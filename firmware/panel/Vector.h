#pragma once
// Eight pixels at a time, with the ESP32-P4's vector unit (the maker calls it PIE). The 7-inch build fills the
// ground with it. Its plain twin draws the same pixels on the desktop, and compare() checks one against the
// other on the board.
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#if defined(ARDUINO_ARCH_ESP32) && TH_PANEL7 == 2
#define TH_VECTOR 1
#else
#define TH_VECTOR 0
#endif
namespace vec {
// A run of a row: its colour at the first pixel of its first block of eight, the step from a pixel to the next
// and the step from a block to the next. Signed; red and blue in 1/512 of a unit and green in 1/256. The adds
// saturate, so between a block's ends a colour may leave its channel by as much again, not more: `steep`.
struct Run {
  int16_t r, g, b;  // Side by side: the assembler takes this load's step doubled, and "4" moves it on by two bytes.
  int16_t dr, dg, db;
  int16_t sr, sg, sb;
};
constexpr float steep = 3.9f;  // The most units a pixel the adds have room for over a block.
constexpr int span = 128;      // Pixels before a run is taken afresh: its steps' rounding stays under 1/16 of a unit.
struct alignas(16) Lanes {
  uint16_t v[8];
};
#if defined(ARDUINO_ARCH_ESP32)
#define TH_FAST DRAM_ATTR
#else
#define TH_FAST
#endif
// In the order the loop reads them.
inline const TH_FAST Lanes constants[] = {
    {{0, 512, 1024, 1536, 2048, 2560, 3072, 3584}},                                           // Each lane's place, x 512.
    {{0xF800, 0xF800, 0xF800, 0xF800, 0xF800, 0xF800, 0xF800, 0xF800}},                       // Red's field.
    {{0x07E0, 0x07E0, 0x07E0, 0x07E0, 0x07E0, 0x07E0, 0x07E0, 0x07E0}},                       // Green's.
    {{64, 64, 64, 64, 64, 64, 64, 64}},                                                       // Green to its field.
    {{2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048}},                                       // Red to its.
    {{1, 1, 1, 1, 1, 1, 1, 1}},                                                               // And blue.
};
// The 4 x 4 ordered dither, (n + .5) / 16 of a unit, by row: for red and blue, then for green.
#define TH_DITHER(a, b, c, d) \
  {{a * 32 + 16, b * 32 + 16, c * 32 + 16, d * 32 + 16, a * 32 + 16, b * 32 + 16, c * 32 + 16, d * 32 + 16}}, \
  {{a * 16 + 8, b * 16 + 8, c * 16 + 8, d * 16 + 8, a * 16 + 8, b * 16 + 8, c * 16 + 8, d * 16 + 8}}
inline const TH_FAST Lanes dither[8] = {TH_DITHER(0, 8, 2, 10), TH_DITHER(12, 4, 14, 6), TH_DITHER(3, 11, 1, 9),
                                        TH_DITHER(15, 7, 13, 5)};
#undef TH_DITHER
#define TH_M(n, k) uint16_t((n) >= (k) ? 0xffff : 0)
#define TH_FROM(k) {{TH_M(0, k), TH_M(1, k), TH_M(2, k), TH_M(3, k), TH_M(4, k), TH_M(5, k), TH_M(6, k), TH_M(7, k)}}
#define TH_UPTO(k) {{TH_M(k, 0), TH_M(k, 1), TH_M(k, 2), TH_M(k, 3), TH_M(k, 4), TH_M(k, 5), TH_M(k, 6), TH_M(k, 7)}}
inline const TH_FAST Lanes from[8] = {TH_FROM(0), TH_FROM(1), TH_FROM(2), TH_FROM(3), TH_FROM(4), TH_FROM(5), TH_FROM(6), TH_FROM(7)};
inline const TH_FAST Lanes upTo[8] = {TH_UPTO(0), TH_UPTO(1), TH_UPTO(2), TH_UPTO(3), TH_UPTO(4), TH_UPTO(5), TH_UPTO(6), TH_UPTO(7)};
#undef TH_M
#undef TH_FROM
#undef TH_UPTO

// `out`: a block of eight, 16-byte aligned; `blocks` of them, the first written where `first` is set and the
// last where `last` is.
inline void runPlain(uint16_t* out, int blocks, const Run* run, const Lanes* row, const Lanes* first, const Lanes* last) {
  auto held = [](int32_t v) { return int16_t(v > 32767 ? 32767 : v < -32768 ? -32768 : v); };
  int16_t r[8], g[8], b[8];
  for (int k = 0; k < 8; k++) {
    r[k] = held(held(int16_t(run->r) + held((int16_t(run->dr) * k * 512) >> 9)) + row[0].v[k]);
    b[k] = held(held(int16_t(run->b) + held((int16_t(run->db) * k * 512) >> 9)) + row[0].v[k]);
    g[k] = held(held(int16_t(run->g) + held((int16_t(run->dg) * k * 512) >> 9)) + row[1].v[k]);
  }
  for (int n = 0; n < blocks; n++, out += 8)
    for (int k = 0; k < 8; k++) {
      bool on = (n || first->v[k]) && (n < blocks - 1 || last->v[k]);
      if (on) out[k] = uint16_t((r[k] << 2 & 0xF800) | (g[k] >> 3 & 0x07E0) | (b[k] >> 9 & 0x1F));
      r[k] = held(r[k] + int16_t(run->sr)), g[k] = held(g[k] + int16_t(run->sg)), b[k] = held(b[k] + int16_t(run->sb));
    }
}
// The rows of a triangle between two edges and two columns, inside the band. Its place in
// memory is the loop's: Vector.S reads it by offset.
struct alignas(16) Rows {
  Lanes ramp[3];           // The loop's own.
  int16_t base[4];         // And this.
  int16_t d[3], pad;       // Red's, green's and blue's step a pixel, as a Run has them,
  int16_t s[3], pad2;      // and a block.
  uint32_t left, leftStep, right, rightStep;  // The edges at this row's middle, in 1/4096 of a pixel.
  int32_t r, g, b;         // The colours this row would have at x = 0, in 1/65536 of a unit,
  int32_t dr, dg, db;      // their steps a pixel,
  int32_t drY, dgY, dbY;   // and a row.
  uint16_t* line;          // The row's first pixel.
  int32_t y, count;        // The row, and how many are left.
  int32_t from, to;        // The columns to fill: a span of them at most.
};
static_assert(sizeof(void*) != 4 || (offsetof(Rows, base) == 48 && offsetof(Rows, left) == 72 && offsetof(Rows, r) == 88 &&
                                      offsetof(Rows, line) == 124 && offsetof(Rows, count) == 132),
              "as Vector.S has them");
inline void rowsPlain(Rows* t, int width) {
  for (; t->count > 0; t->count--) {
    int x0 = int32_t(t->left + 2047) >> 12, x1 = int32_t(t->right + 2047) >> 12;
    if (x0 < t->from) x0 = t->from;
    if (x1 > t->to) x1 = t->to;
    if (x0 < x1) {
      int start = x0 & ~7;
      Run run{int16_t((uint32_t(t->r) + uint32_t(t->dr) * start) >> 7), int16_t((uint32_t(t->g) + uint32_t(t->dg) * start) >> 8),
              int16_t((uint32_t(t->b) + uint32_t(t->db) * start) >> 7), t->d[0], t->d[1], t->d[2], t->s[0], t->s[1], t->s[2]};
      runPlain(t->line + start, ((x1 - 1) >> 3) - (start >> 3) + 1, &run, dither + 2 * (t->y & 3), from + (x0 & 7), upTo + ((x1 - 1) & 7));
    }
    t->left += t->leftStep, t->right += t->rightStep;
    t->r += t->drY, t->g += t->dgY, t->b += t->dbY;
    t->line += width, t->y++;
  }
}
#if TH_VECTOR
extern "C" void th_vec_run(uint16_t* out, int blocks, const Run* run, const Lanes* row, const Lanes* first, const Lanes* last,
                           const Lanes* constants);
extern "C" void th_vec_rows(Rows* t, int widthBytes, const Lanes* constants, const Lanes* dither, const Lanes* from, const Lanes* upTo);
extern "C" void th_vec_fill(uint16_t* out, int blocks, const uint16_t* pattern);  // One block, repeated.
inline void run(uint16_t* out, int blocks, const Run* r, const Lanes* row, const Lanes* first, const Lanes* last) {
  th_vec_run(out, blocks, r, row, first, last, constants);
}
inline void rows(Rows* t, int width) { th_vec_rows(t, width * 2, constants, dither, from, upTo); }
inline void fill(uint16_t* out, int blocks, const uint16_t* pattern) { th_vec_fill(out, blocks, pattern); }
#else
inline void run(uint16_t* out, int blocks, const Run* r, const Lanes* row, const Lanes* first, const Lanes* last) {
  runPlain(out, blocks, r, row, first, last);
}
inline void rows(Rows* t, int width) { rowsPlain(t, width); }
inline void fill(uint16_t* out, int blocks, const uint16_t* pattern) {
  for (; blocks-- > 0; out += 8) memcpy(out, pattern, 16);
}
#endif
#if TH_VECTOR
// The board's own check: runs of every length and slope the fill makes, drawn both ways.
inline bool compare(unsigned& runs) {
  static uint16_t* both = nullptr;
  if (!both) both = static_cast<uint16_t*>(heap_caps_aligned_alloc(16, 640, MALLOC_CAP_INTERNAL));
  if (!both) return false;
  uint16_t *a = both, *b = both + 160;
  static uint32_t seed = 2463534242u;
  auto next = [] { return seed ^= seed << 13, seed ^= seed >> 17, seed ^= seed << 5; };
  auto some = [&](float top) { return top * ((next() >> 9) % 10001) / 10000; };
  for (runs = 0; runs < 20000; runs++) {
    for (int i = 0; i < 144; i++) a[i] = b[i] = uint16_t(next() >> 7);
    int x0 = (next() >> 9) % 8, x1 = x0 + 1 + (next() >> 9) % span;
    Run r;
    // Between two colours inside their channels, as the terrain's are.
    auto channel = [&](float top, float unit, int16_t& at, int16_t& step, int16_t& block) {
      float v0 = .03f + some(top - .03f), v1 = .03f + some(top - .03f), d = (v1 - v0) / (x1 - x0);
      if (d > steep) d = steep;
      if (d < -steep) d = -steep;
      at = int16_t((v0 - d * x0) * unit), step = int16_t(d * unit), block = int16_t(d * 8 * unit);
    };
    channel(30, 512, r.r, r.dr, r.sr), channel(62, 256, r.g, r.dg, r.sg), channel(30, 512, r.b, r.db, r.sb);
    int blocks = (x1 + 7) / 8, row = (next() >> 9) % 4;
    run(a, blocks, &r, dither + 2 * row, from + x0, upTo + (x1 - 1) % 8);
    runPlain(b, blocks, &r, dither + 2 * row, from + x0, upTo + (x1 - 1) % 8);
    if (memcmp(a, b, 288)) {
      for (int i = 0; i < 144; i++)
        if (a[i] != b[i]) {
          Serial.printf("VECTOR differs: x %d..%d at %d, %04x not %04x\n", x0, x1, i, a[i], b[i]);
          break;
        }
      return false;
    }
  }
  // And whole triangles' rows: 16 rows of 128.
  uint16_t* big = static_cast<uint16_t*>(heap_caps_aligned_alloc(16, 2 * 16 * 128 * 2, MALLOC_CAP_SPIRAM));
  if (!big) return false;
  bool same = true;
  for (int k = 0; k < 2000 && same; k++, runs++) {
    for (int i = 0; i < 2 * 16 * 128; i++) big[i] = 0x1234;
    Rows t[2]{};
    float l = some(60), w = some(60), ls = some(4) - 2, rs = some(4) - 2;
    t[0].left = uint32_t(int32_t(l * 4096)), t[0].right = uint32_t(int32_t((l + w) * 4096));
    t[0].leftStep = uint32_t(int32_t(fmaxf(ls, -l / 16) * 4096)), t[0].rightStep = uint32_t(int32_t(fminf(rs, (127 - l - w) / 16) * 4096));
    float d[3], dy[3], at[3];
    for (int c = 0; c < 3; c++) d[c] = some(.2f) - .1f, dy[c] = some(.2f) - .1f, at[c] = 15;
    t[0].r = int32_t(at[0] * 65536), t[0].g = int32_t(at[1] * 65536), t[0].b = int32_t(at[2] * 65536);
    t[0].dr = int32_t(d[0] * 65536), t[0].dg = int32_t(d[1] * 65536), t[0].db = int32_t(d[2] * 65536);
    t[0].drY = int32_t(dy[0] * 65536), t[0].dgY = int32_t(dy[1] * 65536), t[0].dbY = int32_t(dy[2] * 65536);
    t[0].d[0] = int16_t(t[0].dr >> 7), t[0].d[1] = int16_t(t[0].dg >> 8), t[0].d[2] = int16_t(t[0].db >> 7);
    t[0].s[0] = int16_t(t[0].dr >> 4), t[0].s[1] = int16_t(t[0].dg >> 5), t[0].s[2] = int16_t(t[0].db >> 4);
    t[0].y = k, t[0].count = 16, t[0].from = k % 3 ? 0 : 20, t[0].to = k % 5 ? 128 : 90;
    t[1] = t[0];
    t[0].line = big, t[1].line = big + 16 * 128;
    rows(&t[0], 128), rowsPlain(&t[1], 128);
    same = !memcmp(big, big + 16 * 128, 16 * 128 * 2) && t[0].left == t[1].left && t[0].r == t[1].r && t[0].y == t[1].y;
    if (!same) {
      for (int i = 0; i < 16 * 128; i++)
        if (big[i] != big[16 * 128 + i]) {
          Serial.printf("VECTOR rows differ: %d,%d %04x not %04x\n", i & 127, i >> 7, big[i], big[16 * 128 + i]);
          break;
        }
    }
  }
  heap_caps_free(big);
  return same;
}
#endif
}  // namespace vec
