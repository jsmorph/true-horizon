#pragma once
// Two cores draw one frame. Each takes the next band not yet begun, draws it in a buffer in internal memory and
// sends it to the frame buffer, so neither waits for the other until the last band. There is a buffer more than
// there are cores: one is on its way out while both draw. What a band
// changes as it is drawn is each core's own (`drawer`, Glass.h); what a frame works out once is worked out before
// the bands begin (drawFrame, panel.ino). Used by the 7-inch build.
//
// The copies are set up once. The stock memory copy (esp_async_memcpy) allocates two descriptor lists, fills them,
// and frees them again for every piece it moves: 96 pieces a frame took the drawing core 7 ms.
#include <esp_cache.h>
#include <esp_heap_caps.h>
#include <esp_private/gdma.h>
#include <esp_private/gdma_link.h>
#include <atomic>

namespace drawers {
constexpr size_t itemBytes = 4032;  // The most one descriptor moves, in whole cache lines.
// Four of 16 rows, 128 KB. Measured on the 7-inch CrowPanel with the pod's and the phone's radios on, flight display,
// map and Direct-to: 27, 33 and 36 frames a second with 77 KB of this memory always free. Three of 32 rows gave 26, 23
// and 40, because the radios left no room for the third.
// Three of 24 rows: 27.5, 28 and 42, with 59 KB.
constexpr int bufferCount = 4;
inline QueueHandle_t buffers = nullptr;  // Those free to draw in.
inline uint8_t* takeBuffer() {
  uint8_t* b = nullptr;
  xQueueReceive(buffers, &b, portMAX_DELAY);
  return b;
}
// The radio's driver stops the panel when it finds no internal memory (RadioRoom.h). So the buffers past two go back
// to the heap, one at a time and for good, whenever less than this is free.
// Called between frames, when every buffer is in the queue.
constexpr size_t roomForOthers = 48 * 1024;
inline int buffersHeld = bufferCount;
inline bool makeRoom() {
  if (buffersHeld <= 2 || heap_caps_get_free_size(MALLOC_CAP_INTERNAL | MALLOC_CAP_DMA) >= roomForOthers) return false;
  heap_caps_free(takeBuffer());
  buffersHeld--;
  return true;
}
struct Copier {
  gdma_channel_handle_t out = nullptr, in = nullptr;
  gdma_link_list_handle_t from = nullptr, to = nullptr;
  SemaphoreHandle_t idle = nullptr;
  uint8_t* sending = nullptr;

  static bool IRAM_ATTR landed(gdma_channel_handle_t, gdma_event_data_t*, void* self) {
    BaseType_t woken = pdFALSE;
    Copier& c = *static_cast<Copier*>(self);
    xQueueSendFromISR(buffers, &c.sending, &woken);
    xSemaphoreGiveFromISR(c.idle, &woken);
    return woken == pdTRUE;
  }
  static bool mount(gdma_link_list_handle_t list, void* at, size_t bytes) {
    gdma_buffer_mount_config_t m = {};
    m.buffer = at;
    m.buffer_alignment = 64;
    m.length = bytes;
    m.flags.mark_eof = m.flags.mark_final = 1;
    return gdma_link_mount_buffers(list, 0, &m, 1, nullptr) == ESP_OK;
  }
  // Each send copies `size` bytes at most.
  bool begin(size_t bytes) {
    idle = xSemaphoreCreateBinary();
    if (!idle) return false;
    xSemaphoreGive(idle);
    gdma_channel_alloc_config_t c = {};
    c.direction = GDMA_CHANNEL_DIRECTION_TX;
    if (gdma_new_axi_channel(&c, &out) != ESP_OK) return false;
    c.direction = GDMA_CHANNEL_DIRECTION_RX;
    c.sibling_chan = out;
    if (gdma_new_axi_channel(&c, &in) != ESP_OK) return false;
    uint32_t free = 0;
    gdma_get_free_m2m_trig_id_mask(out, &free);
    if (!free) return false;
    gdma_trigger_t trigger = GDMA_MAKE_TRIGGER(GDMA_TRIG_PERIPH_M2M, 0);
    trigger.instance_id = __builtin_ctz(free);
    if (gdma_connect(out, trigger) != ESP_OK || gdma_connect(in, trigger) != ESP_OK) return false;
    gdma_strategy_config_t s = {};
    s.auto_update_desc = true;
    s.eof_till_data_popped = true;
    gdma_apply_strategy(out, &s);
    gdma_apply_strategy(in, &s);
    gdma_transfer_config_t t = {};
    t.max_data_burst_size = 128;
    t.access_ext_mem = true;
    if (gdma_config_transfer(out, &t) != ESP_OK || gdma_config_transfer(in, &t) != ESP_OK) return false;
    gdma_link_list_config_t l = {};
    l.num_items = (bytes + itemBytes - 1) / itemBytes + 1;
    l.item_alignment = 8;
    if (gdma_new_link_list(&l, &from) != ESP_OK || gdma_new_link_list(&l, &to) != ESP_OK) return false;
    gdma_rx_event_callbacks_t cb = {};
    cb.on_recv_eof = landed;
    return gdma_register_rx_event_callbacks(in, &cb, this) == ESP_OK;
  }
  void wait() { xSemaphoreTake(idle, portMAX_DELAY); }  // Its last copy has landed.
  // Sends a buffer, 64-byte aligned, once the copy before it has landed, and gives it back when it has.
  bool send(uint8_t* buffer, void* target, size_t bytes) {
    wait();
    sending = buffer;
    // The band leaves the processor's cache once, whole. The frame buffer was never in it.
    esp_cache_msync(buffer, bytes, ESP_CACHE_MSYNC_FLAG_DIR_C2M);
    if (mount(from, buffer, bytes) && mount(to, target, bytes) &&
        gdma_start(in, gdma_link_get_head_addr(to)) == ESP_OK && gdma_start(out, gdma_link_get_head_addr(from)) == ESP_OK)
      return true;
    memcpy(target, buffer, bytes);  // Slower, and the same picture.
    esp_cache_msync(target, bytes, ESP_CACHE_MSYNC_FLAG_DIR_C2M);
    xQueueSend(buffers, &buffer, portMAX_DELAY);
    xSemaphoreGive(idle);
    return false;
  }
};
inline Copier copier[2];
inline std::atomic<int> nextBand{0};
inline std::atomic<bool> stop{false};  // A touch wants the next frame: no more bands of this one.
inline TaskHandle_t helper = nullptr;
inline SemaphoreHandle_t helperDone = nullptr;
inline void (*drawBands)() = nullptr;  // The sketch's: draws bands until there are none left.
inline uint32_t helperMicros = 0;      // What the helper drew of the last frame.
inline void (*job)(int) = nullptr;    // Another piece of work to share, in place of the bands.
inline void helperRun(void*) {
  drawer = 1;
  for (;;) {
    ulTaskNotifyTake(pdTRUE, portMAX_DELAY);
    uint32_t began = micros();
    if (job)
      job(1);
    else
      drawBands();
    helperMicros = micros() - began;
    xSemaphoreGive(helperDone);
  }
}
// The faces, from flash to PSRAM (Glass.h, fontAt): the linker lays them side by side.
inline void moveFonts() {
  const char *low = nullptr, *high = nullptr;
  auto hold = [&](const void* at, size_t bytes) {
    const char* p = static_cast<const char*>(at);
    if (!low || p < low) low = p;
    if (!high || p + bytes > high) high = p + bytes;
  };
  for (const Font* f : {&k40, &k29, &k26, &k22, &k19, &k17, &k14, &b20, &b15s, &b13s, &b15, &b13, &b12}) {
    const Glyph& last = f->glyphs[f->count - 1];
    size_t bytes = 0;
    for (int i = 0; i < f->count; i++) {
      size_t end = f->glyphs[i].offset + size_t((f->glyphs[i].w + 1) / 2) * f->glyphs[i].h;
      if (end > bytes) bytes = end;
    }
    hold(f->glyphs, reinterpret_cast<const char*>(&last + 1) - reinterpret_cast<const char*>(f->glyphs));
    hold(f->data, bytes);
  }
  size_t bytes = size_t(high - low), slack = uintptr_t(low) & 63;
  if (bytes > 400000) return;  // Not side by side after all: they stay.
  char* to = static_cast<char*>(heap_caps_aligned_alloc(64, bytes + 64, MALLOC_CAP_SPIRAM));
  if (!to) return;
  memcpy(to + slack, low, bytes);
  fontsMoved = (to + slack) - low;
}
// `priority` above the terrain's worker and the card's reader, below the attitude sensor's and the radio's.
// Runs `work` on both cores at once, 0 here and 1 on the helper, and returns when both are done.
inline void both(void (*work)(int)) {
  job = work;
  xTaskNotifyGive(helper);
  work(0);
  xSemaphoreTake(helperDone, portMAX_DELAY);
  job = nullptr;
}
inline bool begin(size_t bytes, void (*draw)(), int priority) {
  moveFonts();
  buffers = xQueueCreate(bufferCount, sizeof(uint8_t*));
  if (!buffers) return false;
  for (int i = 0; i < bufferCount; i++) {
    uint8_t* b = static_cast<uint8_t*>(heap_caps_aligned_alloc(64, bytes, MALLOC_CAP_INTERNAL | MALLOC_CAP_DMA));
    if (!b) return false;
    xQueueSend(buffers, &b, 0);
  }
  drawBands = draw;
  helperDone = xSemaphoreCreateBinary();
  if (!helperDone || !copier[0].begin(bytes) || !copier[1].begin(bytes)) return false;
  return xTaskCreatePinnedToCore(helperRun, "drawer", 8192, nullptr, priority, &helper, 0) == pdPASS;
}
}  // namespace drawers
