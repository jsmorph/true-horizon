#pragma once
#include <stdint.h>

namespace chooserShadow {
// One caller, the panel task. Initialize once before processing any frames.
struct Wasm {
  bool begin();
  uint32_t peakPoolBytes();
  void end();
  bool offer(const uint64_t (&in)[10], uint64_t& out);
  bool settle(const uint64_t (&in)[7], uint64_t (&out)[3]);
};
}  // namespace chooserShadow

extern "C" {
bool shadow_init(void);
bool shadow_offer(const uint64_t*, uint64_t*);
bool shadow_settle(const uint64_t*, uint64_t*);
}

namespace chooserShadow {
struct Native {
  bool begin() { return shadow_init(); }
  void end() {}
  bool offer(const uint64_t (&in)[10], uint64_t& out) { return shadow_offer(in, &out); }
  bool settle(const uint64_t (&in)[7], uint64_t (&out)[3]) { return shadow_settle(in, out); }
};
}  // namespace chooserShadow
