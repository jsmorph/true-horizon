#pragma once
#include <stdint.h>

namespace chooserShadow {
// One history per panel chooser. Zero initialization also works at clock tick zero.
struct History {
  uint64_t airport = 0, rival = 0, since = 0, time = 0;
  uint16_t excluded = 0xffff;
  bool started = false;
};
}  // namespace chooserShadow
