#pragma once
// Bench only (Panel7.h): where each core's time goes. A timer interrupt on the core notes the instruction it
// interrupted, about 10,000 times a second; USB '%' starts it and '^' sends what it saw, for tools on the desk
// to put names to. Off unless asked for.
#include <driver/gptimer.h>
namespace profile7 {
constexpr unsigned most = 9000;
inline uint32_t *seen[2] = {}, *from[2] = {};
inline volatile unsigned count[2] = {};
inline volatile uint32_t cycles0[2], instret0[2];
inline bool IRAM_ATTR tick(gptimer_handle_t, const gptimer_alarm_event_data_t*, void* core) {
  uint32_t pc;
  asm volatile("csrr %0, mepc" : "=r"(pc));
  int c = int(intptr_t(core));
  if (count[c] < most) {
    // The interrupted task's registers lie at the top of its saved stack: mepc, then ra, its caller.
    const uint32_t* frame = *reinterpret_cast<const uint32_t* const*>(xTaskGetCurrentTaskHandle());
    seen[c][count[c]] = pc;
    from[c][count[c]] = frame ? frame[1] : 0;
    count[c] = count[c] + 1;
  }
  return false;
}
inline void arm(void* core) {
  gptimer_handle_t t;
  gptimer_config_t c = {};
  c.clk_src = GPTIMER_CLK_SRC_DEFAULT;
  c.direction = GPTIMER_COUNT_UP;
  c.resolution_hz = 1000000;
  if (gptimer_new_timer(&c, &t) != ESP_OK) return;
  gptimer_event_callbacks_t cb = {tick};
  gptimer_register_event_callbacks(t, &cb, core);
  gptimer_alarm_config_t a = {};
  a.alarm_count = 97;
  a.flags.auto_reload_on_alarm = true;
  gptimer_set_alarm_action(t, &a);
  gptimer_enable(t);
  gptimer_start(t);
}
inline void start() {
  static bool armed = false;
  for (int c = 0; c < 2; c++) {
    if (!seen[c]) seen[c] = static_cast<uint32_t*>(heap_caps_malloc(most * 4, MALLOC_CAP_SPIRAM));
    if (!from[c]) from[c] = static_cast<uint32_t*>(heap_caps_malloc(most * 4, MALLOC_CAP_SPIRAM));
    count[c] = 0;
  }
  if (armed) return;
  armed = true;
  arm(reinterpret_cast<void*>(1));
  xTaskCreatePinnedToCore([](void*) { arm(nullptr); vTaskDelete(nullptr); }, "arm0", 4096, nullptr, 5, nullptr, 0);
}
inline void send() {
  for (int c = 0; c < 2; c++) {
    Serial.printf("PROFILE core=%d n=%u\n", c, count[c]);
    for (unsigned i = 0; i < count[c]; i++) feedLoopWDT(), Serial.printf(i % 6 == 5 ? "%lx,%lx\n" : "%lx,%lx ", (unsigned long)seen[c][i], (unsigned long)from[c][i]);
    Serial.println("\nPROFILE end");
  }
}
}  // namespace profile7
