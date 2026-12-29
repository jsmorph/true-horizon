#pragma once
// The screen and touch of the Elecrow CrowPanel Advanced 7-inch (ESP32-P4, 1024 x 600, EK79007 over MIPI-DSI).
//
// With -DTH_CABIN2=1 it is the cabin unit v2, with every sensor (Board.h, CabinV2Board.h). Without, it is a bare board on
// the bench: the display, the touch and the simulator only, to measure the frame rate.
//
//   TH_PANEL7=1  the screens drawn at 800 x 480 and enlarged 1.25 times by the pixel accelerator, 1000 x 600
//   TH_PANEL7=2  every page laid out and drawn at 1024 x 600, by both cores (Drawers.h)
//
// Pins, timings and the start-up commands are Elecrow's (example/V1.2, bsp_illuminate) and its EK79007 driver's.
#include "Board.h"
#include <driver/ppa.h>
#include <esp_lcd_mipi_dsi.h>
#include <esp_lcd_panel_io.h>
#include <esp_ldo_regulator.h>
#include <esp_partition.h>

namespace panel7 {
constexpr int glassW = 1024, glassH = 600;
// Each of the two lanes, Mbit/s. Elecrow drives this glass at 900.
#ifndef TH_LANE
#define TH_LANE 900
#endif
constexpr int laneMbps = TH_LANE;
// The clock is a whole division of 240 MHz. 51, as Elecrow asks for, comes out at 60 and 66 pictures a second; that
// is too much for 500 Mbit/s lanes, so there it is 48 and 53. Measured: the flight page keeps 30 a second at both,
// the map and Direct-to lose 1 and 3 at 48.
constexpr int pixelMHz = laneMbps >= 900 ? 51 : 48;
constexpr int backlightPin = 31, touchReset = 40, touchInterrupt = 42;
constexpr bool scaled = TH_PANEL7 == 1;
constexpr int marginX = scaled ? (glassW - 1000) / 2 : 0;

inline bool touchOff = false;
inline void light(unsigned percent) {
  static bool attached = false;
  if (!attached) attached = ledcAttach(backlightPin, 30000, 10);
  if (percent > 100) percent = 100;
  ledcWrite(backlightPin, percent ? percent * 9 + 100 : 0);
}
inline esp_lcd_panel_handle_t begin(int buffers, uint16_t** out) {
  static esp_ldo_channel_handle_t phy, pullups;
  esp_ldo_channel_config_t phyPower = {};
  phyPower.chan_id = 3, phyPower.voltage_mv = 2500;
  ESP_ERROR_CHECK(esp_ldo_acquire_channel(&phyPower, &phy));
  esp_ldo_channel_config_t busPower = {};
  busPower.chan_id = 4, busPower.voltage_mv = 3300;
  esp_ldo_acquire_channel(&busPower, &pullups);

  esp_lcd_dsi_bus_handle_t bus;
  esp_lcd_dsi_bus_config_t b = {};
  b.num_data_lanes = 2;
  b.phy_clk_src = static_cast<decltype(b.phy_clk_src)>(MIPI_DSI_PHY_CLK_SRC_DEFAULT);
  b.lane_bit_rate_mbps = laneMbps;
  ESP_ERROR_CHECK(esp_lcd_new_dsi_bus(&b, &bus));
  esp_lcd_panel_io_handle_t io;
  esp_lcd_dbi_io_config_t d = {};
  d.lcd_cmd_bits = d.lcd_param_bits = 8;
  ESP_ERROR_CHECK(esp_lcd_new_panel_io_dbi(bus, &d, &io));
  esp_lcd_dpi_panel_config_t c = {};
  c.dpi_clk_src = MIPI_DSI_DPI_CLK_SRC_DEFAULT;
  c.dpi_clock_freq_mhz = pixelMHz;
  c.pixel_format = LCD_COLOR_PIXEL_FORMAT_RGB565;
  c.num_fbs = buffers;
  c.video_timing.h_size = glassW, c.video_timing.v_size = glassH;
  c.video_timing.hsync_back_porch = 160, c.video_timing.hsync_pulse_width = 70, c.video_timing.hsync_front_porch = 160;
  c.video_timing.vsync_back_porch = 23, c.video_timing.vsync_pulse_width = 10, c.video_timing.vsync_front_porch = 12;
  esp_lcd_panel_handle_t lcd;
  ESP_ERROR_CHECK(esp_lcd_new_panel_dpi(bus, &c, &lcd));
  esp_lcd_panel_io_tx_param(io, 0x01, nullptr, 0);
  delay(20);
  const uint8_t commands[][2] = {{0xb2, 0x10}, {0x80, 0x8b}, {0x81, 0x78}, {0x82, 0x84}, {0x83, 0x88}, {0x84, 0xa8}, {0x85, 0xe3}, {0x86, 0x88}};
  for (const auto& k : commands) ESP_ERROR_CHECK(esp_lcd_panel_io_tx_param(io, k[0], &k[1], 1));
  esp_lcd_panel_io_tx_param(io, 0x11, nullptr, 0);
  delay(120);
  ESP_ERROR_CHECK(esp_lcd_panel_init(lcd));
  void* fb[3] = {};
  ESP_ERROR_CHECK(esp_lcd_dpi_panel_get_frame_buffer(lcd, buffers, &fb[0], &fb[1], &fb[2]));
  for (int i = 0; i < buffers; i++) {
    out[i] = static_cast<uint16_t*>(fb[i]);
    memset(out[i], 0, glassW * glassH * 2);
    esp_cache_msync(out[i], glassW * glassH * 2, ESP_CACHE_MSYNC_FLAG_DIR_C2M);
  }
  return lcd;
}
// The touch controller takes its address from the interrupt pin as the reset ends: low, 0x5D.
inline void resetTouch() {
  pinMode(touchReset, OUTPUT);
  pinMode(touchInterrupt, OUTPUT);
  digitalWrite(touchReset, LOW);
  digitalWrite(touchInterrupt, LOW);
  delay(15);
  digitalWrite(touchReset, HIGH);
  delay(55);
  pinMode(touchInterrupt, INPUT);
  delay(60);
}
inline void touchToScreen(int& x, int& y) {
  if (!scaled) return;
  x = (x - marginX) * 4 / 5;
  y = y * 4 / 5;
  if (x < 0) x = 0;
}
// One band enlarged into the frame buffer by the pixel accelerator, which works while the next is drawn.
inline ppa_client_handle_t enlarger = nullptr;
inline bool beginEnlarger(ppa_event_callback_t done) {
  ppa_client_config_t c = {};
  c.oper_type = PPA_OPERATION_SRM;
  c.max_pending_trans_num = 4;
  if (ppa_register_client(&c, &enlarger) != ESP_OK) return false;
  ppa_event_callbacks_t cbs = {done};
  return ppa_client_register_event_callbacks(enlarger, &cbs) == ESP_OK;
}
inline bool enlarge(const uint16_t* band, int w, int rows, int top, uint16_t* target, void* user) {
  ppa_srm_oper_config_t o = {};
  o.in.buffer = band;
  o.in.pic_w = o.in.block_w = w;
  o.in.pic_h = o.in.block_h = rows;
  o.in.srm_cm = PPA_SRM_COLOR_MODE_RGB565;
  o.out.buffer = target;
  o.out.buffer_size = glassW * glassH * 2;
  o.out.pic_w = glassW, o.out.pic_h = glassH;
  o.out.block_offset_x = marginX, o.out.block_offset_y = top * 5 / 4;
  o.out.srm_cm = PPA_SRM_COLOR_MODE_RGB565;
  o.scale_x = o.scale_y = 1.25f;
  o.mode = PPA_TRANS_MODE_NON_BLOCKING;
  o.user_data = user;
  return ppa_do_scale_rotate_mirror(enlarger, &o) == ESP_OK;
}
}  // namespace panel7
