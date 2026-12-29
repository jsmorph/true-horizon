// Bring-up check for the cabin unit v2: run it as each part is wired, and it says what answers.
//
// Not the panel's firmware. It flies nothing and keeps nothing, and leaves the screen dark. Load it on the 7-inch
// CrowPanel (hardware 1.x) through its USB-C UART0 socket, open a serial terminal at 115200 and send a key for a part, or
// * for all but the directions. Wiring: hardware/cabin-unit-v2/WIRING.md. Pins: CabinV2Board.h.
#include <CabinV2Board.h>
#include <CabinV2Motion.h>
#include <Wire.h>
#include <driver/i2s_std.h>
#include <esp_chip_info.h>
#include <esp_ldo_regulator.h>
#include "../panel/BoardPower.h"

using namespace cabin2;

int passed = 0, failed = 0;
void say(const char* part, bool good, const char* detail) {
  Serial.printf("%-8s %-22s %s\n", good ? "ok" : "MISSING", part, detail);
  (good ? passed : failed)++;
}
// ---- The board ------------------------------------------------------------------------------
void checkBoard() {
  esp_chip_info_t c;
  esp_chip_info(&c);
  char text[96];
  // The panel's firmware is built for revision 1.x chips. A 3.x chip needs a newer build.
  snprintf(text, sizeof(text), "chip revision %d.%d%s", c.revision / 100, c.revision % 100,
           c.revision >= 300 ? ": the panel's present build does not run on it" : "");
  say("ESP32-P4", c.revision < 300, text);
  snprintf(text, sizeof(text), "%u MB of PSRAM, %u MB of flash", unsigned(ESP.getPsramSize() >> 20), unsigned(ESP.getFlashChipSize() >> 20));
  say("Memory", ESP.getPsramSize() >= 16u << 20, text);
}
// ---- The sensor bus -------------------------------------------------------------------------
int readRegister(uint8_t address, uint8_t reg) {
  Wire1.beginTransmission(address);
  Wire1.write(reg);
  if (Wire1.endTransmission(false) || Wire1.requestFrom(address, uint8_t(1)) != 1) return -1;
  return Wire1.read();
}
void checkBus() {
  struct Part {
    const char* name;
    uint8_t address, reg, id;
  };
  static const Part parts[] = {{"MMC5983MA compass", 0x30, 0x2f, 0x30},
                               {"BMP580 pressure", 0x47, 0x01, 0x50},
                               {"LPS22DF pressure", 0x5c, 0x0f, 0xb4},
                               {"ISM330DHCX motion", 0x6a, 0x0f, 0x6b}};
  if (!digitalRead(sda) || !digitalRead(scl)) Serial.println("         The bus is held low: a short, or a board without power.");
  for (const Part& p : parts) {
    int id = readRegister(p.address, p.reg);
    char text[96];
    if (id < 0)
      snprintf(text, sizeof(text), "nothing at 0x%02X", p.address);
    else
      snprintf(text, sizeof(text), "at 0x%02X, identity 0x%02X%s", p.address, id, id == p.id ? "" : ": not this part");
    say(p.name, id == p.id, text);
  }
  Serial.print("         On the bus:");
  for (uint8_t a = 8; a < 0x78; a++) {
    Wire1.beginTransmission(a);
    if (!Wire1.endTransmission()) Serial.printf(" 0x%02X", a);
  }
  Serial.println();
}
// ---- The battery ----------------------------------------------------------------------------
// The board controller's account of the cell (BoardPower.h). It says nothing of current.
void checkBattery() {
  static BoardPower power;
  for (int poll = 0; poll < 2; poll++) {  // A state is taken when two polls agree.
    uint8_t block[BoardPower::blockBytes];
    for (uint8_t i = 0; i < sizeof(block); i++) {
      Wire.beginTransmission(BoardPower::address);
      Wire.write(i);
      if (Wire.endTransmission(false) || Wire.requestFrom(BoardPower::address, uint8_t(1)) != 1) return say("Battery", false, "the board controller does not answer at 0x2F");
      block[i] = Wire.read();
    }
    power.take(block, millis());
    delay(50);
  }
  char text[96];
  snprintf(text, sizeof(text), "%s, %u.%02u V, %u%%", BoardPower::name(power.state(millis())), power.cellMv / 1000, power.cellMv / 10 % 100, power.percent);
  say("Battery", power.state(millis()) != BoardPower::NoBattery, text);
}
// ---- Serial parts ---------------------------------------------------------------------------
// Listens for `ms` and counts. `seen`: the first of it, with what is not text as dots.
size_t hear(HardwareSerial& port, uint32_t ms, char* seen, size_t room) {
  size_t n = 0;
  for (uint32_t t = millis(); millis() - t < ms;)
    while (port.available()) {
      int c = port.read();
      if (n < room - 1) seen[n] = c >= 32 && c < 127 ? char(c) : '.', seen[n + 1] = 0;
      n++;
    }
  return n;
}
void checkSerial() {
  char seen[49] = "", text[128];
  Serial1.begin(38400, SERIAL_8N1, gpsIn, gpsOut);
  size_t n = hear(Serial1, 2500, seen, sizeof(seen));
  snprintf(text, sizeof(text), "%u bytes at 38400: %s", unsigned(n), seen);
  say("NEO-F10N GPS", strstr(seen, "$G") != nullptr || n > 200, text);

  seen[0] = 0;
  Serial2.begin(1000000, SERIAL_8N1, adsbIn, adsbOut);
  Serial2.print("AT+DEVICE_INFO?\r\n");
  n = hear(Serial2, 2500, seen, sizeof(seen));
  snprintf(text, sizeof(text), "%u bytes at 1000000: %s", unsigned(n), seen);
  say("ADSBee", n > 0, text);

  seen[0] = 0;
  Serial3.begin(115200, SERIAL_8N1, monitorIn, monitorOut);
  Serial3.print("?\n");
  n = hear(Serial3, 1500, seen, sizeof(seen));
  snprintf(text, sizeof(text), "%u bytes at 115200: %s", unsigned(n), seen);
  say("Monitor (NUCLEO)", n > 0, text);
}
// ---- Speaker --------------------------------------------------------------------------------
void checkSpeaker() {
  i2s_chan_handle_t out = nullptr;
  i2s_chan_config_t c = I2S_CHANNEL_DEFAULT_CONFIG(I2S_NUM_AUTO, I2S_ROLE_MASTER);
  if (i2s_new_channel(&c, &out, nullptr) != ESP_OK) return say("Speaker", false, "no audio channel");
  i2s_std_config_t s = {};
  s.clk_cfg = I2S_STD_CLK_DEFAULT_CONFIG(16000);
  s.slot_cfg = I2S_STD_PHILIPS_SLOT_DEFAULT_CONFIG(I2S_DATA_BIT_WIDTH_16BIT, I2S_SLOT_MODE_STEREO);
  s.gpio_cfg.mclk = I2S_GPIO_UNUSED, s.gpio_cfg.din = I2S_GPIO_UNUSED;
  s.gpio_cfg.bclk = gpio_num_t(bitClock), s.gpio_cfg.ws = gpio_num_t(wordSelect), s.gpio_cfg.dout = gpio_num_t(audio);
  i2s_channel_init_std_mode(out, &s);
  i2s_channel_enable(out);
  digitalWrite(ampOff, LOW);
  static int16_t tone[320 * 2];
  for (int k = 0; k < 25; k++) {  // Half a second of 800 Hz, quiet.
    for (int i = 0; i < 320; i++) tone[2 * i] = tone[2 * i + 1] = int16_t(3000 * sinf(2 * PI * i / 20));
    size_t wrote;
    i2s_channel_write(out, tone, sizeof(tone), &wrote, 200);
  }
  digitalWrite(ampOff, HIGH);
  i2s_channel_disable(out);
  i2s_del_channel(out);
  Serial.println("listen   Speaker                half a second of tone was sent. Nothing checks it but you");
}
// ---- Which way the motion parts face ---------------------------------------------------------
struct WireBus {
  bool read(uint8_t address, uint8_t reg, uint8_t* out, uint8_t n) {
    Wire1.beginTransmission(address);
    Wire1.write(reg);
    return !Wire1.endTransmission(false) && Wire1.requestFrom(address, n) == n && Wire1.readBytes(out, n) == n;
  }
  bool write(uint8_t address, uint8_t reg, uint8_t value) {
    Wire1.beginTransmission(address);
    Wire1.write(reg);
    Wire1.write(value);
    return !Wire1.endTransmission();
  }
  void wait(int ms) { delay(ms); }
};
// How each chip sits on its board comes from the makers' drawings. These four poses prove it. If one is wrong, correct
// motionAxes or compassAxes in CabinV2Motion.h; both programs then follow.
void checkMotion() {
  WireBus bus;
  Motion<WireBus> motion{bus};
  Compass<WireBus> compass{bus};
  bool m = motion.begin(), c = compass.begin();
  say("Motion sensor runs", m, m ? "417 samples a second" : "it did not take its settings");
  say("Compass runs", c, c ? "" : "it did not start");
  if (!m) return;
  Serial.println("         For 40 s, forward / left / up. Unit standing, screen towards you, expect:");
  Serial.println("           still:                    g near 0 / 0 / +1");
  Serial.println("           top tipped towards you:   first g rises above 0 while tipped, second turn is negative");
  Serial.println("           turned left (seen from above): third turn is positive");
  Serial.println("           facing north, level:      first field positive, second near 0, third negative (Canada)");
  float field[3] = {NAN, NAN, NAN}, g[3] = {}, w[3] = {};
  uint32_t end = millis() + 40000, told = 0, read = 0;
  while (int32_t(millis() - end) < 0 && !Serial.available()) {
    uint32_t now = millis();
    bool answered = true;
    Sample s;
    if (now - read >= 10 && (read = now, motion.take(s)) && s.count) memcpy(g, s.accel, sizeof(g)), memcpy(w, s.gyro, sizeof(w));
    if (c) compass.take(now, field, answered);
    if (now - told >= 500) {
      told = now;
      Serial.printf("         g %+.2f %+.2f %+.2f   turn %+5.0f %+5.0f %+5.0f deg/s   field %+4.0f %+4.0f %+4.0f uT\n", g[0] / standardGravity,
                    g[1] / standardGravity, g[2] / standardGravity, w[0] / degree, w[1] / degree, w[2] / degree, field[0], field[1], field[2]);
    }
    delay(2);
  }
}
// ---- Asked for ------------------------------------------------------------------------------
void help() {
  Serial.println("\nTrue Horizon cabin unit v2, wiring check. *: all but the directions. b board, i sensor bus, s serial parts, v battery,");
  Serial.println("a speaker, m motion and compass directions. MISSING means it did not answer.");
}
void setup() {
  pinMode(ampOff, OUTPUT);
  digitalWrite(ampOff, HIGH);
  pinMode(dimming, OUTPUT);  // The screen has no picture here: dark.
  digitalWrite(dimming, LOW);
  Serial.begin(115200);
  static esp_ldo_channel_handle_t busPower;  // The board's own bus has no level until this is on.
  esp_ldo_channel_config_t c = {};
  c.chan_id = 4, c.voltage_mv = 3300;
  esp_ldo_acquire_channel(&c, &busPower);
  Wire.begin(boardSda, boardScl, 100000);
  Wire1.begin(sda, scl, 400000);
  Wire1.setTimeOut(50);
  delay(500);
  help();
}
void loop() {
  int key = Serial.read();
  if (key < 0) return delay(5);
  if (key == '\n' || key == '\r') return;  // A terminal that sends a key only with Enter must not start anything more.
  passed = failed = 0;
  bool all = key == '*';
  if (all || key == 'b') checkBoard();
  if (all || key == 'i') checkBus();
  if (all || key == 's') checkSerial();
  if (all || key == 'v') checkBattery();
  if (all || key == 'a') checkSpeaker();
  if (key == 'm') checkMotion();
  if (all) Serial.printf("\n%d answered, %d missing.\n", passed, failed);
  if (key == '?' || key == 'h') help();
}
