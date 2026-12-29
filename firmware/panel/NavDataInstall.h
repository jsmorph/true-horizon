#pragma once
// The card's set of airports, navaids and fixes (navdata/navdata.bin, tools/navdata.py) installed
// into the panel's own flash, and used from there at every start (NavDataSet.h).
//
// The card is read seconds after power-up, once the pod radio has brought up the SD host
// (TerrainCard.h), and the flight display is lit long before. So a set found on the card is never
// put in use where it lies: the panel copies it into the "navdata" partition (partitions.csv),
// reads it back, and restarts, and the next start takes it from the flash before anything reads
// it. As soon as the card is read, at a start on the ground (mayInstall), and only when it is not the set
// installed already nor older than the one in use. The installed set then outlasts the card.
//
// The screen is dark while the flash is written. Each erase and write stops the caches, and with them the
// interrupt that hands the glass its next picture: the picture is lost and found again many times a second,
// a rapid flashing over the whole screen. So the page says what is coming, and the backlight is off for it.
//
// An install cut short leaves the partition without a whole set: the header is written last,
// after the body, and is checked with the body's CRC at every start. Without a whole set there the
// panel uses the firmware's own.
#include <esp_partition.h>
#include <esp_system.h>
#include <esp_heap_caps.h>
#include <Preferences.h>
#include <stdio.h>
#include <string.h>
#include "NavDataSet.h"

namespace navinstall {
constexpr uint32_t sector = 4096, block = 65536;  // The least the flash erases, and the most: a block takes hardly longer.
inline navdata::PackHeader installed{};
inline bool installedValid = false;
constexpr uint8_t mostTries = 2;  // A set whose install has ended the panel this often is not tried again.

// The tries at the card's set that never finished, kept through a restart: an install the panel
// died in would otherwise be started again at every power-up. Cleared once a set is installed.
inline uint8_t triesAt(uint32_t crc, bool add) {
  Preferences p;
  if (!p.begin("navinstall", false)) return 0;
  uint8_t tries = p.getUInt("crc", 0) == crc ? p.getUChar("tries", 0) : 0;
  if (add) {
    p.putUInt("crc", crc);
    p.putUChar("tries", ++tries);
  }
  p.end();
  return tries;
}
inline void triesClear() {
  Preferences p;
  if (p.begin("navinstall", false)) {
    p.clear();
    p.end();
  }
}

inline const esp_partition_t* partition() {
  return esp_partition_find_first(ESP_PARTITION_TYPE_DATA, esp_partition_subtype_t(0x40), "navdata");
}

// From setup(), before anything reads the nav data: the installed set, if it is whole, into PSRAM
// and in use.
inline void boot() {
  const esp_partition_t* p = partition();
  if (!p) {
    logNote("PANEL NAVDATA firmware: no navdata partition");
    return;
  }
  navdata::PackHeader h;
  if (esp_partition_read(p, 0, &h, sizeof(h)) != ESP_OK || !navdata::plausible(h) || sizeof(h) + h.bodyBytes > p->size) {
    logNote("PANEL NAVDATA firmware: none installed");
    return;
  }
  size_t size = sizeof(h) + h.bodyBytes;
  uint32_t started = millis();
  uint8_t* data = static_cast<uint8_t*>(heap_caps_malloc(size, MALLOC_CAP_SPIRAM));
  if (!data || esp_partition_read(p, 0, data, size) != ESP_OK || !navdata::check(data, size)) {
    free(data);
    installedBad = true;
    logNote("PANEL NAVDATA firmware: the installed set failed its checks");
    return;
  }
  installed = h, installedValid = true;
  if (navdata::builtinNewer(h)) {
    free(data);
    installedShadowed = true;
    logNote("PANEL NAVDATA firmware: newer than the installed %s of %s", h.region, h.airportsDate);
    return;
  }
  navdata::use(data, size);
  logNote("PANEL NAVDATA installed region=\"%s\" airports=%u navaids=%u fixes=%u date=%s bytes=%u ms=%lu", h.region,
          unsigned(h.airports), unsigned(h.navaids), unsigned(h.fixes), h.airportsDate, unsigned(size),
          (unsigned long)(millis() - started));
}

// Whether this start, and what speed is known, let a set go in.
inline bool onGround() {
  esp_reset_reason_t why = esp_reset_reason();
  bool clean = why == ESP_RST_POWERON || why == ESP_RST_SW || why == ESP_RST_EXT || why == ESP_RST_USB;
  return mayInstall(clean, endedAloft, shown.ias ? shown.iasKt : NAN, shown.gs ? shown.gsKt : NAN);
}

inline uint8_t* readCard(size_t size) {
  FILE* f = fopen("/sdcard/navdata/navdata.bin", "rb");
  if (!f) return nullptr;
  uint8_t* data = static_cast<uint8_t*>(heap_caps_malloc(size, MALLOC_CAP_SPIRAM));
  bool ok = data && fread(data, 1, size, f) == size;
  fclose(f);
  if (!ok || !navdata::check(data, size)) {
    free(data);
    return nullptr;
  }
  return data;
}

// Erases and writes `size` bytes from `data`, the header's sector last, then reads it all back.
inline bool write(const esp_partition_t* p, const uint8_t* data, size_t size) {
  size_t span = (size + sector - 1) / sector * sector;
  if (span > p->size) return false;
  toWrite = uint32_t(size), written = 0;
  // From internal memory: given data in PSRAM the flash driver takes it a few bytes at a time, and the 1.7 MB took 35 s.
  constexpr size_t piece = 8192;
  uint8_t* inside = static_cast<uint8_t*>(heap_caps_malloc(piece, MALLOC_CAP_INTERNAL | MALLOC_CAP_8BIT));
  if (!inside) return false;
  struct Freed {
    uint8_t* p;
    ~Freed() { free(p); }
  } freed{inside};
  auto put = [&](size_t from, size_t to) {
    for (size_t at = from; at < to; at += piece) {
      size_t n = to - at < piece ? to - at : piece;
      memcpy(inside, data + at, n);
      if (esp_partition_write(p, at, inside, n) != ESP_OK) return false;
    }
    return true;
  };
  for (size_t at = 0; at < span; at += block) {  // With the first block goes the header: no set, from here on.
    if (esp_partition_erase_range(p, at, span - at < block ? span - at : block) != ESP_OK) return false;
    size_t from = at ? at : sector, to = size - at < block ? size : at + block;
    if (to > from && !put(from, to)) return false;
    written = uint32_t(to);
    vTaskDelay(2);  // The other tasks between them.
  }
  if (!put(0, size < sector ? size : sector)) return false;
  static uint8_t back[512];
  for (size_t at = 0; at < size; at += sizeof(back)) {
    size_t n = size - at < sizeof(back) ? size - at : sizeof(back);
    if (esp_partition_read(p, at, back, n) != ESP_OK || memcmp(back, data + at, n)) return false;
  }
  written = uint32_t(size);
  return true;
}

// Everything that touches the flash, the settings (nvs) included, is done here, on a stack in
// internal memory: the card's task has its stack in PSRAM.
inline void installRun(void*) {
  if (triesAt(cardSet.crc, false) >= mostTries) {  // The panel died in it before.
    phase = Failed;
    logNote("PANEL NAVDATA card: not tried again, %u installs of it did not finish", unsigned(mostTries));
    vTaskDelete(nullptr);
  }
  size_t size = sizeof(navdata::PackHeader) + cardSet.bodyBytes;
  const esp_partition_t* p = partition();
  uint32_t told = millis();
  putOff = false;
  toWrite = uint32_t(size), written = 0;
  phase = Telling;  // The page from here: the card is read under it, at about 2 MB/s.
  uint8_t* data = p ? readCard(size) : nullptr;
  if (!data) {
    phase = p ? BadFile : Failed;
    logNote(p ? "PANEL NAVDATA card: the set failed its checks as it was read" : "PANEL NAVDATA card: no navdata partition");
    vTaskDelete(nullptr);
  }
  // Put off by the page's key, by a speed that says moving, or by a backlight that does not go out.
  const char* why = nullptr;
  while (!why && millis() - told < tellMs) {
    vTaskDelay(pdMS_TO_TICKS(50));
    if (putOff) why = "put off by the key";
    else if (!onGround()) why = "moving";
  }
  if (!why) {
    darkWanted = true;
    for (uint32_t waited = 0; !dark && waited < 2000; waited += 10) vTaskDelay(pdMS_TO_TICKS(10));
    if (!dark) why = "the backlight did not go out";
  }
  if (why) {
    darkWanted = false;
    free(data);
    phase = Late;
    logNote("PANEL NAVDATA card: not installed, %s; at the next start", why);
    vTaskDelete(nullptr);
  }
  phase = Installing;
  triesAt(cardSet.crc, true);
  uint32_t started = millis();
  logNote("PANEL NAVDATA installing region=\"%s\" date=%s bytes=%u, %lu ms after power-up", cardSet.region, cardSet.airportsDate,
          unsigned(size), (unsigned long)started);
  bool ok = write(p, data, size);
  free(data);
  if (!ok) {
    phase = Failed;
    vTaskDelay(pdMS_TO_TICKS(200));  // The flight display again, before the light.
    darkWanted = false;
    logNote("PANEL NAVDATA install failed after %lu ms: the firmware's set until a start that installs it",
            (unsigned long)(millis() - started));
    vTaskDelete(nullptr);
  }
  triesClear();
  phase = Restarting;
  vTaskDelay(pdMS_TO_TICKS(200));  // The page that says so, before the light.
  darkWanted = false;
  logNote("PANEL NAVDATA installed in %lu ms: restarting", (unsigned long)(millis() - started));
  // The blackbox closes its session before the restart, as for USB disk.
  usbdisk::closing = true;
  for (uint32_t waited = 0; !usbdisk::blackboxParked && waited < 5000; waited += 100) vTaskDelay(pdMS_TO_TICKS(100));
  vTaskDelay(pdMS_TO_TICKS(1500));  // The page says so.
  Serial.flush();
  esp_restart();
}

// From the card's task, once the card is mounted: the card's set, and what becomes of it.
inline void fromCard() {
  FILE* f = fopen("/sdcard/navdata/navdata.bin", "rb");
  if (!f) {
    phase = NoFile;
    return;
  }
  navdata::PackHeader h{};
  bool read = fread(&h, 1, sizeof(h), f) == sizeof(h);
  fclose(f);
  if (!read) {
    phase = BadFile;
    logNote("PANEL NAVDATA card: navdata.bin is shorter than its header");
    return;
  }
  cardSet = h;
  Phase next = choose(h, installedValid ? &installed : nullptr);
  if (next == Waiting && (millis() > windowMs || !onGround())) next = Late;
  logNote("PANEL NAVDATA card region=\"%s\" date=%s: %s", h.region, h.airportsDate,
          next == BadFile ? "not a whole set" : next == Same ? "installed" : next == Older ? "older than the set in use"
          : next == Late ? "installs at the next start" : "installing it now");
  phase = next;
  // Its stack in internal memory, not PSRAM: the flash's erase and write turn the caches off, and the
  // task that asks for them must still reach its stack then (an assert in cache_utils.c otherwise).
  if (next == Waiting && xTaskCreatePinnedToCore(installRun, "navinstall", 6144, nullptr, 1, nullptr, 0) != pdPASS)
    phase = Failed;
}
}  // namespace navinstall
