#pragma once
// The ADS-B receiver's wire on the cabin unit v2: Serial3 on IO52 (what it says) and IO51 (what it is told). Read from
// the loop. Its speed is 1,000,000 baud by the kit's datasheet and 115,200 by the module's, so each is tried in turn,
// asking for CSBee reports, until a line with a good checksum comes. Nothing is stored in the receiver.
#include <CabinV2Board.h>
#include "BlackboxNote.h"
#include "Traffic.h"

struct TrafficFeed {
  static constexpr uint32_t bauds[] = {1000000, 115200, 921600};
  static constexpr uint32_t listenMs = 2500, lostMs = 6000;  // It sends its counts every second.
  traffic::Reader reader;
  uint32_t since = 0, bytes = 0;
  uint8_t index = 0;
  bool begun = false, found = false;

  uint32_t baud() const { return bauds[index]; }
  void ask(uint32_t now) {
    Serial3.updateBaudRate(baud());
    reader.reset();
    Serial3.print("\r\nAT+PROTOCOL_OUT=CONSOLE,CSBEE\r\n");
    since = now;
  }
  void begin() {
    Serial3.setRxBufferSize(8192);
    Serial3.begin(bauds[0], SERIAL_8N1, cabin2::adsbIn, cabin2::adsbOut);
    gpio_pullup_en(gpio_num_t(cabin2::adsbIn));  // An idle line, not noise, with no receiver there.
    begun = true;
    ask(millis());
  }
  void poll(traffic::Table& table, uint32_t now) {
    if (!begun) return;
    char chunk[256];
    for (int count = Serial3.available(); count > 0;) {
      int got = int(Serial3.read(chunk, size_t(count < int(sizeof(chunk)) ? count : int(sizeof(chunk)))));
      if (got <= 0) break;
      bytes += uint32_t(got), count -= got;
      for (int i = 0; i < got; i++) table.reports += reader.receive(chunk[i], table, now);
    }
    bool hearing = table.lineAt && now - table.lineAt < (found ? lostMs : listenMs);
    if (hearing != found) {
      found = hearing;
      if (found) logNote("PANEL TRAFFIC receiver found at %lu baud", (unsigned long)baud());
      else logNote("PANEL TRAFFIC receiver lost");
      since = now;
    }
    if (!found && now - since >= listenMs) {
      index = (index + 1) % (sizeof(bauds) / sizeof(bauds[0]));
      ask(now);
    }
  }
};
