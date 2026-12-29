#pragma once
// The cabin unit v2's wiring: an Elecrow CrowPanel Advanced 7-inch (ESP32-P4), hardware 1.x, with the cabin's sensors
// on its plugs and its 24-way header J7. One list for the panel's firmware (-DTH_PANEL7=2 -DTH_CABIN2=1) and the
// wiring check (firmware/cabin-v2-check). Pins are from Elecrow's board files, V1.0 to V1.3.
//
// Wire the header by the names printed beside it, never by counting contacts: IO49 is contact 18 on V1.0 and V1.1, and 19
// from V1.2. The pins used here are on the header of every version. Hardware 2.0 has another sound chip: not handled.
namespace cabin2 {
// The board's own bus: the touch (0x14 or 0x5D) and the board controller (0x2F).
constexpr int boardSda = 45, boardScl = 46;
// The sensors' bus is their own, on J7, so that one that sticks cannot take the touch with it.
constexpr int sda = 49, scl = 50;
// The receiver, as the P4 sees it. Not on the plug marked UART1: the receiver's board stands over that socket.
constexpr int gpsOut = 2, gpsIn = 3;
constexpr int bitClock = 22, wordSelect = 21, audio = 23, ampOff = 30;  // The amplifiers are on while `ampOff` is low.
constexpr int dimming = 31, touchReset = 40, touchInterrupt = 42;
constexpr int cardClock = 43, cardCommand = 44, cardData = 39;
constexpr int radioClock = 18, radioCommand = 19, radioData[4] = {17, 16, 15, 14}, radioReset = 32;
// Second stage: nothing in the panel's firmware reads these yet.
constexpr int adsbOut = 51, adsbIn = 52, monitorOut = 4, monitorIn = 5;

// What the header J7 carries by version, contact 1 first, for the desktop check. 0: power, ground or not a GPIO.
constexpr int headerV10[24] = {0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 52, 4, 51, 5, 50, 25, 49, 27, 28, 0, 0, 0, 0};
constexpr int headerV12[24] = {0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 54, 4, 53, 5, 52, 25, 51, 49, 50, 0, 0, 0, 0};
}  // namespace cabin2
