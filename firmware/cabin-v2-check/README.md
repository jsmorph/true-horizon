# Cabin unit v2: wiring check and firmware

True Horizon is an experimental, uncertified prototype that has not been flown. Never use it as a primary reference.

**Status: both programs run on a bare CrowPanel Advanced 7-inch (chip revision 1.3), with nothing plugged into it.** No sensor, GPS, card, speaker or battery has been connected to it yet. The sensor code is tested on a desktop against made-up chips (`tests/CabinV2Checks.cpp`).

For the [cabin unit v2](../../hardware/README.md): the 7-inch panel, hardware 1.x, with the parts and pins listed in [CabinV2Board.h](../libraries/CabinV2/src/CabinV2Board.h). **Do not load either program on the 5-inch panel:** its pins carry other things.

| Program | What it does |
| --- | --- |
| **Wiring check**, `firmware/cabin-v2-check` | Says which parts answer, reads the battery gauge, plays a tone, shows which way the sensors face. The screen stays dark. Run it first, and again after each part you wire |
| **Panel firmware**, `firmware/panel` with two build flags | The display itself, at 1024 × 600 |

Set up Arduino CLI as in [Getting started](../../docs/guides/getting-started.md#set-up-arduino-cli). Use the panel's upper USB-C socket, printed UART0. Run these from the project's folder, with your own port in place of `COMx`.

## 1. The wiring check

```
arduino-cli compile --profile check firmware/cabin-v2-check
arduino-cli upload --profile check -p COMx firmware/cabin-v2-check
arduino-cli monitor -p COMx -c baudrate=115200
```

Send a key, then Enter if your terminal needs it. `*` runs all but the directions.

| Key | What to expect |
| --- | --- |
| `b` | Chip revision 1.x, 32 MB of PSRAM, 16 MB of flash. The panel firmware does not run on revision 3 |
| `i` | Motion 0x6A, compass 0x30, pressure 0x47. The LPS22DF, 0x5C, is a later part: MISSING is right |
| `s` | GPS: text at 38400. The ADSBee and the monitor are later parts: MISSING is right |
| `v` | Battery: "No battery" with an empty socket, otherwise its voltage, about 0.1 V high |
| `a` | Half a second of tone |
| `m` | Which way the sensors face, for 40 seconds. **Do this in the finished case.** How each chip lies on its board comes from the makers' drawings and has not been seen on the real boards. If a line does not match, correct `motionAxes` or `compassAxes` in `CabinV2Motion.h`. A wrong one would show a wrong horizon |

## 2. The panel firmware

```
arduino-cli compile --profile panel --build-property "compiler.cpp.extra_flags=-DTH_PANEL7=2 -DTH_CABIN2=1" --build-property "compiler.S.extra_flags=-DTH_PANEL7=2 -DTH_CABIN2=1" --build-path .build/cabin2 firmware/panel
arduino-cli upload --profile panel -p COMx --input-dir .build/cabin2 firmware/panel
```

Then, in the unit:

1. Leave it still for ten seconds. It learns the gyro's error at rest.
2. Set level and which way is forward, in Settings.
3. Turn it slowly through a full circle outdoors to calibrate the compass. Until then the heading says it is relative.

## What it does not do yet

- **Prove its low battery warning.** **BATTERY LOW**, "Battery low", comes when the battery reads under 3.65 V for about 20 seconds. The voltage is worked out, and the warning is tested on a desktop only: note the time from the warning to a dark screen the first time you run a pack down.
- **ADS-B traffic, the monitor, the second gyro and barometer, and the navigation radio** have no code in the panel.
- **Hardware 2.0** of the panel has another sound chip, which is not driven.
