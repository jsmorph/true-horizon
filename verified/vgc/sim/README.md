# Horizon / VGC desktop demo

This is the actual 1024 × 600 Horizon panel renderer, not a recreated
interface. It uses VGC's exact native RV32 instructions from the
linked ESP32-P4 ELF, running in a small, fail-closed desktop interpreter.
The *interpreter* is test infrastructure, not an additional formal
proof. All other panel code executes as a native C++ host build and
WAMR runs its independent reference operations. See the
[integration scope](../HORIZON.md).

## Run

After building `make -C verified horizon-vgc`, from the repository root:

```sh
python3 verified/vgc/sim/serve.py --renderer verified/build/core/vgc-demo/vgc-demo
```

Open http://127.0.0.1:8765/ in a browser. No device connection,
network service or flight data is required; the server binds to
loopback only. To rebuild the demo and retest it against the same
already verified final ELF:

```sh
make -C verified horizon-vgc-demo
```

The demo build uses Linux x86-64, Python 3 (Pillow is needed only for
offline conversion of the scripted RGB565 captures), host C++17,
and the host WAMR library. The browser server itself needs only
Python's standard library.

## Demonstration script

1. Reset cruise: simulated GPS and sensor reports north of Toronto at
   9,500 ft. Open **Fields in reach**. CYTZ shows approximately 5,500 ft
   to spare, CYYZ approximately 2,700 ft.
2. Click the actual CYTZ row (or choose Declare glide). Observe the
   director's glide mode, speed and margin on the original display.
3. Choose **Lose margin**. The synthetic height loss results in an
   amber out-of-reach alert, with about 300 ft short. This scenario
   waits for the real panel's filters and warning logic.
4. Reset cruise, declare glide, and open the map.
5. Choose **Synthetic ridge**. This is explicitly invented terrain
   around the fixture coordinates, not real Toronto terrain. The
   actual terrain worker supplies the VGC scan with samples; the
   Emergency list and margin change. Do not use it for navigation.
6. Choose **Start simulated flight** for Horizon's own flight model
   and sensor simulation rather than the stationary fixture. Set
   Engine idle, use Run/Pause or Advance 1 s and operate the display
   itself by clicking its controls. The altitude slider is disabled
   in this mode because physics determines the altitude.

The browser sidebar shows observed VGC calls and instruction counts,
the declared margin, WAMR faults, dwell differences, and the exact
linked ELF hash. These counters are runtime observations rather than a
claim of formal verification of the UI. In fixture mode altitude
changes are simulated sensor inputs, not a flight dynamics model.

## Reproduction and limits

`build.sh` generates the wrappers from the linked ELF, verifies
instruction identity, runs 6,804 independent reference rows and the
15,369 recorded host leaf calls through the desktop interpreter,
stages the renderer, and captures eight checked screens. `smoke.py`
exercises the local HTTP interface, actual touchscreen row action,
warning, terrain and flight model scenarios, and PNG transport.
It rejects commands without the local request token.

The desktop build uses the existing host implementations of the
intertask transfer operations and a desktop dwell dispatcher checked
against WAMR. The native P4 dispatcher remains in the actual firmware.
Host audio calls are stubbed; it is not a hardware, timing, or
peripheral simulation and no real navigation or aircraft data is
validated. The demo's terrain and sensor inputs are synthetic.

## Stock Horizon comparison

From `verified/` after the VGC demo build:

```sh
bash vgc/sim/compare.sh
```

This compiles the same scenario driver with unmodified stock Horizon
and with the staged VGC backend. Five captures use the same simulated
coordinates, clock steps, altitude (including the fixed 3,510 ft
low-altitude fixture), touch inputs and synthetic terrain. The
[recorded comparison](comparison.json) contains raw margins and
framebuffer results. All five RGB565 images were exactly equal (zero
different pixels out of 614,400 per scene); raw VGC margins were
7.11–8.47 ft lower. This verifies the particular fixture display
parity, not universal numerical equality or the validity of real-world
terrain. Target proof scope remains the 29 VGC entries.
