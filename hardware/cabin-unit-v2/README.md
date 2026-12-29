# Cabin unit v2

True Horizon is an experimental, uncertified prototype that has not been flown. Never use it as a primary reference.

A battery-powered case for the 7-inch Elecrow CrowPanel Advanced (ESP32-P4), with the cabin sensors, GPS, ADS-B receiver and compass. A power bank slides in from the side and feeds it. Bought modules only: no circuit board of our own. The [cabin case v2](../cabin-case-v2/README.md) is for the 5-inch panel.

**Status: built, and in use on the bench and on the road.** Every printed part is fitted, with the redesigned compass post. It has not flown. **Changed since, not printed yet:** the switch slider wobbled, so it now runs in a groove of the shell. That slider and shell belong together: neither fits the first build's other half.

**[Build guide](BUILD.md)** · **[Wiring](WIRING.md)**

![The first unit on the bench](../photos/cabin-v2.jpg)

The first unit. The distances to the nearest airports are blurred.

![Front](renders/01-front.jpg)

| | |
| --- | --- |
| Case | 183 × 115 × 62 mm |
| With antennas | 146 mm to the top of the compass post, 174 mm to the top of the GPS antenna |
| Battery | UGREEN PB720, 20,000 mAh, 72 Wh, 420 g. Take it out to charge it |
| Holds together with | 4 screws for the panel and sled, 4 for the bank's bay, 4 for the cover, a latch for the bank |
| Printing | 5 plates, about 9 h and 260 g, no supports. An optional desk stand |

![Bank half out](renders/11-bank.jpg)

![Inside, cover off](renders/05-inside.jpg)

## How it is laid out

1. **Shell.** Front and all four walls in one piece. The panel goes in from behind and rests on it. A 1 mm lip holds the glass in.
2. **Sled.** One flat part behind the panel. It carries the motion sensor, barometer, both receivers and the wires.
3. **Bank bay.** A closed room for the bank, on four posts of the sled. All wires run in front of it or left of it, none through it. The bank slides on three runners onto a USB-A plug and stops against the plug's holder. Two springs in the upper wall keep it from wobbling, a latch on the right keeps it in. Vents in the floor and both long walls let air through to the slots in the case.
4. **Cover.** Holds the speaker. Four screws, and everything is in reach.

![The bay, the plug's lid lifted, the bank half out](renders/12-plug.jpg)

**Power.** The bank's USB-A port gives 5 V without being asked. A cut cable takes it to UART3-IN. The orange slider on the left moves the panel's own switch. Its rail runs in a groove of the wall, so it only goes up and down. The panel's USB-C sockets stay free for the bench.

**GPS.** The receiver stands right under the roof, so the antenna screws straight onto its own socket. The roof is open under it and an orange ring steadies it, so the antenna can sit low.

**Compass.** On a winged post, 44 mm from the bank and over 100 mm from the speaker's magnet. It goes in from above with its lead already plugged in, under an orange lid. The magnetism of the bank, and of its current, is not measured.

![The compass post](renders/14-compass.jpg)

![In the stand](renders/13-stand.jpg)

## What was checked

`check.py` intersects every pair of the 122 modelled parts, wires included, and the printed parts against 50 parts of Elecrow's own 3D model of the panel. **No collisions.** It then slides the bank all the way out past every part and wire, and moves the bay, cover, USB plug and its lid, power plug, speaker plug, sled, GPS board, antenna, panel, switch slider, compass and its lead's plug along the paths used to fit them: nothing catches. It also tries a bank 0.3 mm wider and thicker, a USB port 0.4 mm off either way with the seat for it, a wider and a longer USB plug, a thicker cable, the printed power plug in its socket and on its way in, the bought 4-pin plug, a thicker GPS lead and a GPS antenna that sits higher or lower.

## What was not

- **How the bank behaves over time** at the panel's draw: whether it switches itself off, and whether it wakes by itself.
- **The printed power plug**, a stopgap for the 4-pin plug. Its fit is drawn from Elecrow's 3D model of the socket and the usual size of a jumper wire's end.
- **Whether the plug meets the bank's port.** The port's place is from photos with a tape measure, right to about 0.4 mm. The plug has 0.35 mm of room sideways until its lid is tight, and three seats set its height.
- **The bay's springs.** How hard they press depends on the curve of the bank's edge, which is from photos.
- The wires' thickness is a guess. The first build's were thicker than drawn; the wider gap for them has not been tried yet.
- How well a clamped cable plug stands up to daily use. The holder fits one plug: 14.7 × 7.2 mm, up to 17.3 long.
- The GPS lead's thickness, the antenna's seat, the ADS-B lead and the bank's button are drawn from photos.
- **Heat** in the closed case, the bank's radio noise near the GPS antenna, strength, vibration, speaker loudness.
- The weight on an aircraft mount. The case has none yet.
- **Sunlight.** Elecrow gives 400 cd/m². Look at it outdoors before you rely on it.

## Files

[Whole assembly, STEP](Cabin-unit-v2.step) · [Printed parts, STEP](Cabin-unit-v2-case.step) · [Each part, STL](print) · Print plates: [1 bank bay](Print-1-Bank-bay.3mf), [2 sled](Print-2-Sled.3mf), [3 small parts](Print-3-Small-parts.3mf), [4 shell](Print-4-Shell.3mf), [5 cover](Print-5-Cover.3mf), [6 desk stand](Print-6-Desk-stand.3mf)

Python 3 with CadQuery, manifold3d and NumPy. Sizes are in [params.py](params.py), shapes in [cabin.py](cabin.py), bought parts in [modules.py](modules.py).

```
python check.py <mesh folder>      # collisions, service moves, tolerances
python export.py                   # STL, 3MF and STEP
python slice.py                    # time, filament and supports, with QIDI Studio on Windows
python check_wiring.py             # WIRING.md against the firmware's pins
blender -b -P render.py -- <mesh folder> <screen picture> <output folder>
python showcase_model.py <mesh folder> ../../web/data/cabin-v2.bin    # the 3D view on true.aero
```

`check.py` takes a mesh of Elecrow's model as a second argument. The model is theirs and is not in this repository.
