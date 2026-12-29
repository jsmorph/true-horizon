# Cabin unit v2: build guide

True Horizon is an experimental, uncertified prototype that has not been flown. Never use it as a primary reference.

**Status: built, and in use on the bench and on the road.** Every printed part is fitted, with the redesigned compass post. It has not flown. **Changed since, not printed yet:** the switch slider wobbled, so it now runs in a groove of the shell. That slider and shell belong together: neither fits the first build's other half. Work in this order: steps 1 and 2 show whether your bank and wires fit, so do them before the long prints.

[Wiring](WIRING.md) · [Overview](README.md)

## Parts

| Qty | Part | Notes |
| --- | --- | --- |
| 1 | Elecrow CrowPanel Advanced 7-inch, ESP32-P4, hardware 1.x | |
| 1 | UGREEN PB720 power bank (25188), 100 W, 20,000 mAh | Measured: 139.3 × 80.7 × 26.9 mm. Another bank will not fit |
| 1 | USB-A plug with its moulded body and 150 mm of cable | The holder is made for a body 14.7 mm wide, 7.2 thick and up to 17.3 long, with a cable of about 4 mm. For another plug, change `PLUG` in [params.py](params.py) and print the bay again |
| 1 | Lead with a 4-pin XH 2.54 mm plug | For UART3-IN. Until you have one: two female jumper wires and the printed power plug, below |
| 1 | SparkFun NEO-F10N, and a helical antenna 28 × 59 mm, male SMA | Its lead lies flat over the board's long edge, at most 5 mm high |
| 1 | Adafruit ISM330DHCX (4502), BMP580 (6411), SparkFun MMC5983MA (19921) | One of each, with QT leads. The one to the compass runs about 110 mm: a 100 mm lead is too short |
| 1 | ADSBee 1421, its cable, a U.FL to SMA lead, a 1090 MHz antenna | |
| 1 | Speaker, 4 Ω 3 W or 8 Ω 1 W | Up to 36 × 19 × 10 mm |
| 1 | microSD card, 32 GB | |
| 5 | M3 × 5.7 heat-set insert, 4.6 mm outside | 4 bank bay, 1 cover |
| 10 | M3 × 8 countersunk | 4 bank bay, 4 cover, 2 compass post. Those two in brass or stainless. The bay's may be up to 12 long |
| 1 | M3 × 10 pan head | Latch |
| 6 | M3 × 16 | 4 sled and panel, pan head. **No longer:** a longer one comes through the front. 2 plug lid |
| 2 | M3 × 8 | GPS board |
| 6 | M2.5 × 8 | 4 sensors, 2 compass lid. Those two in brass or stainless |
| 4 | Rubber feet, 8 mm | |

Also: foam tape, 1 and 1.5 mm soft foam, cable ties, a dab of glue.

## 1. Try the power

Bank, cut plug, 4-pin lead and panel on the table: [wiring](WIRING.md#power). Check with a meter before the lead meets the panel. Then:

- Brightness full for 30 minutes. The bank must not switch itself off.
- Panel off for ten minutes, then on. Does the bank wake by itself, or does its button need a press?
- Hold the bank flat behind the panel. Note how far the compass bearing and the GPS interference number move.

## 2. Print the bay and try the bank

Plate 1: the bay, the plug's lid and three plug seats. Nothing else is needed for this.

1. **USB plug.** Push it into the bank by hand first, with the bank's OUT labels up, and mark the plug's upper side.
2. Bay flat on the table. Lay the **middle seat, two notches,** in the plug's holder. Plug on it, mark up, metal end into the bay, the cable out through the slot. Lid on, two M3 × 16, loose.
3. **Bank** in from the open end, **ports first, OUT labels up**, the side with the button at the wall with the wide gap. Push until it stops.
4. If the plug does not meet the port, change the seat: one notch is 0.4 mm lower, three notches 0.4 mm higher.
5. Bank in: tighten the lid. Then pull the bank out and push it back ten times. It must slide without force, not wobble, and the plug must not move.

![The bay, the plug's lid lifted, the bank half out](renders/12-plug.jpg)

Then plate 2, the sled. Put the sensors on, lay the wires as in [the wiring guide](WIRING.md#where-the-wires-run), and set the bay on its four posts: no wire may be pinched. Then take the bay and the GPS board off again: both cover screws and plugs you need when the sled goes onto the panel. Read a gap or a rub before you print the rest: how much, and where.

![The sled with its wires](renders/21-sled.jpg)

### Printed power plug, a stopgap

It is not on a plate any more: [snug](print/Power-plug.stl), [looser](print/Power-plug-2.stl).

It holds two female jumper wires on the +5V and GND pins of UART3-IN and covers TX and RX. **Bench only: a jumper wire's end has no lock.** Replace it with a real 4-pin XH plug.

1. Two female jumper wires, cut 5 cm behind the black end and soldered to the USB-A cable's red and black. Sleeve the joints. Bare 22 AWG wire cannot grip the pins.
2. Lay both black ends in from the open side: red at the +, next to the solid half, black at the −. Cable tie round the groove.
3. Check with a meter: 5 V between the two ends, the right way round. Unplug the bank.
4. Into UART3-IN with the solid half towards the USB sockets and the open side towards the panel's edge. The one with one dot is snug, the one with two looser. Do not force it.
5. Move the wires a little: the panel must not restart. Stop if the plug gets hot.

## 3. Print the rest

PETG, 0.4 mm nozzle, 0.2 mm layers, 3 walls, 20% infill, 5 top and 4 bottom layers, automatic brim, **no supports**. Times are from QIDI Studio for an X-Plus 3.

| Plate, in printing order | Colour | Time | Filament |
| --- | --- | --- | --- |
| [1 Bank bay](Print-1-Bank-bay.3mf), plug lid, three plug seats | Orange | 2 h 05 | 49 g |
| [2 Sled](Print-2-Sled.3mf) | Orange | 1 h 25 | 41 g |
| [3 Small parts](Print-3-Small-parts.3mf): rings, latch, slider, spacers, compass lid | Orange | 0 h 44 | 12 g |
| [4 Shell](Print-4-Shell.3mf), compass post | Graphite, white and orange in the first two layers | 3 h 08 | 104 g |
| [5 Cover](Print-5-Cover.3mf) | Orange line in the first layer, graphite to 1.4 mm, then orange | 2 h 13 | 62 g |
| [6 Desk stand](Print-6-Desk-stand.3mf), optional | Graphite | 2 h 50 | 118 g |

The small marks on the shell and cover need changes within a layer. Leave them out if you like: they stay as shallow recesses.

## 4. Assemble

![Exploded](renders/04-exploded.jpg)

1. **Inserts.** Four in the bay's pillars, one in the block inside the cover. Glue the four small spacers into the sled's corners, from the front.
2. **Post onto the shell**, its point to the pilot. Two countersunk screws from inside: they cannot be reached once the sled is in. Bring the lead up through the roof and the foot.
3. **Compass.** Plug the lead into it, then lay both in from above: **chip up, its plug to the pilot's right**. The lead makes a loop beside it. 1 mm of soft foam on the lid's pad and over the socket, lid on, two M2.5 × 8 from behind. Glue on both roof rings: the wide one's lip goes down into the hole at the GPS.
   ![The compass post, its lid lifted](renders/15-compass-open.jpg)
4. **Panel into the shell** from behind, card in, header pins and leads on. USB sockets lead, towards their openings.

   ![Panel into the shell](renders/22-panel-in.jpg)
5. **Slider.** Hold it 4 mm right of its place seen from the front, lay it down on the panel, and push it into the wall: its rail goes into the groove, its notch takes the switch's knob. Check that it moves the switch.
6. **Sensors onto the sled.** ISM330DHCX on the right seen from behind, BMP580 on the left, **both with their screw holes up**. **Do not turn the ISM330DHCX or the compass:** the software relies on how they lie. ADSBee in its corner, plug up, foam tape under its metal can.
7. **Sled into the shell.** Header leads through the window first. Four M3 × 16, **snug, not tight**. The sled must lie flat on its spacers by itself: do not press the wires flat with the screws.

   ![Sled into the shell](renders/23-sled-in.jpg)
8. **GPS board**, its antenna socket up into the roof. Two M3 × 8 in its lower holes. Its lead lies flat towards the middle.
9. **ADS-B antenna socket** up through its ring, nut on top.
10. **Wires.** Plug everything in and tie the wires flat to the sled, [along their routes](WIRING.md#where-the-wires-run).
11. **Bay** onto the sled's four posts, the plug already in it. Look all round: no wire between a post and the bay. Four M3 × 8 countersunk from inside, heads flush. **Power plug** into UART3-IN.

    ![The bay goes in](renders/24-bay-in.jpg)
12. **Cover.** Speaker over the slots with foam tape, its lead left of the bay. 1.5 mm foam on the foot above the GPS board. Four countersunk screws. Latch on with M3 × 10, 1 mm foam on its inside.
13. **Bank in:** ports first, **button down, OUT labels to the back**. Push until it stops.
14. **Antennas and feet.** Antennas by hand. The GPS antenna's base may sink into its ring.

The bank's display and button are reached through the slot in the floor. The desk stand covers it.

To open it: bank out, **latch off first**, then the four cover screws.

## 5. First power

1. Every row in Settings → Systems should read as it did on the bench.
2. Set level and which way is forward, in Settings. **Tilt it each way: a sensor the wrong way round would show a wrong horizon.**
3. Turn it slowly through a full circle outdoors to calibrate the compass, bank in.
4. Run it closed for an hour, screen bright. Stop if the bank or the back gets more than warm.

Do not leave a bank in a hot car, or fly with this until its mounting and heat have been worked through.
