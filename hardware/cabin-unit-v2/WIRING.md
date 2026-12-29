# Cabin unit v2: wiring

True Horizon is an experimental, uncertified prototype that has not been flown. Never use it as a primary reference.

**Status: checked against Elecrow's board files and the firmware's pins (`check_wiring.py`). On a V1.3 panel the motion sensor, barometer, compass, GPS receiver, card and ADS-B receiver have all answered. It has started from the power bank through UART3-IN.** Everything here is for the CrowPanel Advanced 7-inch, hardware 1.x. Hardware 2.0 has another sound chip, which the firmware does not drive.

## The 24-pin plug

The panel's 24-way header is a socket, two rows of twelve, facing you when you look at the back. Two 12-pin strips of 2.54 mm male header fit it. In the case the leads must lie along the panel: use right-angle pins, or bend them.

**Go by the names printed beside the socket, never by counting pins.** IO49 is contact 18 on boards V1.0 and V1.1 and contact 19 from V1.2.

| Printed name | Goes to | Colour |
| --- | --- | --- |
| IO49 | Sensors' data: QT lead, blue | Blue |
| IO50 | Sensors' clock: QT lead, yellow | Yellow |
| 3V3 | Sensors' power: QT lead, red | Red |
| GND | Sensors' ground: QT lead, black | Black |
| IO2 | GPS board **RX** | White |
| IO3 | GPS board **TX** | Green |
| 3V3 | GPS board **3V3** | Red |
| GND | GPS board GND | Black |
| IO52 | ADSBee **TX** | Green |
| IO51 | ADSBee **RX** | Blue |
| 3V3 | ADSBee supply. 3.3 V only | Red |
| GND | ADSBee ground | Black |

**Nothing stops this plug going in backwards or one pin along.** Paint a mark on its IO2 end and beside IO2 on the panel, and check red and black with a meter before a board is connected.

Never use the three pins printed 5V: on battery they carry the battery's voltage, not 5 V. The GPS board's own 5V pin stays empty.

On the GPS board, cut the **USB-TX** and **USB-RX** jumpers first. Otherwise its USB chip fights the panel on both lines. A board moved over from cabin v1 should have them cut already. Take the v1 wire off its 5V pin.

The sensors chain on plug-in QT leads: 24-pin plug → ISM330DHCX → BMP580 → compass in the mast. They have a bus of their own, so a sensor that sticks cannot take the touch screen with it.

## Speaker

It goes into **SPK-L**, the socket nearest the corner by the UART3 socket, on a JST PH 2.0 mm lead. Neither wire is ground: keep both off everything else. Up to 36 × 19 × 10 mm fits behind the slots in the cover.

## Power

The case feeds the panel through **UART3-IN**, a 4-pin XH 2.54 mm socket. Its contacts, from the USB sockets down to the corner, on boards V1.0 to V1.3:

| Printed name | Goes to |
| --- | --- |
| TX, RX | Nothing. Cut and sleeve those two wires. **5 V here can destroy the panel** |
| +5V | Red wire of the USB-A plug |
| GND | Black wire of the USB-A plug |

The 5 V passes a 3 A diode (DSS34) on the panel, so the panel cannot feed the bank. Read from the board files, not measured. Find the lead's wires with a meter: their colours may not match. The LiPo socket, BAT, stays empty.

Until a bought plug is at hand there is a printed [stopgap plug](BUILD.md#printed-power-plug-a-stopgap) for two female jumper wires.

## Switch and USB

| | |
| --- | --- |
| Switch, up | ON |
| Upper USB-C, printed UART0 | Bench: programming, files |
| Lower USB-C, printed USB2.0 | Bench |

The two lights between the sockets are the panel's own.

## Where the wires run

The bank has a closed bay of its own. **No wire goes through it.** There are 10.9 mm between the sled and the bay's floor for the wires, and free room left of the bay. Between the panel and the sled there are 7.7 mm, and 4.6 mm over the panel's taller flat parts. Seen from behind:

| Wire | Way |
| --- | --- |
| Header to ISM330DHCX | Up and to the right, round the outside of the upper right post |
| ISM330DHCX to BMP580 | A loop below the two boards |
| BMP580 to the compass | Up, along the groove in the roof, through the hole in its middle |
| Header to GPS board | Up and to the left |
| Header to ADSBee | Beside the first, then over the top into its plug |
| ADS-B antenna lead | Down the right wall |
| Speaker | Straight back, right of the bay |
| Bank's cable | Out of the bay's end, down the right wall to UART3-IN |

Tie them through the pairs of slots in the sled. Keep them off its four posts.

![The sled with its wires](renders/21-sled.jpg)

## Not used

UART1, I2C1, BAT, SPK-R, the camera and wireless sockets. The GPS board covers UART1 and part of I2C1. IO4 and IO5 are free.
