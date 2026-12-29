# Traffic: ADS-B IN in the cabin

**Status: Partial: on the cabin unit v2 only, and not tried in flight.** Code: [Traffic.h](../../firmware/panel/Traffic.h) · [TrafficFeed.h](../../firmware/panel/TrafficFeed.h) · [TrafficView.h](../../firmware/panel/TrafficView.h) · [TrafficScreen.h](../../firmware/panel/TrafficScreen.h) <!-- not numbered: status -->
Checks: `CabinV2Checks` reads made-up reports and judges made-up encounters; `RenderScreens` checks where aircraft are drawn and what is said; the flight `flt-traffic` meets one head on <!-- not numbered: where the checks are -->

The panel hears other aircraft that send their position by ADS-B, draws them on the moving map and in the outside view, says **TRAFFIC** when one comes too close, and records them. On 2026-12-25 the receiver, an ADSBee 1421, heard real aircraft outdoors on the bench fixture. The drawing was seen with real aircraft from the ground later that day. The alert, the chip and the list have met simulated aircraft only. <!-- not numbered: what has been tried -->

**It is an aid to looking outside and never the reason not to.** An aircraft with no ADS-B, or one shadowed from the antenna, is not there at all. The panel never says which way to fly. <!-- not numbered: what it is for -->

## What is drawn

- **Which.** Every aircraft heard in the last 15 s that gives a position. The others are in [the list](#the-aircraft-list) alone. One in the air whose position has not changed for 25 s is left out: the receiver repeats an aircraft for a minute after it has gone. <sup>TFC-001</sup> Between reports each is carried on along its track. <sup>TFC-002</sup> Those standing on an aerodrome are on the map only at 5 NM or closer. <!-- not numbered: a matter of drawing -->
- **Not our own.** An aircraft with its own ADS-B transponder is heard with all the others. One that stays within 150 m and 150 ft of us, on our track and at our speed, for 30 s in flight is taken for ours and left out until the panel is switched off. <sup>TFC-003</sup> Never one that has been seen 0.3 NM away while we were flying: it would be another, overtaking slowly on our own track. <sup>TFC-019</sup>
- **Its symbol.** A cyan arrowhead the way it goes, or a diamond when it does not say; filled within 5 NM and 1,200 ft; amber while **TRAFFIC** is up for it. To its right, always, its call sign and its height against ours in hundreds of feet, "+03" above and "−20" below, with an arrow while it climbs or descends at 500 ft a minute or more. Both heights are pressure altitude, so the altimeter's setting does not matter. With no height of ours it shows its own altitude. <sup>TFC-004</sup> What changes at a limit changes back a little past it, so nothing flickers at its edge: the arrow at 350 ft a minute, the filling at 5.3 NM or 1,300 ft, the fainter drawing at 2,900 ft. <sup>TFC-020</sup>
- **In the outside view.** The nearest eight within 20 NM, each where it is to be looked for, by our heading, pitch and bank, with how far it is. The words keep to the right of the symbol however the aircraft turns: until 28 December 2026 they went wherever there was room, and jumped from side to side as the unit was moved, which drew the eye for nothing. The pitch ladder and the flight path marker are drawn over them, and only a nearer aircraft's words or symbol put them out. The one **TRAFFIC** is up for has its call sign alone, as the alert's line gives its distance and height. Nothing is drawn there without a heading, without a GPS position of our own at that moment, or without both heights: an aircraft put on the horizon for want of its height would be looked for in the wrong place. <sup>TFC-005</sup>
- **On the map.** All of them, with a line to where each will be in a minute. Their names go in before the aerodromes'. <sup>TFC-006</sup>
- **How many.** The traffic chip, at the foot of the outside view across from the GPS chip: **TRAFFIC** in the panel's small capitals, as the outside air has **OAT**, and how many aircraft are heard, without our own, in ink. It points at nothing and names no aircraft. Its name is amber with the **TRAFFIC** caution; **NO DATA** in amber when the receiver has stopped answering, **NO RECEIVER** in dim when none has answered. <sup>TFC-012</sup> Until 28 December 2026 it had an arrowhead, and the near aircraft's distance beside the count, and read as pointing at that aircraft. <!-- not numbered: why -->
- **Far above or below steps back.** Past 2,700 ft of our height, the band traffic displays call normal, an aircraft is drawn fainter. On the map it has its height and no call sign. In the outside view those near our height come first, and only two of the others have words. <sup>TFC-013</sup> The panel heard 20 aircraft in six minutes on the ground on 25 December 2026, six of them airliners at 34,000 ft or more. <!-- not numbered: why -->

In the simulator six made-up aircraft circle where it started, none of them close. <!-- not numbered: a help for trying it indoors -->

## The aircraft list

A tap on the traffic chip, or **Settings → Systems → Traffic → Open**, opens every aircraft heard. <sup>TFC-014</sup> A tap on an aircraft in the outside view or on the map opens it with that one chosen; a brush or a drag there does not. **Close** goes back to where it was opened from. <sup>TFC-015</sup>

- **The list.** An arrow to where it is from the nose, its call sign (its address without one) and its kind, its height against ours over its altitude, and its distance over where to look on the clock. The one **TRAFFIC** is up for first, then the nearest first. Those that send no position are last, the nearest our height first. It is sorted every 3 s, so that a row holds still under a finger. <sup>TFC-016</sup>
- **The chosen one.** Seen from above with the nose up, where to look, how far, how high, and how near it will pass and when if both go on as they are. **All it sends** has the rest: its address, squawk, position and how good that is, GPS altitude and signal. The squawks for a hijack, a radio failure and an emergency are said in amber. <sup>TFC-017</sup> It stays when it is heard no more, with how long ago that was. <!-- not numbered: a matter of drawing -->
- **Show on map.** The map with that aircraft ringed, its range the least that holds it. <sup>TFC-018</sup>
- **One with no position** is on no picture, and **TRAFFIC** cannot come for it. Its card says so. Eight of the 20 aircraft heard on 25 December 2026 never sent one while they were heard, most of them low. <!-- not numbered: a limit, not a rule -->

The [Android app](../../app/android/README.md) shows the same: the aircraft on its outside view and maps, the chip, the caution and a Traffic page. The panel decides which is near or too close and works out how near each will pass; the app draws what it is told, and only moves each along its track between two messages, half a second apart. <!-- not numbered: the app's, checked by its own tests -->

How near one will pass is worked out from straight paths and is no advice. The panel reads the receiver's 1090 MHz reports; its 978 MHz ones, used in the United States, are not read yet. <!-- not numbered: limits -->

## Nearby traffic

**NEARBY TRAFFIC** is an advisory, in the ice blue box the panel's other advisories have, under the aircraft symbol. It tells of an aircraft worth looking for that is no threat. Its line says where to look, as **TRAFFIC**'s does, since the aircraft may be behind. <!-- not numbered: numbered on Alerting -->

- **Which.** The closest one in the air within 5 NM and 1,200 ft of us that has not been told of, neither here nor by **TRAFFIC**. Once for each aircraft for as long as it is heard. <sup>TFC-021</sup>
- **When.** In the air, and in **Driving mode** too, where **TRAFFIC** is quiet: it is silent, and it shows on the road that the receiver works. Not on the ground otherwise, and only from our own GPS position, as for **TRAFFIC**. <sup>TFC-022</sup>
- **How long.** 20 s on screen, or until two taps put it away, as the other advisories; it goes when the aircraft is no longer near or **TRAFFIC** comes for it. <!-- not numbered: ALR-196 and ALR-018, on Alerting -->

## Traffic alerts

**TRAFFIC** is a caution, amber and spoken: "Traffic, two o'clock, high, two miles." Its line says the same with figures. Its place among the alerts, its words and its repeats are in [Alerting](alerting.md). <!-- not numbered: numbered on Alerting -->

- **When.** The limits of the traffic advisory systems in the table. An aircraft with its height already inside the limit, or closing on it as fast, and either inside the distance or due inside it in the time. <sup>TFC-007</sup>
- **Not one that passes wide.** Those systems know only the distance to an aircraft and how fast it shrinks. ADS-B says where it is going, so one whose path would pass more than the last column's distance from ours is left out. This part is ours, not the standard's, and provisional. <sup>TFC-008</sup>
- **How long.** Up once it has held for a second, and until it has not for 4 s. <sup>TFC-009</sup>
- **Where.** In the air only, never driving, and from our own GPS position: not from dead reckoning, nor from a position the receiver says is spoofed. <sup>TFC-010</sup>
- **Which.** With several, the one due soonest. The one already told of keeps its place unless another is 5 s sooner. <sup>TFC-011</sup>

| | Time | Distance | Height | With no height given | Passing |
| --- | --- | --- | --- | --- | --- |
| Over 2,000 ft above ground; with no height above ground, at 120 kt or more | 30 s | 0.55 NM | 800 ft | 20 s | 1 NM <!-- not numbered: TFC-007 and TFC-008, their figures --> |
| Lower or slower | 20 s | 0.2 NM | 600 ft | 15 s | 0.5 NM <!-- not numbered: TFC-007 and TFC-008, their figures --> |

**What this is for certification.** The equipment nearest to it is an ADS-B traffic advisory system (the FAA's TSO-C195b and later, to RTCA DO-317), not TCAS: TCAS II asks other aircraft's transponders for their height and range and coordinates its climb and descend commands with theirs, and the panel only listens. The figures above are those of the older traffic advisory systems (TSO-C147, RTCA DO-197A), as [Garmin's guide to its TAS and TCAS I displays](https://www8.garmin.com/manuals/webhelp/GUID-7317DC85-4516-4684-BBAF-FD7BE84D5E86/EN-US/GUID-718CE299-903D-40BF-8529-357EB3F48D77.html) gives them. **Not done:** DO-317 is sold, not public, and has not been read. Its own rules for ADS-B alerts, its test encounters and what it asks of our own position's accuracy are still to be met, and the receiver is not certified equipment. <!-- not numbered: what the limits rest on -->

## The bench wiring
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

On the v2 panel's header the receiver's TX goes to IO52 and its RX to IO51, with 3V3 and GND. The kit's own cable has black for ground, red for supply, green for TX, blue for RX, yellow for SYNC and white for RESET, by the maker's photo and its programmer's source. The section on J7 below is the 5-inch panel's, which has no code for it. The kit's datasheet gives 1,000,000 baud as shipped and the module's 115,200, so the panel tries both, asks for CSBee reports and stores nothing in the receiver.

The receiver goes in the cabin and wires straight to the panel. Why the cabin and not the sensor pod is at the end. Statements about regulations and coverage below are unverified: check them against your aviation authority before relying on them.

## Parts
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

| Item | Role |
| --- | --- |
| [ADSBee 1421 Developer Kit](https://pantsforbirds.com/product/adsbee-1421-devkit/) | The receiver to fit first. Board, dual-band stick-on antenna, wire harness, USB programmer. |
| [ADSBee 1090U](https://pantsforbirds.com/product/adsbee-1090u/) | The established receiver, to compare against and to fall back on. |
| [1090MHz PCB Antenna](https://pantsforbirds.com/product/1090mhz-pcb-antenna/) | For the 1090U. 9 × 1 cm adhesive strip, U.FL lead, plugs straight in. |
| [1090MHz Waterproof Sleeve Dipole Antenna](https://pantsforbirds.com/product/1090mhz-waterproof-sleeve-dipole-antenna/) | For the 1090U. 2 dBi, IP67, **SMA male**. Needs the pigtail below. |
| SMA to U.FL (MHF1) pigtail, 5 or 10 cm, such as the seller's [Waterproof SMA to MHF1 Cable](https://pantsforbirds.com/product/sma-to-mhf1-cable/) | Without it the sleeve dipole cannot connect: the 1090U's RF inputs are U.FL. Any SMA female bulkhead to U.FL lead does the same job. |
| 2.54 mm jumper wires, male to female, 30 cm or longer | To reach from the receiver at a window to the panel. Four are used. |
| 2.54 mm male pin header strip | Only if J7 turns out to be a socket: the kit's harness ends in sockets too. The GPS is already wired to J7, so the same kind of jumper works. |

Nothing else is needed: no LNA, no filter, no level shifter and no USB serial adapter.

With both receivers and both 1090 MHz antennas, a side-by-side test from the same window compares the 1421 kit on its own strip antenna against the 1090U on the PCB antenna and on the sleeve dipole.

**About the LNA.** An external LNA is needed only with the bare ADSBee m1090 module, which drops one of the two amplifier stages of the full ADSBee 1090U board. That matters only when soldering the module onto a custom board. Neither the kit nor the 1090U needs one.

## The receiver
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

The kit is a carrier board for the ADSBee m1421 module (TI CC1314R10 and Semtech LR2021).

| | |
| --- | --- |
| Bands | 1090 MHz Mode S (optional ADS-B Downlink Format 17 only) and 978 MHz UAT, including the TIS-B and FIS-B uplinks |
| Sensitivity, 90 % of messages decoded | -89 dBm at 1090 MHz, -94 dBm at 978 MHz |
| Supply | 1.8 to 3.3 V, 19 mA |
| Tracks | Up to 400 aircraft, kept in the receiver |
| Serial | UART at the supply's logic level. 1,000,000 baud as shipped, settable from 9600 to 3,000,000 and saved with `AT+SETTINGS=SAVE` |
| Reports | CSBee (ASCII), MAVLink 1 and 2, GDL90, Mode S Beast, raw |
| Board connector | 6-pin JST-GH. The harness breaks it out to six separate 2.54 mm sockets |
| Antenna | Taoglas FXUB1910, a flat black adhesive strip on a short coax lead, one antenna for both bands |
| Firmware | Open source, GPL v3, early releases |

The USB programmer in the kit is a serial bridge for a computer: it updates the firmware and runs the seller's web console with a live map. It is for the bench and does not stay in the aircraft.

## Where it plugs in
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

On **J7**, the 2 × 8 header that already carries the GPS. Pins count from the 5 V end; the top row is the one nearer the middle of the screen, as in the [GPS wiring photo](../wiring/CrowPanel5-NEO-F10N-wiring.png).

| J7 pin | Label | Today | With the receiver |
| --- | --- | --- | --- |
| Top 1 | 5V | GPS supply | unchanged |
| Top 2 | 5V | free | free |
| Top 3 | IO29 | GPS TX | unchanged |
| **Top 4** | **IO30** | free | **receiver TX, the panel listens** |
| Top 5 | IO31 | GPS RX | unchanged |
| **Top 6** | **IO32** | free | **receiver RX, the panel talks** |
| **Top 7** | **GND** | free | **receiver ground** |
| Top 8 | GND | GPS ground | unchanged |
| **Bottom 1** | **3V3** | free | **receiver supply** |
| Bottom 2 | 3V3 | free | free |
| Bottom 3, 4, 5 | IO26, IO47, IO48 | IO47 and IO48 are the cabin IMU's UART | leave alone |
| Bottom 6, 7, 8 | GND | free | free |

- **Four wires:** supply, ground, TX and RX. Leave the harness's SYNC and RESET leads unconnected and insulated. SYNC high at power-up puts the receiver to sleep; the board pulls it low.
- **Never 5 V.** The module's limit is 3.3 V.
- **Which harness lead is which** is drawn on page 6 of the [kit datasheet](https://github.com/PantsForBirds/adsbee/blob/main/word/exports/datasheet_adsbee_1421_devkit.pdf). The seller's product photo shows the harness on the programmer with the black lead on GND, the red lead on 3V3 and the 5V pin left empty; green, blue, yellow and white sit on GP29, GP28, GP27 and GP26. Which of those four is TX, RX, SYNC and RESET is not recorded here. Read it from the diagram before applying power.
- **Firmware side:** IO30 and IO32 are used by nothing in the panel firmware, and the vendor routes them only to J7. The ESP32-P4 has five UARTs; `Serial`, `Serial1` (cabin IMU) and `Serial2` (GPS) are taken, and the Arduino core declares `Serial3`. The port would open as `Serial3.begin(baud, SERIAL_8N1, 30, 32)`.

The panel also has a **UART3-IN** socket (XH2.54, IO28 and IO27). The vendor describes its power pin as a 5 V input to the panel, so it is the wrong place for a 3.3 V device.

## Where it sits
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

- **Receiver and antenna together.** The antenna's lead is short, so the board mounts within reach of it and the four wires make the run to the panel.
- **Antenna upright** on a side window or the canopy, strip vertical, away from metal and with the widest view outside.
- **A printed case** for the bare board.
- **Baud rate.** 1,000,000 baud over half a metre of loose jumper wire may not be clean. If the panel sees errors, lower it; the datasheet warns that 115200 can choke on the wordier report formats.

## What it will and will not show
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

- **Direct traffic needs a position report.** The receiver also hears other Mode S replies. Those alone do not place an aircraft on the map. An aircraft with only a Mode C transponder cannot appear by direct reception.
- **978 MHz is a United States service.** Canada uses 1090 MHz only, so there the second band adds nothing. It costs nothing extra, since the kit's one antenna covers both.
- **No ground rebroadcast without ADS-B Out.** In the United States, ground stations rebroadcast traffic around aircraft that themselves transmit.
- **Low-altitude coverage in Canada is thin.** Much light traffic there is not required to carry ADS-B Out.
- **A cabin antenna is shadowed** by the airframe, the engine and the people on board, more so in a metal fuselage.

Traffic from this receiver is an aid to looking outside. It must never be the reason not to look.

## ADS-B-aided dead reckoning
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

**Research question.** Can a single cabin receiver use other aircraft to reduce [dead-reckoning drift](sensors.md#position) after the panel loses GPS? This experiment needs no ADS-B Out of our own. Keep it offline. It has no effect on the position shown, the dead-reckoning timeout, guidance or terrain alerts.

### When the 1421 arrives
<!-- not numbered, this section: an idea, no rule of the panel's -->

1. Note the firmware version and check RAW or Beast output in default Mode S mode. The [m1421 guide](https://www.adsbee.aero/wiki/latest/adsbee-1421/m1421/) describes two measurements per 1090 MHz packet. Check both on the shipped unit.
   - The received signal strength indicator (RSSI) saturates near −53 dBm in this mode. Count missing and saturated readings separately and exclude both from range estimates. Compare with DF17-only mode, which extends the range to 0 dBm but drops arrival timestamps.
   - A hardware arrival timestamp of zero means unavailable. Check how often that happens as traffic increases. Keep the receiver time separate from the time the computer reads the serial port.
2. For replay, retain raw packets, signal levels, validity flags and times. Group by aircraft and keep position, altitude and its reference, velocity, report age and integrity indicators. Align these with our GPS reference, heading, pitch, bank, airspeed, pressure altitude and wind estimate. Keep any recordings and identifiers in `.private/`. Use synthetic inputs for shared tests.
3. Start at a known fixed point. Check whether a passing aircraft's signal follows the change in its calculated three-dimensional distance. Measure how often the signal jumps, clips or disappears. This checks reception only. A moving receiver is a separate test.

### What to try
<!-- not numbered, this section: an idea, no rule of the panel's -->

With known altitude and accurate distances to three well-spaced aircraft, we could solve for horizontal position. The missing measurement is distance. [DART](https://landonmello.com/projects/dart) times the same transmission at separated receivers. One ADSBee hears separate transmissions with [unknown send times](https://tik-db.ee.ethz.ch/file/5d2aaa9a35be99cd693b35ae5d14a501/ADS_B_Combined_Localization_IPIN_2021.pdf#page=3). Subtracting their arrival times cannot give us ranges.

While GPS is reliable, learn each aircraft's signal level at a known distance. In free space, halving distance adds about 6 dB. During a simulated outage, fit the **change** in signal over each pass against the distances predicted by dead reckoning. Allow a separate constant offset per transmitter and estimate the velocity error shared across tracks. Use the whole pass. A peak alone can move away from closest approach when antennas switch or the airframe blocks the signal. A [PLANS 2027 abstract](https://www.ion.org/plans/abstracts.cfm?paperID=17613) proposes similar calibration and ranging. It gives no measured accuracy.

### What the simulation suggested
<!-- not numbered, this section: an idea, no rule of the panel's -->

**Synthetic results only.** In 5,000 five-minute outages per case, four aircraft crossed at constant relative velocities. Their positions were exact. A constant velocity error left us 1 nautical mile (NM) off course after five minutes. Each track had a fixed signal offset and a linear drift over the pass, plus independent noise every 10 seconds. Each of those three effects had a standard deviation of 1 dB.

| Estimate at five minutes | Median horizontal error | 95th percentile |
| --- | ---: | ---: |
| Dead reckoning alone | 1.00 NM | 1.00 NM |
| Signal fit, traffic starting about 19–24 NM away horizontally | 0.52 NM | 1.14 NM |
| Same fit, initial horizontal distances doubled | 2.14 NM | 4.48 NM |

Even with favorable crossings, the correction sometimes made the estimate worse. The model omitted dropouts and antenna switching. The first question for the bench is how much a real signal varies after accounting for distance.

### How to judge it
<!-- not numbered, this section: an idea, no rule of the panel's -->

Hide GPS from the estimator after calibration and keep it only for scoring. Replay the same 30-second, 5-minute and 15-minute gaps with and without the correction. Compare median and 95th-percentile horizontal error, how often the correction hurts and how often it has to abstain. Test distant or clustered traffic, turns, stale reports and loss of a nearby aircraft. [Regional interference](https://www.faa.gov/about/office_org/headquarters_offices/avs/offices/afx/afs/afs400/afs410/GNSS/GPS_GNSS_Interference_Resource_Guide.pdf) can corrupt several aircraft's reported positions together, even when they agree.

If signal changes follow aircraft attitude, try mapping reception by direction while GPS is good. A later two-receiver experiment could compare the same packet on differently oriented antennas for a rough bearing. Both ideas need separate measurements.

## Wind at different heights
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

**Experiment for the same bench session.** Can traffic tell us anything about the wind below us? In default Mode S mode, count usable pairs of Enhanced Surveillance reports from the same aircraft, close in time. Look for track, groundspeed and true airspeed (BDS 5,0) and magnetic heading (BDS 6,0). Count by height, area and age. Local coverage depends on which reports ground stations request. A count of ADS-B positions alone tells us little.

Convert heading to true, then subtract the air velocity vector from ground velocity. Reject ambiguous message types, missing fields, turns and stale pairs. A heading error can look like wind. [European work on aircraft weather observations](https://amt.copernicus.org/articles/18/3341/2025/amt-18-3341-2025.html) describes corrections and quality checks.

First build a profile from our own climb. Compare a single wind, our last observations by altitude and a profile augmented by traffic against a simulated descent with known winds. Score the wind error and the change in [glide coverage](engine-out.md#glide-coverage-along-a-route). Leave gaps where observations are too sparse. This would give no assurance about runway wind or wind shear.

## Open questions
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

- Whether J7 is a pin header or a socket.
- How many real encounters the alert would call in a circuit with other traffic, and whether that is too many.
- How much the airframe blocks a window-mounted antenna.

## Risks and the fallback
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

The 1421 line is new, with early firmware. If it proves unreliable, the fallback is the ADSBee 1090U with a 1090 MHz antenna. With only the 1090 MHz antennas above it is single-band.

| | ADSBee 1421 Developer Kit | ADSBee 1090U |
| --- | --- | --- |
| Supply | 3.3 V, 19 mA | 5 V, 120 mA with Wi-Fi off, about 400 mA with it on |
| 1090 MHz sensitivity | -89 dBm | -84 dBm |
| 1090 MHz messages | Mode S by default, optional DF17 only | DF4, 5, 11, 17 |
| Extra radios on board | none | Wi-Fi, to be turned off |
| J7 wiring | 3V3, GND, IO30, IO32 | 5V on top pin 2, GND, IO30, IO32. UART is 3.3 V logic, 115200 as shipped |
| Maturity | New | Established, the seller's main product |

Both report in the same formats, so one parser in the panel works with either.

If cabin reception is poor, the same module is sold bare as the [ADSBee m1421](https://pantsforbirds.com/product/adsbee-m1421/). At 19 mA it would barely dent the pod's battery, so a later pod board could carry it.

## Decoding on the panel
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

A software radio on the panel's own USB port could receive ADS-B with no receiver board: [ADSBin](https://github.com/Kemerd/ADSBin) does it on an ESP32-P4 with RTL-SDR dongles, and [RF Scope](https://github.com/thefatmoop/rf-scope-p4-c5) has an ADS-B decoder too. Not on the panel:

- **The processor.** ADSBin gives the 1090 MHz demodulator a whole core, and two demodulators (1090 and 978) saturate one. The panel's core 1 draws and its core 0 has the attitude, GPS and radio tasks ([Cores and tasks](../design/performance.md#cores-and-tasks)). The ADSBee decodes on its own chip and sends finished reports over a UART.
- **The port.** The panel's one high-speed USB socket is the card-upload port. [Radio navigation](navigation/radio-navigation.md) wants it more.

**GDL90 both ways.** ADSBin, Stratux and the ADSBee all speak GDL90, the format electronic flight bags read. Parsing GDL90 makes the panel indifferent to which receiver feeds it. Sending it the other way, the panel's attitude, GPS position and traffic could go to ForeFlight or Garmin Pilot on a phone, beside the [Android app](phone-link.md). An idea only.

**Testing without a radio.** ADSBin pushes recorded frames with known answers through its decoder on the device and checks the output, as the desktop checks do here. The test vectors in Junzi Sun's [1090 MHz Riddle](https://mode-s.org/1090mhz/) would do the same for the panel's parser.

## Alternatives ruled out
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

| Option | Why not |
| --- | --- |
| [uAvionix pingRX Pro](https://uavionix.com/?p=79963) | Closed, no FIS-B, and several times the cost. |
| [Aerobits TT-SC1-EXT](https://www.unmannedsystemstechnology.com/company/aerobits/tt-sc1-ext-oem-ads-b-receiver/) and its [evaluation kit](https://ozrobotics.com/shop/evaluation-kit-for-oem-ads-b-receiver-tt-sc1-ext/) | Closed, 1090 MHz only. |
| [GNS5892 breakout, sysmocom](https://shop.sysmocom.de/GNS5892-ADS-B-Mode-S-receiver-breakout-board-kit/gns5892-breakout) | 1090 MHz only. Its output format was not checked. |
| [ADSBee m1090](https://pantsforbirds.com/product/adsbee-m1090/) and its [eval board](https://pantsforbirds.com/product/adsbee-m1090-eval-board/) | A solder-down module for a custom board. Needs an external LNA to match the 1090U. |
| Tablet receivers such as Stratux | Built to feed a tablet over Wi-Fi, and the panel's Wi-Fi is the pod link. |
| An RTL-SDR dongle decoded on the panel, as [ADSBin](https://github.com/Kemerd/ADSBin) does on its own ESP32-P4 | A whole core for the decoding, and the panel's only high-speed USB port. [Decoding on the panel](#decoding-on-the-panel) |

## Why the cabin and not the pod
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

- **No radio link in the middle.** In the pod, traffic would cross the pod's Wi-Fi link, which needs a new message in the pod protocol and both boards flashed together.
- **No board respin.** The earlier revision B board is full and routed. MK3 has no current board layout.
- **The position it needs is already there.** Traffic is placed relative to the panel's own GPS.
- **Independent failure.** Losing the pod does not take traffic with it.

What the cabin gives up is the belly antenna's clear view.

## Sources
<!-- not numbered, this section: parts, reception and ideas, no rule of the panel's -->

- [ADSBee 1421 Developer Kit](https://pantsforbirds.com/product/adsbee-1421-devkit/), its [datasheet](https://github.com/PantsForBirds/adsbee/blob/main/word/exports/datasheet_adsbee_1421_devkit.pdf), the [m1421 datasheet](https://github.com/PantsForBirds/adsbee/blob/main/word/exports/datasheet_adsbee_m1421.pdf) and the [firmware notes](https://github.com/PantsForBirds/adsbee/blob/main/firmware/adsbee_1421/README.md)
- [ADSBee project](https://github.com/PantsForBirds/adsbee) and the [ADSBee 1090U](https://pantsforbirds.com/product/adsbee-1090u/)
- [Elecrow CrowPanel Advanced 5-inch wiki](https://www.elecrow.com/wiki/CrowPanel_Advanced_5inch_ESP32-P4_HMI_AI_Display_800x480_IPS_Touch_Screen_with_WiFi_6.html) for J7 and UART3-IN
