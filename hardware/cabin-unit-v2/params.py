"""Sizes and positions for the cabin unit. Millimetres.

x runs right and y up as the pilot sees the front, y from the case's lowest edge. d is depth behind the glass face.
CAD z is -d, so the axes stay right-handed and lettering is not mirrored.

"src" on a board says where its size came from:
  drawing   the maker's mechanical drawing, 3D model or stated size
  estimate  photo or typical size. MEASURE BEFORE PRINTING
"""

# ---- The panel: Elecrow CrowPanel Advanced 7-inch, ESP32-P4. From Elecrow's 3D model and V1.2 board file ----
YC = 59.4                               # height of the glass's middle above the case's lowest edge
GLASS = (-82.45, 82.45, YC - 50.0, YC + 50.0)
SCREEN_BACK = 5.5                       # glass and display together
PCB = (-88.45, 88.45, YC - 52.0, YC + 52.0)
PCB_D = (6.0, 7.7)                      # front and back of its circuit board
PCB_HOLES = [(sx * 85.45, YC + sy * 49.0) for sx in (-1, 1) for sy in (-1, 1)]
FLEX = (-46.0, 10.0)                    # the two flat cables fold round the glass's lower edge here, 1.2 past it

# ---- Stack, front to back -----------------------------------------------------------
FACE, LIP = -1.4, -0.4                  # front of the case; back of the lip that overlaps the glass
LAP = 1.1                               # how far the lip covers the glass, whose picture starts 5 in from the edge
GAP = 4.0                               # extra room between panel and sled for real wires, found on the first build. Everything behind the panel moves back by it
P0, P1 = 11.4 + GAP, 13.4 + GAP         # the sled's plate, 4.6 behind the panel's parts. Taller ones pass through it
D_IN, D = 54.2 + GAP, 56.6 + GAP        # inside and outside of the back

# ---- Outline ----------------------------------------------------------------------------
W, H, R = 183.0, 115.0, 6.2
WALL = 2.4
X_IN = W / 2 - WALL                     # 89.1
Y0, Y1 = WALL, H - WALL                 # inside of floor and roof

# ---- Roof ----------------------------------------------------------------------
# The receiver stands right under the roof, so the GPS antenna screws straight onto its own socket: no lead between them.
ANT_X, ANT_D = 68.4, 19.2 + GAP               # GPS at +x, ADS-B at -x
HELIX = (28.2, 59.3)                    # helical antenna: diameter, height
HELIX_GAP = 3.3                         # from the receiver's edge to the antenna's base, from a photo. Anything from 0.6 up fits
SLOT = 5.6                              # half width of the roof's slot, open to the back, that the socket slides in through
GPS_HOLE = 16.0                         # radius of the roof's round opening: the antenna's base may sink into it
GPS_RING = (14.6, 18.2, 6.0)            # its ring: inner and outer radius, and height
COLLAR = (15.2, 7.0, 10.5, 2.0)          # ring at the ADS-B antenna: radius, height, and its two pegs: distance from the middle, radius
SMA_HOLE = 6.5

# ---- Compass post, in the middle of the roof ---------------------------------------------------
# From the front a pair of thin wings on a waisted foot, from above swept back. Open at the top: the compass goes in with its lead already plugged in.
POST_RIM, POST_TOP = 143.6, 146.4       # y where its lid begins, and of the lid's crown
POST_BACK = 31.0                        # its flat rear. It and its lid print on it
POST_WING = (3.2, 8.0, 34.0)            # d of its point, how round the point is, half width
POST_FLOOR = 137.2                      # floor of the room inside
POST_ROOM = (17.5, 7.0, 28.4)           # the room: half width, front and back. Right of the compass 15 free for the lead's plug and its bend
POST_FOOT = 16.0 + GAP                  # d of its screws and of the hole for the lead
POST_SCREWS = [(-9.6, POST_FOOT), (9.6, POST_FOOT)]
MMC_AT = (-16.5, 138.0, 20.5)           # the compass board's left lower front corner
LID_SCREWS = [(-21.2, 141.3), (21.2, 141.3)]        # x, y: from behind, through two tabs of the lid into the wings

# ---- Fixings: M3 and M2.5 screws. Four heat-set inserts, for the cover, which is opened often -------
COVER_SCREWS = [(-64.4, 8.1), (64.4, 8.1), (-44.5, 99.6), (44.5, 99.6)]
INSERT = (4.0, 6.8)                     # hole for an M3 x 5.7 heat-set insert, 4.6 outside: diameter and depth
M3, M25 = 1.3, 1.05                     # radius of the hole each screw bites into
SPACER = (3.4, 2.35)                    # rings that hold the sled off the panel's corners: radius, peg radius

# ---- Openings on the left, and the speaker ----------------------------------------------
USB = [YC + 10.47, YC - 10.47]          # UART0: power, charging, programming. Below it USB 2.0
USB_D = 9.25
SWITCH = (-83.67, YC + 27.44, 1.0)      # its knob: x, middle of its travel, travel each way. ON is up
SPK, SPK_AT = (36.0, 19.0, 10.0), (-69.0, 22.9)      # the largest speaker that fits, taped over the slots in the cover
CARD, CARD_D = (57.5, 80.5), 11.4       # x of the notch under the card slot, and how deep it goes

# ---- Marks --------------------------------------------------------------------------
MARK = (-80.0, 4.3)
INLAY = 0.4                             # front marks: the first two layers
BACK_INLAY = 0.2                        # back marks: the first layer
SKIN = 1.4                              # the cover's outer layers; from here in it is orange, which shows as a line round the case

COLORS = {"graphite": "#2b2e33", "stone": "#c9c8c1", "orange": "#f26a1b", "white": "#f4f4f0"}

# ---- The power bank: UGREEN PB720 (25188), 100 W, 20,000 mAh -------------------------------
# Measured by the user. Its long edges are a shallow curve: 10 wide, 4.5 high. From their photos
BANK_SIZE = (139.3, 80.7, 26.9)
BANK_EDGE = (10.0, 4.5)
BANK_AT = (W / 2 - 0.6 - BANK_SIZE[0], 14.1)   # lower left corner. Its right end is just inside the wall
# Its bay: a tray on four posts of the sled. All wires run in front of the tray's floor, 10.9 deep behind the sled, or round its left end
BAY_D = (24.3 + GAP, 25.9 + GAP)                    # front and back of its floor
BAY_RIB = 0.8                           # three runners on the floor, which the bank slides on
BAY_WALL = 1.6
BAY_GAP = (0.05, 0.45)                  # under and over the bank. Two springs in the upper wall take up the upper one
BAY_SPRING = 0.5                        # how far they are pushed back
BAY_SCREWS = [(-42.0, 20.0), (64.0, 22.0), (-42.0, 82.0), (20.0, 88.0)]     # countersunk M3 x 8, under the bank
BANK_D = BAY_D[1] + BAY_RIB + 0.05      # its front
# It lies with its button down and the side its OUT labels are nearest to the back. From the user's photos:
# the USB-A port is in the middle of its width, 12.5 from the back, give or take 0.4. PLUG_SEATS take that up
PORT_Y = BANK_AT[1] + BANK_SIZE[1] / 2
PORT_D = BANK_D + BANK_SIZE[2] - 12.5
BUTTON = (10.0, 52.0)                   # display and button, from its port end. From a shop's photo
# The plug in the bay: the user's own USB-A cable. Width and thickness measured; length, neck and cable from a photo beside a printed part
PLUG = (14.7, 7.2, 16.7)                # its moulded body: width, thickness, length
PLUG_NECK = (4.7, 3.6)                  # the sleeve behind it: diameter, length
PLUG_CABLE = 4.1                        # diameter
PLUG_OUT = 12.0                         # its metal shell: USB standard
CRADLE_X = BANK_AT[0] - 0.2             # front face of the holder, where the bank stops
CRADLE_LIP = 0.8                        # the lip the plug's body stands behind
CRADLE_FIN = 0.5                          # one printed line: soft enough to bend
CRADLE_SCREWS = [(-54.3, 11.4), (-63.7, -11.4)]     # x, and distance from the plug's middle: across the body, one at each end
PLUG_SEATS = (0.6, 1.0, 1.4)             # a thin plate under the plug sets its height: low, normal, high
LATCH = (102.0, 39.0 + GAP)                   # y, d of the pivot of the latch that keeps the bank in

# ---- A printed stand-in for the 4-pin plug, until a bought one is at hand ---------------------------
# The panel's UART3-IN socket, measured from Elecrow's 3D model: its hollow, floor, rim, and pins (TX, RX, +5V, GND)
UART = (-85.85, -81.35, YC - 37.85, YC - 26.53)
UART_D = (9.7, 14.7)
UART_X, UART_Y = -84.05, [YC - 28.44, YC - 30.94, YC - 33.44, YC - 35.94]
JUMPER = (2.54, 14.0)                   # black housing of one female jumper wire: width and length. The usual size, not measured
PLUG_FIT = {"Power-plug-1": 0.08, "Power-plug-2": 0.18}     # gap each side in the socket: a snug one and a looser one
