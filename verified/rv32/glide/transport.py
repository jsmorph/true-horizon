"""Cross-check the last 16 synthetic observations in the RV32 replay corpus."""
from fractions import Fraction
from math import ceil, isqrt
from pathlib import Path

ORDER = ["flight", "grid", "peak", "ray", "field", "field", "rank", "field", "rank", "publish", "take", "fill", "choose", "target", "notify"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def packets():
    rows = []
    for line in Path("build/rv32/calls").read_text().splitlines():
        name, *args = line.split()
        if name in ORDER:
            rows.append((name, list(map(int, args))))
    require(len(rows) >= 16*len(ORDER), "missing observations")
    rows = rows[-16*len(ORDER):]
    require([n for n, _ in rows] == ORDER*16, "observation order")
    return [[row for _, row in rows[i:i+len(ORDER)]] for i in range(0, len(rows), len(ORDER))]


def check_rounding(plane, fields):
    # Exact arithmetic for the fixed synthetic track in TripCases.h.
    # No RV32 rounded rate or height is used to construct the reference.
    turn = Fraction(3569*5*90**2, 10000*1000)
    after = 6553600+350000-100*turn
    speed = isqrt(900**2-20**2)+50
    rate = Fraction(607612*900, 1000*speed)
    require(plane[11:] == [speed, 6903600-100*ceil(turn), ceil(rate), 300], "performance")
    for index, field in enumerate(fields):
        nominal = []
        integer = []
        for distance, ground in [(3000, field[6]), (1000, field[9]), (2000, field[10])]:
            reserve = min(distance, 2000)*300
            nominal.append(2000000000 + 20*(after-ground) - 2*distance*rate - reserve)
            integer.append(2000000000 + 20*(plane[12]-ground) - 2*distance*plane[13] - reserve)
        budget = 4040+2*(3000+plane[13])+2000+300
        require(field[7] == min(integer) and 0 <= min(nominal)-field[7] <= budget, "route bound")
        if index == 0:
            require(integer[0] == integer[2] and field[8] == 0 and
                    nominal[2] < min(nominal[:2]), "limiting sample")


def check(frames):
    mine, prior, since = 0, 0, 0
    history = [0, 0, 0]
    buckets = {}
    watch = [0, 0, 0, 65536, 0, 0, 0, 0]
    front, back, middle = 1, 0, 2
    airport_id = {0: 65535, 1: 0, 3: 412}
    for n, frame in enumerate(frames):
        plane, grid, peak, ray, current, first, left, last, right, post, take, fill, vote, target, notice = frame
        require(post == [middle, back, middle, back | 4], "publish")
        require(take == [post[3], front, back | 4, front], "take")
        front, back, middle = back, middle, front
        addresses = []
        for row in (255, 256):
            for col in (1023, 0):
                addresses.extend([row//256, col//256, (row%256)*256+col%256])
        require(grid[5:] == [255]+addresses, "addresses")
        require(peak == [6553600, 32768, 32765, 32766, 32767, 32768], "peak")
        limit = min(80000, (plane[12]-6513600)*10//plane[13]+1)
        require(ray == plane[12:15]+[5000, limit, 5000, peak[0]], "radial")
        for field in (current, first, last):
            require(field[:3] == [plane[12], plane[13], plane[14]], "path")
            require(field[3:6] == [1000, 2750, 3000] and len(field) == 11, "grid")
        check_rounding(plane, [current, first, last])
        require([first[7], last[7]] == [left[0], right[0]], "margin")
        require([left[3], right[3]] == [mine == 1, mine == 3], "incumbent")
        require(vote[:4] == [3, mine, prior, since], "rival")
        require(vote[5:9] == [0, left[4], 0, right[4]], "raw")
        require(vote[18:22] == [65535, 0, 65535, 412], "identifier")
        require(vote[53:] == [left[5], 0, right[5]], "keys")
        require(fill[:6] == [3, 102, airport_id[mine], airport_id[prior], since, vote[4]], "arguments")
        require(fill[6:18] == [0, first[7], 2, 3, 102, 2300000000, 0, 0, 412, last[7], 2, 3], "fields")
        require(fill[103:106] == vote[53:], "key pointer")
        require(target == [current[7], 45, 1, current[7], 45] and notice[6] == 45, "target")
        mine = vote[32]
        prior = vote[31] if vote[33] else 0
        if vote[33] == 2:
            since = vote[4]
        require(mine in (1, 3), "missing selection")
        margin = (first if mine == 1 else last)[7]
        airport, score = (vote[34], margin) if margin >= 2000000000 else (65535, 0)
        require(vote[36:40] == [0, first[7], 0, last[7]], "codes")
        require(fill[54:85] == vote[:31] and fill[90:103] == vote[36:49], "packet")
        require([vote[49], vote[51], vote[52]] == [vote[4], airport, score], "delivery")
        require(notice[2:6] == [vote[4], current[7], airport, score], "watch")
        require(notice[7:15] == watch, "filter")
        watch = notice[20:28]
        require(notice[28:31] == history, "dwell")
        history = [notice[2], notice[32], notice[33]]
        key = 0 if notice[0] == 65535 else notice[0]+1
        require(notice[31] == buckets.get(key >> 5, 0), "history")
        # Independent clock, age, notice and bitmap for the joined trace.
        # Key 413 is reported by OutOfReach, key 1 by Better.
        require(notice[35] == (2 if n == 3 else 3 if n == 14 else 0), "branch")
        require(notice[34] == (1 << 29 if 3 <= n <= 10 else 2 if n >= 14 else 0), "bitmap")
        if n >= 11:
            elapsed = (notice[2] - frames[11][-1][2]) % 2**32
            require(elapsed == (0, 1000, 4999, 5000, 6000)[n-11], "clock")
            require(notice[32:34] == ([1, elapsed] if elapsed < 5000 else [0, 0]), "deadline")
        buckets[key >> 5] = notice[34]
        require(notice[0] == (65535 if n < 2 else 412 if n < 11 else 0), "candidate")
    return len(frames)


def verify():
    frames = packets()
    count = check(frames)
    # A control run must pass before demanding specific failures at each boundary.
    mutations = [
        (1, 6, "addresses"), (2, 4, "peak"), (3, 4, "radial"), (4, 1, "path"),
        (6, 0, "margin"), (6, 3, "incumbent"), (9, 2, "rival"), (9, 6, "raw"),
        (9, 21, "identifier"), (9, 55, "keys"), (9, 39, "codes"), (9, 52, "delivery"),
        (10, 5, "watch"), (10, 31, "history"), (10, 34, "bitmap"), (10, 35, "branch"),
    ]
    mutations += [(10, j, "filter") for j in range(7, 15)]
    mutations += [(10, j, "dwell") for j in range(28, 31)]
    mutations = [({9: 12, 10: 14}.get(k, k), i, reason) for k, i, reason in mutations]
    mutations += [(9, 3, "publish"), (10, 2, "take"), (11, 2, "arguments"), (11, 7, "fields"),
                  (11, 61, "packet"), (11, 104, "key pointer"), (13, 3, "target")]
    for packet, index, boundary in mutations:
        frames[9][packet][index] ^= 1
        try:
            check(frames)
        except ValueError as exc:
            require(str(exc) == boundary, f"wrong failure for {boundary}")
        else:
            raise ValueError(f"undetected corruption at {boundary}")
        frames[9][packet][index] ^= 1
    return count, len(mutations)


if __name__ == "__main__":
    count, rejected = verify()
    print(f"{count} joined observations passed, {rejected} corrupted transfers rejected")
