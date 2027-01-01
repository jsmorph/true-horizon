"""Cross-check the last 16 synthetic observations in the RV32 replay corpus."""
from pathlib import Path

ORDER = ["flight", "field", "field", "rank", "field", "rank", "choose", "notify"]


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
    return [[row for _, row in rows[i:i+8]] for i in range(0, len(rows), 8)]


def check(frames):
    mine, prior, since = 0, 0, 0
    history = [0, 0, 0]
    buckets = {}
    watch = [0, 0, 0, 65536, 0, 0, 0, 0]
    for n, (plane, current, first, left, last, right, vote, notice) in enumerate(frames):
        for field in (current, first, last):
            require(field[:3] == [plane[11], plane[12], plane[14]], "path")
            require(field[3:6] == [1000, 2750, 3000] and len(field) == 11, "grid")
        require([first[7], last[7]] == [left[0], right[0]], "margin")
        require([left[3], right[3]] == [mine == 1, mine == 3], "incumbent")
        require(vote[:4] == [3, mine, prior, since], "rival")
        require(vote[5:9] == [0, left[4], 0, right[4]], "raw")
        require(vote[18:22] == [65535, 0, 65535, 412], "identifier")
        require(vote[36:] == [left[5], 0, right[5]], "keys")
        mine = vote[32]
        prior = vote[31] if vote[33] else 0
        if vote[33] == 2:
            since = vote[4]
        require(mine in (1, 3), "missing selection")
        margin = (first if mine == 1 else last)[7]
        airport, score = (vote[34], margin) if margin >= 2000000000 else (65535, 0)
        require(notice[2:6] == [vote[4], current[7], airport, score], "watch")
        require(notice[7:15] == watch, "filter")
        watch = notice[20:28]
        require(notice[28:31] == history, "dwell")
        history = [notice[2], notice[32], notice[33]]
        key = 0 if notice[0] == 65535 else notice[0]+1
        require(notice[31] == buckets.get(key >> 5, 0), "history")
        buckets[key >> 5] = notice[34]
        require(notice[0] == (65535 if n < 2 else 412 if n < 11 else 0), "candidate")
    return len(frames)


def verify():
    frames = packets()
    count = check(frames)
    # A control run must pass before demanding specific failures at each boundary.
    for packet, index, boundary in [(1, 1, "path"), (3, 0, "margin"), (3, 3, "incumbent"),
                                    (6, 2, "rival"), (6, 6, "raw"), (6, 21, "identifier"),
                                    (6, 38, "keys"), (7, 5, "watch"), (7, 8, "filter"),
                                    (7, 30, "dwell"), (7, 31, "history")]:
        frames[9][packet][index] ^= 1
        try:
            check(frames)
        except ValueError as exc:
            require(str(exc) == boundary, f"wrong failure for {boundary}")
        else:
            raise ValueError(f"undetected corruption at {boundary}")
        frames[9][packet][index] ^= 1
    return count


if __name__ == "__main__":
    print(f"{verify()} joined observations passed, 11 corrupted transfers rejected")
