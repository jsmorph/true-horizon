"""Change matching application and ELF bytes. Require a specific kernel proof to fail."""
from pathlib import Path
from runpy import run_path
from struct import unpack_from
from subprocess import run
from tempfile import TemporaryDirectory

# (file, last declaration excluded, claim, address and bit to flip).
# The two checks of each reader/writer cover both compiled instances.
TESTS = [
    ("PacketTailMachine", "def execute", "linked", [
        (0x4001e5be,20),(0x4001e5c2,12),(0x4001e5c6,2),(0x4001e5d8,2),(0x4001e5dc,2),(0x4001e5e0,21)]),
    ("PacketHeadMachine", "def execute", "linked", [
        (0x4001e598,20),(0x4001e59c,20),(0x4001e5a4,12),(0x4001e5a8,20),(0x4001e5b4,2),(0x4001e5ba,20)]),
    ("WorkerScoreMachine", "def linkedWords", "linked", [
        (0x40104dc2,2),(0x40104dc4,2),(0x40104dc6,12),(0x40104dd8,12),(0x40104ddc,20),(0x40104df0,12),
        (0x40104e00,12),(0x40104bcc,2),(0x401e0ae8,0),(0x401e0a10,0),(0x401e0d04,0)]),
    ("SpareReturnMachine", "def execute", "linked", [
        (0x40104bce,2),(0x40104bd0,2),(0x40104bd2,2),(0x40104bd4,2),(0x40104bd6,20),(0x40104be4,2),
        (0x40104be6,6),(0x40104be8,7)]),
    ("SpareBack", "def backTick", "back_linked", [(0x40105084,2)]),
    ("FiniteMachine", "def flags", "linked", [
        (0x4000b208,12),(0x4000b20c,20),(0x4000b210,12),(0x4000b214,20),(0x4000b218,12),
        (0x4000b21c,20),(0x4000b220,7),(0x401e08ac,0)]),

    ("WorkerReturnMachine", "def execute", "linked", [
        (0x40105014, 2), (0x40105016, 2), (0x4010501c, 10), (0x4010502c, 3),
        (0x4010502e, 2), (0x40105036, 4), (0x40105038, 6), (0x4010503a, 7)]),
    ("PathReturnMachine", "theorem fetch", "linked", [
        (0x4001e44c, 2), (0x4001e44e, 2), (0x4001e450, 2), (0x4001e458, 2),
        (0x4001e466, 6), (0x4001e468, 7), (0x4001e5e4, 2), (0x4001e5e6, 2), (0x4001e5e8, 2)]),
    ("WorkerPathCall", "def execute", "linked", [
        (0x40104fd4, 20), (0x40104fd8, 2), (0x40104fda, 6), (0x40104fdc, 21)]),
    ("WorkerTimeMachine", "def quietCalls", "linked", [
        (0x40104fe0, 2), (0x40104fe6, 20), (0x40104fea, 20),
        (0x40104ff6, 20), (0x40104ffa, 12), (0x40104ffe, 2),
        (0x4010500c, 20), (0x40105012, 2), (0x40105056, 2),
        (0x401e0ae4, 0), (0x401e08c8, 0), (0x401e0cd4, 0), (0x401e0928, 0)]),
    ("SpanCheck", "end GlideRV", "linked", [
        (0x4010419a, 9), (0x4010419c, 10), (0x401041a0, 21), (0x401041d0, 21),
        (0x401041d8, 12), (0x401041fc, 31), (0x40104286, 27), (0x40104778, 26),
        (0x4010481c, 12), (0x40104828, 12), (0x40104952, 12), (0x40104964, 12)]),
    ("ClampMachine", "def put", "linked", [
        (0x401042b2, 7), (0x401042b6, 20), (0x401042ba, 7), (0x401042be, 2),
        (0x401042c0, 12), (0x401042c4, 2), (0x401042c6, 20), (0x401042ca, 12),
        (0x401042ce, 7), (0x401042d2, 21), (0x401e1120, 0)]),
    ("CommitMachine", "def effect", "linked", [
        (0x4010374a, 20), (0x4010374e, 12), (0x40104524, 20), (0x40104528, 21),
        (0x40104184, 20), (0x40104188, 12), (0x40104838, 20), (0x4010483c, 2)]),
    ("ListedMachine", "-- Nonempty paths", "linked", [
        (0x4010432e, 20), (0x4010433e, 12), (0x4010434c, 20), (0x40104354, 2),
        (0x40104356, 12), (0x4010435e, 20), (0x40104368, 2)]),
    ("GuardImage", "variable {f g", "linked", [
        (0x401040ee, 7), (0x401040f6, 12), (0x40104100, 20), (0x40104104, 20),
        (0x40104128, 7), (0x401043d8, 20), (0x401043dc, 21), (0x401e0d0c, 1)]),
    ("Resume", "structure Access", "linked", [
        (0x4010412c, 20), (0x40104134, 20), (0x4010413c, 20), (0x40104144, 7)]),
    ("GeoImage", "theorem instruction", "linked", [
        (0x4010406c, 20), (0x40104086, 20), (0x4010408e, 20), (0x4010409c, 7),
        (0x401040a0, 4), (0x401040aa, 21), (0x401040ba, 20), (0x401040c6, 20),
        (0x401040d6, 2), (0x401040de, 21), (0x401040e2, 12), (0x401040e6, 20),
        (0x401e0270, 0), (0x401e0274, 8)]),
    ("Epilogue", "def returnPC", "return_code", [(0x40104bd4, 10), (0x40104be6, 6)]),
    ("Reload", "def dataStep", "read_code", [(0x40103716, 21), (0x40104144, 22)]),
    ("Timer", "-- SH", "timer_code", [(0x40104524, 9), (0x40104184, 8)]),
    ("Corridor", "theorem checked", "graph_image",
     [(0x40104286, 27), (0x401041a0, 21), (0x401041fc, 8)]),
    ("Lookup", "theorem lookup_code", "shortcuts_code",
     [(0x40104064, 20), (0x40104068, 8), (0x401040ae, 12)]),
    ("Lookup", "theorem guard_code", "lookup_code",
     [(0x4010433e, 12), (0x4010434c, 22), (0x4010435e, 15)]),
    ("Lookup", "-- The search reads", "guard_code",
     [(0x401040f2, 22), (0x401040fa, 8), (0x401e0d0c, 8)]),
    ("Seconds", "theorem under_limit", "seconds_code",
     [(0x401042b6, 22), (0x401042c6, 22), (0x401e1120, 23)]),
]


def offset(image, ext, address, size):
    segments = []
    if ext == "elf":
        ph = unpack_from("<I", image, 28)[0]
        stride, count = unpack_from("<HH", image, 42)
        for i in range(count):
            kind, pos, base, _, n, _, flags = unpack_from("<7I", image, ph+i*stride)
            if kind == 1 and bool(flags & 1) == (address not in (0x401e1120, 0x401e0d0c, 0x401e0270, 0x401e0274, 0x401e0ae4, 0x401e08c8, 0x401e0cd4, 0x401e0928, 0x401e0ae8, 0x401e0a10, 0x401e0d04, 0x401e08ac)):
                segments.append((pos, base, n))
    else:
        pos = 24
        for _ in range(image[1]):
            base, n = unpack_from("<II", image, pos)
            segments.append((pos+8, base, n))
            pos += 8+n
    (pos, base, n), = [(p, a, k) for p, a, k in segments if address < a+k and a < address+size]
    if not (base <= address and address+size <= base+n and pos+n <= len(image)):
        raise ValueError("truncated interval")
    return pos+address-base


def check():
    app = run_path("rv32/link.py")["app"]
    images = {ext: (app / ("panel.ino."+ext)).read_bytes() for ext in ("elf", "bin")}
    # Re-elaborate Regions for every case, never import its cached constants.
    regions = Path("build/rv32/rv32/glide/Regions.lean").read_text()
    lookup = Path("rv32/glide/Lookup.lean").read_text()
    seconds = Path("rv32/glide/Seconds.lean").read_text()
    local = {"ClampMachine": ("Clamp", regions+"\n"+seconds, ["seconds", "cap"]),
             "CommitMachine": ("Commit", regions,
                              ["primarySave", "primaryTimer", "alternateSave", "alternateTimer"]),
             "ListedMachine": ("Listed", lookup, ["searchBlock"]),
             "GuardImage": ("Guard", lookup, ["judgeGate", "noTarget", "boundary"]),
             "Resume": ("Resume", regions, ["alternateRead"])}
    with TemporaryDirectory(dir="build/rv32") as tmp:
        out = Path(tmp) / app
        out.mkdir(parents=True)
        script = Path(tmp) / "Broken.lean"
        for module, end, theorem, cases in TESTS:
            src = Path(f"rv32/glide/{module}.lean").read_text()
            scope = "GlideRV.Bridge.Glue.Flow"
            if module == "SpanCheck":
                # Shadow only the data. Keep the compiled parser, semantics
                # and checker, and re-read every block from the changed pair.
                scope += ".Span.Probe"
                slices = "\n".join(line for line in regions.splitlines()
                                   if line.startswith("def ") and " : Slice " in line)
                cfg = Path("rv32/glide/Corridor.lean").read_text()
                decode = Path("rv32/glide/SpanDecode.lean").read_text()
                claim = "\n".join([
                    "import rv32.glide.SpanCheck", "open P4", "namespace "+scope,
                    "set_option maxHeartbeats 9000000", "set_option maxRecDepth 16000",
                    slices, cfg[cfg.index("def blocks :"):cfg.index("def graph :")],
                    decode[decode.index("def raw :="):decode.index("def image :")],
                    src[src.index("theorem linked"):src.index(end)]])
            elif module in local:
                # Re-read the exact declarations inside this module's namespace.
                # Importing just the compiled slices would hide both mutations.
                child, definitions, names = local[module]
                scope += "."+child
                lines = []
                for name in names:
                    (line,) = [x for x in definitions.splitlines() if x.startswith("def "+name+" : Slice")]
                    lines.append(line)
                anchor = src.index("def first" if module == "CommitMachine" else "def words")
                claim = src[:anchor]+"\n".join(lines)+"\n"+src[anchor:src.index(end)]
            elif module in ("WorkerReturnMachine", "PathReturnMachine", "WorkerPathCall"):
                scope += {"WorkerReturnMachine": ".WorkerReturn", "PathReturnMachine": ".PathReturn",
                          "WorkerPathCall": ".PathCall"}[module]
                claim = src[:src.index(end)]
            elif module in ("PacketTailMachine", "PacketHeadMachine", "WorkerScoreMachine", "SpareReturnMachine", "SpareBack", "FiniteMachine"):
                scope += "." + {"PacketTailMachine": "PacketTail", "PacketHeadMachine": "PacketHead",
                                "WorkerScoreMachine": "WorkerScore", "SpareReturnMachine": "SpareReturn",
                                "SpareBack": "SpareReturn", "FiniteMachine": "Finite"}[module]
                claim = src[:src.index(end)]
            elif module == "WorkerTimeMachine":
                scope += ".WorkerTime"
                claim = src[:src.index(end)]
            elif module == "GeoImage":
                scope += ".Geo"
                # Re-elaborate both file views, including both data words.
                claim = src[:src.index(end)]
            else:
                claim = regions + src[src.index("open P4"):src.index(end)]
            if module == "Seconds":
                claim = claim.replace("def cap :", "def stop : W := 0x401042ae\ndef cap :")
            line = claim[:claim.index("decide +kernel", claim.index("theorem "+theorem))].count("\n")+1
            script.write_text(claim+"\nend "+scope+"\n")
            for addr, bit in [(0, 0)]+cases:
                for ext, blob in images.items():
                    image = bytearray(blob)
                    if addr:
                        image[offset(image, ext, addr, 1+bit//8)+bit//8] ^= 1 << (bit % 8)
                    (out / ("panel.ino."+ext)).write_bytes(image)
                result = run(["lean", "-j2", "-s", "65536", script.name],
                             cwd=tmp, capture_output=True, text=True)
                report = result.stdout+result.stderr
                if not addr:
                    if result.returncode:
                        raise RuntimeError("positive control failed\n"+report[:900])
                    continue
                if not (result.returncode == 1 and f"Broken.lean:{line}:" in report
                        and "Tactic `decide` proved" in report and "is false" in report):
                    raise RuntimeError(f"unexpected result for {theorem} at {addr:#x}\n"+report[:900])
                print(f"{theorem} rejected the paired mutation at {addr:#x}", flush=True)


if __name__ == "__main__":
    check()
