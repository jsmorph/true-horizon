"""Synthetic host handoff between two separately checked native links."""
from hashlib import sha256
from pathlib import Path
import json
import struct
import sys
sys.path.insert(0, "vgc/bench")
from execute import Image, Machine

OUT = Path("build/integrity")
BASE = 0x20000000
assert sha256((OUT/"gate.elf").read_bytes()).hexdigest() == json.loads(
    Path("vsim/evidence.json").read_text())["linked"]["elf"]
gate = Image(OUT/"gate.elf")
monitor = Image(OUT/"integrity.elf")


def call(elf, symbol, retained, packet, words):
    data = retained + packet
    buf = struct.pack(f"<{words}I", *(data + [0]*(words-len(data))))
    cpu = Machine(elf,[(BASE,buf,True,"context")])
    result = cpu.run(symbol,[BASE],1586)
    out = [cpu.mem(BASE+i*4,4,account=False) for i in range(len(retained))]
    assert result["return_words"][0] == out[0]
    return out


def scenario():
    state = call(monitor,"vsim_integrity_init",[0]*21,[9]+[0]*12,409)
    access = call(gate,"vsim_init",[0]*18,[9]+[0]*22,358)
    serial = 0
    grants = []
    receipts = {}
    for i in range(123):
        t = i*10000
        # X stays constant for exactly 100 comparisons. Y and Z move.
        codes = [42 if i<=100 else i, 500+i, 700-i]
        state = call(monitor,"vsim_integrity_step",state,
                     [9,1,1]+[t,0]*3+[i+1,*codes],409)
        assert state[0] == (1 <= i < 100 or i >= 102)
        serial += 1
        access = call(gate,"vsim_step",access,
                      [9,1,serial,t,0,1,state[0],i+1]+[t,0]*3+[t+50001,0]+[0]*7,358)
        if access[0]:
            grants.append(i)
            receipts[i] = [9,access[13],i+1,t,0,access[11],access[12]]
        if i in (99,100,122):
            # Use a tick for a new evaluation time. Never reuse an old
            # passing value without calling the monitor again.
            for origin in ([99,122] if i==122 else [99]):
                t += 1
                state = call(monitor,"vsim_integrity_step",state,[9,2,1]+[t,0]*3+[0]*4,409)
                serial += 1
                access = call(gate,"vsim_step",access,
                              [9,3,serial,t,0,1,state[0]]+[0]*9+receipts[origin],358)
                assert access[0] == (i == origin), (i,origin,state,access)
                if i == 100:
                    assert t < receipts[99][5] and access[13] == 0
    assert grants == list(range(21,100))+[122]
    assert receipts[99][1] != receipts[122][1]
    return dict(native_calls_each=serial+1, first_grant_us=210000, blocked_us=1000000,
                evidence_recovered_us=1020000, gate_requalified_us=1220000,
                rejected_before_expiry=True, stale_uses_accepted=0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    result = scenario()
    print(result)
    (OUT/"handoff.json").write_text(json.dumps(result,indent=2)+"\n")
