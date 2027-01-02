"""Synthetic original receipts from five independent instances of the native use gate."""
from hashlib import sha256
from pathlib import Path
import json
import struct
from oracle import Image, Machine, OUT, ROLES, Run, SESSIONS, counts, lane, limbs

GATE = Path("build/vsim/vsim.elf")
image = Image(GATE)
base = 0x20000000


class Stream:
    calls = 0

    def __init__(self, sid, expiry):
        self.sid = sid
        self.state = [0]*18
        self.call([sid]+[0]*22,True)
        for seq,t in ((1,0),(2,200000)):
            self.call([sid,1,seq,*limbs(t),1,1,seq]+limbs(t)*3+limbs(expiry)+[0]*7)
            assert self.state[0] == (seq == 2)
        w = self.state
        self.receipt = [w[2],w[13],w[6],*w[4:6],*w[11:13]]

    def call(self,event,init=False):
        buf = struct.pack("<358I",*(self.state + event + [0]*317))
        cpu = Machine(image,[(base,buf,True,"gate")])
        info = cpu.run("vsim_init" if init else "vsim_step",[base],1500)
        self.state = [cpu.mem(base+i*4,4,account=False) for i in range(18)]
        assert info["return_words"][0] == self.state[0]
        Stream.calls += 1

    def query(self,t,live):
        event = [self.sid,3,self.state[3]+1,*limbs(t),1,live]+[0]*9+self.receipt
        self.call(event)
        return [self.state[0],event[0],event[1],*event[3:5]]


def exercise():
    assert sha256(GATE.read_bytes()).hexdigest() == json.loads(
        Path("vsim/evidence.json").read_text())["linked"]["elf"]
    streams = [Stream(sid,300000 if i == 4 else 650000) for i,sid in enumerate(SESSIONS)]

    def use(t,failed=None):
        return [streams[r].query(t,int(r != failed)) for r in ROLES]

    r = Run()
    assert r.send(299999,lane(0,1,1,2),lane(1,1,1,2),ports=use(299999)) == 1
    assert r.out[2:5] == [201,1,2]
    # At exact expiry the shared observation is unusable. Both corrections fail.
    expired = use(300000)
    assert [p[0] for p in expired] == [1,1,0,1,1,0]
    assert r.send(300000,lane(0,mode=2),lane(1,mode=2),ports=expired) == 0
    assert r.out[1] == 4+8+65536+131072
    # Independent scenario. An actually rejected update preserves A's prediction.
    q = Run()
    assert q.send(300001,lane(0,1,1,1),lane(1,1,1,2),ports=use(300001)) == 1
    assert q.out[2:5] == [101,1,1] and q.out[1] == 8+131072
    # Reject earlier timestamps and reports from another role.
    wrong = use(300002)
    wrong[0],wrong[1] = wrong[1],wrong[0]
    assert Run().send(300002,ports=wrong) == 2
    assert not Run().send(300003,ports=expired)
    # A gyro revocation breaks A even before receipt expiry. The first good
    # query on that same, revoked generation must still deny it.
    u = Run()
    cached = use(300004)
    assert u.send(300004,ports=cached) == 1
    revoked = use(300004,0)
    assert revoked[0][0] == 0 and u.send(300004,ports=revoked) == 2
    # Negative control outside the contract. At the same clock value,
    # replacing a revoked use with its old positive verdict fools the
    # selector. A fresh session with new gate bindings rejects the copy.
    stale = [cached[0],*revoked[1:]]
    assert Run().send(300004,ports=stale) == 1
    rebound = Run(binding=8,sessions=tuple(s+100 for s in SESSIONS))
    assert rebound.send(300004,ports=stale) == 0
    later = use(300006)
    assert later[0][0] == 0 and u.send(300006,ports=later) == 2
    assert u.send(300007,ports=use(300007,3)) == 0
    return dict(gate_calls=Stream.calls, selector_calls=sum(counts.values()), gate_instances=5,
                shared_expiry_us=300000, both_corrections_withheld=True,
                rejected_observation_prediction=101, revocation_path=[1,2,2,0],
                out_of_contract_cached_verdict_selected="A",
                after_rebinding_cached_verdict_selected="none")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    result = exercise()
    print(result)
    (OUT/"handoff.json").write_text(json.dumps(result,indent=2)+"\n")
