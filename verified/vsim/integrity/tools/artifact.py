"""Extract proposed ranges and let Lean read and decode the linked bytes."""
from pathlib import Path
import json
import sys

sys.path.insert(0, "vsim/tools")
from image import regions, sha

ROOT = Path("build/rv32/vsim/integrity")
OUT = Path("build/integrity")
ENTRIES = {
    "vsim_integrity_init": ("IntegrityInit", "reset"),
    "vsim_integrity_step": ("IntegrityStep", "step"),
}

def goals(elf):
    rows = regions(elf, ENTRIES)
    data = bytearray(elf.read_bytes())
    record = {"elf_sha256": sha(data), "entries": {}}
    header = ["import vsim.integrity.proof.Native", "import vgc.proof.Elf",
              "open P4 VSIM VSIM.Integrity", "namespace VSIM.Integrity.Linked",
              "set_option maxHeartbeats 80000000", "set_option maxRecDepth 150000",
              "set_option Elab.async false"]
    positive, negative = header.copy(), header.copy()
    for sym, ((module, law), pc, body, off) in rows.items():
        n = len(body)
        record["entries"][sym] = dict(address=hex(pc), bytes=n, instructions=n//4,
            sha256=sha(body), theorem="VSIM.Integrity.Linked."+sym+"_file")
        target = f"{pc} {sym}_bytes {module}.rows {module}.size"
        positive += [f"def {sym}_bytes : List UInt8 := vgcElf% {pc} {n}",
                     f"theorem {sym}_file : Checked {target} {law}Law := by",
                     "  apply check", "  · decide +kernel", f"  · exact {law}_native"]
        # Change a store deep in each body, preserving the surrounding ELF.
        [j] = [i for i in range(0,n,4) if body[i:i+4] == bytes.fromhex("23205500")]
        data[off+j:off+j+4] = bytes.fromhex("13000000")
        negative += [f"theorem reject_{sym} : ¬ Image {pc} (vgcElf% {pc} {n}) "
                     f"{module}.rows {module}.size := by decide +kernel"]
    positive += ["def program : Program := ⟨_,_,_,_,vsim_integrity_init_file,vsim_integrity_step_file⟩"]
    for name, src in (("Linked", positive), ("Negative", negative)):
        (ROOT/(name+".lean")).write_text("\n".join(src+["end VSIM.Integrity.Linked",""]))
    (OUT/"mutated.elf").write_bytes(data)
    (OUT/"link.json").write_text(json.dumps(record,indent=2)+"\n")

if __name__ == "__main__":
    goals(Path(sys.argv[1]))
