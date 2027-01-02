"""Record evidence only after prove.sh's kernel and fresh checker exit successfully."""
import hashlib
import json
import re
from pathlib import Path

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
root=Path('build/vgc/bench')
proof=Path('build/rv32/vgc/proof/Benchmark.lean')
measure=json.loads((root/'measurements.json').read_text())
image=root/'vgc-all.elf'
assert sha(image)==measure['size']['vgc-all']['elf_sha256']
expected={name.removeprefix('glide_') for name in measure['size']['vgc-all']['vgc_leaf_symbols']}
lines=(root/'proof.log').read_text().splitlines()
roots={}
for line in lines:
    m=re.fullmatch(r"'VGC\.(\w+)_file' depends on axioms: \[([^\]]+)\]",line)
    assert m,line
    axioms=set(m[2].split(', '))
    assert axioms<= {'propext','Classical.choice','Quot.sound'}
    assert m[1] not in roots
    roots[m[1]]=sorted(axioms)
assert set(roots)==expected
assert (root/'fresh.log').read_text().strip()=='replaying vgc.proof.Benchmark with --fresh'
record={
 "scope":"Actual combined benchmark ELF retained VGC entry-to-return proofs; not correctness of benchmark C++ or stock, instruction simulator, or timing.",
 "elf_sha256":sha(image),"measurements_sha256":sha(root/'measurements.json'),
 "archive_sha256":measure['archive_sha256'],"lean_version":"4.36.0",
 "expected_symbols":sorted("glide_"+n for n in expected),
 "proof_source_sha256":sha(proof),"proof_module_sha256":sha(proof.with_suffix('.olean')),
 "theorem_axioms":{"VGC."+n+"_file":v for n,v in roots.items()},
 "kernel_check_exit_code":0,"fresh_kernel_replay_exit_code":0,
 "proof_log_sha256":sha(root/'proof.log'),"fresh_log_sha256":sha(root/'fresh.log'),
 "artifact_reader_sha256":sha('vgc/tools/artifact.py'),
}
(root/'proof-evidence.json').write_text(json.dumps(record,indent=2)+'\n')
print("Recorded",len(expected),"actual benchmark proof roots and fresh kernel replay")
