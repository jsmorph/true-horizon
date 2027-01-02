"""Change the store of word zero in each entry, keeping ELF layout unchanged."""
import image
from pathlib import Path
path=image.OUT/'vsim.elf'
raw=bytearray(path.read_bytes())
lines=['import vsim.proof.Correct','import vgc.proof.Elf','open VSIM',
       'set_option maxHeartbeats 80000000','set_option maxRecDepth 120000',
       'set_option Elab.async false']
for sym,(ns,a,b,pos) in image.regions(path).items():
    stores=[i for i in range(0,len(b),4) if b[i:i+4]==bytes.fromhex("23205500")]
    [i]=stores
    raw[pos+i:pos+i+4]=bytes.fromhex('13000000')
    lines += [f'theorem rejected_{sym} : ¬ Image {a} (vgcElf% {a} {len(b)}) {ns}.rows {ns}.size := by',
              '  decide +kernel',f'#print axioms rejected_{sym}']
(image.OUT/'mutated.elf').write_bytes(raw)
(image.ROOT/'Negative.lean').write_text('\n'.join(lines)+'\n')
