"""Fixed ranges in the checked P4 link. Lean independently decodes both views."""
from pathlib import Path

RANGES = [
    ("leaveSpare", 0x40104bce, 0x40104bea),
    ("backToJudge", 0x40105084, 0x40105086),
    ("speed", 0x40104fd4, 0x40105000),
    ("finiteTime", 0x40105000, 0x40105010),
    ("infiniteTime", 0x4010504e, 0x40105058),
    ("leaveJudge", 0x40105010, 0x4010503c),
    ("primaryRead", 0x40103712, 0x4010371e),
    ("alternateRead", 0x4010412c, 0x40104148),
    ("primarySave", 0x40103742, 0x40103758),
    ("primaryTimer", 0x40104516, 0x4010452c),
    ("alternateSave", 0x4010417c, 0x40104192),
    ("alternateTimer", 0x4010482a, 0x4010483e),
    ("shadow", 0x40104192, 0x401041d8),
    ("statistics", 0x401041d8, 0x40104228),
    ("compareField", 0x40104228, 0x4010424e),
    ("showField", 0x4010424e, 0x401042ae),
    ("seconds", 0x401042ae, 0x401042d6),
    ("resetShadow", 0x40104750, 0x40104806),
    ("hasField", 0x40104806, 0x4010482a),
    ("missing", 0x40104948, 0x40104954),
    ("mismatch", 0x4010495e, 0x40104966),
]

if __name__ == "__main__":
    lines = ["import rv32.glide.Flow", "namespace GlideRV.Bridge.Glue.Flow"]
    for name, start, end in RANGES:
        size = end-start
        lines.append(f"def {name} : Slice := ⟨{start},glideApp% {start} {size},glideElf% {start} {size}⟩")
    lines.append("end GlideRV.Bridge.Glue.Flow")
    Path("build/rv32/rv32/glide/Regions.lean").write_text("\n".join(lines)+"\n")
