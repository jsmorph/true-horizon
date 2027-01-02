import rv32.Image
import rv32.glide.FileCore
open P4
namespace GlideRV

elab "glideApp% " addr:num size:num : term => do
  return Lean.toExpr (← Dwell.extractAt false addr.getNat size.getNat)
elab "glideElf% " addr:num size:num : term => do
  return Lean.toExpr (← Dwell.extractAt true addr.getNat size.getNat)

end GlideRV
