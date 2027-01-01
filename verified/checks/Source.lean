import Horizon
import Horizon.Phase
import Horizon.Geometry
import Horizon.Alerts
import Horizon.Clearance
import Horizon.Director
import Horizon.Sensors
import Horizon.Approach
import Horizon.Spatial
import Horizon.Geodesy
import Horizon.Sampling
import Horizon.Range
import Horizon.Offset
import Horizon.ArcBounds
import Horizon.Radial
import Horizon.LineBounds
import Horizon.Descent
import Horizon.Turns
import Horizon.Glidepath
import Horizon.Tiles
import Horizon.AirData
import Horizon.Junction
import Horizon.Passage
import Horizon.Stepper
import Horizon.Vectors
import Horizon.Readout
import Lean

-- Audit the transitive dependencies of every source declaration, including
-- helper lemmas. The executable and file checks have a separate audit.
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants do
    let some modIdx := env.getModuleIdxFor? name | continue
    unless (`Horizon).isPrefixOf env.header.moduleNames[modIdx.toNat]! do continue
    if info.isTheorem then count := count + 1
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  if count == 0 then throwError "Empty proof audit"
  logInfo m!"Source audit passed for {count} theorems including generated lemmas"
