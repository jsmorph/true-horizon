# Run make -C verified check from the repository root.
LAKE ?= lake
export LEAN_NUM_THREADS ?= 3
BUILD = $(LAKE) -R -K leanThreads=1 build
LX = .lake/packages/leanexe
RUN = $(LAKE) env $(LX)/tests/verified/checked-env.sh
.NOTPARALLEL:
.PHONY: chooser check-chooser check test source compile verify fusion replay recheck

check test: verify fusion replay parity

# Optional Mathlib cache for the modules imported by the pinned dependencies.
.PHONY: cache
cache:
	$(LAKE) exe cache get Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite \
	  Mathlib.Analysis.Calculus.Deriv.Add \
	  Mathlib.Analysis.Calculus.Deriv.Mul \
	  Mathlib.Analysis.Calculus.Deriv.Prod \
	  Mathlib.Analysis.Matrix.PosDef \
	  Mathlib.Analysis.Real.Pi.Bounds \
	  Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv \
	  Mathlib.Basic.Real.Basic \
	  Mathlib.Data.Finset.Max \
	  Mathlib.Data.Nat.Sqrt \
	  Mathlib.LinearAlgebra.CrossProduct \
	  Mathlib.LinearAlgebra.Matrix.Determinant.Basic \
	  Mathlib.LinearAlgebra.Matrix.NonsingularInverse \
	  Mathlib.LinearAlgebra.Matrix.Notation \
	  Mathlib.Probability.Distributions.Uniform \
	  Mathlib.Tactic \
	  Mathlib.Tactic.Abel \
	  Mathlib.Tactic.FieldSimp \
	  Mathlib.Tactic.FinCases \
	  Mathlib.Tactic.Linarith \
	  Mathlib.Tactic.NormNum \
	  Mathlib.Tactic.Order \
	  Mathlib.Tactic.Positivity \
	  Mathlib.Tactic.Ring

source:
	$(BUILD) Horizon Horizon.Geometry Horizon.Geodesy Horizon.ArcBounds Horizon.LineBounds $(addprefix Horizon.,$(EXTRA))
	$(RUN) lean -j1 checks/Source.lean

# A two-export target. It has no dependency on the IMU proof or the larger module.
chooser: check-chooser
	cmp build/chooser.wasm dist/chooser.wasm

check-chooser:
	$(BUILD) Horizon.ChooserCompiled Horizon.Certificate LeanExe.Pipeline.FileBytes
	mkdir -p build
	$(RUN) bash checks/chooser.sh
	$(CXX) -std=c++17 -O1 -I ../firmware/panel checks/GlideChoice.cpp -o build/chooser
	node checks/chooser.mjs

compile: check-chooser
	$(BUILD) Horizon.Checked $(EXTRA_MODULES) LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
	mkdir -p build
	$(RUN) lean --run $(LX)/tools/Emit.lean Horizon.Compiled Horizon.compiled.module build/horizon.wasm

verify: compile
	$(RUN) bash checks/verify.sh
	cmp build/chooser.wasm dist/chooser.wasm
	cmp build/horizon.wasm dist/horizon.wasm

fusion:
	$(BUILD) Horizon.Attitude Imu.FusionMaster LeanExe.Pipeline.FileBytes
	$(RUN) lean -j1 -s 65536 checks/Fusion.lean

replay:
	mkdir -p build
	$(CXX) -std=c++17 -O1 -I ../firmware/panel checks/GlideChoice.cpp -o build/chooser
	$(CXX) -std=c++17 -O1 -I ../firmware/panel checks/Reference.cpp -o build/reference
	node checks/chooser.mjs full
	node checks/replay.mjs

# Optional independent replay of this package's compiled Lean declarations.
recheck: compile
	$(RUN) bash checks/recheck.sh

ROUTING = Junction Passage Stepper Vectors Readout
EXTRA = Phase Encounter Alerts Clearance Director Sensors Approach Spatial Sampling Range Offset Curve Radial Track Descent Turns Glidepath Tiles AirData $(ROUTING)
EXTRA_MODULES = Horizon.Geometry Horizon.Geodesy Horizon.ArcBounds Horizon.LineBounds $(addprefix Horizon.,$(addsuffix Compiled,$(EXTRA)))
.PHONY: parity
parity:
	$(BUILD) $(EXTRA_MODULES) Horizon.Certificate LeanExe.Pipeline.FileBytes
	mkdir -p build
	CXX="$(CXX)" $(RUN) bash checks/parity.sh $(EXTRA)

# Quick C++ comparisons with the checked-in artifacts, without rebuilding Lean.
.PHONY: compare
compare:
	CXX="$(CXX)" bash checks/compare.sh dist $(EXTRA)

# Only the procedure controller and its geometry and guidance dependencies.
PROCEDURE = Approach Turns Track Radial Curve Descent $(ROUTING)
.PHONY: sequence
sequence:
	$(BUILD) Horizon.ArcBounds Horizon.LineBounds Horizon.Certificate LeanExe.Pipeline.FileBytes \
	  $(addprefix Horizon.,$(addsuffix Compiled,$(PROCEDURE)))
	mkdir -p build
	CXX="$(CXX)" $(RUN) bash checks/parity.sh $(PROCEDURE)
