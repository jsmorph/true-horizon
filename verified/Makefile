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
	$(BUILD) Horizon.ChooserCompiled Horizon.Shadow Horizon.Certificate LeanExe.Pipeline.FileBytes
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
EXTRA = Better Phase Encounter Alerts Clearance Director Sensors Approach Spatial Sampling Range Offset Curve Radial Track Descent Turns Glidepath Tiles AirData $(ROUTING)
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

# Opt-in chooser integration. All staged sources and executables stay in build/.
SCOPE = runtime
export SCOPE
RT = build/$(SCOPE)
RTFLAGS = -std=c++17 -O2 -UNDEBUG -Wall -I../firmware/panel -I$(RT)
RTLINK = -L$(RT) -lwamr -Wl,--gc-sections,-rpath,'$$ORIGIN'
.PHONY: runtime runtime-wasm runtime-prepare runtime-native runtime-panel runtime-bench

runtime-prepare:
	mkdir -p $(RT)
	python3 -B runtime/catalog.py bind $(SCOPE)
	CC="$(CC)" bash runtime/wasm.sh
	$(CXX) $(RTFLAGS) -c runtime/Wamr.cpp -o $(RT)/Wamr.o
	$(CXX) -std=c++17 -O1 -I ../firmware/panel checks/GlideChoice.cpp -o build/chooser

runtime-native: chooser
	$(BUILD) LeanExe.Native.CText
	mkdir -p $(RT)
	$(RUN) lean --run runtime/Emit.lean build/chooser.wasm $(RT)/ChooserC.inc
	python3 -B runtime/catalog.py native $(SCOPE)
	$(CC) -std=c99 -Os -ffunction-sections -fdata-sections -I$(RT) -c runtime/native.c -o $(RT)/native.o

runtime-wasm: runtime-prepare
	$(CXX) $(RTFLAGS) runtime/Check.cpp $(RT)/Wamr.o $(RTLINK) -o $(RT)/check
	node checks/chooser.mjs shadow
	$(MAKE) runtime-panel BACKEND=wasm

runtime-bench: runtime-native runtime-prepare
	$(CXX) $(RTFLAGS) -DWITH_NATIVE runtime/Check.cpp $(RT)/Wamr.o $(RT)/native.o $(RTLINK) -o $(RT)/check
	node checks/chooser.mjs shadow
	$(CXX) $(RTFLAGS) runtime/Bench.cpp $(RT)/Wamr.o $(RT)/native.o $(RTLINK) -o $(RT)/bench
	$(RT)/bench

PANEL_WASM = firmware/panel/Wamr.cpp -L.. -lwamr -Wl,-rpath,'$$ORIGIN/..'
PANEL_NATIVE = ../native.o -Wl,--gc-sections
# Run from the staged tree so that the renderer can open its own test fixtures.
runtime-panel:
	python3 -B runtime/stage.py $(BACKEND)
	cd $(RT)/$(BACKEND) && $(CXX) -std=c++17 -O1 -UNDEBUG -I. -I.. -I../../../../tests/host \
	  -Ifirmware/libraries/PodLink/src -Ifirmware/libraries/CabinV2/src ../../../runtime/Panel.cpp \
	  $(if $(filter wasm paired,$(BACKEND)),$(PANEL_WASM)) $(if $(filter native paired,$(BACKEND)),$(PANEL_NATIVE)) \
	  -o panel-shadow
ifneq ($(BACKEND),native)
	python3 -B runtime/catalog.py check $(SCOPE) $(RT)/$(BACKEND)/panel-shadow
endif
	cd $(RT)/$(BACKEND) && ./panel-shadow

runtime: runtime-bench
	$(MAKE) runtime-panel BACKEND=wasm
	$(MAKE) runtime-panel BACKEND=native

.PHONY: runtime-p4-wasm runtime-p4-native
runtime-p4-wasm: chooser
	mkdir -p $(RT)
	python3 -B runtime/catalog.py bind $(SCOPE)
	bash runtime/p4.sh wasm

runtime-p4-native: runtime-native
	bash runtime/p4.sh native

# The complete catalogue. Keep the small chooser targets available independently.
.PHONY: core-verify core-wasm core core-run core-p4-wasm core-p4-native core-p4-paired
core-verify:
	$(BUILD) Horizon.Checked Horizon.ChooserCompiled Horizon.Shadow $(EXTRA_MODULES) \
	  Horizon.Certificate LeanExe.Pipeline.FileBytes LeanExe.Native.CText
	$(RUN) python3 -B runtime/prove.py

core-wasm:
	$(MAKE) SCOPE=core core-run

core: core-verify
	$(MAKE) SCOPE=core WITH_NATIVE=1 core-run

core-run: runtime-prepare
	$(CXX) -std=c++17 -O1 -I ../firmware/panel checks/Reference.cpp -o build/reference
ifdef WITH_NATIVE
	$(CC) -std=c99 -Os -ffunction-sections -fdata-sections -I$(RT) -c runtime/native.c -o $(RT)/native.o
endif
	$(CXX) $(RTFLAGS) runtime/Replay.cpp $(RT)/Wamr.o $(if $(WITH_NATIVE),-DWITH_NATIVE $(RT)/native.o) \
	  $(RTLINK) -o $(RT)/replay
	CXX="$(CXX)" HORIZON_CAPTURE=1 bash runtime/replay.sh $(EXTRA)
	$(MAKE) runtime-panel BACKEND=wasm
ifdef WITH_NATIVE
	$(MAKE) runtime-panel BACKEND=native
	$(MAKE) runtime-panel BACKEND=paired
endif

core-p4-wasm core-p4-native core-p4-paired: core-verify
	python3 -B runtime/catalog.py bind core
	SCOPE=core bash runtime/p4.sh $(patsubst core-p4-%,%,$@)

# Direct Linux x86-64 proof for the alternate-field timer only.
.PHONY: core-x86
core-x86:
	$(BUILD) Horizon.BetterCompiled Horizon.Certificate LeanExe.Pipeline.FileBytes
	mkdir -p build/checks build/x86
	$(RUN) lean --run $(LX)/tools/Emit.lean Horizon.BetterCompiled Horizon.Better.compiled.module build/better.wasm
	cmp dist/better.wasm build/better.wasm
	$(RUN) lean -j1 -s 65536 -o build/checks/Better.olean checks/Better.lean
	$(LAKE) -d $(LX)/x86 -R -K leanThreads=1 build DirectX86.Object DirectX86.ProgramCall \
	  DirectX86.ObjectProgram DirectX86.PackedImage DirectX86.DepthLimit
	CC="$(CC)" $(RUN) bash runtime/x86.sh

# Check the ELF descriptor and linker's byte preservation across the full set.
.PHONY: core-x86-layout
core-x86-layout: core-verify
	$(LAKE) -d $(LX)/x86 -R -K leanThreads=1 build DirectX86.ObjectFile
	python3 -B runtime/catalog.py bind core
	CC="$(CC)" $(RUN) bash runtime/x86.sh layout

# This staged P4 variant gives the native decision control of a panel alert.
.PHONY: core-p4-dwell core-p4-dwell-check dwell-compare
core-p4-dwell:
	python3 -B runtime/catalog.py bind core
	SCOPE=core bash runtime/p4.sh dwell
	$(MAKE) SCOPE=core dwell-compare

core-p4-dwell-check:
	bash rv32/check.sh
	$(MAKE) SCOPE=core dwell-compare

dwell-compare: runtime-prepare
	$(CXX) $(RTFLAGS) -Iruntime rv32/Compare.cpp $(RT)/Wamr.o $(RTLINK) -o $(RT)/rv32-compare
	$(RT)/rv32-compare <build/rv32/frames

.PHONY: core-p4-glide core-p4-glide-check glide-compare
core-p4-glide:
	rm -f build/rv32/glide-evidence.json
	python3 -B runtime/catalog.py bind core
	SCOPE=core bash runtime/p4.sh glide
	$(MAKE) SCOPE=core glide-compare
	GLIDE_P4=1 python3 -B rv32/glide/evidence.py

core-p4-glide-check:
	rm -f build/rv32/glide-evidence.json
	bash rv32/glide/emit.sh
	GLIDE_P4=1 bash rv32/check.sh
	$(MAKE) SCOPE=core glide-compare
	GLIDE_P4=1 python3 -B rv32/glide/evidence.py

glide-compare: dwell-compare
	cmp rv32/glide/Transfer.S $(RT)/glide/firmware/panel/Transfer.S
	cmp rv32/glide/Transfer.h $(RT)/glide/firmware/panel/Transfer.h
	cmp rv32/glide/Kernel.h $(RT)/glide/firmware/panel/Kernel.h
	cmp rv32/glide/Notify.h $(RT)/glide/firmware/panel/Notify.h
	cmp rv32/glide/Sample.h $(RT)/glide/firmware/panel/Sample.h
	cmp build/rv32/Glide.S $(RT)/glide/firmware/panel/Glide.S
	cp $(RT)/glide/firmware/panel/Glide.h build/rv32/StagedGlide.h
	$(CXX) $(RTFLAGS) -pthread -Iruntime -Ibuild/rv32 -Irv32/glide -Ivgc/include rv32/glide/Compare.cpp $(RT)/Wamr.o $(RTLINK) -o $(RT)/glide-replay
	$(RT)/glide-replay >build/rv32/calls
	python3 -B rv32/glide/transport.py
	LEAN_PATH="$(CURDIR)/build/rv32" lean -s 65536 --run rv32/glide/Replay.lean <build/rv32/calls
	$(CXX) -std=c++17 -O2 -fno-fast-math -frounding-math -ffp-contract=off rv32/glide/FP32Compare.cpp -o build/core/fp32-compare
	build/core/fp32-compare >build/rv32/fp32-cases
	LEAN_PATH="$(CURDIR)/build/rv32" lean -s 65536 --run rv32/glide/WorkerTimeReplay.lean <build/rv32/fp32-cases
	LEAN_PATH="$(CURDIR)/build/rv32" lean -s 65536 --run rv32/glide/WorkerReturnReplay.lean
	LEAN_PATH="$(CURDIR)/build/rv32" lean -s 65536 --run rv32/glide/FlightTimeReplay.lean <build/rv32/calls
	LEAN_PATH="$(CURDIR)/build/rv32" lean -s 65536 --run rv32/glide/PacketFlightReplay.lean <build/rv32/calls
	LEAN_PATH="$(CURDIR)/build/rv32" lean -s 65536 --run rv32/glide/PacketHeadReplay.lean <build/rv32/calls
	$(CXX) -std=c++17 -O2 -fno-fast-math -frounding-math -ffp-contract=off rv32/glide/ScoreCompare.cpp -o build/core/score-compare
	build/core/score-compare >build/rv32/score-cases
	LEAN_PATH="$(CURDIR)/build/rv32" lean -s 65536 --run rv32/glide/ScoreSpareReplay.lean <build/rv32/score-cases
	LEAN_PATH="$(CURDIR)/build/rv32" lean -s 65536 --run rv32/glide/FieldScoreReplay.lean <build/rv32/calls
	$(CXX) -std=c++17 -O2 -fno-fast-math -frounding-math -ffp-contract=off rv32/glide/FiniteCompare.cpp -o build/core/finite-compare
	build/core/finite-compare >build/rv32/finite-cases
	LEAN_PATH="$(CURDIR)/build/rv32" lean -s 65536 --run rv32/glide/FiniteReplay.lean <build/rv32/finite-cases

# VGC first-class archive, actual final P4 ELF/flash and hardware-free demo.
.PHONY: horizon-vgc horizon-vgc-demo
horizon-vgc:
	bash vgc/tools/horizon_check.sh

# After horizon-vgc: rebuild/check just the desktop demo.
horizon-vgc-demo:
	bash vgc/sim/build.sh
