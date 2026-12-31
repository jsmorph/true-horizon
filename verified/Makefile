# Run make -C verified check from the repository root.
LAKE ?= lake
export LEAN_NUM_THREADS ?= 3
BUILD = $(LAKE) -R -K leanThreads=1 build
LX = .lake/packages/leanexe
RUN = $(LAKE) env $(LX)/tests/verified/checked-env.sh
.NOTPARALLEL:
.PHONY: chooser check-chooser check test source compile verify replay recheck

check test: verify replay

source:
	$(BUILD) Horizon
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
	$(BUILD) Horizon.Checked LeanExe.Pipeline.FileBytes LeanExe.Encoding.Correctness
	mkdir -p build
	$(RUN) lean --run $(LX)/tools/Emit.lean Horizon.Compiled Horizon.compiled.module build/horizon.wasm

verify: compile
	$(RUN) bash checks/verify.sh
	cmp build/chooser.wasm dist/chooser.wasm
	cmp build/horizon.wasm dist/horizon.wasm

replay:
	mkdir -p build
	$(CXX) -std=c++17 -O1 -I ../firmware/panel checks/GlideChoice.cpp -o build/chooser
	$(CXX) -std=c++17 -O1 -I ../firmware/panel checks/Reference.cpp -o build/reference
	node checks/chooser.mjs full
	node checks/replay.mjs

# Optional independent replay of this package's compiled Lean declarations.
recheck: compile
	$(RUN) bash checks/recheck.sh
