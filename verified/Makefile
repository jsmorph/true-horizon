# Run make -C verified chooser from the repository root.
LAKE ?= lake
export LEAN_NUM_THREADS ?= 3
BUILD = $(LAKE) -R -K leanThreads=1 build
LX = .lake/packages/leanexe
RUN = $(LAKE) env $(LX)/tests/verified/checked-env.sh
.NOTPARALLEL:
.PHONY: chooser check-chooser

# A two-export target. It has no dependency on the IMU proof or the larger module.
chooser: check-chooser
	cmp build/chooser.wasm dist/chooser.wasm

check-chooser:
	$(BUILD) Horizon.ChooserCompiled Horizon.Certificate LeanExe.Pipeline.FileBytes
	mkdir -p build
	$(RUN) bash checks/chooser.sh
	$(CXX) -std=c++17 -O1 -I ../firmware/panel checks/GlideChoice.cpp -o build/chooser
	node checks/chooser.mjs
