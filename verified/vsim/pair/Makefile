.NOTPARALLEL:
.PHONY: all verify
all: verify

# Resolve an explicitly provided checkout relative to this Make invocation.
ifdef IMU_DIR
override export IMU_DIR := $(abspath $(IMU_DIR))
endif
ifdef LEANEXE_DIR
override export LEANEXE_DIR := $(abspath $(LEANEXE_DIR))
endif
verify:
	cd ../.. && bash vsim/pair/tools/verify.sh
