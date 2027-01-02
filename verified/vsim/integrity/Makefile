.NOTPARALLEL:
.PHONY: all verify
all: verify

ifdef LEANEXE_DIR
override export LEANEXE_DIR := $(abspath $(LEANEXE_DIR))
endif
verify:
	cd ../.. && bash vsim/integrity/tools/verify.sh
