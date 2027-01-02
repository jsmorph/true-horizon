# Standalone component; no Arduino core, Horizon sketch or WAMR needed.
.NOTPARALLEL:
.PHONY: all build verify verify-elf compare-dist
all: verify
build:
	cd .. && bash vgc/tools/build.sh
verify: build
	cd .. && bash vgc/tools/check.sh
verify-elf:
	test -n "$(ELF)"
	cd .. && bash rv32/glide/emit.sh
	cd .. && bash vgc/tools/check.sh "$(abspath $(ELF))"
compare-dist: verify
	cmp dist/libvgc.a ../build/vgc/libvgc.a

.PHONY: bench bench-proof
# Prepared native Horizon stage and standalone verified fixture required.
bench:
	bash bench/build.sh
bench-proof:
	bash bench/prove.sh
