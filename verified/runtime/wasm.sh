#!/usr/bin/env bash
# Build the classic interpreter for Linux or the panel in an isolated directory.
set -euo pipefail
revision=47c7c85ac21f240a878026af603e032065d183fb  # WAMR-2.4.0
scope=${SCOPE:-runtime}
[[ $scope == core || $scope == runtime ]]
out="$PWD/build/$scope"
src=${WAMR_DIR:-"$out/wamr"}
if [[ ! -d "$src" && -z "${WAMR_DIR:-}" ]]; then
  git clone --quiet --depth 1 --branch WAMR-2.4.0 \
    https://github.com/wasm-micro-runtime/wasm-micro-runtime.git "$src"
fi
if [[ $(git -C "$src" rev-parse HEAD) != "$revision" || -n $(git -C "$src" status --porcelain -- core) ]]; then
  echo "Use clean WAMR sources at $revision" >&2
  exit 1
fi
props=${1:-}
cd "$src"
cp core/iwasm/include/{wasm_export,lib_export}.h "$out/"
flags=(
  -DWASM_ENABLE_INTERP=1 -DWASM_ENABLE_FAST_INTERP=0 -DWASM_ENABLE_AOT=0
  -DWASM_ENABLE_LIBC_BUILTIN=0 -DWASM_ENABLE_LIBC_WASI=0 -DWASM_DISABLE_HW_BOUND_CHECK=1
  -DBH_MALLOC=wasm_runtime_malloc -DBH_FREE=wasm_runtime_free
  -Icore -Icore/iwasm/{include,common,interpreter}
  -Icore/shared/{include,platform/include,mem-alloc,utils}
)
sources=(
  core/iwasm/common/*.c
  core/iwasm/interpreter/{wasm_interp_classic,wasm_loader,wasm_runtime}.c
  core/shared/{mem-alloc,mem-alloc/ems,utils}/*.c
)

if [[ -z "$props" ]]; then
  [[ $(uname -sm) == "Linux x86_64" ]] || { echo 'Desktop build needs Linux x86_64' >&2; exit 1; }
  "${CC:-cc}" -O2 -std=gnu11 -fPIC -shared -Wl,--no-undefined \
    -D_GNU_SOURCE -DWASM_HAVE_MREMAP=1 -DBH_PLATFORM_LINUX -DBUILD_TARGET_X86_64 \
    -Icore/shared/platform/linux "${flags[@]}" "${sources[@]}" \
    core/iwasm/common/arch/invokeNative_em64.s core/shared/platform/linux/*.c \
    core/shared/platform/common/posix/posix_{blocking_op,malloc,memmap,sleep,thread,time}.c \
    -o "$out/libwamr.so" -lpthread -lm -ldl
  exit
fi

# Use the same SDK, floating-point ABI and include paths as Arduino's ESP32-P4 build.
property() { sed -n "s/^$1=//p" "$props"; }
[[ $(property build.mcu) == esp32p4 ]]
sdk=$(property compiler.sdk.path)
prefix="$(property compiler.path)$(property compiler.prefix)"
flags+=(-Os -c -DBH_PLATFORM_ESP_IDF -DBUILD_TARGET_RISCV32_ILP32F
  -Icore/shared/platform/esp-idf -Icore/shared/platform/common/libc-util
  "@$sdk/flags/defines" -iprefix "$sdk/include/" "@$sdk/flags/includes"
  "-I$sdk/$(property build.memory_type)/include")
sources+=(core/shared/platform/esp-idf/*.c core/shared/platform/common/libc-util/*.c
  core/iwasm/common/arch/invokeNative_riscv.S)
mkdir -p "$out/objects"
objects=()
for file in "${sources[@]}"; do
  kind=c
  if [[ $file == *.S ]]; then kind=S; fi
  obj="$out/objects/${file//\//_}.o"
  "${prefix}gcc" "@$sdk/flags/${kind}_flags" "${flags[@]}" "$file" -o "$obj"
  objects+=("$obj")
done
rm -f "$out/libwamr-p4.a"
"${prefix}ar" rcs "$out/libwamr-p4.a" "${objects[@]}"
