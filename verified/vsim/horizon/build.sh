#!/usr/bin/env bash
set -euo pipefail
python3 -B vsim/horizon/stage.py
out="$PWD/build/vsim/horizon"
fw="$out/firmware"
app="$out/p4"
if [[ ${P4_INSTALLED:-0} == 1 ]]; then
  board=$(awk '/fqbn:/ {print $2;exit}' "$fw/panel/sketch.yaml")
  mv "$fw/panel/sketch.yaml" "$fw/sketch.yaml"
  options=(--fqbn "$board" --libraries "$fw/libraries")
else
  options=(--profile panel)
fi
arduino-cli compile "${options[@]}" --show-properties "$fw/panel" >"$out/properties"
grep -q '^build.mcu=esp32p4$' "$out/properties"
grep -q '^build.extra_libs=$' "$out/properties"
SCOPE=core bash runtime/wasm.sh "$out/properties"
cp build/core/{wasm_export,lib_export}.h "$fw/panel/"
arduino-cli compile "${options[@]}" --jobs "${P4_JOBS:-2}" --build-path "$app" \
  --build-property "build.extra_libs=\"$PWD/build/core/libwamr-p4.a\" \"$PWD/vgc/dist/libvgc.a\" \"$PWD/vsim/dist/libvsim.a\"" "$fw/panel"
python3 -B runtime/catalog.py check core "$app/panel.ino.bin"
