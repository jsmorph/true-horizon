#!/usr/bin/env bash
# Cross-build only. Never open a device or upload a sketch.
set -euo pipefail
backend=$1
scope=${SCOPE:-runtime}
[[ $scope == core || $scope == runtime ]]
out="$PWD/build/$scope"
if [[ $backend == glide && ${VGC_HORIZON:-0} != 1 ]]; then bash rv32/glide/emit.sh; fi
if [[ ${VGC_HORIZON:-0} == 1 ]]; then
  [[ $backend == glide && $scope == core ]]
  python3 -B vgc/tools/horizon_image.py archive
fi
python3 -B runtime/stage.py "$backend"
fw="$out/$backend/firmware"
app="$out/$backend/p4"
props="$out/$backend/p4.properties"
options=(--profile panel)
if [[ ${P4_INSTALLED:-0} == 1 ]]; then
  # For a preinstalled core and libraries, use the profile's board settings
  # without asking Arduino CLI to download another private profile cache.
  board=$(awk '/fqbn:/ {print $2; exit}' "$fw/panel/sketch.yaml")
  mv "$fw/panel/sketch.yaml" "$fw/sketch.yaml"
  options=(--fqbn "$board" --libraries "$fw/libraries")
fi
arduino-cli compile "${options[@]}" --show-properties "$fw/panel" >"$props"
grep -q '^build.mcu=esp32p4$' "$props"
if [[ $backend != native ]]; then
  bash runtime/wasm.sh "$props"
  cp "$out"/{wasm_export,lib_export}.h "$fw/panel/"
  grep -q '^build.extra_libs=$' "$props"
  if [[ ${VGC_HORIZON:-0} == 1 ]]; then
    options+=(--build-property "build.extra_libs=\"$out/libwamr-p4.a\" \"$PWD/vgc/dist/libvgc.a\"")
  else
    options+=(--build-property "build.extra_libs=\"$out/libwamr-p4.a\"")
  fi
fi
arduino-cli compile "${options[@]}" --jobs "${P4_JOBS:-2}" --build-path "$app" "$fw/panel"
if [[ $backend == dwell ]]; then
  bash rv32/check.sh
elif [[ $backend == glide && ${VGC_HORIZON:-0} == 1 ]]; then
  python3 -B runtime/catalog.py check "$scope" "$app/panel.ino.bin"
  python3 -B vgc/tools/horizon_image.py image
elif [[ $backend == glide ]]; then
  GLIDE_P4=1 bash rv32/check.sh
elif [[ $backend != native ]]; then
  python3 -B runtime/catalog.py check "$scope" "$app/panel.ino.bin"
fi
