#!/usr/bin/env bash
set -euo pipefail
lean -j1 checks/Source.lean
lean -j1 -s 65536 checks/File.lean
