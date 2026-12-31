#!/usr/bin/env bash
set -euo pipefail
for file in Horizon.lean Horizon/*.lean; do
    mod=${file%.lean}
    export REPLAY_MODULE=${mod//\//.}
    echo "Replaying $REPLAY_MODULE"
    lean -j1 -s 65536 .lake/packages/leanexe/tests/verified/Replay.lean
done
