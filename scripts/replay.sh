#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd -P)"
work="$(mktemp -d "${TMPDIR:-/tmp}/wheel-uam-replay.XXXXXX")"
echo "Fresh replay workspace: $work"
cd "$work"
bash "$root/scripts/cycle-lean-bootstrap.sh"
export PATH="$work/LeanCycleToolchain/lean-4.36.0-linux/bin:$PATH"
cd "$work/CycleMathlib"
cmp lake-manifest.json "$root/dependencies/mathlib-lake-manifest.json"
cmp lean-toolchain "$root/dependencies/mathlib-lean-toolchain"
mapfile -t modules < "$root/dependencies/mathlib-cache-modules.txt"
lake exe cache get "${modules[@]}"
lake env python3 "$root/scripts/replay.py" --work-dir "$work/project" --jobs "${WHEEL_REPLAY_JOBS:-2}" | tee "$work/replay.log"
