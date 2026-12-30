#!/usr/bin/env bash
# Pinned toolchain and targeted Mathlib cache. Run in a scratch directory.
# Optionally give a directory with the six or more certified pilot source files.
set -euo pipefail
WORK="$(pwd)"
SRC="${1:-}"
LEAN_REV=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
MATHLIB_REV=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
mkdir -p LeanCycleToolchain
exec 9>"$WORK/.cycle-lean-bootstrap.lock"
flock 9
if [[ ! -x "$WORK/LeanCycleToolchain/lean-4.36.0-linux/bin/lean" ]]; then
  curl -fsSL --retry 1 --max-time 180 \
    https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst \
    -o LeanCycleToolchain/lean.tar.zst
  tar --zstd -xf LeanCycleToolchain/lean.tar.zst -C LeanCycleToolchain
  rm LeanCycleToolchain/lean.tar.zst
fi
export PATH="$WORK/LeanCycleToolchain/lean-4.36.0-linux/bin:$PATH"
lean --version | grep -F "$LEAN_REV"
if [[ ! -d CycleMathlib/.git ]]; then
  git clone -q --depth 1 --branch v4.36.0 \
    https://github.com/leanprover-community/mathlib4.git CycleMathlib
fi
if [[ -n "$SRC" ]]; then SRC="$(realpath "$SRC")"; fi
cd CycleMathlib
[[ "$(git rev-parse HEAD)" == "$MATHLIB_REV" ]]
python3 - <<'PY'
import json, pathlib, subprocess, concurrent.futures
p = pathlib.Path('.lake/packages')
p.mkdir(parents=True, exist_ok=True)
def fetch(q):
    d = p / q['name']
    d.mkdir(exist_ok=True)
    def git(*args, check=True):
        return subprocess.run(['git', '-C', str(d), *args], check=check,
                              stdout=subprocess.PIPE, text=True)
    if (d / '.git').is_dir():
        if git('rev-parse', 'HEAD', check=False).stdout.strip() == q['rev']:
            return
    else:
        git('init', '-q')
    if git('remote', 'get-url', 'origin', check=False).returncode != 0:
        git('remote', 'add', 'origin', q['url'])
    subprocess.run(['timeout', '90', 'git', '-C', str(d), 'fetch', '-q',
                    '--depth', '1', q['url'], q['rev']], check=True)
    git('checkout', '-q', '--detach', 'FETCH_HEAD')
    assert git('rev-parse','HEAD').stdout.strip() == q['rev']
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(fetch, json.load(open('lake-manifest.json'))['packages']))
PY
imports=(
  Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
  Mathlib.Analysis.Normed.Algebra.MatrixExponential
  Mathlib.Analysis.SpecialFunctions.Exponential
  Mathlib.Tactic.FinCases Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
  Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
)
ready=yes
for mod in "${imports[@]}"; do
  [[ -s ".lake/build/lib/lean/${mod//./\/}.olean" ]] || ready=no
done
if [[ "$ready" != yes ]]; then
  time timeout 360 lake exe cache get "${imports[@]}"
else
  echo "Targeted cache already present; skipping download."
fi
[[ -n "$SRC" ]] || exit 0
mods=(CyclePilotAbstract CyclePilotReal CyclePilotMatrix CyclePilotFourier
      CyclePilotCorrelation CyclePilotWeighted CyclePilotCosineAlgebra)
for f in "${mods[@]}"; do
  [[ -f "$SRC/$f.lean" ]]
  if [[ ! -e "$f.lean" ]] || ! cmp -s "$SRC/$f.lean" "$f.lean"; then
    cp "$SRC/$f.lean" "$f.lean"
  fi
done
# Rebuild a suffix only when a local source/object or dependency is newer.
lake env bash -c 'set -e; export LEAN_PATH="$LEAN_PATH:$PWD"; rebuild=no
for f in "$@"; do
  if [[ ! -s "$f.olean" || "$f.lean" -nt "$f.olean" || "$rebuild" == yes ]]; then
    lean -o "$f.olean" "$f.lean"
    rebuild=yes
  fi
done' _ "${mods[@]}"
