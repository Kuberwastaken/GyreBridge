#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build Gate Standards.Fips204.Lemmas
rev=d13f23b723b8a846827a245b89c10fc7d3f11612
math=${MATHLIB:-$PWD/.lake/mathlib}
if [[ ! -d "$math" ]]; then
  git clone --filter=blob:none --no-checkout https://github.com/leanprover-community/mathlib4 "$math"
  git -C "$math" checkout --detach "$rev"
fi
if [[ -d "$math/.git" ]]; then
  test "$(git -C "$math" rev-parse HEAD)" = "$rev"
fi
if [[ ! -f "$math/.lake/build/lib/lean/Mathlib/RingTheory/AdjoinRoot.olean" ]]; then
  (cd "$math" && lake exe cache get Mathlib.Data.Matrix.Mul Mathlib.Data.ZMod.Basic Mathlib.RingTheory.AdjoinRoot Mathlib.Tactic.IntervalCases)
fi
out="$PWD/.lake/build/lib/lean"
export LEAN_PATH="$out:$math/.lake/build/lib/lean"
for dir in "$math"/.lake/packages/*; do export LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib/lean"; done
mkdir -p "$out/Theorems/Fips204"
for name in Ring Correctness; do
  lean -o "$out/Theorems/Fips204/$name.olean" "Theorems/Fips204/$name.lean"
done
lean Compose.lean
