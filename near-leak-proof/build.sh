#!/bin/bash
# Checks the proof: see README.md. VG is this repository's lean/ directory, built
# (set it if it is not ../lean).
set -euo pipefail
cd "$(dirname "$0")"
VG=$(cd "${VG:-../lean}" && pwd)
UPSTREAM=https://raw.githubusercontent.com/bwesterb/mldsa-rejorder/d372f5cbb38fd00670807445797ff05a41b7ee77/RejOrder.lean
SHA256=d566c6710b5f707984a6a78e45fcf0151345c36e3469d5d348331c413e0010c1

mkdir -p build
[ -f build/upstream.lean ] || curl -fsSL "$UPSTREAM" -o build/upstream.lean
echo "$SHA256  build/upstream.lean" | sha256sum -c -
# Two lemmas have new names in this repository's Mathlib.
sed 's/eval_finset_sum/eval_finsetSum/; s/finset_sum_coeff/finsetSum_coeff/' build/upstream.lean > build/RejOrder.lean

lake exe cache get
export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/build:$VG/.lake/build/lib/lean"
lean -R build -o build/RejOrder.olean build/RejOrder.lean > build/RejOrder.log
for f in Deviation States Simulator Bounds Attempts Arith Checks Contract; do
  echo "$f"
  lean -R src -o "build/$f.olean" "src/$f.lean"
done
