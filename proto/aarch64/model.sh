#!/bin/sh
# bench/ only: the llvm-mca estimate (no Arm hardware). Traces one call of each function under QEMU and simulates the
# dynamic instruction stream (branches left out) on LLVM's models of several cores. An estimate, not a measurement.
set -e
cd "$(dirname "$0")"
T=${TMPDIR:-/tmp}/inv-a64-model; mkdir -p "$T"
qemu-aarch64 -one-insn-per-tb -d exec,nochain -D "$T/vg.log" ./trace1 || true
qemu-aarch64 -one-insn-per-tb -d exec,nochain -D "$T/c.log" ./trace1 x || true
qemu-aarch64 -one-insn-per-tb -d exec,nochain -D "$T/s.log" ./trace1s x || true
python3 -I trace.py trace1 "$T/vg.log" vg_inv6 vg_divsteps59 vg_inv_lin > "$T/vg.s"
python3 -I trace.py trace1 "$T/c.log" inva64 > "$T/c.s"
python3 -I trace.py trace1s "$T/s.log" inva64s inva64s_core > "$T/s.s"
for alias in true false; do
  echo "noalias=$alias: cycles of vg_inv6, inva64 (C), inva64s (asm)"
  for cpu in neoverse-n1 neoverse-n2 neoverse-v1 neoverse-v2 cortex-a76 apple-m1 cortex-a55 cortex-a510; do
    r=""
    for f in vg c s; do r="$r $(llvm-mca -mtriple=aarch64 -mcpu=$cpu -noalias=$alias -iterations=1 "$T/$f.s" 2>/dev/null | awk '/Total Cycles/{print $3}')"; done
    echo "$cpu$r" | awk '{printf "  %-12s %6d %6d (%+.1f%%) %6d (%+.1f%%)\n", $1, $2, $3, 100*($3/$2-1), $4, 100*($4/$2-1)}'
  done
done
