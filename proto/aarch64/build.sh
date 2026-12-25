#!/bin/sh
# Cross-builds the harness (or natively on AArch64 with CC=cc). Run: qemu-aarch64 -L /usr/aarch64-linux-gnu ./tm_a64 -c
set -e
cd "$(dirname "$0")"
CC=${CC:-clang --target=aarch64-linux-gnu}
$CC -O2 -c inva64.c -o inva64.o
$CC -O2 -c inva64i.c -o inva64i.o
$CC -O2 -c vg_inv6_main.s -o vg_inv6_main.o
$CC -O2 -c tm_a64.c -o tm_a64.o
${LD_CC:-aarch64-linux-gnu-gcc} -static tm_a64.o inva64.o vg_inv6_main.o -o tm_a64
${LD_CC:-aarch64-linux-gnu-gcc} -static tm_a64.o inva64i.o vg_inv6_main.o -o tm_a64i
$CC -O2 -c inva64s.c -o inva64s.o
$CC -c inva64s.s -o inva64s_core.o
sed "s/inva64(/inva64s(/g" tm_a64.c > tm_a64s.c
$CC -O2 -c tm_a64s.c -o tm_a64s.o
${LD_CC:-aarch64-linux-gnu-gcc} -static tm_a64s.o inva64s.o inva64s_core.o vg_inv6_main.o -o tm_a64s
sed "s/inva64(/inva64s(/g" trace1.c > trace1s.c
$CC -O2 -c trace1.c -o trace1.o
$CC -O2 -c trace1s.c -o trace1s.o
${LD_CC:-aarch64-linux-gnu-gcc} -static trace1.o inva64.o vg_inv6_main.o -o trace1
${LD_CC:-aarch64-linux-gnu-gcc} -static trace1s.o inva64s.o inva64s_core.o vg_inv6_main.o -o trace1s
