#!/bin/sh
# The generated riscv64 P-384 inversions and multiplications, as assembly a harness can link (bench/ only).
set -e
A=../../crates/verified-garbage-asm-riscv64/assembly/internal
out=$1
{
  for f in vg_p384_inv_mod_p vg_p384_inv_mod_n vg_p384_mul_mod_p vg_p384_mul_mod_n; do
    echo ".text"; echo ".globl $f"; echo ".p2align 2"
    sed -e 's/{\(vg_[a-z0-9_]*\)}/\1/g' -e '/^\/\//d' $A/$f.s
  done
  for f in p n; do cat <<EOT
.globl ref_inv_$f
ref_inv_$f:
	addi sp, sp, -112
	sd ra, 0(sp)
	sd s0, 8(sp)
	sd s1, 16(sp)
	sd s2, 24(sp)
	sd s3, 32(sp)
	sd s4, 40(sp)
	sd s5, 48(sp)
	sd s6, 56(sp)
	sd s7, 64(sp)
	sd s8, 72(sp)
	sd s9, 80(sp)
	sd s10, 88(sp)
	sd s11, 96(sp)
	mv s0, a0
	call vg_p384_inv_mod_$f
	ld ra, 0(sp)
	ld s0, 8(sp)
	ld s1, 16(sp)
	ld s2, 24(sp)
	ld s3, 32(sp)
	ld s4, 40(sp)
	ld s5, 48(sp)
	ld s6, 56(sp)
	ld s7, 64(sp)
	ld s8, 72(sp)
	ld s9, 80(sp)
	ld s10, 88(sp)
	ld s11, 96(sp)
	addi sp, sp, 112
	ret
EOT
  done
} > $out
