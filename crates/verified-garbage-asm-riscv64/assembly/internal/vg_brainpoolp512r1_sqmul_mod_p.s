// The functions of `src/internal/vg_brainpoolp512r1_sqmul_mod_p.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_sqmul_mod_p:
	.option push
	.option arch, +m, +c
	addi s0, s0, 2047
	sd ra, 1473(s0)
	addi s0, s0, -2047
20:
	addi s1, s1, -1
	addi a0, s0, 0
	addi a1, zero, 1920
	addi a2, zero, 1920
	addi a3, zero, 1920
	call {vg_brainpoolp512r1_mul_mod_p}
	andi t0, s1, 2047
	bnez t0, 20b
	srli a3, s1, 12
	addi a0, s0, 0
	addi a1, zero, 1920
	addi a2, zero, 1920
	call {vg_brainpoolp512r1_mul_mod_p}
	addi ra, s0, 2047
	ld ra, 1473(ra)
	ret
	.p2align 6
	.option pop
