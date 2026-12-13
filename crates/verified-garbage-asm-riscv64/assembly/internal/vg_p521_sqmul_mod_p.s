// The functions of `src/internal/vg_p521_sqmul_mod_p.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_sqmul_mod_p:
	.option push
	.option arch, +m, +c
	addi s0, s0, 2047
	sd ra, 1905(s0)
	addi s0, s0, -2047
20:
	addi s1, s1, -1
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 105
	addi a2, zero, 2047
	addi a2, a2, 105
	addi a3, zero, 2047
	addi a3, a3, 105
	call {vg_p521_mul_mod_p}
	andi t0, s1, 2047
	bnez t0, 20b
	srli a3, s1, 12
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 105
	addi a2, zero, 2047
	addi a2, a2, 105
	call {vg_p521_mul_mod_p}
	addi ra, s0, 2047
	ld ra, 1905(ra)
	ret
	.p2align 6
	.option pop
