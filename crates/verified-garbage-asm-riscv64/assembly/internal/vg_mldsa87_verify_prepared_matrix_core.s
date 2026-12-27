// The functions of `src/internal/vg_mldsa87_verify_prepared_matrix_core.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_verify_prepared_matrix_core:
	.option push
	.option arch, +m, +c
	lui a4, 1
	addi a4, a4, -1504
	add a4, a0, a4
	lbu a5, 0(a4)
	bnez a5, 20f
	addi a0, zero, 0
	j 21f
20:
	addi sp, sp, -16
	sd ra, 8(sp)
	lui a4, 1
	addi a4, a4, -1504
	add a4, a0, a4
	lbu a5, 0(a4)
	addi a4, a4, 32
	lui t0, 16
	addi t0, t0, 0
	mul a5, a5, t0
	call {vg_mldsa87_verify_with_rows}
	ld ra, 8(sp)
	addi sp, sp, 16
21:
	ret
	.p2align 6
	.option pop
