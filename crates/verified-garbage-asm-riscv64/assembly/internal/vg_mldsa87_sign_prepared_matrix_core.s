// The functions of `src/internal/vg_mldsa87_sign_prepared_matrix_core.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_prepared_matrix_core:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	lui a5, 1
	addi a5, a5, 800
	add a5, a0, a5
	lbu a6, 0(a5)
	addi a5, a5, 32
	lui t0, 16
	addi t0, t0, 0
	mul a6, a6, t0
	call {vg_mldsa87_sign_with_rows}
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
