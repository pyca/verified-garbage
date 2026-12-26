// The functions of `src/internal/vg_mldsa65_sign_core.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_sign_core:
	.option push
	.option arch, +m, +c
	lui t2, 11
	addi t2, t2, -1024
	add t2, a4, t2
	sd s5, 0(t2)
	sd s6, 8(t2)
	sd s7, 16(t2)
	sd s8, 24(t2)
	sd s9, 32(t2)
	sd s10, 40(t2)
	sd ra, 48(t2)
	addi s5, a0, 0
	addi s6, a1, 0
	addi s7, a2, 0
	addi s8, a3, 0
	addi s9, a4, 0
	addi s10, t2, 0
	addi a0, s5, 0
	addi a1, s10, 1024
	addi a2, s9, 0
	call {vg_mldsa65_prepare_signing_key_matrix_core}
	addi a0, s10, 1024
	addi a1, s6, 0
	addi a2, s7, 0
	addi a3, s8, 0
	addi a4, s9, 0
	call {vg_mldsa65_sign_prepared_matrix_core}
	ld ra, 48(s10)
	ld s5, 0(s10)
	ld s6, 8(s10)
	ld s7, 16(s10)
	ld s8, 24(s10)
	ld s9, 32(s10)
	ld s10, 40(s10)
	ret
	.p2align 6
	.option pop
