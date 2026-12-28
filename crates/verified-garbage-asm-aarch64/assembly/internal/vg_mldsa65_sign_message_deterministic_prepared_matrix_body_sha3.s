// The functions of `src/internal/vg_mldsa65_sign_message_deterministic_prepared_matrix_body_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_sign_message_deterministic_prepared_matrix_body_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x7, x6, #0
	add x6, x5, #0
	adrp x5, {VG_MLDSA_ZERO_RND}
	add x5, x5, {VG_MLDSA_ZERO_RND}
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa65_sign_prepared_matrix_body_sha3}
	add x16, x16, {vg_mldsa65_sign_prepared_matrix_body_sha3}
	str x16, [sp, #24]
	bl {vg_mldsa65_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
