// The functions of `src/internal/vg_secp256k1_jac_double.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_jac_double:
	movq xmm9, r12
	movq xmm10, r13
	movq xmm11, r14
	movq xmm12, r15
	call {vg_secp256k1_jac_double_core}
	mov r14d, 512
	mov r15d, 608
	call {vg_secp256k1_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_secp256k1_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_secp256k1_copy}
	movq r12, xmm9
	movq r13, xmm10
	movq r14, xmm11
	movq r15, xmm12
	ret
	.p2align 6
