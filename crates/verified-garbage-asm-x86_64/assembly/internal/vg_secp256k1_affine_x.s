// The functions of `src/internal/vg_secp256k1_affine_x.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_affine_x:
	mov r14d, 512
	movabs r15, -9222246136947932192
	call {vg_secp256k1_mul_at}
	mov r14d, 1152
	movabs r15, -6916403127734239040
	call {vg_secp256k1_mul_at}
	ret
	.p2align 6
