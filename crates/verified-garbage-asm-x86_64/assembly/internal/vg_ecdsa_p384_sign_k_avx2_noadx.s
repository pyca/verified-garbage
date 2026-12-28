// The functions of `src/internal/vg_ecdsa_p384_sign_k_avx2_noadx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_sign_k_avx2_noadx:
	call {vg_p384_setup}
	call {vg_p384_mul_base_avx2_noadx}
	mov r9d, 880
	mov r8d, 64
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 832
	call {vg_p384_copy}
	call {vg_p384_inv_consts_p}
	call {vg_inv6}
	call {vg_ecdsa_p384_sign_middle}
	mov r9d, 880
	mov r8d, 112
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 1840
	call {vg_p384_copy}
	call {vg_p384_inv_consts_n}
	call {vg_inv6}
	call {vg_ecdsa_p384_sign_scalar}
	ret
	.p2align 6
