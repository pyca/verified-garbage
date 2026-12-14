// The functions of `src/internal/vg_ecdsa_p384_verify_uv_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_verify_uv_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov r12, rsi
	mov esi, 1984
	mov edx, 1600
	mov ecx, 544
	call {vg_p384_mul_mod_n_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1936
	mov edx, 1552
	mov ecx, 544
	call {vg_p384_mul_mod_n_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2032
	mov edx, 1984
	mov ecx, 1456
	call {vg_p384_mul_mod_n_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 1936
	mov ecx, 1456
	call {vg_p384_mul_mod_n_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1696
	mov edx, 2032
	mov ecx, 256
	call {vg_p384_mul_mod_n_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 2080
	mov ecx, 256
	call {vg_p384_mul_mod_n_adx}
	mov rsi, r12
	ret
	.cfi_endproc
	.p2align 6
