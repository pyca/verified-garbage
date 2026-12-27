// The functions of `src/internal/vg_mldsa65_sign_message_prepared_matrix_wiped.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_sign_message_prepared_matrix_wiped:
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	call {vg_mldsa65_sign_message_prepared_matrix_core}
	mov DWORD PTR [esp+32], eax
	mov DWORD PTR [esp+36], edx
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp], eax
	mov eax, 48128
	mov DWORD PTR [esp+4], eax
	call {vg_zeroize_core}
	mov eax, DWORD PTR [esp+32]
	mov edx, DWORD PTR [esp+36]
	lea esp, [esp+44]
	ret
	.p2align 6
