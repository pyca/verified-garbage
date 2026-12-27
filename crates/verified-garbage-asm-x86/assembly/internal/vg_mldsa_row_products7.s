// The functions of `src/internal/vg_mldsa_row_products7.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_row_products7:
	push ebx
	push esi
	push edi
	push ebp
	mov esi, DWORD PTR [esp+20]
	mov eax, esi
	add eax, 1024
	mov ecx, DWORD PTR [esp+28]
	add ecx, 1024
	mov edx, DWORD PTR [esp+24]
	add edx, 0
	push edx
	push ecx
	push eax
	call {vg_mldsa_multiply_ntt}
	pop eax
	pop eax
	pop eax
	mov eax, esi
	add eax, 1024
	mov ecx, DWORD PTR [esp+28]
	add ecx, 2048
	mov edx, DWORD PTR [esp+24]
	add edx, 1024
	push edx
	push ecx
	push eax
	call {vg_mldsa_multiply_add_ntt}
	pop eax
	pop eax
	pop eax
	mov eax, esi
	add eax, 1024
	mov ecx, DWORD PTR [esp+28]
	add ecx, 3072
	mov edx, DWORD PTR [esp+24]
	add edx, 2048
	push edx
	push ecx
	push eax
	call {vg_mldsa_multiply_add_ntt}
	pop eax
	pop eax
	pop eax
	mov eax, esi
	add eax, 1024
	mov ecx, DWORD PTR [esp+28]
	add ecx, 4096
	mov edx, DWORD PTR [esp+24]
	add edx, 3072
	push edx
	push ecx
	push eax
	call {vg_mldsa_multiply_add_ntt}
	pop eax
	pop eax
	pop eax
	mov eax, esi
	add eax, 1024
	mov ecx, DWORD PTR [esp+28]
	add ecx, 5120
	mov edx, DWORD PTR [esp+24]
	add edx, 4096
	push edx
	push ecx
	push eax
	call {vg_mldsa_multiply_add_ntt}
	pop eax
	pop eax
	pop eax
	mov eax, esi
	add eax, 1024
	mov ecx, DWORD PTR [esp+28]
	add ecx, 6144
	mov edx, DWORD PTR [esp+24]
	add edx, 5120
	push edx
	push ecx
	push eax
	call {vg_mldsa_multiply_add_ntt}
	pop eax
	pop eax
	pop eax
	mov eax, esi
	add eax, 1024
	mov ecx, DWORD PTR [esp+28]
	add ecx, 7168
	mov edx, DWORD PTR [esp+24]
	add edx, 6144
	push edx
	push ecx
	push eax
	call {vg_mldsa_multiply_add_ntt}
	pop eax
	pop eax
	pop eax
	mov eax, esi
	add eax, 0
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7168
	mov edx, DWORD PTR [esp+28]
	add edx, 0
	push edx
	push ecx
	push eax
	call {vg_mldsa_multiply_ntt}
	pop eax
	pop eax
	pop eax
	mov eax, esi
	add eax, 1024
	mov ecx, esi
	add ecx, 0
	push ecx
	push eax
	call {vg_mldsa_sub}
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
