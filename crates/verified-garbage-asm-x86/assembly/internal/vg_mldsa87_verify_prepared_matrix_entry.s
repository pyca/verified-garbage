// The functions of `src/internal/vg_mldsa87_verify_prepared_matrix_entry.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_verify_prepared_matrix_entry:
	push ebx
	push esi
	push edi
	push ebp
	mov esi, DWORD PTR [esp+32]
	mov eax, DWORD PTR [esp+20]
	mov eax, DWORD PTR [eax+2592]
	test eax, eax
	jne 20f
	mov eax, DWORD PTR [esp+20]
	add eax, 32
	mov ecx, esi
	add ecx, 45056
	push ecx
	push eax
	call {vg_mldsa_unpack_t1}
	pop eax
	pop eax
	mov eax, esi
	add eax, 45056
	mov ecx, esi
	add ecx, 0
	push ecx
	push eax
	call {vg_mldsa_ntt}
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+20]
	add eax, 352
	mov ecx, esi
	add ecx, 46080
	push ecx
	push eax
	call {vg_mldsa_unpack_t1}
	pop eax
	pop eax
	mov eax, esi
	add eax, 46080
	mov ecx, esi
	add ecx, 0
	push ecx
	push eax
	call {vg_mldsa_ntt}
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+20]
	add eax, 672
	mov ecx, esi
	add ecx, 47104
	push ecx
	push eax
	call {vg_mldsa_unpack_t1}
	pop eax
	pop eax
	mov eax, esi
	add eax, 47104
	mov ecx, esi
	add ecx, 0
	push ecx
	push eax
	call {vg_mldsa_ntt}
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+20]
	add eax, 992
	mov ecx, esi
	add ecx, 48128
	push ecx
	push eax
	call {vg_mldsa_unpack_t1}
	pop eax
	pop eax
	mov eax, esi
	add eax, 48128
	mov ecx, esi
	add ecx, 0
	push ecx
	push eax
	call {vg_mldsa_ntt}
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+20]
	add eax, 1312
	mov ecx, esi
	add ecx, 49152
	push ecx
	push eax
	call {vg_mldsa_unpack_t1}
	pop eax
	pop eax
	mov eax, esi
	add eax, 49152
	mov ecx, esi
	add ecx, 0
	push ecx
	push eax
	call {vg_mldsa_ntt}
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+20]
	add eax, 1632
	mov ecx, esi
	add ecx, 50176
	push ecx
	push eax
	call {vg_mldsa_unpack_t1}
	pop eax
	pop eax
	mov eax, esi
	add eax, 50176
	mov ecx, esi
	add ecx, 0
	push ecx
	push eax
	call {vg_mldsa_ntt}
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+20]
	add eax, 1952
	mov ecx, esi
	add ecx, 51200
	push ecx
	push eax
	call {vg_mldsa_unpack_t1}
	pop eax
	pop eax
	mov eax, esi
	add eax, 51200
	mov ecx, esi
	add ecx, 0
	push ecx
	push eax
	call {vg_mldsa_ntt}
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+20]
	add eax, 2272
	mov ecx, esi
	add ecx, 52224
	push ecx
	push eax
	call {vg_mldsa_unpack_t1}
	pop eax
	pop eax
	mov eax, esi
	add eax, 52224
	mov ecx, esi
	add ecx, 0
	push ecx
	push eax
	call {vg_mldsa_ntt}
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+1088], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 0
	mov ecx, DWORD PTR [esp+24]
	add ecx, 0
	mov edx, DWORD PTR [esp+28]
	add edx, 0
	mov ebx, esi
	add ebx, 0
	mov edi, esi
	add edi, 45056
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_mldsa87_verify_core}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	jmp 21f
20:
	mov edi, DWORD PTR [esp+20]
	add edi, 2624
	mov ebp, esi
	add ebp, 45056
	mov ecx, 256
22:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 22b
	mov edi, DWORD PTR [esp+20]
	add edi, 10816
	mov ebp, esi
	add ebp, 46080
	mov ecx, 256
23:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 23b
	mov edi, DWORD PTR [esp+20]
	add edi, 19008
	mov ebp, esi
	add ebp, 47104
	mov ecx, 256
24:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 24b
	mov edi, DWORD PTR [esp+20]
	add edi, 27200
	mov ebp, esi
	add ebp, 48128
	mov ecx, 256
25:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 25b
	mov edi, DWORD PTR [esp+20]
	add edi, 35392
	mov ebp, esi
	add ebp, 49152
	mov ecx, 256
26:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 26b
	mov edi, DWORD PTR [esp+20]
	add edi, 43584
	mov ebp, esi
	add ebp, 50176
	mov ecx, 256
27:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 27b
	mov edi, DWORD PTR [esp+20]
	add edi, 51776
	mov ebp, esi
	add ebp, 51200
	mov ecx, 256
28:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 28b
	mov edi, DWORD PTR [esp+20]
	add edi, 59968
	mov ebp, esi
	add ebp, 52224
	mov ecx, 256
29:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 29b
	mov eax, 1
	mov DWORD PTR [esi+1088], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 0
	mov ecx, DWORD PTR [esp+24]
	add ecx, 0
	mov edx, DWORD PTR [esp+28]
	add edx, 0
	mov ebx, esi
	add ebx, 0
	mov edi, esi
	add edi, 45056
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_mldsa87_verify_core}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
21:
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
