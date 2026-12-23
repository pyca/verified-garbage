// The functions of `src/internal/vg_mldsa65_sign_prepared_matrix_entry.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_sign_prepared_matrix_entry:
	push ebx
	push esi
	push edi
	push ebp
	mov esi, DWORD PTR [esp+36]
	mov eax, DWORD PTR [esp+20]
	mov eax, DWORD PTR [eax+4032]
	test eax, eax
	jne 20f
	mov eax, 0
	mov DWORD PTR [esi+1104], eax
	jmp 21f
20:
	mov edi, DWORD PTR [esp+20]
	add edi, 4096
	mov ebp, esi
	add ebp, 44032
	mov ecx, 256
22:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 22b
	mov edi, DWORD PTR [esp+20]
	add edi, 5120
	mov ebp, esi
	add ebp, 50176
	mov ecx, 1280
23:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 23b
	mov edi, DWORD PTR [esp+20]
	add edi, 10240
	mov ebp, esi
	add ebp, 45056
	mov ecx, 256
24:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 24b
	mov edi, DWORD PTR [esp+20]
	add edi, 11264
	mov ebp, esi
	add ebp, 55296
	mov ecx, 1280
25:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 25b
	mov edi, DWORD PTR [esp+20]
	add edi, 16384
	mov ebp, esi
	add ebp, 46080
	mov ecx, 256
26:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 26b
	mov edi, DWORD PTR [esp+20]
	add edi, 17408
	mov ebp, esi
	add ebp, 60416
	mov ecx, 1280
27:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 27b
	mov edi, DWORD PTR [esp+20]
	add edi, 22528
	mov ebp, esi
	add ebp, 47104
	mov ecx, 256
28:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 28b
	mov edi, DWORD PTR [esp+20]
	add edi, 23552
	mov ebp, esi
	add ebp, 65536
	mov ecx, 1280
29:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 29b
	mov edi, DWORD PTR [esp+20]
	add edi, 28672
	mov ebp, esi
	add ebp, 48128
	mov ecx, 256
210:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 210b
	mov edi, DWORD PTR [esp+20]
	add edi, 29696
	mov ebp, esi
	add ebp, 70656
	mov ecx, 1280
211:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 211b
	mov edi, DWORD PTR [esp+20]
	add edi, 34816
	mov ebp, esi
	add ebp, 49152
	mov ecx, 256
212:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 212b
	mov edi, DWORD PTR [esp+20]
	add edi, 35840
	mov ebp, esi
	add ebp, 75776
	mov ecx, 1280
213:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 213b
	mov eax, 1
	mov DWORD PTR [esi+1104], eax
21:
	mov eax, DWORD PTR [esp+20]
	add eax, 0
	mov ecx, DWORD PTR [esp+24]
	add ecx, 0
	mov edx, DWORD PTR [esp+28]
	add edx, 0
	mov ebx, DWORD PTR [esp+32]
	add ebx, 0
	mov edi, esi
	add edi, 0
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_mldsa65_sign_core}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
