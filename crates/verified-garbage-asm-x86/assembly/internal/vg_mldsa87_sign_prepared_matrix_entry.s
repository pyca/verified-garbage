// The functions of `src/internal/vg_mldsa87_sign_prepared_matrix_entry.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_prepared_matrix_entry:
	push ebx
	push esi
	push edi
	push ebp
	mov esi, DWORD PTR [esp+36]
	mov eax, DWORD PTR [esp+20]
	mov eax, DWORD PTR [eax+4896]
	test eax, eax
	jne 20f
	mov eax, 0
	mov DWORD PTR [esi+1104], eax
	jmp 21f
20:
	mov edi, DWORD PTR [esp+20]
	add edi, 4928
	mov ebp, esi
	add ebp, 56320
	mov ecx, 256
22:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 22b
	mov edi, DWORD PTR [esp+20]
	add edi, 5952
	mov ebp, esi
	add ebp, 64512
	mov ecx, 1792
23:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 23b
	mov edi, DWORD PTR [esp+20]
	add edi, 13120
	mov ebp, esi
	add ebp, 57344
	mov ecx, 256
24:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 24b
	mov edi, DWORD PTR [esp+20]
	add edi, 14144
	mov ebp, esi
	add ebp, 71680
	mov ecx, 1792
25:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 25b
	mov edi, DWORD PTR [esp+20]
	add edi, 21312
	mov ebp, esi
	add ebp, 58368
	mov ecx, 256
26:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 26b
	mov edi, DWORD PTR [esp+20]
	add edi, 22336
	mov ebp, esi
	add ebp, 78848
	mov ecx, 1792
27:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 27b
	mov edi, DWORD PTR [esp+20]
	add edi, 29504
	mov ebp, esi
	add ebp, 59392
	mov ecx, 256
28:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 28b
	mov edi, DWORD PTR [esp+20]
	add edi, 30528
	mov ebp, esi
	add ebp, 86016
	mov ecx, 1792
29:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 29b
	mov edi, DWORD PTR [esp+20]
	add edi, 37696
	mov ebp, esi
	add ebp, 60416
	mov ecx, 256
210:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 210b
	mov edi, DWORD PTR [esp+20]
	add edi, 38720
	mov ebp, esi
	add ebp, 93184
	mov ecx, 1792
211:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 211b
	mov edi, DWORD PTR [esp+20]
	add edi, 45888
	mov ebp, esi
	add ebp, 61440
	mov ecx, 256
212:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 212b
	mov edi, DWORD PTR [esp+20]
	add edi, 46912
	mov ebp, esi
	add ebp, 100352
	mov ecx, 1792
213:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 213b
	mov edi, DWORD PTR [esp+20]
	add edi, 54080
	mov ebp, esi
	add ebp, 62464
	mov ecx, 256
214:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 214b
	mov edi, DWORD PTR [esp+20]
	add edi, 55104
	mov ebp, esi
	add ebp, 107520
	mov ecx, 1792
215:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 215b
	mov edi, DWORD PTR [esp+20]
	add edi, 62272
	mov ebp, esi
	add ebp, 63488
	mov ecx, 256
216:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 216b
	mov edi, DWORD PTR [esp+20]
	add edi, 63296
	mov ebp, esi
	add ebp, 114688
	mov ecx, 1792
217:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebp], eax
	add edi, 4
	add ebp, 4
	sub ecx, 1
	jne 217b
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
	call {vg_mldsa87_sign_core}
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
