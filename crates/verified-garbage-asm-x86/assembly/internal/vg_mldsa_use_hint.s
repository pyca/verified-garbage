// The functions of `src/internal/vg_mldsa_use_hint.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_use_hint:
	push ebx
	push esi
	push edi
	push ebp
	mov edx, DWORD PTR [esp+28]
	mov esi, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [esp+32]
	mov eax, ebx
	add eax, 1024
	mov DWORD PTR [esp+28], eax
	mov ecx, 0
	cmp edx, 261888
	je 20f
22:
	mov eax, DWORD PTR [edi]
	add eax, 127
	shr eax, 7
	mov edx, 11275
	mul edx
	add eax, 8388608
	shr eax, 24
	mov ecx, eax
	mov edx, 190464
	mul edx
	sub eax, DWORD PTR [edi]
	sbb eax, eax
	and eax, 2
	sub eax, 1
	mov edx, 0
	sub edx, DWORD PTR [esi]
	sbb edx, edx
	and eax, edx
	add eax, ecx
	add eax, 44
	sub eax, 44
	sbb edx, edx
	and edx, 44
	add eax, edx
	sub eax, 44
	sbb edx, edx
	and edx, 44
	add eax, edx
	mov DWORD PTR [ebx], eax
	add esi, 4
	add edi, 4
	add ebx, 4
	cmp ebx, DWORD PTR [esp+28]
	jne 22b
	jmp 21f
20:
23:
	mov eax, DWORD PTR [edi]
	add eax, 127
	shr eax, 7
	mov edx, 1025
	mul edx
	add eax, 2097152
	shr eax, 22
	mov ecx, eax
	mov edx, 523776
	mul edx
	sub eax, DWORD PTR [edi]
	sbb eax, eax
	and eax, 2
	sub eax, 1
	mov edx, 0
	sub edx, DWORD PTR [esi]
	sbb edx, edx
	and eax, edx
	add eax, ecx
	add eax, 16
	sub eax, 16
	sbb edx, edx
	and edx, 16
	add eax, edx
	sub eax, 16
	sbb edx, edx
	and edx, 16
	add eax, edx
	mov DWORD PTR [ebx], eax
	add esi, 4
	add edi, 4
	add ebx, 4
	cmp ebx, DWORD PTR [esp+28]
	jne 23b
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
