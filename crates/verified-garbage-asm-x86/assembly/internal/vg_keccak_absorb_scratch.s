// The functions of `src/internal/vg_keccak_absorb_scratch.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_absorb_scratch:
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+512], ebx
	mov DWORD PTR [eax+516], esi
	mov DWORD PTR [eax+520], edi
	mov DWORD PTR [eax+524], ebp
	mov ebp, eax
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	add ecx, ebx
	mov DWORD PTR [ebp+528], ecx
	mov ecx, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+532], ecx
	mov esi, DWORD PTR [esp+16]
	mov edi, DWORD PTR [esp+20]
	test edi, edi
	je 20f
21:
	mov ecx, DWORD PTR [ebp+528]
	mov edx, DWORD PTR [ebp+532]
	mov eax, ecx
	sub eax, ebx
	add eax, 8
	cmp edx, eax
	jb 22f
	cmp edi, 8
	jb 24f
	movq xmm0, QWORD PTR [esi]
	movq xmm1, QWORD PTR [ecx]
	pxor xmm0, xmm1
	movq QWORD PTR [ecx], xmm0
	add ecx, 8
	mov DWORD PTR [ebp+528], ecx
	mov DWORD PTR [ebp+532], edx
	add esi, 8
	sub edi, 8
	jmp 25f
24:
	movzx eax, BYTE PTR [esi]
	xor eax, DWORD PTR [ecx]
	mov BYTE PTR [ecx], al
	add ecx, 1
	mov DWORD PTR [ebp+528], ecx
	mov DWORD PTR [ebp+532], edx
	add esi, 1
	sub edi, 1
25:
	jmp 23f
22:
	movzx eax, BYTE PTR [esi]
	xor eax, DWORD PTR [ecx]
	mov BYTE PTR [ecx], al
	add ecx, 1
	mov DWORD PTR [ebp+528], ecx
	mov DWORD PTR [ebp+532], edx
	add esi, 1
	sub edi, 1
23:
	mov eax, ecx
	sub eax, ebx
	cmp eax, edx
	je 26f
	jmp 27f
26:
	mov DWORD PTR [ebp+528], ebx
	push ebp
	push ebx
	call {vg_keccak_f1600}
	pop eax
	pop eax
27:
	test edi, edi
	jne 21b
20:
	mov eax, DWORD PTR [ebp+528]
	sub eax, ebx
	mov ecx, ebp
	mov ebx, DWORD PTR [ecx+512]
	mov esi, DWORD PTR [ecx+516]
	mov edi, DWORD PTR [ecx+520]
	mov ebp, DWORD PTR [ecx+524]
	ret
	.p2align 6
