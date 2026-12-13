// The functions of `src/internal/vg_rsa_keygen_div.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_keygen_div:
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov ecx, DWORD PTR [esp+36]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
20:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 20b
	mov esi, DWORD PTR [esp+36]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
21:
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov edi, edi
	add edi, 160
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+88]
	mov eax, ecx
	and eax, 1
	mov DWORD PTR [edi+136], eax
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov edi, edi
	add edi, 160
	add edi, edx
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 4
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+88]
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, edi
	add eax, 160
	add eax, edx
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+136]
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 3
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 4
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+88]
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov DWORD PTR [edi+140], ebx
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edi, DWORD PTR [esp+36]
	add edi, 7
	and edi, -8
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 22f
	jmp 23f
22:
24:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 24b
23:
	and edi, 15
	jne 25f
	jmp 26f
25:
27:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 27b
26:
	mov edi, DWORD PTR [esp+88]
	mov edx, DWORD PTR [esp+36]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+140]
	mov DWORD PTR [eax], ecx
	sub esi, 1
	cmp esi, 0
	jne 21b
	ret
	.p2align 6
