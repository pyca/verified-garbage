// The functions of `src/internal/vg_ffdh_prepare_public_wide.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_prepare_public_wide:
	lea esp, [esp-76]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+132]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+152]
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 3
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
20:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 20b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 3
	add eax, edi
	add eax, 3336
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 7
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
21:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 21b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 7
	add eax, edi
	add eax, 3336
	mov ecx, 3
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 3
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
22:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 22b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [edi+3336]
	and edx, 1
	mov eax, 0
	sub eax, edx
	and ecx, eax
	xor ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 7
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
23:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 23b
	mov edi, DWORD PTR [esp+68]
	mov ebx, DWORD PTR [edi+3336]
	mov ecx, ebx
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add eax, edx
	sub eax, 4
	mov eax, DWORD PTR [eax]
	test eax, eax
	je 24f
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 4
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
26:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 26b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 4
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add eax, edx
	sub eax, 4
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	shr esi, 3
	add esi, 32
27:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ecx, edx, 4
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov eax, 0
	call {vg_rsa_chain_adc_s}
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add eax, edx
	mov edx, 0
	sub edx, ecx
	mov DWORD PTR [eax], edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 4
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [ebx]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	mov ecx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	mov edx, edi
	add edx, 3336
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 4
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
28:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 28b
	and edi, 15
	jne 29f
	jmp 210f
29:
211:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 211b
210:
	mov edi, DWORD PTR [esp+68]
	sub esi, 1
	jne 27b
	jmp 25f
24:
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 4
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
212:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 212b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 4
	add eax, edi
	add eax, 3336
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	mov eax, esi
	shr eax, 3
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, eax
213:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ecx, edx, 4
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov eax, 0
	call {vg_rsa_chain_adc_s}
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add eax, edx
	mov edx, 0
	sub edx, ecx
	mov DWORD PTR [eax], edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 4
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [ebx]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	mov ecx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	mov edx, edi
	add edx, 3336
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 4
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
214:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 214b
	and edi, 15
	jne 215f
	jmp 216f
215:
217:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 217b
216:
	mov edi, DWORD PTR [esp+68]
	sub esi, 1
	jne 213b
25:
	mov esi, 6
218:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	sub esi, 1
	cmp esi, 0
	jne 218b
	lea esp, [esp+76]
	ret
	.p2align 6
