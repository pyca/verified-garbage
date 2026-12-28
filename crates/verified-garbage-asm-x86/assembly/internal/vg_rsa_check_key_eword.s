// The functions of `src/internal/vg_rsa_check_key_eword.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_check_key_eword:
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 15
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+72]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov ecx, DWORD PTR [esp+12]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 16
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+12]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
20:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 20b
	mov ecx, DWORD PTR [esp+12]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 17
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+12]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
21:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 21b
	mov eax, 0
	mov DWORD PTR [edi+96], eax
22:
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 3
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+96]
	add eax, eax
	add eax, eax
	add ebx, eax
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 16
	add ecx, edi
	add ecx, 160
	add ecx, eax
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 12
	add esi, edi
	add esi, 160
	mov edi, DWORD PTR [esp+12]
	add edi, 7
	and edi, -8
	mov edx, DWORD PTR [ebx]
	movd xmm7, edx
	mov ebx, 0
23:
	movd edx, xmm7
	mov eax, DWORD PTR [esi]
	mul edx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ecx]
	adc edx, 0
	mov DWORD PTR [ecx], eax
	mov ebx, edx
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 23b
	mov DWORD PTR [ecx], ebx
	mov edi, DWORD PTR [esp+72]
	mov eax, DWORD PTR [edi+96]
	add eax, 1
	mov DWORD PTR [edi+96], eax
	cmp eax, 2
	jne 22b
	mov ecx, DWORD PTR [esp+12]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 15
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+36]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 8
	mov eax, DWORD PTR [ebx+4]
	or eax, -2147483648
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [edi+60], eax
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+88], eax
	mov esi, DWORD PTR [edi+60]
	mov edx, esi
	xor edx, -1
	mov ecx, 0
	mov edi, 32
24:
	mov eax, esi
	sub eax, 1
	sub eax, edx
	cmp edx, eax
	sbb ebx, ebx
	xor ebx, -1
	add edx, edx
	add edx, 1
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 24b
	mov edi, DWORD PTR [esp+72]
	mov DWORD PTR [edi+64], ecx
	mov ecx, DWORD PTR [esp+12]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 18
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+12]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
25:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 25b
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 16
	add esi, edi
	add esi, 160
	mov ecx, DWORD PTR [esp+36]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ecx, 8
	add esi, ecx
	mov ecx, DWORD PTR [esp+36]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	sub ecx, 4
	sub esi, ecx
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 18
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+36]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 26f
27:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 27b
26:
	mov edi, DWORD PTR [esp+72]
	mov eax, DWORD PTR [esp+36]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	add eax, 8
	shr eax, 2
	mov ecx, DWORD PTR [esp+36]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	shr ecx, 2
	sub eax, ecx
	add eax, 1
	mov DWORD PTR [edi+72], eax
28:
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+92], eax
	mov ecx, DWORD PTR [esp+12]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 18
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+36]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+80], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+68], eax
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+84], eax
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+76], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, DWORD PTR [edi+68]
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, DWORD PTR [edi+68]
	sub edx, eax
	cmp ecx, edx
	sbb eax, eax
	add ebx, eax
	and eax, esi
	add edx, eax
	mov eax, esi
	sub eax, 1
	cmp eax, edx
	adc ebx, 0
	or ebx, DWORD PTR [edi+76]
	mov DWORD PTR [edi+76], ebx
	mov ecx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [edi+88]
	mul ecx
	mov ebx, eax
	mov esi, edx
	mov eax, DWORD PTR [edi+60]
	mul ecx
	add eax, esi
	adc edx, 0
	mov esi, DWORD PTR [edi+80]
	sub esi, ebx
	mov ecx, DWORD PTR [edi+68]
	sbb ecx, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	mov ebx, DWORD PTR [edi+76]
	add ebx, edx
	mov DWORD PTR [edi+76], ebx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ecx, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	mov ebx, DWORD PTR [edi+76]
	add ebx, edx
	mov DWORD PTR [edi+76], ebx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ecx, edx
	adc eax, 0
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 15
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 18
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 19
	add ecx, edi
	add ecx, 160
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [edi+76]
	movd xmm7, edx
	mul edx
	mov DWORD PTR [ecx+4], edx
	mov edx, DWORD PTR [edi+92]
	sub edx, eax
	mov DWORD PTR [ecx], edx
	sbb eax, eax
	mov edx, DWORD PTR [ecx+4]
	sub edx, eax
	mov DWORD PTR [ecx+4], edx
	mov edi, DWORD PTR [esp+36]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ecx, 4
29:
	movd edx, xmm7
	mov eax, DWORD PTR [ebx]
	mul edx
	add eax, DWORD PTR [ecx]
	adc edx, 0
	mov DWORD PTR [ecx+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ecx], edx
	sbb eax, eax
	mov edx, DWORD PTR [ecx+4]
	sub edx, eax
	mov DWORD PTR [ecx+4], edx
	add ebx, 4
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 29b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ecx]
	mov DWORD PTR [ecx], edx
	mov edi, DWORD PTR [esp+72]
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 15
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+12]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 19
	add edx, edi
	add edx, 160
	mov edi, DWORD PTR [esp+36]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, edx
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
210:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	sbb esi, esi
	add ebx, 4
	add edx, 4
	sub edi, 4
	jne 210b
	mov eax, DWORD PTR [edx]
	sub eax, esi
	mov DWORD PTR [edx], eax
	mov edi, DWORD PTR [esp+72]
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 19
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 18
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+36]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
211:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 211b
	mov edi, DWORD PTR [esp+72]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 28b
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, edi
	add ecx, 160
	add ecx, edx
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+72]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 18
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+72]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	ret
	.p2align 6
