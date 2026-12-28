// The functions of `src/internal/vg_rsa_check_key_div.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_check_key_div:
	mov ecx, DWORD PTR [esp+12]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 13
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
	mov esi, DWORD PTR [esp+12]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
21:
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
	imul ecx, edx, 12
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	mov edi, 0
22:
	cmp edx, 32
	jae 23f
	add edi, edi
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	sbb edi, edi
	add ebx, 4
	add ecx, 4
	sub edx, 4
	jmp 24f
23:
	add edi, edi
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [ebx+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [ebx+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [ebx+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [ebx+28], eax
	sbb edi, edi
	add ebx, 32
	add ecx, 32
	sub edx, 32
24:
	cmp edx, 0
	jne 22b
	mov ecx, edi
	mov edi, DWORD PTR [esp+72]
	mov eax, ecx
	and eax, 1
	mov DWORD PTR [edi+136], eax
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 13
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 4
	mov edi, 0
25:
	cmp edx, 32
	jae 26f
	add edi, edi
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	sbb edi, edi
	add ebx, 4
	add ecx, 4
	sub edx, 4
	jmp 27f
26:
	add edi, edi
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [ebx+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [ebx+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [ebx+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [ebx+28], eax
	sbb edi, edi
	add ebx, 32
	add ecx, 32
	sub edx, 32
27:
	cmp edx, 0
	jne 25b
	mov ecx, edi
	mov edi, DWORD PTR [esp+72]
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 13
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+136]
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 15
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 4
	mov eax, 0
	mov DWORD PTR [edi], eax
28:
	cmp edx, 32
	jae 29f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	sbb eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 210f
29:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	sbb eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	sbb eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	sbb eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	sbb eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	sbb eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	sbb eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	sbb eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	sbb eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
210:
	cmp edx, 0
	jne 211f
	jmp 212f
211:
	mov DWORD PTR [edi], eax
212:
	jne 28b
	mov ecx, eax
	mov edi, DWORD PTR [esp+72]
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov DWORD PTR [edi+140], ebx
	mov eax, DWORD PTR [esp+12]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 15
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+12]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 13
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+12]
	add edi, 7
	and edi, -8
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 213f
	jmp 214f
213:
215:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 215b
214:
	and edi, 15
	jne 216f
	jmp 217f
216:
218:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 218b
217:
	mov edi, DWORD PTR [esp+72]
	mov edx, DWORD PTR [esp+12]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 12
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+140]
	mov DWORD PTR [eax], ecx
	sub esi, 1
	cmp esi, 0
	jne 21b
	ret
	.p2align 6
