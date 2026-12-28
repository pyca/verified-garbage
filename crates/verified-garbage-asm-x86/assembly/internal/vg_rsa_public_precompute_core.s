// The functions of `src/internal/vg_rsa_public_precompute_core.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_public_precompute_core:
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], ebp
	mov DWORD PTR [eax+8], esi
	mov DWORD PTR [eax+12], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	movzx eax, BYTE PTR [esi]
	mov ebx, esi
	add ebx, ecx
	sub ebx, 1
	movzx edx, BYTE PTR [ebx]
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	and edx, 1
	xor edx, 1
	or ebx, edx
	mov edx, ecx
	sub edx, 64
	ror edx, 24
	add edx, eax
	sub edx, 128
	shr edx, 31
	or ebx, edx
	cmp ebx, 0
	je 20f
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov eax, 0
22:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 22b
	jmp 21f
20:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esp+8], eax
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov edx, edi
	add edx, 256
	mov eax, 0
23:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 23b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov ebx, edi
	add ebx, 256
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	add esi, ecx
	sub esi, 1
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 24b
	mov ebx, DWORD PTR [edi+256]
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
	mov DWORD PTR [edi+152], eax
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov ebx, edi
	add ebx, 256
	mov ecx, DWORD PTR [esp+8]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx+8]
	mov esi, 1
	mov edx, 31
25:
	mov ecx, eax
	shr ecx, 31
	sub ecx, 1
	and ecx, esi
	add esi, ecx
	mov ecx, eax
	shr ecx, 31
	sub ecx, 1
	and ecx, eax
	add eax, ecx
	sub edx, 1
	jne 25b
	mov DWORD PTR [edi+160], esi
	mov ecx, eax
	mov eax, DWORD PTR [ebx+4]
	mul esi
	add ecx, edx
	mov DWORD PTR [edi+164], ecx
	mov ecx, eax
	mov eax, DWORD PTR [ebx]
	mul esi
	add ecx, edx
	mov DWORD PTR [edi+192], ecx
	mov esi, DWORD PTR [edi+164]
	mov edx, esi
	xor edx, -1
	mov ecx, 0
	mov edi, 32
26:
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
	jne 26b
	mov edi, DWORD PTR [esp+20]
	mov DWORD PTR [edi+168], ecx
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	imul edx, ecx, 4
	add edx, edi
	add edx, 256
	mov eax, 0
27:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 27b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	imul eax, ecx, 4
	add eax, edi
	add eax, 256
	mov ecx, DWORD PTR [esp+8]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add eax, ecx
	sub eax, 4
	mov edx, 1
	mov DWORD PTR [eax], edx
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	mov ecx, eax
	add eax, ecx
	add eax, eax
	add eax, ecx
	shr eax, 4
	add eax, 1
	mov edx, DWORD PTR [esp+8]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	shr edx, 2
	sub eax, edx
	mov DWORD PTR [edi+176], eax
28:
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	imul ebx, ecx, 4
	add ebx, edi
	add ebx, 256
	mov ecx, DWORD PTR [esp+8]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 16
	mov esi, DWORD PTR [edi+160]
	mov eax, DWORD PTR [ebx]
	mul esi
	mov ecx, edx
	mov eax, DWORD PTR [ebx+4]
	mul esi
	add eax, ecx
	mov ecx, edx
	mov DWORD PTR [edi+184], eax
	mov eax, DWORD PTR [ebx+8]
	mul esi
	add eax, ecx
	mov ecx, edx
	mov ebx, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+172], eax
	mov eax, ebx
	mul esi
	add eax, ecx
	mov DWORD PTR [edi+188], eax
	mov ecx, DWORD PTR [edi+164]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+180], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+168]
	mul ecx
	add eax, DWORD PTR [edi+172]
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+164]
	mul esi
	mov edx, DWORD PTR [edi+172]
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
	or ebx, DWORD PTR [edi+180]
	mov DWORD PTR [edi+180], ebx
	mov ecx, DWORD PTR [edi+180]
	mov eax, DWORD PTR [edi+192]
	mul ecx
	mov ebx, eax
	mov esi, edx
	mov eax, DWORD PTR [edi+164]
	mul ecx
	add eax, esi
	adc edx, 0
	mov esi, DWORD PTR [edi+184]
	sub esi, ebx
	mov ecx, DWORD PTR [edi+172]
	sbb ecx, eax
	mov eax, DWORD PTR [edi+188]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	mov ebx, DWORD PTR [edi+180]
	add ebx, edx
	mov DWORD PTR [edi+180], ebx
	mov ebx, edx
	and ebx, DWORD PTR [edi+192]
	and edx, DWORD PTR [edi+164]
	add esi, ebx
	adc ecx, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	mov ebx, DWORD PTR [edi+180]
	add ebx, edx
	mov DWORD PTR [edi+180], ebx
	mov ebx, edx
	and ebx, DWORD PTR [edi+192]
	and edx, DWORD PTR [edi+164]
	add esi, ebx
	adc ecx, edx
	adc eax, 0
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ebx, edi
	add ebx, 256
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul esi, edx, 4
	add esi, edi
	add esi, 256
	mov ecx, DWORD PTR [edi+180]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, edi
	add edi, 256
	add edi, edx
	add edi, edx
	add edi, edx
	add edi, edx
	add edi, edx
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [edi+4], edx
	mov edx, 0
	sub edx, eax
	mov DWORD PTR [edi], edx
	sbb eax, eax
	mov edx, DWORD PTR [edi+4]
	sub edx, eax
	mov DWORD PTR [edi+4], edx
	add ebx, 4
	add edi, 4
29:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [edi]
	adc edx, 0
	mov DWORD PTR [edi+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [edi], edx
	sbb eax, eax
	mov edx, DWORD PTR [edi+4]
	sub edx, eax
	mov DWORD PTR [edi+4], edx
	add ebx, 4
	add esi, 4
	add edi, 4
	mov eax, ebx
	sub eax, DWORD PTR [esp+20]
	sub eax, 256
	cmp eax, DWORD PTR [esp+8]
	jb 29b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [edi]
	mov DWORD PTR [edi], edx
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ebx, edi
	add ebx, 256
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	imul edx, eax, 5
	add edx, edi
	add edx, 256
	mov edi, DWORD PTR [esp+8]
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
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul esi, edx, 5
	add esi, edi
	add esi, 256
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	imul edx, eax, 4
	add edx, edi
	add edx, 256
	mov edi, DWORD PTR [esp+8]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
211:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edx], eax
	add esi, 4
	add edx, 4
	sub edi, 4
	jne 211b
	mov edi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [edi+176]
	sub eax, 1
	mov DWORD PTR [edi+176], eax
	jne 28b
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	shr esi, 3
	and esi, 1
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	mov DWORD PTR [edi+176], esi
	je 212f
213:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul esi, edx, 5
	add esi, edi
	add esi, 256
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 256
	mov ecx, 0
214:
	mov eax, DWORD PTR [ebx]
	add ecx, ecx
	adc eax, eax
	mov DWORD PTR [esi], eax
	sbb ecx, ecx
	add ebx, 4
	add esi, 4
	sub edx, 4
	jne 214b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [esi], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul eax, edx, 4
	add eax, edi
	add eax, 256
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul esi, edx, 5
	add esi, edi
	add esi, 256
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ebx, edi
	add ebx, 256
	mov edi, eax
	mov ecx, 0
215:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add esi, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 215b
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	mov ecx, eax
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul esi, edx, 5
	add esi, edi
	add esi, 256
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 256
	mov edi, edx
216:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [esi]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add esi, 4
	add ebx, 4
	sub edi, 4
	jne 216b
	mov edi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [edi+176]
	sub eax, 1
	mov DWORD PTR [edi+176], eax
	jne 213b
212:
	mov esi, 2
217:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 256
	mov DWORD PTR [esp+12], eax
	mov eax, 152
	mov DWORD PTR [esp+16], eax
	imul eax, edx, 5
	add eax, 256
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 4
	add eax, 256
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 4
	add eax, 256
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
	add eax, 256
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	sub esi, 1
	jne 217b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov esi, edi
	add esi, 256
	mov edx, DWORD PTR [esp+4]
218:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edx], eax
	add esi, 4
	add edx, 4
	sub ecx, 4
	jne 218b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	imul esi, ecx, 4
	add esi, edi
	add esi, 256
	mov edx, DWORD PTR [esp+4]
	add edx, ecx
219:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edx], eax
	add esi, 4
	add edx, 4
	sub ecx, 4
	jne 219b
	mov eax, 1
21:
	mov ebx, DWORD PTR [edi]
	mov ebp, DWORD PTR [edi+4]
	mov esi, DWORD PTR [edi+8]
	mov edi, DWORD PTR [edi+12]
	ret
	.p2align 6
