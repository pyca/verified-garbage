// The functions of `src/internal/vg_ffdh_parameter_candidate_sieved.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_parameter_candidate_sieved:
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+32], ebx
	mov DWORD PTR [eax+36], ebp
	mov DWORD PTR [eax+40], esi
	mov DWORD PTR [eax+44], edi
	mov edi, eax
	lea esp, [esp-76]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+100]
	mov ecx, DWORD PTR [esp+84]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+100]
	mov ecx, DWORD PTR [esp+84]
	add eax, ecx
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+100]
	mov ecx, DWORD PTR [esp+84]
	add eax, ecx
	add eax, ecx
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+32], eax
	mov eax, 0
	mov DWORD PTR [esp+36], eax
	mov eax, 0
	mov DWORD PTR [esp+40], eax
	mov eax, 0
	mov DWORD PTR [esp+44], eax
	mov eax, 0
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+52], eax
	mov eax, 0
	mov DWORD PTR [esp+56], eax
	mov eax, 0
	mov DWORD PTR [esp+60], eax
	mov eax, 0
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [esp+52]
	cmp eax, DWORD PTR [esp+16]
	jb 20f
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 9
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
22:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 22b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	add esi, ecx
	sub esi, 1
23:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 23b
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+28], eax
	mov eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+64], eax
	mov ecx, DWORD PTR [edi+64]
	sub ecx, 1
	mov edx, ecx
	shr edx, 5
	add edx, edx
	add edx, edx
	and ecx, 31
	add ecx, 1
	mov eax, 0
24:
	add eax, eax
	add eax, 1
	sub ecx, 1
	jne 24b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 32
	imul ebx, ecx, 9
	add ebx, edi
	add ebx, 3336
	add ebx, edx
	mov ecx, DWORD PTR [ebx]
	and ecx, eax
	mov edx, eax
	shr edx, 1
	xor eax, edx
	or ecx, eax
	mov DWORD PTR [ebx], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov eax, DWORD PTR [ebx]
	or eax, 1
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [edi+20]
	cmp eax, 2
	je 25f
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 16
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
27:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 27b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 16
	add eax, edi
	add eax, 3336
	mov ecx, 2
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ecx, edx, 16
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 12
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 12
	add eax, edi
	add eax, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, eax
	lea esp, [esp-20]
	test byte ptr [esp], 0
	mov edi, eax
	mov DWORD PTR [esp+4], ecx
	mov ebx, 5
	mov esi, 858993459
	mov ecx, 0
28:
	mov eax, DWORD PTR [edi]
	add eax, ecx
	mov ecx, 0
	adc ecx, 1
	cmp eax, 1
	sbb ecx, 0
	mul esi
	mul ebx
	add edx, ecx
	mov ecx, edx
	add edi, 4
	cmp edi, DWORD PTR [esp+4]
	jne 28b
	mov eax, 0
	mov edx, ecx
	sub edx, 1
	adc eax, 0
	sub ecx, ebx
	sub ecx, 1
	adc eax, 0
	lea esp, [esp+20]
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+80], eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 16
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
29:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 29b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 16
	add eax, edi
	add eax, 3336
	mov ecx, 3
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ecx, edx, 16
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 12
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 12
	add eax, edi
	add eax, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, eax
	lea esp, [esp-20]
	test byte ptr [esp], 0
	mov edi, eax
	mov DWORD PTR [esp+4], ecx
	mov ebx, 5
	mov esi, 858993459
	mov ecx, 0
210:
	mov eax, DWORD PTR [edi]
	add eax, ecx
	mov ecx, 0
	adc ecx, 1
	cmp eax, 1
	sbb ecx, 0
	mul esi
	mul ebx
	add edx, ecx
	mov ecx, edx
	add edi, 4
	cmp edi, DWORD PTR [esp+4]
	jne 210b
	mov eax, 0
	mov edx, ecx
	sub edx, 1
	adc eax, 0
	sub ecx, ebx
	sub ecx, 1
	adc eax, 0
	lea esp, [esp+20]
	mov edi, DWORD PTR [esp+68]
	or eax, DWORD PTR [edi+80]
	jmp 26f
25:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 9
	add eax, edi
	add eax, 3336
	mov eax, DWORD PTR [eax]
	and eax, 7
	cmp eax, 3
	je 211f
	mov eax, 0
	jmp 212f
211:
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 16
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
213:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 213b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 16
	add eax, edi
	add eax, 3336
	mov ecx, 2
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ecx, edx, 16
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 12
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 12
	add eax, edi
	add eax, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, eax
	lea esp, [esp-20]
	test byte ptr [esp], 0
	mov edi, eax
	mov DWORD PTR [esp+4], ecx
	mov ebx, 3
	mov esi, 1431655765
	mov ecx, 0
214:
	mov eax, DWORD PTR [edi]
	add eax, ecx
	mov ecx, 0
	adc ecx, 1
	cmp eax, 1
	sbb ecx, 0
	mul esi
	mul ebx
	add edx, ecx
	mov ecx, edx
	add edi, 4
	cmp edi, DWORD PTR [esp+4]
	jne 214b
	mov eax, 0
	mov edx, ecx
	sub edx, 1
	adc eax, 0
	sub ecx, ebx
	sub ecx, 1
	adc eax, 0
	lea esp, [esp+20]
	mov edi, DWORD PTR [esp+68]
212:
26:
	test eax, eax
	je 215f
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 9
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 10
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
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
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 10
	add esi, edi
	add esi, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add esi, ecx
	mov ebx, 0
218:
	sub esi, 4
	mov eax, DWORD PTR [esi]
	mov edx, eax
	and edx, 1
	shr eax, 1
	ror ebx, 1
	or eax, ebx
	mov DWORD PTR [esi], eax
	mov ebx, edx
	sub ecx, 4
	jne 218b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 10
	add eax, edi
	add eax, 3336
	mov eax, DWORD PTR [eax]
	and eax, 1
	je 219f
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 9
	add eax, edi
	add eax, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, eax
	mov edx, DWORD PTR [edi+16]
	cmp edx, 1025
	sbb edx, edx
	and edx, -512
	add edx, 1024
	lea esp, [esp-20]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], eax
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+12], edx
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_RSA_KEYGEN_TRIAL32}
	pop ecx
	mov DWORD PTR [esp+8], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
221:
	mov edx, DWORD PTR [esp+8]
	mov ebx, DWORD PTR [edx]
	mov esi, DWORD PTR [edx+4]
	mov edi, DWORD PTR [esp]
	mov ecx, 0
222:
	mov eax, DWORD PTR [edi]
	add eax, ecx
	mov ecx, 0
	adc ecx, 1
	cmp eax, 1
	sbb ecx, 0
	mul esi
	mul ebx
	add edx, ecx
	mov ecx, edx
	add edi, 4
	cmp edi, DWORD PTR [esp+4]
	jne 222b
	mov eax, 0
	mov edx, ecx
	sub edx, 1
	adc eax, 0
	sub ecx, ebx
	sub ecx, 1
	adc eax, 0
	mov DWORD PTR [esp+16], eax
	mov ecx, eax
	sub ecx, 1
	mov edx, DWORD PTR [esp+8]
	add edx, 8
	mov DWORD PTR [esp+8], edx
	mov eax, DWORD PTR [esp+12]
	sub eax, 1
	and eax, ecx
	mov DWORD PTR [esp+12], eax
	cmp eax, 0
	jne 221b
	mov eax, DWORD PTR [esp+16]
	lea esp, [esp+20]
	mov edi, DWORD PTR [esp+68]
	test eax, eax
	jne 223f
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 10
	add eax, edi
	add eax, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, eax
	mov edx, DWORD PTR [edi+16]
	cmp edx, 1025
	sbb edx, edx
	and edx, -512
	add edx, 1024
	lea esp, [esp-20]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], eax
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+12], edx
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_RSA_KEYGEN_TRIAL32}
	pop ecx
	mov DWORD PTR [esp+8], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
225:
	mov edx, DWORD PTR [esp+8]
	mov ebx, DWORD PTR [edx]
	mov esi, DWORD PTR [edx+4]
	mov edi, DWORD PTR [esp]
	mov ecx, 0
226:
	mov eax, DWORD PTR [edi]
	add eax, ecx
	mov ecx, 0
	adc ecx, 1
	cmp eax, 1
	sbb ecx, 0
	mul esi
	mul ebx
	add edx, ecx
	mov ecx, edx
	add edi, 4
	cmp edi, DWORD PTR [esp+4]
	jne 226b
	mov eax, 0
	mov edx, ecx
	sub edx, 1
	adc eax, 0
	sub ecx, ebx
	sub ecx, 1
	adc eax, 0
	mov DWORD PTR [esp+16], eax
	mov ecx, eax
	sub ecx, 1
	mov edx, DWORD PTR [esp+8]
	add edx, 8
	mov DWORD PTR [esp+8], edx
	mov eax, DWORD PTR [esp+12]
	sub eax, 1
	and eax, ecx
	mov DWORD PTR [esp+12], eax
	cmp eax, 0
	jne 225b
	mov eax, DWORD PTR [esp+16]
	lea esp, [esp+20]
	mov edi, DWORD PTR [esp+68]
	test eax, eax
	jne 227f
	mov eax, 0
	mov DWORD PTR [edi+84], eax
229:
	mov eax, DWORD PTR [edi+84]
	cmp eax, 0
	je 230f
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 9
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 16
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
232:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 232b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 10
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 9
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
233:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 233b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 16
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 10
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
234:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 234b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+84]
	cmp eax, 1
	je 235f
	mov eax, DWORD PTR [edi+16]
	sub eax, 0
	mov DWORD PTR [edi+64], eax
	add eax, 7
	shr eax, 3
	mov DWORD PTR [edi+60], eax
	mov eax, DWORD PTR [edi+64]
	cmp eax, 2049
	sbb ecx, ecx
	and ecx, -64
	add ecx, 127
	mov DWORD PTR [edi+52], ecx
	jmp 236f
235:
	mov eax, DWORD PTR [edi+16]
	sub eax, 1
	mov DWORD PTR [edi+64], eax
	add eax, 7
	shr eax, 3
	mov DWORD PTR [edi+60], eax
	mov eax, DWORD PTR [edi+64]
	cmp eax, 2049
	sbb ecx, ecx
	and ecx, -64
	add ecx, 128
	mov DWORD PTR [edi+52], ecx
236:
	jmp 231f
230:
	mov eax, DWORD PTR [edi+16]
	sub eax, 0
	mov DWORD PTR [edi+64], eax
	add eax, 7
	shr eax, 3
	mov DWORD PTR [edi+60], eax
	mov eax, DWORD PTR [edi+64]
	cmp eax, 2049
	sbb ecx, ecx
	and ecx, -64
	add ecx, 128
	mov DWORD PTR [edi+52], ecx
	mov eax, 1
	mov DWORD PTR [edi+52], eax
231:
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 9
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
237:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 237b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_prepare_wide}
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 14
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
238:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 238b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 14
	add eax, edi
	add eax, 3336
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 15
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 15
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 11
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
239:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 239b
	mov edi, DWORD PTR [esp+68]
	mov eax, 0
	mov DWORD PTR [edi+56], eax
240:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 11
	add esi, edi
	add esi, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add esi, ecx
	mov ebx, 0
241:
	sub esi, 4
	mov eax, DWORD PTR [esi]
	mov edx, eax
	and edx, 1
	shr eax, 1
	ror ebx, 1
	or eax, ebx
	mov DWORD PTR [esi], eax
	mov ebx, edx
	sub ecx, 4
	jne 241b
	mov eax, DWORD PTR [edi+56]
	add eax, 1
	mov DWORD PTR [edi+56], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 11
	add eax, edi
	add eax, 3336
	mov eax, DWORD PTR [eax]
	and eax, 1
	je 240b
	mov eax, 0
	mov DWORD PTR [edi+68], eax
242:
	mov eax, DWORD PTR [esp+52]
	sub eax, DWORD PTR [edi+28]
	cmp eax, DWORD PTR [edi+60]
	jb 243f
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 13
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
245:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 245b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+12]
	add esi, DWORD PTR [edi+28]
	mov ecx, DWORD PTR [edi+60]
	add esi, ecx
	sub esi, 1
246:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 246b
	mov eax, DWORD PTR [edi+60]
	add eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+28], eax
	mov ecx, DWORD PTR [edi+64]
	sub ecx, 1
	mov edx, ecx
	shr edx, 5
	add edx, edx
	add edx, edx
	and ecx, 31
	add ecx, 1
	mov eax, 0
247:
	add eax, eax
	add eax, 1
	sub ecx, 1
	jne 247b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 32
	imul ebx, ecx, 13
	add ebx, edi
	add ebx, 3336
	add ebx, edx
	mov ecx, DWORD PTR [ebx]
	and ecx, eax
	mov DWORD PTR [ebx], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 14
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 13
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
248:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 248b
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 13
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 15
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
249:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 249b
	mov edi, DWORD PTR [esp+68]
	and ecx, DWORD PTR [edi+12]
	test ecx, ecx
	je 250f
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 13
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
251:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 251b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 11
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 8
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
252:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 252b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_window_wide}
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 6
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 3
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
253:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 253b
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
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
	imul eax, edx, 6
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
254:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 254b
	mov edi, DWORD PTR [esp+68]
	or ecx, ebx
	xor ecx, -1
	mov DWORD PTR [edi+72], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 6
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 15
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
255:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 255b
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 15
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 6
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
256:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 256b
	mov edi, DWORD PTR [esp+68]
	or ecx, ebx
	xor ecx, -1
	or ecx, DWORD PTR [edi+72]
	mov DWORD PTR [edi+72], ecx
	mov eax, DWORD PTR [edi+56]
	sub eax, 1
	mov DWORD PTR [edi+76], eax
	je 257f
258:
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
	imul eax, edx, 6
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 6
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 6
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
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
	imul eax, edx, 6
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 6
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 6
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 15
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
259:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 259b
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 15
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 6
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
260:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 260b
	mov edi, DWORD PTR [esp+68]
	or ecx, ebx
	xor ecx, -1
	or ecx, DWORD PTR [edi+72]
	mov DWORD PTR [edi+72], ecx
	mov eax, DWORD PTR [edi+76]
	sub eax, 1
	mov DWORD PTR [edi+76], eax
	jne 258b
257:
	mov ecx, DWORD PTR [edi+72]
	test ecx, ecx
	je 261f
	mov eax, DWORD PTR [edi+52]
	sub eax, 1
	mov DWORD PTR [edi+52], eax
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [edi+68], eax
	jmp 262f
261:
	mov eax, 2
	mov DWORD PTR [edi+68], eax
262:
250:
	jmp 244f
243:
	mov eax, 3
	mov DWORD PTR [edi+68], eax
244:
	mov eax, DWORD PTR [edi+68]
	cmp eax, 0
	je 242b
	mov eax, DWORD PTR [edi+68]
	cmp eax, 1
	je 263f
	mov ecx, 0
	cmp ecx, 0
	jmp 264f
263:
	mov ecx, DWORD PTR [edi+84]
	add ecx, 1
	mov DWORD PTR [edi+84], ecx
	cmp ecx, 3
264:
	jne 229b
	cmp eax, 1
	je 265f
	cmp eax, 2
	je 267f
	mov ecx, 0
	mov DWORD PTR [edi+8], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
269:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 269b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
270:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 270b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	mov eax, 0
	mov ecx, DWORD PTR [edi+24]
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov eax, 0
	jmp 268f
267:
	mov ecx, 0
	mov DWORD PTR [edi+8], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
271:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 271b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
272:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 272b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	mov eax, DWORD PTR [edi+28]
	mov ecx, DWORD PTR [edi+24]
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov eax, 2
268:
	jmp 266f
265:
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 9
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 19
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
273:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 273b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov DWORD PTR [edi+8], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
274:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 274b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
275:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 275b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	mov eax, DWORD PTR [edi+28]
	mov ecx, DWORD PTR [edi+24]
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov eax, 1
266:
	jmp 228f
227:
	mov ecx, 0
	mov DWORD PTR [edi+8], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
276:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 276b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
277:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 277b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	mov eax, DWORD PTR [edi+28]
	mov ecx, DWORD PTR [edi+24]
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov eax, 2
228:
	jmp 224f
223:
	mov ecx, 0
	mov DWORD PTR [edi+8], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
278:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 278b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
279:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 279b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	mov eax, DWORD PTR [edi+28]
	mov ecx, DWORD PTR [edi+24]
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov eax, 2
224:
	jmp 220f
219:
	mov ecx, 0
	mov DWORD PTR [edi+8], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
280:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 280b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
281:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 281b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	mov eax, DWORD PTR [edi+28]
	mov ecx, DWORD PTR [edi+24]
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov eax, 2
220:
	jmp 216f
215:
	mov ecx, 0
	mov DWORD PTR [edi+8], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
282:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 282b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
283:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 283b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	mov eax, DWORD PTR [edi+28]
	mov ecx, DWORD PTR [edi+24]
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov eax, 2
216:
	jmp 21f
20:
	mov ecx, 0
	mov DWORD PTR [edi+8], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
284:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 284b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
285:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 285b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	mov eax, 0
	mov ecx, DWORD PTR [edi+24]
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov eax, 0
21:
	lea esp, [esp+76]
	mov ebx, DWORD PTR [edi+32]
	mov ebp, DWORD PTR [edi+36]
	mov esi, DWORD PTR [edi+40]
	mov edi, DWORD PTR [edi+44]
	ret
	.p2align 6
