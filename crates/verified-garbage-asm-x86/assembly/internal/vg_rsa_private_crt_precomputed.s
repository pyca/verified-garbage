// The functions of `src/internal/vg_rsa_private_crt_precomputed.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_private_crt_precomputed:
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [eax+32], ebx
	mov DWORD PTR [eax+36], ebp
	mov DWORD PTR [eax+40], esi
	mov DWORD PTR [eax+44], edi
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
	mov eax, 0
22:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 22b
	jmp 21f
20:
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
	add ecx, ecx
	mov eax, 0
23:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 23b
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
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 24b
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 15
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	mov eax, 0
25:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 25b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 15
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	add esi, ecx
	sub esi, 1
26:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 26b
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 10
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
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
	add esi, ecx
	sub esi, 1
28:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 28b
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 11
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
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+36]
	mov ecx, DWORD PTR [esp+40]
	add esi, ecx
	sub esi, 1
210:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 210b
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 12
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
211:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 211b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+48]
	add esi, ecx
	sub esi, 1
212:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 212b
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
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+52]
	mov ecx, DWORD PTR [esp+56]
	add esi, ecx
	sub esi, 1
214:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 214b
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
	add ecx, ecx
	mov eax, 0
215:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 215b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+60]
	mov ecx, DWORD PTR [esp+64]
	add esi, ecx
	sub esi, 1
216:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 216b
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
	imul eax, edx, 9
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
217:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 217b
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+8], ecx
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
	imul eax, edx, 10
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
218:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 218b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+8]
	and eax, ecx
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [edi+20], eax
	mov eax, 2
	mov DWORD PTR [edi+24], eax
219:
	mov eax, DWORD PTR [edi+16]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, 1
	cmp eax, edx
	jb 220f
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
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
222:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 222b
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
	imul ebx, eax, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
223:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 223b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 12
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
224:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 224b
	mov edi, DWORD PTR [esp+68]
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
225:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 225b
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
226:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 226b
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
227:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 227b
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
228:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 228b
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
229:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 229b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	shr edx, 3
	mov eax, edx
	sub eax, 2
	sbb eax, eax
	and eax, 1
	add edx, eax
	add edx, edx
	add edx, edx
	add edx, edx
	mov eax, DWORD PTR [edi+24]
	and eax, 1
	sub eax, 1
	xor eax, -1
	and edx, eax
	mov esi, DWORD PTR [esp+76]
	add esi, edx
	mov edx, DWORD PTR [edi+16]
	add edx, 7
	shr edx, 3
	mov eax, edx
	sub eax, 2
	sbb eax, eax
	and eax, 1
	add edx, eax
	add edx, edx
	add edx, edx
	add edx, edx
	mov ecx, edx
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 4
	add ebx, edi
	add ebx, 3336
230:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx], eax
	add esi, 4
	add ebx, 4
	sub ecx, 4
	jne 230b
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	sub esi, edx
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	je 231f
232:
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
	mov DWORD PTR [edi], eax
233:
	cmp edx, 32
	jae 234f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 235f
234:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
235:
	cmp edx, 0
	jne 236f
	jmp 237f
236:
	mov DWORD PTR [edi], eax
237:
	jne 233b
	mov ecx, eax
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
	mov DWORD PTR [edi], eax
238:
	cmp edx, 32
	jae 239f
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
	jmp 240f
239:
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
240:
	cmp edx, 0
	jne 241f
	jmp 242f
241:
	mov DWORD PTR [edi], eax
242:
	jne 238b
	mov ecx, eax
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
243:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 243b
	and edi, 15
	jne 244f
	jmp 245f
244:
246:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 246b
245:
	mov edi, DWORD PTR [esp+68]
	sub esi, 1
	jne 232b
231:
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
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 3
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
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 6
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 20
	add ebx, edi
	add ebx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
247:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 247b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 5
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 20
	add ebx, edi
	add ebx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add ebx, eax
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
248:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 248b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 5
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 7
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
249:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 249b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 20
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add esi, edx
	add esi, edx
250:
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
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 7
	add edx, edi
	add edx, 3336
	mov ebx, esi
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
	mov esi, ebx
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 20
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	cmp esi, edx
	jne 250b
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	add esi, esi
252:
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
	imul eax, edx, 6
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 8
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add eax, edx
	sub eax, 4
	mov eax, DWORD PTR [eax]
	shr eax, 28
	mov DWORD PTR [edi+4], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
253:
	mov eax, DWORD PTR [ebx]
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, ecx
	mov ecx, DWORD PTR [ebx]
	shr ecx, 28
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 253b
	mov eax, DWORD PTR [edi+4]
	add eax, 16
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 20
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
254:
	mov eax, DWORD PTR [edi+4]
	xor eax, 16
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+4]
	sub eax, 1
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 7
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
255:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 255b
	and edi, 15
	jne 256f
	jmp 257f
256:
258:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 258b
257:
	mov edi, DWORD PTR [esp+68]
	mov ebx, DWORD PTR [esp+8]
	add ebx, 7
	and ebx, -8
	add ebx, ebx
	add ebx, 32
	imul eax, ebx, 20
	add eax, edi
	add eax, 3336
	mov ebx, DWORD PTR [esp+8]
	add ebx, 7
	and ebx, -8
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	cmp edx, eax
	jne 254b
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
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	sub esi, 1
	jne 252b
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
	imul eax, edx, 3
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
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
	add ecx, ecx
	mov eax, 0
259:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 259b
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 6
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
260:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 260b
	mov edi, DWORD PTR [esp+68]
	jmp 221f
220:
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
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
261:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 261b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 12
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 8
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
262:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 262b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 3
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	and ecx, -16
	shr ecx, 1
	mov eax, 0
263:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 263b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 7
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	and ecx, -16
	shr ecx, 1
	mov eax, 0
264:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 264b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul esi, edx, 3
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov ecx, 0
265:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 265b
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
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 7
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
266:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 266b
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
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 4
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	and ecx, -16
	shr ecx, 1
	mov eax, 0
267:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 267b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	shr edx, 3
	mov eax, edx
	sub eax, 2
	sbb eax, eax
	and eax, 1
	add edx, eax
	add edx, edx
	add edx, edx
	add edx, edx
	mov eax, DWORD PTR [edi+24]
	and eax, 1
	sub eax, 1
	xor eax, -1
	and edx, eax
	mov esi, DWORD PTR [esp+76]
	add esi, edx
	mov edx, DWORD PTR [edi+16]
	add edx, 7
	shr edx, 3
	mov eax, edx
	sub eax, 2
	sbb eax, eax
	and eax, 1
	add edx, eax
	add edx, edx
	add edx, edx
	add edx, edx
	mov ecx, edx
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 4
	add ebx, edi
	add ebx, 3336
268:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx], eax
	add esi, 4
	add ebx, 4
	sub ecx, 4
	jne 268b
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	add esi, 8
	and esi, -16
	shr esi, 1
	sub esi, edx
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	je 269f
270:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ecx, edx, 4
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
271:
	cmp edx, 32
	jae 272f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 273f
272:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
273:
	cmp edx, 0
	jne 274f
	jmp 275f
274:
	mov DWORD PTR [edi], eax
275:
	jne 271b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add eax, edx
	mov edx, 0
	sub edx, ecx
	mov DWORD PTR [eax], edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul eax, edx, 4
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
276:
	cmp edx, 32
	jae 277f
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
	jmp 278f
277:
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
278:
	cmp edx, 0
	jne 279f
	jmp 280f
279:
	mov DWORD PTR [edi], eax
280:
	jne 276b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [ebx]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	mov ecx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	mov edx, edi
	add edx, 3336
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 4
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
281:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 281b
	and edi, 15
	jne 282f
	jmp 283f
282:
284:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 284b
283:
	mov edi, DWORD PTR [esp+68]
	sub esi, 1
	jne 270b
269:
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
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
285:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 285b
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
	add eax, 8
	and eax, -16
	shr eax, 1
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 6
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
286:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 286b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 3
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ecx, edx, 6
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
287:
	cmp edx, 32
	jae 288f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 289f
288:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
289:
	cmp edx, 0
	jne 290f
	jmp 291f
290:
	mov DWORD PTR [edi], eax
291:
	jne 287b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add eax, edx
	mov edx, 0
	sub edx, ecx
	mov DWORD PTR [eax], edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul eax, edx, 5
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
292:
	cmp edx, 32
	jae 293f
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
	jmp 294f
293:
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
294:
	cmp edx, 0
	jne 295f
	jmp 296f
295:
	mov DWORD PTR [edi], eax
296:
	jne 292b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [ebx]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	mov ecx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	mov edx, edi
	add edx, 3336
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
297:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 297b
	and edi, 15
	jne 298f
	jmp 299f
298:
2100:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2100b
299:
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 3
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 6
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 20
	add ebx, edi
	add ebx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2101:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2101b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 5
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 20
	add ebx, edi
	add ebx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add ebx, eax
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2102:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2102b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 5
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 7
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2103:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2103b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 20
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add esi, edx
	add esi, edx
2104:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 7
	add edx, edi
	add edx, 3336
	mov ebx, esi
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2105:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2105b
	mov edi, DWORD PTR [esp+68]
	mov esi, ebx
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 20
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	add edx, eax
	cmp esi, edx
	jne 2104b
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	add esi, 8
	and esi, -16
	shr esi, 1
	add esi, esi
2106:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	add edx, 8
	and edx, -16
	shr edx, 1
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
	add edx, 8
	and edx, -16
	shr edx, 1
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
	add edx, 8
	and edx, -16
	shr edx, 1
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
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul eax, edx, 8
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add eax, edx
	sub eax, 4
	mov eax, DWORD PTR [eax]
	shr eax, 28
	mov DWORD PTR [edi+4], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov ecx, 0
2107:
	mov eax, DWORD PTR [ebx]
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, ecx
	mov ecx, DWORD PTR [ebx]
	shr ecx, 28
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 2107b
	mov eax, DWORD PTR [edi+4]
	add eax, 16
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 20
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
2108:
	mov eax, DWORD PTR [edi+4]
	xor eax, 16
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+4]
	sub eax, 1
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 7
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
2109:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2109b
	and edi, 15
	jne 2110f
	jmp 2111f
2110:
2112:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2112b
2111:
	mov edi, DWORD PTR [esp+68]
	mov ebx, DWORD PTR [esp+8]
	add ebx, 7
	and ebx, -8
	add ebx, ebx
	add ebx, 32
	imul eax, ebx, 20
	add eax, edi
	add eax, 3336
	mov ebx, DWORD PTR [esp+8]
	add ebx, 7
	and ebx, -8
	add ebx, 8
	and ebx, -16
	shr ebx, 1
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	add eax, ebx
	cmp edx, eax
	jne 2108b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	sub esi, 1
	jne 2106b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 3
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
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
	add ecx, ecx
	mov eax, 0
2113:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2113b
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 6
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
	add edi, 8
	and edi, -16
	shr edi, 1
2114:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2114b
	mov edi, DWORD PTR [esp+68]
221:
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
	imul ebx, eax, 18
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2115:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2115b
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
	imul ebx, eax, 10
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2116:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2116b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 18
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
2117:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2117b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 12
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 18
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2118:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2118b
	mov edi, DWORD PTR [esp+68]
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
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2119:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2119b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 18
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 13
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2120:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2120b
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
	imul ebx, eax, 18
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, edi
2121:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2121b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 17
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
	add edi, edi
2122:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2122b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 18
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 17
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, edi
2123:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2123b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov DWORD PTR [edi+16], ecx
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [edi+24]
	sub eax, 1
	mov DWORD PTR [edi+24], eax
	jne 219b
	mov eax, DWORD PTR [edi+16]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, 1
	cmp eax, edx
	jb 2124f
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
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2126:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2126b
	mov edi, DWORD PTR [esp+68]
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
2127:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2127b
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
2128:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2128b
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
2129:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 2129b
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
2130:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2130b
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
2131:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2131b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	shr edx, 3
	mov eax, edx
	sub eax, 2
	sbb eax, eax
	and eax, 1
	add edx, eax
	add edx, edx
	add edx, edx
	add edx, edx
	mov eax, DWORD PTR [edi+24]
	and eax, 1
	sub eax, 1
	xor eax, -1
	and edx, eax
	mov esi, DWORD PTR [esp+76]
	add esi, edx
	mov edx, DWORD PTR [edi+16]
	add edx, 7
	shr edx, 3
	mov eax, edx
	sub eax, 2
	sbb eax, eax
	and eax, 1
	add edx, eax
	add edx, edx
	add edx, edx
	add edx, edx
	mov ecx, edx
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 4
	add ebx, edi
	add ebx, 3336
2132:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx], eax
	add esi, 4
	add ebx, 4
	sub ecx, 4
	jne 2132b
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	sub esi, edx
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	je 2133f
2134:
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
	mov DWORD PTR [edi], eax
2135:
	cmp edx, 32
	jae 2136f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 2137f
2136:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
2137:
	cmp edx, 0
	jne 2138f
	jmp 2139f
2138:
	mov DWORD PTR [edi], eax
2139:
	jne 2135b
	mov ecx, eax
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
	mov DWORD PTR [edi], eax
2140:
	cmp edx, 32
	jae 2141f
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
	jmp 2142f
2141:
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
2142:
	cmp edx, 0
	jne 2143f
	jmp 2144f
2143:
	mov DWORD PTR [edi], eax
2144:
	jne 2140b
	mov ecx, eax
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
2145:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2145b
	and edi, 15
	jne 2146f
	jmp 2147f
2146:
2148:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2148b
2147:
	mov edi, DWORD PTR [esp+68]
	sub esi, 1
	jne 2134b
2133:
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
	imul ebx, eax, 6
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2149:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2149b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 17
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
2150:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2150b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 14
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
2151:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2151b
	mov edi, DWORD PTR [esp+68]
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
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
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
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 3
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 6
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ecx, edx, 5
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 7
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2152:
	cmp edx, 32
	jae 2153f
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
	jmp 2154f
2153:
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
2154:
	cmp edx, 0
	jne 2155f
	jmp 2156f
2155:
	mov DWORD PTR [edi], eax
2156:
	jne 2152b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 3336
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
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2157:
	cmp edx, 32
	jae 2158f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 2159f
2158:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
2159:
	cmp edx, 0
	jne 2160f
	jmp 2161f
2160:
	mov DWORD PTR [edi], eax
2161:
	jne 2157b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov ecx, DWORD PTR [edi+12]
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
	imul ebx, eax, 7
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2162:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2162b
	mov edi, DWORD PTR [esp+68]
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
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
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
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	jmp 2125f
2124:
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
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2163:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2163b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 3
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	and ecx, -16
	shr ecx, 1
	mov eax, 0
2164:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2164b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 7
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	and ecx, -16
	shr ecx, 1
	mov eax, 0
2165:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2165b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul esi, edx, 3
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov ecx, 0
2166:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [edi]
	sbb ecx, ecx
	add esi, 4
	add edi, 4
	sub edx, 4
	jne 2166b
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
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 7
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2167:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2167b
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
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 4
	add edx, edi
	add edx, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	and ecx, -16
	shr ecx, 1
	mov eax, 0
2168:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2168b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	shr edx, 3
	mov eax, edx
	sub eax, 2
	sbb eax, eax
	and eax, 1
	add edx, eax
	add edx, edx
	add edx, edx
	add edx, edx
	mov eax, DWORD PTR [edi+24]
	and eax, 1
	sub eax, 1
	xor eax, -1
	and edx, eax
	mov esi, DWORD PTR [esp+76]
	add esi, edx
	mov edx, DWORD PTR [edi+16]
	add edx, 7
	shr edx, 3
	mov eax, edx
	sub eax, 2
	sbb eax, eax
	and eax, 1
	add edx, eax
	add edx, edx
	add edx, edx
	add edx, edx
	mov ecx, edx
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 4
	add ebx, edi
	add ebx, 3336
2169:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx], eax
	add esi, 4
	add ebx, 4
	sub ecx, 4
	jne 2169b
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	add esi, 8
	and esi, -16
	shr esi, 1
	sub esi, edx
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	je 2170f
2171:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ecx, edx, 4
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2172:
	cmp edx, 32
	jae 2173f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 2174f
2173:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
2174:
	cmp edx, 0
	jne 2175f
	jmp 2176f
2175:
	mov DWORD PTR [edi], eax
2176:
	jne 2172b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add eax, edx
	mov edx, 0
	sub edx, ecx
	mov DWORD PTR [eax], edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul eax, edx, 4
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2177:
	cmp edx, 32
	jae 2178f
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
	jmp 2179f
2178:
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
2179:
	cmp edx, 0
	jne 2180f
	jmp 2181f
2180:
	mov DWORD PTR [edi], eax
2181:
	jne 2177b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [ebx]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	mov ecx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	mov edx, edi
	add edx, 3336
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 4
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
2182:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2182b
	and edi, 15
	jne 2183f
	jmp 2184f
2183:
2185:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2185b
2184:
	mov edi, DWORD PTR [esp+68]
	sub esi, 1
	jne 2171b
2170:
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 14
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2186:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2186b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 14
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 6
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2187:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2187b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 3
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ecx, edx, 6
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2188:
	cmp edx, 32
	jae 2189f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 2190f
2189:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
2190:
	cmp edx, 0
	jne 2191f
	jmp 2192f
2191:
	mov DWORD PTR [edi], eax
2192:
	jne 2188b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add eax, edx
	mov edx, 0
	sub edx, ecx
	mov DWORD PTR [eax], edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul eax, edx, 5
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2193:
	cmp edx, 32
	jae 2194f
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
	jmp 2195f
2194:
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
2195:
	cmp edx, 0
	jne 2196f
	jmp 2197f
2196:
	mov DWORD PTR [edi], eax
2197:
	jne 2193b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [ebx]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	mov ecx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	mov edx, edi
	add edx, 3336
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
2198:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2198b
	and edi, 15
	jne 2199f
	jmp 2200f
2199:
2201:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2201b
2200:
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 17
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2202:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2202b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 17
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 6
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2203:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2203b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 3
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ecx, edx, 6
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2204:
	cmp edx, 32
	jae 2205f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 2206f
2205:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
2206:
	cmp edx, 0
	jne 2207f
	jmp 2208f
2207:
	mov DWORD PTR [edi], eax
2208:
	jne 2204b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add eax, edx
	mov edx, 0
	sub edx, ecx
	mov DWORD PTR [eax], edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul eax, edx, 5
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2209:
	cmp edx, 32
	jae 2210f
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
	jmp 2211f
2210:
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
2211:
	cmp edx, 0
	jne 2212f
	jmp 2213f
2212:
	mov DWORD PTR [edi], eax
2213:
	jne 2209b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [ebx]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	mov ecx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	mov edx, edi
	add edx, 3336
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
2214:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2214b
	and edi, 15
	jne 2215f
	jmp 2216f
2215:
2217:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2217b
2216:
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
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 6
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2218:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2218b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ebx, edx, 6
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ecx, edx, 5
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul eax, edx, 7
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2219:
	cmp edx, 32
	jae 2220f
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
	jmp 2221f
2220:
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
2221:
	cmp edx, 0
	jne 2222f
	jmp 2223f
2222:
	mov DWORD PTR [edi], eax
2223:
	jne 2219b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	add edx, edx
	add edx, 32
	mov eax, edi
	add eax, 3336
	add eax, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2224:
	cmp edx, 32
	jae 2225f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 2226f
2225:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
2226:
	cmp edx, 0
	jne 2227f
	jmp 2228f
2227:
	mov DWORD PTR [edi], eax
2228:
	jne 2224b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
	mov ecx, DWORD PTR [edi+12]
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	mov edx, edi
	add edx, 3336
	add edx, eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul ebx, eax, 7
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2229:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2229b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	add edx, 8
	and edx, -16
	shr edx, 1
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
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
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
	add ecx, ecx
	mov eax, 0
2230:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2230b
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	and eax, -16
	shr eax, 1
	add eax, eax
	add eax, 32
	imul edx, eax, 6
	add edx, edi
	add edx, 3336
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul ebx, eax, 7
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 8
	and edi, -16
	shr edi, 1
2231:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2231b
	mov edi, DWORD PTR [esp+68]
2125:
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 32
	imul edx, eax, 11
	add edx, edi
	add edx, 3336
	mov ebx, edi
	add ebx, 2312
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2232:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2232b
	mov edi, DWORD PTR [esp+68]
	mov edx, edi
	add edx, 256
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 4
	mov eax, 0
2233:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2233b
	mov ebx, edi
	add ebx, 256
2234:
	mov eax, DWORD PTR [ebx+2056]
	mov DWORD PTR [edi+48], eax
	mov eax, 0
	mov DWORD PTR [edi+52], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ecx, edx, 7
	add ecx, edi
	add ecx, 3336
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
2235:
	mov eax, DWORD PTR [edi+48]
	mov edx, DWORD PTR [ecx]
	mul edx
	add eax, DWORD PTR [ebx]
	adc edx, 0
	add eax, DWORD PTR [edi+52]
	adc edx, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [edi+52], edx
	add ecx, 4
	add ebx, 4
	sub esi, 4
	jne 2235b
	mov eax, DWORD PTR [edi+52]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	sub ebx, eax
	add ebx, 4
	add eax, edi
	add eax, 256
	cmp ebx, eax
	jne 2234b
	mov ebx, edi
	add ebx, 256
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ecx, edx, 17
	add ecx, edi
	add ecx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 19
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edi], eax
2236:
	cmp edx, 32
	jae 2237f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 2238f
2237:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
2238:
	cmp edx, 0
	jne 2239f
	jmp 2240f
2239:
	mov DWORD PTR [edi], eax
2240:
	jne 2236b
	mov ecx, eax
	mov edi, DWORD PTR [esp+68]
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
2241:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub edx, 4
	jne 2241b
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
2242:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2242b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
21:
	mov ebx, DWORD PTR [edi+32]
	mov ebp, DWORD PTR [edi+36]
	mov esi, DWORD PTR [edi+40]
	mov edi, DWORD PTR [edi+44]
	ret
	.p2align 6
