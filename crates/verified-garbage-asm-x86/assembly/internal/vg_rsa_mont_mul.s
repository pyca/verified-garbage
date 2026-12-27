// The functions of `src/internal/vg_rsa_mont_mul.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_mont_mul:
	push ebx
	push esi
	push edi
	push ebp
	mov edi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esp+36]
	add eax, eax
	add eax, eax
	add eax, eax
	add edi, eax
	mov edi, DWORD PTR [edi+64]
	mov edx, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esp+28]
	add eax, eax
	add eax, eax
	add eax, eax
	add edx, eax
	mov edx, DWORD PTR [edx+64]
	mov ebx, DWORD PTR [esp+20]
	mov esi, DWORD PTR [ebx+64]
	mov ecx, DWORD PTR [ebx+80]
	add ebx, 56
	mov eax, DWORD PTR [esp+32]
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [esp+20]
	mov eax, DWORD PTR [eax+64]
	push eax
	push ebx
	push ecx
	push edx
	push esi
	push edi
	push eax
	mov eax, ebx
	sub eax, 8
	mov eax, DWORD PTR [eax]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esp+24], eax
	lea esp, [esp-12]
	stmxcsr DWORD PTR [esp+4]
	mov eax, 8127
	mov DWORD PTR [esp], eax
	ldmxcsr DWORD PTR [esp]
	lfence
	mov ebx, DWORD PTR [esp+28]
	add ebx, 24
	mov eax, DWORD PTR [esp+36]
	add ebx, eax
	add ebx, eax
	mov esi, DWORD PTR [esp+12]
	mov edi, DWORD PTR [esp+36]
20:
	mov eax, DWORD PTR [esi]
	sub ebx, 4
	mov DWORD PTR [ebx], eax
	add esi, 4
	sub edi, 4
	jne 20b
	mov ebx, DWORD PTR [esp+28]
	mov eax, 0
	mov DWORD PTR [ebx+16], eax
	mov DWORD PTR [ebx+20], eax
	mov ecx, 0
	pxor xmm6, xmm6
	mov eax, DWORD PTR [esp+12]
	mov ebx, DWORD PTR [esp+16]
	cmp eax, ebx
	je 21f
23:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	mov edx, ecx
	add edx, 4
	mov esi, DWORD PTR [esp+28]
	add esi, 24
	mov eax, DWORD PTR [esp+36]
	add esi, eax
	add esi, eax
	sub esi, edx
	mov edi, DWORD PTR [esp+16]
	cmp edx, 32
	jae 24f
	jmp 25f
24:
26:
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu xmm3, XMMWORD PTR [edi+16]
	pshufd xmm7, xmm5, 49
	pmuludq xmm5, xmm3
	psrlq xmm3, 32
	pmuludq xmm7, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
	add esi, 32
	add edi, 32
	sub edx, 32
	cmp edx, 32
	jae 26b
25:
	cmp edx, 16
	jb 27f
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	add esi, 16
	add edi, 16
	sub edx, 16
27:
	cmp edx, 8
	jae 28f
	jmp 29f
28:
	movq xmm5, QWORD PTR [esi]
	movq xmm3, QWORD PTR [edi]
	punpckldq xmm5, xmm5
	punpckldq xmm3, xmm3
	pmuludq xmm5, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	add esi, 8
	add edi, 8
	sub edx, 8
29:
	cmp edx, 4
	jae 210f
	jmp 211f
210:
	mov eax, DWORD PTR [esi]
	movd xmm7, eax
	mov eax, DWORD PTR [edi]
	movd xmm3, eax
	pmuludq xmm7, xmm3
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
211:
	mov edx, ecx
	sub edx, 8
	jae 212f
	mov edx, 0
212:
	mov esi, DWORD PTR [esp+28]
	add esi, 32
	mov eax, DWORD PTR [esp+36]
	add esi, eax
	sub esi, ecx
	mov edi, DWORD PTR [esp+20]
	add edi, 12
	cmp edx, 32
	jae 213f
	jmp 214f
213:
215:
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu xmm3, XMMWORD PTR [edi+16]
	pshufd xmm7, xmm5, 49
	pmuludq xmm5, xmm3
	psrlq xmm3, 32
	pmuludq xmm7, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
	add esi, 32
	add edi, 32
	sub edx, 32
	cmp edx, 32
	jae 215b
214:
	cmp edx, 16
	jb 216f
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	add esi, 16
	add edi, 16
	sub edx, 16
216:
	cmp edx, 8
	jae 217f
	jmp 218f
217:
	movq xmm5, QWORD PTR [esi]
	movq xmm3, QWORD PTR [edi]
	punpckldq xmm5, xmm5
	punpckldq xmm3, xmm3
	pmuludq xmm5, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	add esi, 8
	add edi, 8
	sub edx, 8
218:
	cmp edx, 4
	jae 219f
	jmp 220f
219:
	mov eax, DWORD PTR [esi]
	movd xmm7, eax
	mov eax, DWORD PTR [edi]
	movd xmm3, eax
	pmuludq xmm7, xmm3
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
220:
	mov eax, DWORD PTR [esp+36]
	cmp eax, 12
	mov eax, DWORD PTR [esp+20]
	jae 221f
	mov eax, DWORD PTR [eax+4]
	movd xmm4, eax
	jmp 222f
221:
	movq xmm4, QWORD PTR [eax+4]
	punpckldq xmm4, xmm4
222:
	movdqa xmm2, xmm6
	pmuludq xmm2, xmm4
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	movdqa xmm2, xmm0
	psrldq xmm2, 8
	paddq xmm0, xmm2
	movdqa xmm2, xmm1
	psrldq xmm2, 8
	paddq xmm1, xmm2
	mov ebx, DWORD PTR [esp+28]
	movq QWORD PTR [ebx], xmm0
	movq QWORD PTR [ebx+8], xmm1
	mov eax, DWORD PTR [ebx]
	add eax, DWORD PTR [ebx+16]
	mov edx, DWORD PTR [ebx+4]
	adc edx, DWORD PTR [ebx+20]
	mov esi, edx
	mov edi, eax
	mov edx, DWORD PTR [esp+32]
	mov edx, DWORD PTR [edx]
	mul edx
	mov edx, DWORD PTR [esp+36]
	add edx, ebx
	sub edx, ecx
	mov DWORD PTR [edx+20], eax
	movd xmm1, eax
	punpcklqdq xmm1, xmm6
	movdqa xmm6, xmm1
	mov edx, DWORD PTR [esp+20]
	mov edx, DWORD PTR [edx]
	mul edx
	add eax, edi
	adc esi, edx
	mov eax, DWORD PTR [ebx+8]
	add eax, edx
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, 0
	mov DWORD PTR [ebx+12], eax
	mov edx, esi
	mov DWORD PTR [ebx+16], edx
	cmp edx, DWORD PTR [ebx+8]
	mov eax, DWORD PTR [ebx+12]
	adc eax, 0
	mov DWORD PTR [ebx+20], eax
	add ecx, 4
	mov eax, DWORD PTR [esp+36]
	cmp ecx, eax
	jne 23b
223:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	mov eax, DWORD PTR [esp+36]
	mov edx, eax
	add edx, eax
	sub edx, 4
	sub edx, ecx
	mov esi, DWORD PTR [esp+28]
	add esi, 24
	mov eax, DWORD PTR [esp+36]
	add esi, eax
	mov edi, DWORD PTR [esp+16]
	add edi, ecx
	add edi, 4
	sub edi, eax
	cmp edx, 32
	jae 224f
	jmp 225f
224:
226:
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu xmm3, XMMWORD PTR [edi+16]
	pshufd xmm7, xmm5, 49
	pmuludq xmm5, xmm3
	psrlq xmm3, 32
	pmuludq xmm7, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
	add esi, 32
	add edi, 32
	sub edx, 32
	cmp edx, 32
	jae 226b
225:
	cmp edx, 16
	jb 227f
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	add esi, 16
	add edi, 16
	sub edx, 16
227:
	cmp edx, 8
	jae 228f
	jmp 229f
228:
	movq xmm5, QWORD PTR [esi]
	movq xmm3, QWORD PTR [edi]
	punpckldq xmm5, xmm5
	punpckldq xmm3, xmm3
	pmuludq xmm5, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	add esi, 8
	add edi, 8
	sub edx, 8
229:
	cmp edx, 4
	jae 230f
	jmp 231f
230:
	mov eax, DWORD PTR [esi]
	movd xmm7, eax
	mov eax, DWORD PTR [edi]
	movd xmm3, eax
	pmuludq xmm7, xmm3
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
231:
	mov eax, DWORD PTR [esp+36]
	mov edx, eax
	add edx, eax
	sub edx, 4
	sub edx, ecx
	mov esi, DWORD PTR [esp+28]
	add esi, 24
	mov eax, DWORD PTR [esp+36]
	mov edi, DWORD PTR [esp+20]
	add edi, ecx
	add edi, 4
	sub edi, eax
	cmp edx, 32
	jae 232f
	jmp 233f
232:
234:
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu xmm3, XMMWORD PTR [edi+16]
	pshufd xmm7, xmm5, 49
	pmuludq xmm5, xmm3
	psrlq xmm3, 32
	pmuludq xmm7, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
	add esi, 32
	add edi, 32
	sub edx, 32
	cmp edx, 32
	jae 234b
233:
	cmp edx, 16
	jb 235f
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	add esi, 16
	add edi, 16
	sub edx, 16
235:
	cmp edx, 8
	jae 236f
	jmp 237f
236:
	movq xmm5, QWORD PTR [esi]
	movq xmm3, QWORD PTR [edi]
	punpckldq xmm5, xmm5
	punpckldq xmm3, xmm3
	pmuludq xmm5, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	add esi, 8
	add edi, 8
	sub edx, 8
237:
	cmp edx, 4
	jae 238f
	jmp 239f
238:
	mov eax, DWORD PTR [esi]
	movd xmm7, eax
	mov eax, DWORD PTR [edi]
	movd xmm3, eax
	pmuludq xmm7, xmm3
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
239:
	movdqa xmm2, xmm0
	psrldq xmm2, 8
	paddq xmm0, xmm2
	movdqa xmm2, xmm1
	psrldq xmm2, 8
	paddq xmm1, xmm2
	mov ebx, DWORD PTR [esp+28]
	movq QWORD PTR [ebx], xmm0
	movq QWORD PTR [ebx+8], xmm1
	mov eax, DWORD PTR [ebx]
	add eax, DWORD PTR [ebx+16]
	mov edx, DWORD PTR [ebx+4]
	adc edx, DWORD PTR [ebx+20]
	mov esi, DWORD PTR [esp+36]
	add esi, esi
	add esi, ebx
	sub esi, ecx
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [ebx+16], edx
	cmp edx, DWORD PTR [ebx+8]
	mov eax, DWORD PTR [ebx+12]
	adc eax, 0
	mov DWORD PTR [ebx+20], eax
	add ecx, 4
	mov eax, DWORD PTR [esp+36]
	add eax, eax
	cmp ecx, eax
	jne 223b
	jmp 22f
21:
240:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	mov ebx, ecx
	add ebx, 4
	shr ebx, 3
	add ebx, ebx
	add ebx, ebx
	mov edx, ebx
	mov esi, DWORD PTR [esp+28]
	add esi, 24
	mov eax, DWORD PTR [esp+36]
	add esi, eax
	add esi, eax
	sub esi, ebx
	mov edi, DWORD PTR [esp+12]
	add edi, ecx
	add edi, 4
	sub edi, ebx
	cmp edx, 32
	jae 241f
	jmp 242f
241:
243:
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu xmm3, XMMWORD PTR [edi+16]
	pshufd xmm7, xmm5, 49
	pmuludq xmm5, xmm3
	psrlq xmm3, 32
	pmuludq xmm7, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
	add esi, 32
	add edi, 32
	sub edx, 32
	cmp edx, 32
	jae 243b
242:
	cmp edx, 16
	jb 244f
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	add esi, 16
	add edi, 16
	sub edx, 16
244:
	cmp edx, 8
	jae 245f
	jmp 246f
245:
	movq xmm5, QWORD PTR [esi]
	movq xmm3, QWORD PTR [edi]
	punpckldq xmm5, xmm5
	punpckldq xmm3, xmm3
	pmuludq xmm5, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	add esi, 8
	add edi, 8
	sub edx, 8
246:
	cmp edx, 4
	jae 247f
	jmp 248f
247:
	mov eax, DWORD PTR [esi]
	movd xmm7, eax
	mov eax, DWORD PTR [edi]
	movd xmm3, eax
	pmuludq xmm7, xmm3
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
248:
	paddq xmm0, xmm0
	paddq xmm1, xmm1
	mov eax, ebx
	add eax, eax
	cmp eax, ecx
	je 249f
	jmp 250f
249:
	mov esi, DWORD PTR [esp+12]
	add esi, ebx
	mov eax, DWORD PTR [esi]
	movd xmm2, eax
	pmuludq xmm2, xmm2
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
250:
	mov edx, ecx
	sub edx, 8
	jae 251f
	mov edx, 0
251:
	mov esi, DWORD PTR [esp+28]
	add esi, 32
	mov eax, DWORD PTR [esp+36]
	add esi, eax
	sub esi, ecx
	mov edi, DWORD PTR [esp+20]
	add edi, 12
	cmp edx, 32
	jae 252f
	jmp 253f
252:
254:
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu xmm3, XMMWORD PTR [edi+16]
	pshufd xmm7, xmm5, 49
	pmuludq xmm5, xmm3
	psrlq xmm3, 32
	pmuludq xmm7, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
	add esi, 32
	add edi, 32
	sub edx, 32
	cmp edx, 32
	jae 254b
253:
	cmp edx, 16
	jb 255f
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	add esi, 16
	add edi, 16
	sub edx, 16
255:
	cmp edx, 8
	jae 256f
	jmp 257f
256:
	movq xmm5, QWORD PTR [esi]
	movq xmm3, QWORD PTR [edi]
	punpckldq xmm5, xmm5
	punpckldq xmm3, xmm3
	pmuludq xmm5, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	add esi, 8
	add edi, 8
	sub edx, 8
257:
	cmp edx, 4
	jae 258f
	jmp 259f
258:
	mov eax, DWORD PTR [esi]
	movd xmm7, eax
	mov eax, DWORD PTR [edi]
	movd xmm3, eax
	pmuludq xmm7, xmm3
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
259:
	mov eax, DWORD PTR [esp+36]
	cmp eax, 12
	mov eax, DWORD PTR [esp+20]
	jae 260f
	mov eax, DWORD PTR [eax+4]
	movd xmm4, eax
	jmp 261f
260:
	movq xmm4, QWORD PTR [eax+4]
	punpckldq xmm4, xmm4
261:
	movdqa xmm2, xmm6
	pmuludq xmm2, xmm4
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	movdqa xmm2, xmm0
	psrldq xmm2, 8
	paddq xmm0, xmm2
	movdqa xmm2, xmm1
	psrldq xmm2, 8
	paddq xmm1, xmm2
	mov ebx, DWORD PTR [esp+28]
	movq QWORD PTR [ebx], xmm0
	movq QWORD PTR [ebx+8], xmm1
	mov eax, DWORD PTR [ebx]
	add eax, DWORD PTR [ebx+16]
	mov edx, DWORD PTR [ebx+4]
	adc edx, DWORD PTR [ebx+20]
	mov esi, edx
	mov edi, eax
	mov edx, DWORD PTR [esp+32]
	mov edx, DWORD PTR [edx]
	mul edx
	mov edx, DWORD PTR [esp+36]
	add edx, ebx
	sub edx, ecx
	mov DWORD PTR [edx+20], eax
	movd xmm1, eax
	punpcklqdq xmm1, xmm6
	movdqa xmm6, xmm1
	mov edx, DWORD PTR [esp+20]
	mov edx, DWORD PTR [edx]
	mul edx
	add eax, edi
	adc esi, edx
	mov eax, DWORD PTR [ebx+8]
	add eax, edx
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, 0
	mov DWORD PTR [ebx+12], eax
	mov edx, esi
	mov DWORD PTR [ebx+16], edx
	cmp edx, DWORD PTR [ebx+8]
	mov eax, DWORD PTR [ebx+12]
	adc eax, 0
	mov DWORD PTR [ebx+20], eax
	add ecx, 4
	mov eax, DWORD PTR [esp+36]
	cmp ecx, eax
	jne 240b
262:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	mov ebx, ecx
	add ebx, 4
	shr ebx, 3
	add ebx, ebx
	add ebx, ebx
	mov eax, DWORD PTR [esp+36]
	mov edx, ebx
	add edx, eax
	sub edx, ecx
	sub edx, 4
	mov esi, DWORD PTR [esp+28]
	add esi, 24
	mov eax, DWORD PTR [esp+36]
	add esi, eax
	add esi, eax
	sub esi, ebx
	mov edi, DWORD PTR [esp+12]
	add edi, ecx
	add edi, 4
	sub edi, ebx
	cmp edx, 32
	jae 263f
	jmp 264f
263:
265:
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu xmm3, XMMWORD PTR [edi+16]
	pshufd xmm7, xmm5, 49
	pmuludq xmm5, xmm3
	psrlq xmm3, 32
	pmuludq xmm7, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
	add esi, 32
	add edi, 32
	sub edx, 32
	cmp edx, 32
	jae 265b
264:
	cmp edx, 16
	jb 266f
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	add esi, 16
	add edi, 16
	sub edx, 16
266:
	cmp edx, 8
	jae 267f
	jmp 268f
267:
	movq xmm5, QWORD PTR [esi]
	movq xmm3, QWORD PTR [edi]
	punpckldq xmm5, xmm5
	punpckldq xmm3, xmm3
	pmuludq xmm5, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	add esi, 8
	add edi, 8
	sub edx, 8
268:
	cmp edx, 4
	jae 269f
	jmp 270f
269:
	mov eax, DWORD PTR [esi]
	movd xmm7, eax
	mov eax, DWORD PTR [edi]
	movd xmm3, eax
	pmuludq xmm7, xmm3
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
270:
	paddq xmm0, xmm0
	paddq xmm1, xmm1
	mov eax, ebx
	add eax, eax
	cmp eax, ecx
	je 271f
	jmp 272f
271:
	mov esi, DWORD PTR [esp+12]
	add esi, ebx
	mov eax, DWORD PTR [esi]
	movd xmm2, eax
	pmuludq xmm2, xmm2
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
272:
	mov eax, DWORD PTR [esp+36]
	mov edx, eax
	add edx, eax
	sub edx, 4
	sub edx, ecx
	mov esi, DWORD PTR [esp+28]
	add esi, 24
	mov eax, DWORD PTR [esp+36]
	mov edi, DWORD PTR [esp+20]
	add edi, ecx
	add edi, 4
	sub edi, eax
	cmp edx, 32
	jae 273f
	jmp 274f
273:
275:
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu xmm3, XMMWORD PTR [edi+16]
	pshufd xmm7, xmm5, 49
	pmuludq xmm5, xmm3
	psrlq xmm3, 32
	pmuludq xmm7, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
	add esi, 32
	add edi, 32
	sub edx, 32
	cmp edx, 32
	jae 275b
274:
	cmp edx, 16
	jb 276f
	movdqu xmm2, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [edi]
	pshufd xmm4, xmm2, 49
	pmuludq xmm2, xmm3
	psrlq xmm3, 32
	pmuludq xmm4, xmm3
	paddq xmm0, xmm2
	psrlq xmm2, 32
	paddq xmm1, xmm2
	paddq xmm0, xmm4
	psrlq xmm4, 32
	paddq xmm1, xmm4
	add esi, 16
	add edi, 16
	sub edx, 16
276:
	cmp edx, 8
	jae 277f
	jmp 278f
277:
	movq xmm5, QWORD PTR [esi]
	movq xmm3, QWORD PTR [edi]
	punpckldq xmm5, xmm5
	punpckldq xmm3, xmm3
	pmuludq xmm5, xmm3
	paddq xmm0, xmm5
	psrlq xmm5, 32
	paddq xmm1, xmm5
	add esi, 8
	add edi, 8
	sub edx, 8
278:
	cmp edx, 4
	jae 279f
	jmp 280f
279:
	mov eax, DWORD PTR [esi]
	movd xmm7, eax
	mov eax, DWORD PTR [edi]
	movd xmm3, eax
	pmuludq xmm7, xmm3
	paddq xmm0, xmm7
	psrlq xmm7, 32
	paddq xmm1, xmm7
280:
	movdqa xmm2, xmm0
	psrldq xmm2, 8
	paddq xmm0, xmm2
	movdqa xmm2, xmm1
	psrldq xmm2, 8
	paddq xmm1, xmm2
	mov ebx, DWORD PTR [esp+28]
	movq QWORD PTR [ebx], xmm0
	movq QWORD PTR [ebx+8], xmm1
	mov eax, DWORD PTR [ebx]
	add eax, DWORD PTR [ebx+16]
	mov edx, DWORD PTR [ebx+4]
	adc edx, DWORD PTR [ebx+20]
	mov esi, DWORD PTR [esp+36]
	add esi, esi
	add esi, ebx
	sub esi, ecx
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [ebx+16], edx
	cmp edx, DWORD PTR [ebx+8]
	mov eax, DWORD PTR [ebx+12]
	adc eax, 0
	mov DWORD PTR [ebx+20], eax
	add ecx, 4
	mov eax, DWORD PTR [esp+36]
	add eax, eax
	cmp ecx, eax
	jne 262b
22:
	lfence
	ldmxcsr DWORD PTR [esp+4]
	lea esp, [esp+12]
	mov edi, DWORD PTR [esp+16]
	mov eax, DWORD PTR [esp+24]
	add edi, eax
	mov ebx, edi
	add ebx, 24
	mov esi, DWORD PTR [esp+8]
	mov ecx, 0
281:
	sub edi, 4
	mov eax, DWORD PTR [edi+24]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [esi]
	mov DWORD PTR [ebx], eax
	sbb ecx, ecx
	add esi, 4
	add ebx, 4
	cmp edi, DWORD PTR [esp+16]
	jne 281b
	mov eax, DWORD PTR [esp+16]
	mov eax, DWORD PTR [eax+16]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edi, DWORD PTR [esp+16]
	mov eax, DWORD PTR [esp+24]
	add edi, eax
	mov ebx, edi
	add ebx, 24
	mov esi, DWORD PTR [esp+12]
282:
	sub edi, 4
	mov eax, DWORD PTR [edi+24]
	mov edx, DWORD PTR [ebx]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [esi], eax
	add ebx, 4
	add esi, 4
	cmp edi, DWORD PTR [esp+16]
	jne 282b
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebp, DWORD PTR [esp]
	mov edi, DWORD PTR [esp+4]
	mov esi, DWORD PTR [esp+8]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
