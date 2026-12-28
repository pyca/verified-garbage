// The functions of `src/internal/vg_rsa_keygen_key.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_keygen_key:
	push ebx
	push ebp
	push esi
	push edi
	mov edi, DWORD PTR [esp+84]
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [edi+28], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [edi+32], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [edi+36], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [edi+40], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [edi+44], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [edi+48], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [edi+52], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [edi+60], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [edi+64], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [edi+68], eax
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov edx, edi
	add edx, 160
	imul ecx, ecx, 32
	mov eax, 0
20:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 20b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
21:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 21b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 160
	mov eax, 1
	mov DWORD PTR [ebp], eax
	mov esi, DWORD PTR [esp+36]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+40]
	add ecx, 7
	and ecx, -8
	add ebx, ecx
	sub ebx, 4
	shr ecx, 2
22:
	mov eax, DWORD PTR [esi]
	bswap eax
	mov DWORD PTR [ebx], eax
	add esi, 4
	sub ebx, 4
	sub ecx, 1
	jne 22b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
23:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 23b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov ecx, -1
24:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 24b
	mov edi, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+40]
	add ecx, 7
	and ecx, -8
	add ebx, ecx
	sub ebx, 4
	shr ecx, 2
25:
	mov eax, DWORD PTR [esi]
	bswap eax
	mov DWORD PTR [ebx], eax
	add esi, 4
	sub ebx, 4
	sub ecx, 1
	jne 25b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
26:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 26b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov ecx, -1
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
	mov edi, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+76]
	mov ecx, DWORD PTR [esp+80]
	mov eax, 0
	mov edx, edi
	sub edx, 8
28:
	mov DWORD PTR [edx+88], eax
	add edx, 4
	cmp edx, edi
	jne 28b
	mov ebx, edi
	add ebx, 80
	add esi, ecx
	sub esi, 1
29:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 29b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 27
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
210:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 210b
	mov ebp, edi
	add ebp, 80
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 27
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+80]
	add edi, 7
	and edi, -8
	mov ecx, -1
211:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 211b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 17
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 16
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 212f
	jmp 213f
212:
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
213:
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
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 17
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 16
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 218f
	jmp 219f
218:
220:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 220b
219:
	and edi, 15
	jne 221f
	jmp 222f
221:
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
222:
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 12
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 17
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 224f
	jmp 225f
224:
226:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 226b
225:
	and edi, 15
	jne 227f
	jmp 228f
227:
229:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 229b
228:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 10
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 16
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 15
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 10
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 12
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 230f
	jmp 231f
230:
232:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 232b
231:
	and edx, 15
	jne 233f
	jmp 234f
233:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
234:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 12
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 18
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 10
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 17
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 15
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 10
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 12
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 235f
	jmp 236f
235:
237:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 237b
236:
	and edx, 15
	jne 238f
	jmp 239f
238:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
239:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 12
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 19
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+40]
	add ecx, 7
	and ecx, -8
	mov eax, DWORD PTR [esp+40]
	add eax, 7
	and eax, -8
	add ecx, eax
	add ecx, 8
	mov eax, 0
240:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 240b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
241:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 20
	add eax, edi
	add eax, 160
	mov ecx, ebp
	sub ecx, eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 18
	add eax, edi
	add eax, 160
	add eax, ecx
	mov edx, DWORD PTR [eax]
	mov DWORD PTR [edi+128], edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 19
	add ecx, edi
	add ecx, 160
	mov esi, DWORD PTR [esp+40]
	add esi, 7
	and esi, -8
	mov ebx, 0
242:
	mov eax, DWORD PTR [edi+128]
	mov edx, DWORD PTR [ecx]
	mul edx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	add eax, ebx
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add ecx, 4
	add ebp, 4
	sub esi, 4
	jne 242b
	mov DWORD PTR [ebp], ebx
	mov eax, DWORD PTR [esp+40]
	add eax, 7
	and eax, -8
	sub ebp, eax
	add ebp, 4
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 20
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add eax, edx
	cmp ebp, eax
	jne 241b
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 18
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 29
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 243f
	jmp 244f
243:
245:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 245b
244:
	and edi, 15
	jne 246f
	jmp 247f
246:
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
247:
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 19
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 30
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 249f
	jmp 250f
249:
251:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 251b
250:
	and edi, 15
	jne 252f
	jmp 253f
252:
254:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 254b
253:
	mov edi, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+32]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
255:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 29
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 30
	add eax, edi
	add eax, 160
	or ecx, DWORD PTR [eax]
	and ecx, 1
	xor ecx, 1
	mov DWORD PTR [edi+92], ecx
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 29
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 31
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 256f
	jmp 257f
256:
258:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 258b
257:
	and edi, 15
	jne 259f
	jmp 260f
259:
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
260:
	mov edi, DWORD PTR [esp+84]
	mov ebx, 0
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 31
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add eax, edx
	mov DWORD PTR [eax], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 31
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
262:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 262b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 31
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 29
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 263f
	jmp 264f
263:
265:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 265b
264:
	and edi, 15
	jne 266f
	jmp 267f
266:
268:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 268b
267:
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 30
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 31
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 269f
	jmp 270f
269:
271:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 271b
270:
	and edi, 15
	jne 272f
	jmp 273f
272:
274:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 274b
273:
	mov edi, DWORD PTR [esp+84]
	mov ebx, 0
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 31
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add eax, edx
	mov DWORD PTR [eax], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 31
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
275:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 275b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 31
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 30
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 276f
	jmp 277f
276:
278:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 278b
277:
	and edi, 15
	jne 279f
	jmp 280f
279:
281:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 281b
280:
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 20
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 31
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 282f
	jmp 283f
282:
284:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 284b
283:
	and edi, 15
	jne 285f
	jmp 286f
285:
287:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 287b
286:
	mov edi, DWORD PTR [esp+84]
	mov ebx, 0
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 31
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add eax, edx
	mov DWORD PTR [eax], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 31
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
288:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 288b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 31
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 20
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 289f
	jmp 290f
289:
291:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 291b
290:
	and edi, 15
	jne 292f
	jmp 293f
292:
294:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 294b
293:
	mov edi, DWORD PTR [esp+84]
	sub esi, 1
	cmp esi, 0
	jne 255b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 30
	add eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [edi+92]
	xor eax, 1
	mov DWORD PTR [edi+92], eax
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 29
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 11
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 295f
	jmp 296f
295:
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
296:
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
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 30
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 29
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2101f
	jmp 2102f
2101:
2103:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2103b
2102:
	and edi, 15
	jne 2104f
	jmp 2105f
2104:
2106:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2106b
2105:
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 11
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 30
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2107f
	jmp 2108f
2107:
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
2108:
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
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2113:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2113b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov eax, 3
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 11
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, 1
	sub eax, ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	and eax, DWORD PTR [ebp]
	and eax, 1
	mov DWORD PTR [edi+92], eax
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 11
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 30
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 28
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 2114f
	jmp 2115f
2114:
2116:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2116b
2115:
	and edx, 15
	jne 2117f
	jmp 2118f
2117:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
2118:
	mov edi, DWORD PTR [esp+84]
	mov ecx, DWORD PTR [esp+40]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov edx, edi
	add edx, 160
	imul ecx, ecx, 15
	mov eax, 0
2119:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2119b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 29
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov ecx, -1
2120:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2120b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov ecx, -1
2121:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2121b
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov eax, DWORD PTR [esp+40]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+40]
	add eax, 7
	and eax, -8
	add eax, 8
	mov ebx, edi
	add ebx, 160
	add ebx, eax
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2122f
	jmp 2123f
2122:
2124:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2124b
2123:
	and edi, 15
	jne 2125f
	jmp 2126f
2125:
2127:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2127b
2126:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 2
	add eax, edi
	add eax, 160
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 8
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 9
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, DWORD PTR [esp+40]
	mov ecx, eax
	add ecx, 7
	shr ecx, 3
	mov edx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	sub ecx, edx
	add ecx, 35
	push eax
	push ecx
	push edi
	call {vg_rsa_keygen_inverse}
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2128:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2128b
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 28
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov ecx, -1
2129:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2129b
	mov edi, DWORD PTR [esp+84]
	mov ecx, DWORD PTR [edi+92]
	sub ecx, 1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 15
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 28
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2130f
	jmp 2131f
2130:
2132:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2132b
2131:
	and edi, 15
	jne 2133f
	jmp 2134f
2133:
2135:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2135b
2134:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 2
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add ebp, edx
	mov eax, 0
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2136:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2136b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2137:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2137b
	mov edi, DWORD PTR [esp+84]
	call {vg_rsa_keygen_div}
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 21
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2138:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2138b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2139:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2139b
	mov edi, DWORD PTR [esp+84]
	mov eax, DWORD PTR [edi+80]
	xor eax, 0
	or eax, DWORD PTR [edi+84]
	cmp eax, 0
	je 2140f
	mov eax, DWORD PTR [edi+80]
	xor eax, 1
	or eax, DWORD PTR [edi+84]
	cmp eax, 0
	je 2142f
	mov eax, DWORD PTR [edi+80]
	and eax, 1
	cmp eax, 0
	je 2144f
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 2
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add ebp, edx
	mov eax, 0
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2146:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2146b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 27
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2147:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2147b
	mov edi, DWORD PTR [esp+84]
	call {vg_rsa_keygen_div}
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 29
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2148:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2148b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2149:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2149b
	mov edi, DWORD PTR [esp+84]
	mov ecx, DWORD PTR [esp+80]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov edx, edi
	add edx, 160
	imul ecx, ecx, 15
	mov eax, 0
2150:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2150b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+80]
	add edi, 7
	and edi, -8
	mov ecx, -1
2151:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2151b
	mov edi, DWORD PTR [esp+84]
	mov ebp, edi
	add ebp, 80
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+80]
	add edi, 7
	and edi, -8
	mov ecx, -1
2152:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2152b
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov eax, DWORD PTR [esp+80]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+80]
	add eax, 7
	and eax, -8
	add eax, 8
	mov ebx, edi
	add ebx, 160
	add ebx, eax
	mov edi, DWORD PTR [esp+80]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2153f
	jmp 2154f
2153:
2155:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2155b
2154:
	and edi, 15
	jne 2156f
	jmp 2157f
2156:
2158:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2158b
2157:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 2
	add eax, edi
	add eax, 160
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 8
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 9
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, DWORD PTR [esp+80]
	mov ecx, eax
	add ecx, 7
	shr ecx, 3
	mov edx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	sub ecx, edx
	add ecx, 35
	push eax
	push ecx
	push edi
	call {vg_rsa_keygen_inverse}
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+80]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2159:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2159b
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov eax, 1
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 12
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, edi
	add ecx, 160
	add ecx, edx
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2160:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2160b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov eax, 2
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 21
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 11
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, 1
	sub eax, ebx
	and eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2161:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2161b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov eax, DWORD PTR [edi+80]
	mov edx, DWORD PTR [edi+84]
	sub eax, DWORD PTR [edi+208]
	sbb edx, DWORD PTR [edi+212]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], edx
	mov ebp, edi
	add ebp, 184
	mov ecx, DWORD PTR [esp+80]
	add ecx, 7
	and ecx, -8
	mov eax, DWORD PTR [esp+80]
	add eax, 7
	and eax, -8
	add ecx, eax
	add ecx, 8
	mov eax, 0
2162:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2162b
	mov ebp, edi
	add ebp, 184
2163:
	mov eax, edi
	add eax, 184
	mov ecx, ebp
	sub ecx, eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 30
	add eax, edi
	add eax, 160
	add eax, ecx
	mov edx, DWORD PTR [eax]
	mov DWORD PTR [edi+128], edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 28
	add ecx, edi
	add ecx, 160
	mov esi, DWORD PTR [esp+80]
	add esi, 7
	and esi, -8
	mov ebx, 0
2164:
	mov eax, DWORD PTR [edi+128]
	mov edx, DWORD PTR [ecx]
	mul edx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	add eax, ebx
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add ecx, 4
	add ebp, 4
	sub esi, 4
	jne 2164b
	mov DWORD PTR [ebp], ebx
	mov eax, DWORD PTR [esp+80]
	add eax, 7
	and eax, -8
	sub ebp, eax
	add ebp, 4
	mov eax, edi
	add eax, 184
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add eax, edx
	cmp ebp, eax
	jne 2163b
	mov ebp, edi
	add ebp, 208
	mov ecx, 16
	add ecx, 8
	mov eax, 0
2165:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2165b
	mov ebp, edi
	add ebp, 208
	mov eax, 1
	mov DWORD PTR [ebp], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 16
2166:
	mov eax, DWORD PTR [edx+200]
	add ecx, ecx
	adc eax, DWORD PTR [edx+224]
	mov DWORD PTR [edx+176], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2166b
	mov ebp, edi
	add ebp, 208
	mov ecx, 16
	add ecx, 8
	mov eax, 0
2167:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2167b
	mov ebp, edi
	add ebp, 80
	mov ebx, edi
	add ebx, 208
	mov edi, DWORD PTR [esp+80]
	add edi, 7
	and edi, -8
	mov ecx, -1
2168:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2168b
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, edi
	sub edx, 20
2169:
	mov DWORD PTR [edx+204], eax
	add edx, 4
	cmp edx, edi
	jne 2169b
	mov esi, 128
2170:
	mov ecx, 0
	mov edx, edi
	sub edx, 16
2171:
	mov eax, DWORD PTR [edx+176]
	add ecx, ecx
	adc eax, DWORD PTR [edx+176]
	mov DWORD PTR [edx+248], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2171b
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	mov edx, edi
	sub edx, 16
2172:
	mov eax, DWORD PTR [edx+248]
	xor eax, DWORD PTR [edx+248]
	and eax, ecx
	xor eax, DWORD PTR [edx+248]
	mov DWORD PTR [edx+176], eax
	add edx, 4
	cmp edx, edi
	jne 2172b
	mov ecx, 0
	mov edx, edi
	sub edx, 20
2173:
	mov eax, DWORD PTR [edx+204]
	add ecx, ecx
	adc eax, DWORD PTR [edx+204]
	mov DWORD PTR [edx+252], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2173b
	mov ecx, 0
	mov edx, edi
	sub edx, 20
2174:
	mov eax, DWORD PTR [edx+252]
	xor eax, DWORD PTR [edx+252]
	and eax, ecx
	xor eax, DWORD PTR [edx+252]
	mov DWORD PTR [edx+204], eax
	add edx, 4
	cmp edx, edi
	jne 2174b
	mov eax, DWORD PTR [edi+184]
	add eax, ebx
	mov DWORD PTR [edi+184], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 20
2175:
	mov eax, DWORD PTR [edx+204]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+228]
	mov DWORD PTR [edx+252], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2175b
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov edx, edi
	sub edx, 20
2176:
	mov eax, DWORD PTR [edx+252]
	xor eax, DWORD PTR [edx+204]
	and eax, ecx
	xor eax, DWORD PTR [edx+204]
	mov DWORD PTR [edx+204], eax
	add edx, 4
	cmp edx, edi
	jne 2176b
	mov eax, DWORD PTR [edi+160]
	add eax, ebx
	mov DWORD PTR [edi+160], eax
	sub esi, 1
	cmp esi, 0
	jne 2170b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2177:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2177b
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+80]
	add edi, 7
	and edi, -8
	mov ecx, -1
2178:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2178b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	mov eax, DWORD PTR [esp+80]
	add eax, 7
	and eax, -8
	add ecx, eax
	add ecx, 8
	mov eax, 0
2179:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2179b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
2180:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, edi
	add eax, 160
	mov ecx, ebp
	sub ecx, eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 29
	add eax, edi
	add eax, 160
	add eax, ecx
	mov edx, DWORD PTR [eax]
	mov DWORD PTR [edi+128], edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 28
	add ecx, edi
	add ecx, 160
	mov esi, DWORD PTR [esp+80]
	add esi, 7
	and esi, -8
	mov ebx, 0
2181:
	mov eax, DWORD PTR [edi+128]
	mov edx, DWORD PTR [ecx]
	mul edx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	add eax, ebx
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add ecx, 4
	add ebp, 4
	sub esi, 4
	jne 2181b
	mov DWORD PTR [ebp], ebx
	mov eax, DWORD PTR [esp+80]
	add eax, 7
	and eax, -8
	sub ebp, eax
	add ebp, 4
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add eax, edx
	cmp ebp, eax
	jne 2180b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 30
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 22
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_adc_s}
	mov edi, DWORD PTR [esp+84]
	jmp 2145f
2144:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2182:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2182b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov eax, 3
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 21
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 11
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, 1
	sub eax, ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	and eax, DWORD PTR [ebp]
	and eax, 1
	mov DWORD PTR [edi+92], eax
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 11
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 21
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 28
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 2183f
	jmp 2184f
2183:
2185:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2185b
2184:
	and edx, 15
	jne 2186f
	jmp 2187f
2186:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
2187:
	mov edi, DWORD PTR [esp+84]
	mov eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 2
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add ebp, edx
	mov eax, 0
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 27
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2188:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2188b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2189:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2189b
	mov edi, DWORD PTR [esp+84]
	call {vg_rsa_keygen_div}
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 29
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2190:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2190b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2191:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2191b
	mov edi, DWORD PTR [esp+84]
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov edx, edi
	add edx, 160
	imul ecx, ecx, 15
	mov eax, 0
2192:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2192b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2193:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2193b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2194:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2194b
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	mov ebx, edi
	add ebx, 160
	add ebx, eax
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2195f
	jmp 2196f
2195:
2197:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2197b
2196:
	and edi, 15
	jne 2198f
	jmp 2199f
2198:
2200:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2200b
2199:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 2
	add eax, edi
	add eax, 160
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 8
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 9
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, DWORD PTR [esp+32]
	mov ecx, eax
	add ecx, 7
	shr ecx, 3
	mov edx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	sub ecx, edx
	add ecx, 35
	push eax
	push ecx
	push edi
	call {vg_rsa_keygen_inverse}
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2201:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2201b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov eax, 1
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 12
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, edi
	add ecx, 160
	add ecx, edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov eax, DWORD PTR [edi+88]
	and eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 3
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 22
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2202f
	jmp 2203f
2202:
2204:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2204b
2203:
	and edi, 15
	jne 2205f
	jmp 2206f
2205:
2207:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2207b
2206:
	mov edi, DWORD PTR [esp+84]
2145:
	jmp 2143f
2142:
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 15
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 22
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2208f
	jmp 2209f
2208:
2210:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2210b
2209:
	and edi, 15
	jne 2211f
	jmp 2212f
2211:
2213:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2213b
2212:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 21
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 15
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 15
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 21
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov eax, 1
	sub eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
2143:
	jmp 2141f
2140:
	mov eax, 0
	mov DWORD PTR [edi+88], eax
2141:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2214:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2214b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov eax, 1
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add ebp, edx
	mov eax, 1
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 22
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 11
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, DWORD PTR [edi+88]
	and eax, ebx
	cmp eax, 0
	jne 2215f
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2217:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2217b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov eax, 3
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 11
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, 1
	sub eax, ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	and eax, DWORD PTR [ebp]
	and eax, 1
	mov DWORD PTR [edi+92], eax
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 11
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 16
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 28
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 2218f
	jmp 2219f
2218:
2220:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2220b
2219:
	and edx, 15
	jne 2221f
	jmp 2222f
2221:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
2222:
	mov edi, DWORD PTR [esp+84]
	mov ecx, DWORD PTR [esp+40]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov edx, edi
	add edx, 160
	imul ecx, ecx, 15
	mov eax, 0
2223:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2223b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov ecx, -1
2224:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2224b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov ecx, -1
2225:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2225b
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov eax, DWORD PTR [esp+40]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+40]
	add eax, 7
	and eax, -8
	add eax, 8
	mov ebx, edi
	add ebx, 160
	add ebx, eax
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2226f
	jmp 2227f
2226:
2228:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2228b
2227:
	and edi, 15
	jne 2229f
	jmp 2230f
2229:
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
2230:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 2
	add eax, edi
	add eax, 160
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 8
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 9
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, DWORD PTR [esp+40]
	mov ecx, eax
	add ecx, 7
	shr ecx, 3
	mov edx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	sub ecx, edx
	add ecx, 35
	push eax
	push ecx
	push edi
	call {vg_rsa_keygen_inverse}
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+40]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2232:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2232b
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov eax, 1
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 12
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, edi
	add ecx, 160
	add ecx, edx
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov eax, DWORD PTR [edi+88]
	and eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 24
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2233:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2233b
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 24
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov ecx, -1
2234:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2234b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2235:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2235b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov eax, 0
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 11
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 18
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 18
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 15
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 28
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 2236f
	jmp 2237f
2236:
2238:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2238b
2237:
	and edx, 15
	jne 2239f
	jmp 2240f
2239:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
2240:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 2
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add ebp, edx
	mov eax, 0
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2241:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2241b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2242:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2242b
	mov edi, DWORD PTR [esp+84]
	call {vg_rsa_keygen_div}
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 29
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2243:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2243b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 25
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2244:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2244b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2245:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2245b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov eax, 0
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 11
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 19
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 19
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 15
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 28
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 2246f
	jmp 2247f
2246:
2248:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2248b
2247:
	and edx, 15
	jne 2249f
	jmp 2250f
2249:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
2250:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 2
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add ebp, edx
	mov eax, 0
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2251:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2251b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2252:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2252b
	mov edi, DWORD PTR [esp+84]
	call {vg_rsa_keygen_div}
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 29
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2253:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2253b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 26
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ecx, -1
2254:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2254b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 23
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+40]
	add ecx, 7
	and ecx, -8
	mov eax, DWORD PTR [esp+40]
	add eax, 7
	and eax, -8
	add ecx, eax
	add ecx, 8
	mov eax, 0
2255:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2255b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 23
	add ebp, edi
	add ebp, 160
2256:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 23
	add eax, edi
	add eax, 160
	mov ecx, ebp
	sub ecx, eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 16
	add eax, edi
	add eax, 160
	add eax, ecx
	mov edx, DWORD PTR [eax]
	mov DWORD PTR [edi+128], edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 17
	add ecx, edi
	add ecx, 160
	mov esi, DWORD PTR [esp+40]
	add esi, 7
	and esi, -8
	mov ebx, 0
2257:
	mov eax, DWORD PTR [edi+128]
	mov edx, DWORD PTR [ecx]
	mul edx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	add eax, ebx
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add ecx, 4
	add ebp, 4
	sub esi, 4
	jne 2257b
	mov DWORD PTR [ebp], ebx
	mov eax, DWORD PTR [esp+40]
	add eax, 7
	and eax, -8
	sub ebp, eax
	add ebp, 4
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 23
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add eax, edx
	cmp ebp, eax
	jne 2256b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 23
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add ebp, edx
	sub ebp, 4
	mov eax, DWORD PTR [ebp]
	shr eax, 31
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [edi+88]
	and eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 16
	add eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [edi+88]
	and eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 17
	add eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [edi+88]
	and eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 27
	add eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [edi+88]
	and eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
	mov eax, DWORD PTR [edi+84]
	cmp eax, 2
	sbb eax, eax
	and eax, 1
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [edi+88]
	and eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2258:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2258b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov eax, 3
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 27
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 11
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, DWORD PTR [edi+88]
	mov DWORD PTR [edi+92], eax
	mov eax, 1
	sub eax, ebx
	and eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
	mov eax, DWORD PTR [edi+88]
	mov DWORD PTR [edi+96], eax
	jmp 2216f
2215:
	mov eax, 0
	mov DWORD PTR [edi+88], eax
	mov eax, 2
	mov DWORD PTR [edi+96], eax
2216:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov eax, 0
2259:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2259b
	mov ecx, DWORD PTR [edi+88]
	sub ecx, 1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 23
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2260f
	jmp 2261f
2260:
2262:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2262b
2261:
	and edi, 15
	jne 2263f
	jmp 2264f
2263:
2265:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2265b
2264:
	mov edi, DWORD PTR [esp+84]
	mov ebx, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 23
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2266:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2266b
	mov ecx, DWORD PTR [edi+88]
	sub ecx, 1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 22
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2267f
	jmp 2268f
2267:
2269:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2269b
2268:
	and edi, 15
	jne 2270f
	jmp 2271f
2270:
2272:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2272b
2271:
	mov edi, DWORD PTR [esp+84]
	mov ebx, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 22
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2273:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2273b
	mov ecx, DWORD PTR [edi+88]
	sub ecx, 1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 16
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2274f
	jmp 2275f
2274:
2276:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2276b
2275:
	and edi, 15
	jne 2277f
	jmp 2278f
2277:
2279:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2279b
2278:
	mov edi, DWORD PTR [esp+84]
	mov ebx, DWORD PTR [esp+36]
	mov ecx, DWORD PTR [esp+40]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 16
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2280:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2280b
	mov ecx, DWORD PTR [edi+88]
	sub ecx, 1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 17
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2281f
	jmp 2282f
2281:
2283:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2283b
2282:
	and edi, 15
	jne 2284f
	jmp 2285f
2284:
2286:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2286b
2285:
	mov edi, DWORD PTR [esp+84]
	mov ebx, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+48]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 17
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2287:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2287b
	mov ecx, DWORD PTR [edi+88]
	sub ecx, 1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 25
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2288f
	jmp 2289f
2288:
2290:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2290b
2289:
	and edi, 15
	jne 2291f
	jmp 2292f
2291:
2293:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2293b
2292:
	mov edi, DWORD PTR [esp+84]
	mov ebx, DWORD PTR [esp+52]
	mov ecx, DWORD PTR [esp+56]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 25
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2294:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2294b
	mov ecx, DWORD PTR [edi+88]
	sub ecx, 1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 26
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2295f
	jmp 2296f
2295:
2297:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2297b
2296:
	and edi, 15
	jne 2298f
	jmp 2299f
2298:
2300:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2300b
2299:
	mov edi, DWORD PTR [esp+84]
	mov ebx, DWORD PTR [esp+60]
	mov ecx, DWORD PTR [esp+64]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 26
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2301:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2301b
	mov ecx, DWORD PTR [edi+88]
	sub ecx, 1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 24
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2302f
	jmp 2303f
2302:
2304:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2304b
2303:
	and edi, 15
	jne 2305f
	jmp 2306f
2305:
2307:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2307b
2306:
	mov edi, DWORD PTR [esp+84]
	mov ebx, DWORD PTR [esp+68]
	mov ecx, DWORD PTR [esp+72]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 24
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2308:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2308b
	mov eax, DWORD PTR [edi+96]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp+8]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
