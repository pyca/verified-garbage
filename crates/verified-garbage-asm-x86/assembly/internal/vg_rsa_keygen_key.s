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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	imul ecx, edx, 32
	mov eax, 0
20:
	mov DWORD PTR [ebp], eax
	add ebp, 4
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
	mov ebp, edi
28:
	mov DWORD PTR [ebp+80], eax
	add ebp, 4
	mov edx, edi
	add edx, 8
	cmp ebp, edx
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
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov ecx, -1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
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
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 214b
213:
	and edi, 15
	jne 215f
	jmp 216f
215:
217:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 217b
216:
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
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
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 220b
219:
	and edi, 15
	jne 221f
	jmp 222f
221:
223:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 223b
222:
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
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
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 226b
225:
	and edi, 15
	jne 227f
	jmp 228f
227:
229:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 229b
228:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 230f
	jmp 231f
230:
232:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 232b
231:
	and edx, 15
	jne 233f
	jmp 234f
233:
235:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 235b
234:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 18
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 236f
	jmp 237f
236:
238:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 238b
237:
	and edx, 15
	jne 239f
	jmp 240f
239:
241:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 241b
240:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 19
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
242:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 242b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
243:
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
244:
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
	jne 244b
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
	jne 243b
	mov ecx, -1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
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
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 245f
	jmp 246f
245:
247:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 247b
246:
	and edi, 15
	jne 248f
	jmp 249f
248:
250:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 250b
249:
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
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
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 251f
	jmp 252f
251:
253:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 253b
252:
	and edi, 15
	jne 254f
	jmp 255f
254:
256:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 256b
255:
	mov edi, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+32]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
257:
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 29
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 31
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 258f
	jmp 259f
258:
260:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 260b
259:
	and edi, 15
	jne 261f
	jmp 262f
261:
263:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 263b
262:
	mov edi, DWORD PTR [esp+84]
	mov ebx, 0
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 31
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 31
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
264:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 264b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 31
	add ebp, edi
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
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 265f
	jmp 266f
265:
267:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 267b
266:
	and edi, 15
	jne 268f
	jmp 269f
268:
270:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 270b
269:
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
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
	imul ebx, edx, 31
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 271f
	jmp 272f
271:
273:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 273b
272:
	and edi, 15
	jne 274f
	jmp 275f
274:
276:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 276b
275:
	mov edi, DWORD PTR [esp+84]
	mov ebx, 0
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 31
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 31
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
277:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 277b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 31
	add ebp, edi
	add ebp, 160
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
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 278f
	jmp 279f
278:
280:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 280b
279:
	and edi, 15
	jne 281f
	jmp 282f
281:
283:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 283b
282:
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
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
	imul ebx, edx, 31
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 284f
	jmp 285f
284:
286:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 286b
285:
	and edi, 15
	jne 287f
	jmp 288f
287:
289:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 289b
288:
	mov edi, DWORD PTR [esp+84]
	mov ebx, 0
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 31
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 31
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
290:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 290b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 31
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 291f
	jmp 292f
291:
293:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 293b
292:
	and edi, 15
	jne 294f
	jmp 295f
294:
296:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 296b
295:
	mov edi, DWORD PTR [esp+84]
	sub esi, 1
	cmp esi, 0
	jne 257b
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 29
	add ebp, edi
	add ebp, 160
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
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 297f
	jmp 298f
297:
299:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 299b
298:
	and edi, 15
	jne 2100f
	jmp 2101f
2100:
2102:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2102b
2101:
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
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
	imul ebx, edx, 29
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2103f
	jmp 2104f
2103:
2105:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2105b
2104:
	and edi, 15
	jne 2106f
	jmp 2107f
2106:
2108:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2108b
2107:
	mov edi, DWORD PTR [esp+84]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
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
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2109f
	jmp 2110f
2109:
2111:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2111b
2110:
	and edi, 15
	jne 2112f
	jmp 2113f
2112:
2114:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2114b
2113:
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
2115:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2115b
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
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 28
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2116f
	jmp 2117f
2116:
2118:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2118b
2117:
	and edx, 15
	jne 2119f
	jmp 2120f
2119:
2121:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 2121b
2120:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	imul ecx, edx, 15
	mov eax, 0
2122:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2122b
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
2123:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2123b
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
2124:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2124b
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2125f
	jmp 2126f
2125:
2127:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2127b
2126:
	and edi, 15
	jne 2128f
	jmp 2129f
2128:
2130:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2130b
2129:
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
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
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
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
2131:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2131b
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
2132:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2132b
	mov edi, DWORD PTR [esp+84]
	mov ecx, DWORD PTR [edi+92]
	sub ecx, 1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 28
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2133f
	jmp 2134f
2133:
2135:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2135b
2134:
	and edi, 15
	jne 2136f
	jmp 2137f
2136:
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
2137:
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
2140:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2140b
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
2141:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2141b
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
2142:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2142b
	mov edi, DWORD PTR [esp+84]
	mov eax, DWORD PTR [edi+80]
	xor eax, 0
	or eax, DWORD PTR [edi+84]
	cmp eax, 0
	je 2143f
	mov eax, DWORD PTR [edi+80]
	xor eax, 1
	or eax, DWORD PTR [edi+84]
	cmp eax, 0
	je 2145f
	mov eax, DWORD PTR [edi+80]
	and eax, 1
	cmp eax, 0
	je 2147f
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
2150:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2150b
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
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	imul ecx, edx, 15
	mov eax, 0
2153:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2153b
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
2154:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2154b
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
2155:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2155b
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edi, DWORD PTR [esp+80]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2156f
	jmp 2157f
2156:
2158:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2158b
2157:
	and edi, 15
	jne 2159f
	jmp 2160f
2159:
2161:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2161b
2160:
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
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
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
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
2162:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2162b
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
	mov ebp, edi
	add ebp, 160
	add ebp, edx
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+80]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
2163:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2163b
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
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
2164:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2164b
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
2165:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2165b
	mov ebp, edi
	add ebp, 184
2166:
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
2167:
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
	jne 2167b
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
	jne 2166b
	mov ebp, edi
	add ebp, 208
	mov ecx, 16
	add ecx, 8
	mov eax, 0
2168:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2168b
	mov ebp, edi
	add ebp, 208
	mov eax, 1
	mov DWORD PTR [ebp], eax
	mov ecx, 0
	mov ebp, edi
2169:
	mov eax, DWORD PTR [ebp+184]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+208]
	mov DWORD PTR [ebp+160], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 16
	cmp ebp, edx
	jne 2169b
	mov ebp, edi
	add ebp, 208
	mov ecx, 16
	add ecx, 8
	mov eax, 0
2170:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2170b
	mov ebp, edi
	add ebp, 80
	mov ebx, edi
	add ebx, 208
	mov edi, DWORD PTR [esp+80]
	add edi, 7
	and edi, -8
	mov ecx, -1
2171:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2171b
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov ebp, edi
2172:
	mov DWORD PTR [ebp+184], eax
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2172b
	mov esi, 128
2173:
	mov ecx, 0
	mov ebp, edi
2174:
	mov eax, DWORD PTR [ebp+160]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+160]
	mov DWORD PTR [ebp+232], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 16
	cmp ebp, edx
	jne 2174b
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	mov ebp, edi
2175:
	mov eax, DWORD PTR [ebp+232]
	mov edx, DWORD PTR [ebp+232]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+160], eax
	add ebp, 4
	mov edx, edi
	add edx, 16
	cmp ebp, edx
	jne 2175b
	mov ecx, 0
	mov ebp, edi
2176:
	mov eax, DWORD PTR [ebp+184]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+184]
	mov DWORD PTR [ebp+232], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2176b
	mov ecx, 0
	mov ebp, edi
2177:
	mov eax, DWORD PTR [ebp+232]
	mov edx, DWORD PTR [ebp+232]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+184], eax
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2177b
	mov eax, DWORD PTR [edi+184]
	add eax, ebx
	mov DWORD PTR [edi+184], eax
	mov ecx, 0
	mov ebp, edi
2178:
	mov eax, DWORD PTR [ebp+184]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+208]
	mov DWORD PTR [ebp+232], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2178b
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov ebp, edi
2179:
	mov eax, DWORD PTR [ebp+184]
	mov edx, DWORD PTR [ebp+232]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+184], eax
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2179b
	mov eax, DWORD PTR [edi+160]
	add eax, ebx
	mov DWORD PTR [edi+160], eax
	sub esi, 1
	cmp esi, 0
	jne 2173b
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
2180:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2180b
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
2181:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2181b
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
2182:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2182b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
2183:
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
2184:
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
	jne 2184b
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
	jne 2183b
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
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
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
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+84]
	jmp 2148f
2147:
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
2185:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2185b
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
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 28
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2186f
	jmp 2187f
2186:
2188:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2188b
2187:
	and edx, 15
	jne 2189f
	jmp 2190f
2189:
2191:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 2191b
2190:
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
2192:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2192b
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
2195:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2195b
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	imul ecx, edx, 15
	mov eax, 0
2196:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2196b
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
2197:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2197b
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
2198:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2198b
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2199f
	jmp 2200f
2199:
2201:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2201b
2200:
	and edi, 15
	jne 2202f
	jmp 2203f
2202:
2204:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2204b
2203:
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
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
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
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
2205:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2205b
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
	mov ebp, edi
	add ebp, 160
	add ebp, edx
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
	mov edx, DWORD PTR [esp+32]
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
	imul ebx, edx, 22
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2206f
	jmp 2207f
2206:
2208:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2208b
2207:
	and edi, 15
	jne 2209f
	jmp 2210f
2209:
2211:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2211b
2210:
	mov edi, DWORD PTR [esp+84]
2148:
	jmp 2146f
2145:
	mov ecx, -1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 22
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2212f
	jmp 2213f
2212:
2214:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2214b
2213:
	and edi, 15
	jne 2215f
	jmp 2216f
2215:
2217:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2217b
2216:
	mov edi, DWORD PTR [esp+84]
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
	imul ebx, edx, 15
	add ebx, edi
	add ebx, 160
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
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov eax, 1
	sub eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+88], eax
2146:
	jmp 2144f
2143:
	mov eax, 0
	mov DWORD PTR [edi+88], eax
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
2218:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2218b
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
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov eax, DWORD PTR [edi+88]
	and eax, ebx
	cmp eax, 0
	jne 2219f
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
2221:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2221b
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
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 28
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2222f
	jmp 2223f
2222:
2224:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2224b
2223:
	and edx, 15
	jne 2225f
	jmp 2226f
2225:
2227:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 2227b
2226:
	mov edi, DWORD PTR [esp+84]
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	imul ecx, edx, 15
	mov eax, 0
2228:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2228b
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
2229:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2229b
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
2230:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2230b
	mov edi, DWORD PTR [esp+84]
	mov ecx, -1
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edi, DWORD PTR [esp+40]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2231f
	jmp 2232f
2231:
2233:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2233b
2232:
	and edi, 15
	jne 2234f
	jmp 2235f
2234:
2236:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2236b
2235:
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
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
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
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
2237:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2237b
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
	mov ebp, edi
	add ebp, 160
	add ebp, edx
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+40]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
2238:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2238b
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
2239:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2239b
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
2240:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2240b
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
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 28
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2241f
	jmp 2242f
2241:
2243:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2243b
2242:
	and edx, 15
	jne 2244f
	jmp 2245f
2244:
2246:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 2246b
2245:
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
2247:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2247b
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
2248:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2248b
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
2249:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2249b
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
2250:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2250b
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
2251:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2251b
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
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+84]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+92], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 28
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2252f
	jmp 2253f
2252:
2254:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2254b
2253:
	and edx, 15
	jne 2255f
	jmp 2256f
2255:
2257:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 2257b
2256:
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
2258:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2258b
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
2259:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2259b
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
2260:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2260b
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
2261:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2261b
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
2262:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2262b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 23
	add ebp, edi
	add ebp, 160
2263:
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
2264:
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
	jne 2264b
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
	jne 2263b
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
2265:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2265b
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
	imul ebp, edx, 27
	add ebp, edi
	add ebp, 160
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
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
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
	jmp 2220f
2219:
	mov eax, 0
	mov DWORD PTR [edi+88], eax
	mov eax, 2
	mov DWORD PTR [edi+96], eax
2220:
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
2266:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2266b
	mov ecx, DWORD PTR [edi+88]
	sub ecx, 1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 23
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
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2269b
2268:
	and edi, 15
	jne 2270f
	jmp 2271f
2270:
2272:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2272b
2271:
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 22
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
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2276b
2275:
	and edi, 15
	jne 2277f
	jmp 2278f
2277:
2279:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2279b
2278:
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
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
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2283b
2282:
	and edi, 15
	jne 2284f
	jmp 2285f
2284:
2286:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2286b
2285:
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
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
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2290b
2289:
	and edi, 15
	jne 2291f
	jmp 2292f
2291:
2293:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2293b
2292:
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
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
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2295f
	jmp 2296f
2295:
2297:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2297b
2296:
	and edi, 15
	jne 2298f
	jmp 2299f
2298:
2300:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2300b
2299:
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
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
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2302f
	jmp 2303f
2302:
2304:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2304b
2303:
	and edi, 15
	jne 2305f
	jmp 2306f
2305:
2307:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2307b
2306:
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
2308:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2308b
	mov ecx, DWORD PTR [edi+88]
	sub ecx, 1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 24
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2309f
	jmp 2310f
2309:
2311:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2311b
2310:
	and edi, 15
	jne 2312f
	jmp 2313f
2312:
2314:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2314b
2313:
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
2315:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2315b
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
