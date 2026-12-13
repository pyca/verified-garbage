// The functions of `src/rsa.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_recover_primes_det:
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], ebp
	mov DWORD PTR [eax+8], esi
	mov DWORD PTR [eax+12], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	movzx eax, BYTE PTR [esi]
	mov ebx, esi
	add ebx, ecx
	sub ebx, 1
	movzx edx, BYTE PTR [ebx]
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov ebp, ecx
	sub ebp, 64
	ror ebp, 24
	add ebp, eax
	sub ebp, 128
	shr ebp, 31
	and edx, 1
	xor edx, 1
	or ebx, edx
	or ebx, ebp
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
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	mov eax, 0
23:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 23b
	mov eax, 0
	jmp 21f
20:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	imul ecx, edx, 44
	mov eax, 0
24:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 24b
	mov esi, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 32
	add ebx, edi
	add ebx, 160
	add esi, ecx
	sub esi, 1
25:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 25b
	mov esi, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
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
	mov esi, DWORD PTR [esp+36]
	mov ecx, DWORD PTR [esp+40]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	add esi, ecx
	sub esi, 1
27:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 27b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 4
	add eax, edi
	add eax, 160
	add eax, edx
	sub eax, 12
	mov ecx, -2147483648
	mov DWORD PTR [eax], ecx
	mov esi, DWORD PTR [esp+32]
	add esi, esi
	add esi, esi
	add esi, esi
28:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov eax, edi
	add eax, 160
	add eax, edx
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+104], eax
	mov ecx, 0
	sub ecx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 5
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 29f
	jmp 210f
29:
211:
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
	jne 211b
210:
	and edx, 15
	jne 212f
	jmp 213f
212:
214:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 214b
213:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 6
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 6
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 7
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 8
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+108], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 3
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 215f
	jmp 216f
215:
217:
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
	jne 217b
216:
	and edx, 15
	jne 218f
	jmp 219f
218:
220:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 220b
219:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 6
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 2
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 6
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 7
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 8
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+108], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 2
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 221f
	jmp 222f
221:
223:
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
	jne 223b
222:
	and edx, 15
	jne 224f
	jmp 225f
224:
226:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 226b
225:
	mov edi, DWORD PTR [esp+44]
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
227:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 227b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	sub esi, 1
	cmp esi, 0
	jne 28b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
228:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 228b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 9
	add eax, edi
	add eax, 160
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 10
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+120], ebx
	mov eax, DWORD PTR [edi+116]
	or eax, DWORD PTR [edi+120]
	mov DWORD PTR [edi+144], eax
	mov eax, DWORD PTR [edi+144]
	xor eax, 1
	mov DWORD PTR [edi+144], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 22
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 229f
	jmp 230f
229:
231:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 231b
230:
	and edi, 15
	jne 232f
	jmp 233f
232:
234:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 234b
233:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul eax, edx, 22
	add eax, edi
	add eax, 160
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 32
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 22
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul edx, edx, 24
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 235f
	jmp 236f
235:
237:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 237b
236:
	and edi, 15
	jne 238f
	jmp 239f
238:
240:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 240b
239:
	mov edi, DWORD PTR [esp+44]
	mov eax, 512
	mov DWORD PTR [edi+120], eax
241:
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	mov ecx, DWORD PTR [edi+120]
	cmp ecx, eax
	jb 242f
	jmp 243f
242:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul esi, edx, 24
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov ecx, 0
	mov edx, DWORD PTR [edi+120]
244:
	or ecx, DWORD PTR [esi]
	or ecx, DWORD PTR [ebp]
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 244b
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
245:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 245b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul esi, edx, 24
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [edi+120]
	add esi, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
246:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 246b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 24
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 247f
	jmp 248f
247:
249:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 249b
248:
	and edi, 15
	jne 250f
	jmp 251f
250:
252:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 252b
251:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
253:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 253b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [edi+120]
	add esi, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
254:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 254b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 255f
	jmp 256f
255:
257:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 257b
256:
	and edi, 15
	jne 258f
	jmp 259f
258:
260:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 260b
259:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
261:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 261b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 13
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [edi+120]
	add ebp, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
262:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 262b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 263f
	jmp 264f
263:
265:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 265b
264:
	and edi, 15
	jne 266f
	jmp 267f
266:
268:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 268b
267:
	mov edi, DWORD PTR [esp+44]
243:
	mov eax, DWORD PTR [edi+120]
	shr eax, 1
	mov DWORD PTR [edi+120], eax
	cmp eax, 4
	jae 241b
	mov eax, 16
	mov DWORD PTR [edi+128], eax
269:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul esi, edx, 24
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov eax, DWORD PTR [esi]
	or eax, DWORD PTR [ebp]
	mov ecx, eax
	mov edx, DWORD PTR [edi+128]
270:
	shr eax, 1
	sub edx, 1
	jne 270b
	mov edx, DWORD PTR [edi+128]
271:
	add eax, eax
	sub edx, 1
	jne 271b
	xor ecx, eax
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 24
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 272f
	jmp 273f
272:
274:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 274b
273:
	and edi, 15
	jne 275f
	jmp 276f
275:
277:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 277b
276:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
278:
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
279:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 279b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 278b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 24
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 280f
	jmp 281f
280:
282:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 282b
281:
	and edi, 15
	jne 283f
	jmp 284f
283:
285:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 285b
284:
	mov edi, DWORD PTR [esp+44]
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 286f
	jmp 287f
286:
288:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 288b
287:
	and edi, 15
	jne 289f
	jmp 290f
289:
291:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 291b
290:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
292:
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
293:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 293b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 292b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 294f
	jmp 295f
294:
296:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 296b
295:
	and edi, 15
	jne 297f
	jmp 298f
297:
299:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 299b
298:
	mov edi, DWORD PTR [esp+44]
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2100f
	jmp 2101f
2100:
2102:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2102b
2101:
	and edi, 15
	jne 2103f
	jmp 2104f
2103:
2105:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2105b
2104:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2106:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2106b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2107f
	jmp 2108f
2107:
2109:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2109b
2108:
	and edi, 15
	jne 2110f
	jmp 2111f
2110:
2112:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2112b
2111:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	shr eax, 1
	mov DWORD PTR [edi+128], eax
	cmp eax, 1
	jae 269b
	mov eax, 512
	mov DWORD PTR [edi+120], eax
2113:
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	mov ecx, DWORD PTR [edi+120]
	cmp ecx, eax
	jb 2114f
	jmp 2115f
2114:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul esi, edx, 24
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 24
	add ebp, edi
	add ebp, 160
	mov ecx, 0
	mov edx, DWORD PTR [edi+120]
2116:
	or ecx, DWORD PTR [esi]
	or ecx, DWORD PTR [ebp]
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 2116b
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
2117:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2117b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul esi, edx, 24
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [edi+120]
	add esi, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
2118:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 2118b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 24
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2119f
	jmp 2120f
2119:
2121:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2121b
2120:
	and edi, 15
	jne 2122f
	jmp 2123f
2122:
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
2123:
	mov edi, DWORD PTR [esp+44]
2115:
	mov eax, DWORD PTR [edi+120]
	shr eax, 1
	mov DWORD PTR [edi+120], eax
	cmp eax, 4
	jae 2113b
	mov eax, 16
	mov DWORD PTR [edi+128], eax
2125:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul esi, edx, 24
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 24
	add ebp, edi
	add ebp, 160
	mov eax, DWORD PTR [esi]
	or eax, DWORD PTR [ebp]
	mov ecx, eax
	mov edx, DWORD PTR [edi+128]
2126:
	shr eax, 1
	sub edx, 1
	jne 2126b
	mov edx, DWORD PTR [edi+128]
2127:
	add eax, eax
	sub edx, 1
	jne 2127b
	xor ecx, eax
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 24
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2128f
	jmp 2129f
2128:
2130:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2130b
2129:
	and edi, 15
	jne 2131f
	jmp 2132f
2131:
2133:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2133b
2132:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2134:
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
2135:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 2135b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2134b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 24
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2136f
	jmp 2137f
2136:
2138:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2138b
2137:
	and edi, 15
	jne 2139f
	jmp 2140f
2139:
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
2140:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	shr eax, 1
	mov DWORD PTR [edi+128], eax
	cmp eax, 1
	jae 2125b
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 24
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2142f
	jmp 2143f
2142:
2144:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2144b
2143:
	and edi, 15
	jne 2145f
	jmp 2146f
2145:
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
2146:
	mov edi, DWORD PTR [esp+44]
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2148f
	jmp 2149f
2148:
2150:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2150b
2149:
	and edi, 15
	jne 2151f
	jmp 2152f
2151:
2153:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2153b
2152:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov eax, edi
	add eax, 160
	mov DWORD PTR [edi+52], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov eax, edi
	add eax, 160
	add eax, edx
	mov DWORD PTR [edi+56], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 2
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+60], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 4
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+64], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 5
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+68], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 6
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+72], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 7
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+76], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 11
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+80], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 12
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+84], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 13
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+88], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 14
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	shr eax, 1
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	mov DWORD PTR [edi+96], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2154:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2154b
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2155f
	jmp 2156f
2155:
2157:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2157b
2156:
	and edi, 15
	jne 2158f
	jmp 2159f
2158:
2160:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2160b
2159:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2161:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2161b
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2162f
	jmp 2163f
2162:
2164:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2164b
2163:
	and edi, 15
	jne 2165f
	jmp 2166f
2165:
2167:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2167b
2166:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2168:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2168b
	mov ecx, DWORD PTR [edi+160]
	and ecx, 1
	sub ecx, 1
	mov ebp, DWORD PTR [edi+76]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2169f
	jmp 2170f
2169:
2171:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2171b
2170:
	and edi, 15
	jne 2172f
	jmp 2173f
2172:
2174:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2174b
2173:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [edi+96]
	add edx, 4
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul eax, eax, 8
	add edi, eax
	add edi, 160
	mov ecx, 0
2175:
	cmp edx, 32
	jae 2176f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2177f
2176:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	adc eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	adc eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	adc eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	adc eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	adc eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	adc eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	adc eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2177:
	cmp edx, 0
	jne 2175b
	mov edi, DWORD PTR [esp+44]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov ebp, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
2178:
	mov eax, DWORD PTR [ebp]
	mov DWORD PTR [esi], eax
	add ebp, 4
	add esi, 16
	sub ecx, 1
	jne 2178b
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
2179:
	mov eax, DWORD PTR [ebp]
	mov DWORD PTR [esi+4], eax
	add ebp, 4
	add esi, 16
	sub ecx, 1
	jne 2179b
	mov eax, 1
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	shr eax, 2
	mov ecx, eax
	add eax, ecx
	add eax, ecx
	add eax, 6
	shr eax, 1
	mov DWORD PTR [edi+100], eax
2180:
	mov ebx, DWORD PTR [edi+64]
	add ebx, 16
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+24], eax
	mov eax, 1
	mov DWORD PTR [edi+28], eax
	mov eax, 0
	mov DWORD PTR [edi+32], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov eax, 1
	mov DWORD PTR [edi+40], eax
	mov esi, 30
2181:
	sub esi, 1
	mov eax, DWORD PTR [edi+24]
	mov edx, DWORD PTR [edi+16]
	mov ebx, edx
	and eax, 1
	mov ecx, 0
	sub ecx, eax
	shr edx, 31
	sub edx, 1
	and edx, ecx
	mov eax, ebx
	xor eax, edx
	sub eax, edx
	add eax, 2
	mov DWORD PTR [edi+16], eax
	mov ebx, DWORD PTR [edi+20]
	mov eax, DWORD PTR [edi+24]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+32], ebx
	mov DWORD PTR [edi+40], eax
	test esi, esi
	jne 2181b
	mov eax, DWORD PTR [edi+28]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+32]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+164], eax
	mov eax, DWORD PTR [edi+36]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+168], eax
	mov eax, DWORD PTR [edi+40]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+172], eax
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
2182:
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2182b
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+28]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967284]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+32]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967288], ebx
	mov edi, DWORD PTR [esp+44]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
2183:
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2183b
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+36]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967284]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+40]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967292], ebx
	mov edi, DWORD PTR [esp+44]
	mov ebx, DWORD PTR [edi+64]
	add ebx, 16
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+24], eax
	mov eax, 1
	mov DWORD PTR [edi+28], eax
	mov eax, 0
	mov DWORD PTR [edi+32], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov eax, 1
	mov DWORD PTR [edi+40], eax
	mov esi, 30
2184:
	sub esi, 1
	mov eax, DWORD PTR [edi+24]
	mov edx, DWORD PTR [edi+16]
	mov ebx, edx
	and eax, 1
	mov ecx, 0
	sub ecx, eax
	shr edx, 31
	sub edx, 1
	and edx, ecx
	mov eax, ebx
	xor eax, edx
	sub eax, edx
	add eax, 2
	mov DWORD PTR [edi+16], eax
	mov ebx, DWORD PTR [edi+20]
	mov eax, DWORD PTR [edi+24]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+32], ebx
	mov DWORD PTR [edi+40], eax
	test esi, esi
	jne 2184b
	mov eax, DWORD PTR [edi+28]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+32]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+164], eax
	mov eax, DWORD PTR [edi+36]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+168], eax
	mov eax, DWORD PTR [edi+40]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+172], eax
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
2185:
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+28]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+28]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2185b
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967288]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+28]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967292]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+32]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967280], ebx
	mov edi, DWORD PTR [esp+44]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
2186:
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+28]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+28]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2186b
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967288]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+36]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967292]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+40]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967284], ebx
	mov edi, DWORD PTR [esp+44]
	mov esi, DWORD PTR [edi+100]
	sub esi, 1
	mov DWORD PTR [edi+100], esi
	test esi, esi
	jne 2180b
	mov ebx, DWORD PTR [edi+64]
	add ebx, 16
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+24], eax
	mov eax, 1
	mov DWORD PTR [edi+28], eax
	mov eax, 0
	mov DWORD PTR [edi+32], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov eax, 1
	mov DWORD PTR [edi+40], eax
	mov esi, 30
2187:
	sub esi, 1
	mov eax, DWORD PTR [edi+24]
	mov edx, DWORD PTR [edi+16]
	mov ebx, edx
	and eax, 1
	mov ecx, 0
	sub ecx, eax
	shr edx, 31
	sub edx, 1
	and edx, ecx
	mov eax, ebx
	xor eax, edx
	sub eax, edx
	add eax, 2
	mov DWORD PTR [edi+16], eax
	mov ebx, DWORD PTR [edi+20]
	mov eax, DWORD PTR [edi+24]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+32], ebx
	mov DWORD PTR [edi+40], eax
	test esi, esi
	jne 2187b
	mov eax, DWORD PTR [edi+28]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+32]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+164], eax
	mov eax, DWORD PTR [edi+36]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+168], eax
	mov eax, DWORD PTR [edi+40]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+172], eax
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
2188:
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2188b
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+28]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967284]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+32]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967288], ebx
	mov edi, DWORD PTR [esp+44]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
2189:
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2189b
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+36]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967284]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+40]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967292], ebx
	mov edi, DWORD PTR [esp+44]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov ebp, DWORD PTR [edi+92]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
2190:
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebp], eax
	add ebp, 4
	add esi, 16
	sub ecx, 1
	jne 2190b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2191:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2191b
	mov ebp, DWORD PTR [edi+84]
	mov ebx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+96]
	add edx, 0
	mov edi, DWORD PTR [edi+84]
	mov ecx, 0
2192:
	cmp edx, 32
	jae 2193f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2194f
2193:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	sbb eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	sbb eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	sbb eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	sbb eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	sbb eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	sbb eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	sbb eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2194:
	cmp edx, 0
	jne 2192b
	mov edi, DWORD PTR [esp+44]
	mov ebx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	xor ecx, -1
	mov ebp, DWORD PTR [edi+92]
	mov ebx, DWORD PTR [edi+84]
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2195f
	jmp 2196f
2195:
2197:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2197b
2196:
	and edi, 15
	jne 2198f
	jmp 2199f
2198:
2200:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2200b
2199:
	mov edi, DWORD PTR [esp+44]
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 24
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2201f
	jmp 2202f
2201:
2203:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2203b
2202:
	and edi, 15
	jne 2204f
	jmp 2205f
2204:
2206:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2206b
2205:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
2207:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2207b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2208:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2208b
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 28
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2209f
	jmp 2210f
2209:
2211:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2211b
2210:
	and edi, 15
	jne 2212f
	jmp 2213f
2212:
2214:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2214b
2213:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2215:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2215b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2216:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2216b
	mov eax, 0
	mov DWORD PTR [edi+96], eax
2217:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+96]
	add eax, eax
	add eax, eax
	add ebx, eax
	mov ecx, DWORD PTR [ebx]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	add ebp, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 13
	add esi, edi
	add esi, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov ebx, 0
2218:
	mov eax, DWORD PTR [esi]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2218b
	mov DWORD PTR [ebp], ebx
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+96]
	add eax, 1
	mov DWORD PTR [edi+96], eax
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	shr ecx, 2
	cmp eax, ecx
	jne 2217b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2219:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2219b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 17
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add eax, ecx
	mov ecx, 0
	mov DWORD PTR [eax], ecx
	mov DWORD PTR [eax+4], ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2220:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2220b
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 32
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 38
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2221f
	jmp 2222f
2221:
2223:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2223b
2222:
	and edi, 15
	jne 2224f
	jmp 2225f
2224:
2226:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2226b
2225:
	mov edi, DWORD PTR [esp+44]
	mov eax, 0
	mov DWORD PTR [edi+104], eax
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul ebx, ecx, 19
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 4
	mov eax, DWORD PTR [ebx]
	test eax, -2147483648
	jne 2227f
2228:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 19
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 17
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 4
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+104]
	add eax, 1
	mov DWORD PTR [edi+104], eax
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul ebx, ecx, 19
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 4
	mov eax, DWORD PTR [ebx]
	test eax, -2147483648
	je 2228b
2227:
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul ebx, ecx, 19
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+24]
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
2229:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 2229b
	mov edi, DWORD PTR [esp+44]
	mov DWORD PTR [edi+64], ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2230:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2230b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 17
	add esi, edi
	add esi, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	add esi, ecx
	mov ecx, DWORD PTR [esp+24]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	sub ecx, 4
	sub esi, ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2231f
2232:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2232b
2231:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 4
	shr eax, 2
	mov ecx, DWORD PTR [esp+24]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	shr ecx, 2
	sub eax, ecx
	add eax, 1
	mov DWORD PTR [edi+72], eax
2233:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+92], eax
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul ebx, ecx, 20
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+80], eax
	mov ebp, DWORD PTR [ebx+4]
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+84], eax
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+68], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+68]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+76], ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [edi+92]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ebp, 4
2234:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2234b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	add ebp, eax
	mov eax, DWORD PTR [ebp]
	add eax, eax
	sbb eax, eax
	add eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+108], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, ebp
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
2235:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2235b
	mov eax, DWORD PTR [ebp]
	sub eax, esi
	mov DWORD PTR [ebp], eax
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 21
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2236:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2236b
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [edi+108]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2233b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 17
	add esi, edi
	add esi, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub esi, edx
	add esi, 8
2237:
	mov eax, 0
	mov DWORD PTR [esi], eax
	add esi, 4
	sub edx, 4
	jne 2237b
	mov eax, DWORD PTR [edi+104]
	test eax, eax
	je 2238f
2239:
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
2240:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 2240b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [edi+104]
	sub eax, 1
	mov DWORD PTR [edi+104], eax
	jne 2239b
2238:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2241:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2241b
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 32
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 38
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2242f
	jmp 2243f
2242:
2244:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2244b
2243:
	and edi, 15
	jne 2245f
	jmp 2246f
2245:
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
2246:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+16], ebx
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 26
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2248f
	jmp 2249f
2248:
2250:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2250b
2249:
	and edi, 15
	jne 2251f
	jmp 2252f
2251:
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
2252:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul eax, edx, 26
	add eax, edi
	add eax, 160
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 32
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 40
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul edx, edx, 30
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 34
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 26
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul edx, edx, 28
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2254:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2254b
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 28
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2255f
	jmp 2256f
2255:
2257:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2257b
2256:
	and edi, 15
	jne 2258f
	jmp 2259f
2258:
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
2259:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2261:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2261b
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2262f
	jmp 2263f
2262:
2264:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2264b
2263:
	and edi, 15
	jne 2265f
	jmp 2266f
2265:
2267:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2267b
2266:
	mov edi, DWORD PTR [esp+44]
	mov eax, 512
	mov DWORD PTR [edi+120], eax
2268:
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [edi+120]
	cmp ecx, eax
	jb 2269f
	jmp 2270f
2269:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 7
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	add esi, edx
	mov edx, DWORD PTR [edi+120]
	sub esi, edx
	mov ecx, 0
2271:
	or ecx, DWORD PTR [esi]
	add esi, 4
	sub edx, 4
	jne 2271b
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2272:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2272b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 7
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [edi+120]
	add ebp, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
2273:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 2273b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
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
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2280:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2280b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 8
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [edi+120]
	add ebp, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
2281:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 2281b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2282f
	jmp 2283f
2282:
2284:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2284b
2283:
	and edi, 15
	jne 2285f
	jmp 2286f
2285:
2287:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2287b
2286:
	mov edi, DWORD PTR [esp+44]
2270:
	mov eax, DWORD PTR [edi+120]
	shr eax, 1
	mov DWORD PTR [edi+120], eax
	cmp eax, 4
	jae 2268b
	mov eax, 16
	mov DWORD PTR [edi+128], eax
2288:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 7
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	add esi, edx
	sub esi, 4
	mov eax, DWORD PTR [esi]
	mov ecx, eax
	mov edx, DWORD PTR [edi+128]
2289:
	add eax, eax
	sub edx, 1
	jne 2289b
	mov edx, DWORD PTR [edi+128]
2290:
	shr eax, 1
	sub edx, 1
	jne 2290b
	xor ecx, eax
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2291f
	jmp 2292f
2291:
2293:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2293b
2292:
	and edi, 15
	jne 2294f
	jmp 2295f
2294:
2296:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2296b
2295:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2297:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2297b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2298f
	jmp 2299f
2298:
2300:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2300b
2299:
	and edi, 15
	jne 2301f
	jmp 2302f
2301:
2303:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2303b
2302:
	mov edi, DWORD PTR [esp+44]
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2304f
	jmp 2305f
2304:
2306:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2306b
2305:
	and edi, 15
	jne 2307f
	jmp 2308f
2307:
2309:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2309b
2308:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2310:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2310b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2311f
	jmp 2312f
2311:
2313:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2313b
2312:
	and edi, 15
	jne 2314f
	jmp 2315f
2314:
2316:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2316b
2315:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	shr eax, 1
	mov DWORD PTR [edi+128], eax
	cmp eax, 1
	jae 2288b
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul ebx, ecx, 7
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+24]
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
2317:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 2317b
	mov edi, DWORD PTR [esp+44]
	mov DWORD PTR [edi+64], ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2318:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2318b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 8
	add esi, edi
	add esi, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add esi, ecx
	mov ecx, DWORD PTR [esp+24]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	sub ecx, 4
	sub esi, ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2319f
2320:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2320b
2319:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	shr eax, 2
	mov ecx, DWORD PTR [esp+24]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	shr ecx, 2
	sub eax, ecx
	add eax, 1
	mov DWORD PTR [edi+72], eax
2321:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+92], eax
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul ebx, ecx, 6
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+80], eax
	mov ebp, DWORD PTR [ebx+4]
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+84], eax
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+68], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+68]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+76], ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 6
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [edi+92]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ebp, 4
2322:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2322b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	add ebp, eax
	mov eax, DWORD PTR [ebp]
	add eax, eax
	sbb eax, eax
	add eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+108], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, ebp
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
2323:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2323b
	mov eax, DWORD PTR [ebp]
	sub eax, esi
	mov DWORD PTR [ebp], eax
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 21
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2324:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2324b
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [edi+108]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2321b
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2325f
	jmp 2326f
2325:
2327:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2327b
2326:
	and edi, 15
	jne 2328f
	jmp 2329f
2328:
2330:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2330b
2329:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, 0
2331:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	or ecx, eax
	add ebp, 4
	add ebx, 4
	sub edx, 4
	jne 2331b
	mov eax, 0
	sub eax, ecx
	or eax, ecx
	shr eax, 31
	xor eax, 1
	mov DWORD PTR [edi+20], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 26
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul edx, edx, 30
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 34
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
2332:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2332b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 35
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
2333:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2333b
	mov eax, 0
	mov DWORD PTR [edi+96], eax
2334:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+96]
	add eax, eax
	add eax, eax
	add ebx, eax
	mov ecx, DWORD PTR [ebx]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 34
	add ebp, edi
	add ebp, 160
	add ebp, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul esi, edx, 30
	add esi, edi
	add esi, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov ebx, 0
2335:
	mov eax, DWORD PTR [esi]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2335b
	mov DWORD PTR [ebp], ebx
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+96]
	add eax, 1
	mov DWORD PTR [edi+96], eax
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	shr ecx, 2
	cmp eax, ecx
	jne 2334b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 19
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 19
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2336:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2336b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 21
	add eax, edi
	add eax, 160
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 20
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+24], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 21
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+28], ebx
	mov eax, DWORD PTR [edi+24]
	or eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+32], eax
	mov eax, DWORD PTR [edi+32]
	xor eax, 1
	mov DWORD PTR [edi+32], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	add esi, edx
	add esi, edx
	sub esi, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	sub edx, eax
	sub edx, eax
	je 2337f
2338:
	mov eax, 0
	mov DWORD PTR [esi], eax
	add esi, 4
	sub edx, 4
	jne 2338b
2337:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
2339:
	or ecx, DWORD PTR [esi]
	add esi, 4
	sub edx, 4
	jne 2339b
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov eax, DWORD PTR [edi+112]
	mov DWORD PTR [edi+124], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	or eax, DWORD PTR [esi]
	mov DWORD PTR [esi], eax
	mov eax, 0
	mov DWORD PTR [edi+104], eax
	mov DWORD PTR [edi+108], eax
	mov eax, 1024
	mov DWORD PTR [edi+120], eax
2340:
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [edi+120]
	cmp ecx, eax
	jb 2341f
	jmp 2342f
2341:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	add esi, edx
	add esi, edx
	mov edx, DWORD PTR [edi+120]
	sub esi, edx
	mov ecx, 0
2343:
	or ecx, DWORD PTR [esi]
	add esi, 4
	sub edx, 4
	jne 2343b
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov edx, 0
	sub edx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [edi+120]
	shr eax, 2
	and edx, eax
	add edx, DWORD PTR [edi+104]
	mov DWORD PTR [edi+104], edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2344:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2344b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [edi+120]
	add ebp, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
2345:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 2345b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2346f
	jmp 2347f
2346:
2348:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2348b
2347:
	and edi, 15
	jne 2349f
	jmp 2350f
2349:
2351:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2351b
2350:
	mov edi, DWORD PTR [esp+44]
2342:
	mov eax, DWORD PTR [edi+120]
	shr eax, 1
	mov DWORD PTR [edi+120], eax
	cmp eax, 4
	jae 2340b
	mov eax, 16
	mov DWORD PTR [edi+128], eax
2352:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	add esi, edx
	add esi, edx
	sub esi, 4
	mov eax, DWORD PTR [esi]
	mov ecx, eax
	mov edx, DWORD PTR [edi+128]
2353:
	add eax, eax
	sub edx, 1
	jne 2353b
	mov edx, DWORD PTR [edi+128]
2354:
	shr eax, 1
	sub edx, 1
	jne 2354b
	xor ecx, eax
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov edx, 0
	sub edx, DWORD PTR [edi+112]
	and edx, DWORD PTR [edi+128]
	add edx, DWORD PTR [edi+108]
	mov DWORD PTR [edi+108], edx
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 20
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2355f
	jmp 2356f
2355:
2357:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2357b
2356:
	and edi, 15
	jne 2358f
	jmp 2359f
2358:
2360:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2360b
2359:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2361:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2361b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2362f
	jmp 2363f
2362:
2364:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2364b
2363:
	and edi, 15
	jne 2365f
	jmp 2366f
2365:
2367:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2367b
2366:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	shr eax, 1
	mov DWORD PTR [edi+128], eax
	cmp eax, 2
	jae 2352b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2368:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2368b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 20
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	add eax, edx
	add eax, edx
	sub eax, 4
	mov ebp, DWORD PTR [eax]
	sub eax, 4
	mov edx, DWORD PTR [eax]
	mov DWORD PTR [edi+36], edx
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, 32
	mov DWORD PTR [edi+48], eax
2369:
	mov eax, ecx
	shr eax, 30
	add esi, esi
	add esi, esi
	add esi, eax
	mov eax, ebp
	shr eax, 30
	add ecx, ecx
	add ecx, ecx
	add ecx, eax
	mov edx, DWORD PTR [edi+36]
	mov eax, edx
	shr eax, 30
	add ebp, ebp
	add ebp, ebp
	add ebp, eax
	add edx, edx
	add edx, edx
	mov DWORD PTR [edi+36], edx
	mov eax, ebx
	add eax, eax
	add eax, eax
	or eax, 1
	mov DWORD PTR [edi+40], eax
	mov edx, ebx
	shr edx, 30
	mov DWORD PTR [edi+44], edx
	cmp ecx, eax
	mov eax, esi
	sbb eax, edx
	sbb eax, eax
	xor eax, -1
	mov edx, DWORD PTR [edi+40]
	and edx, eax
	mov DWORD PTR [edi+40], edx
	mov edx, DWORD PTR [edi+44]
	and edx, eax
	and eax, 1
	add ebx, ebx
	add ebx, eax
	mov eax, DWORD PTR [edi+40]
	sub ecx, eax
	sbb esi, edx
	mov eax, DWORD PTR [edi+48]
	sub eax, 1
	mov DWORD PTR [edi+48], eax
	jne 2369b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 20
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	add eax, edx
	add eax, edx
	sub eax, 4
	mov DWORD PTR [eax], esi
	sub eax, 4
	mov DWORD PTR [eax], ecx
	mov DWORD PTR [edi+60], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 7
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	add eax, edx
	sub eax, 4
	mov edx, ebx
	add edx, edx
	mov DWORD PTR [eax], edx
	mov edx, ebx
	shr edx, 31
	mov DWORD PTR [eax+4], edx
	mov esi, DWORD PTR [edi+60]
	mov edx, esi
	xor edx, -1
	mov ecx, 0
	mov edi, 32
2370:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 2370b
	mov edi, DWORD PTR [esp+44]
	mov DWORD PTR [edi+64], ecx
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	shr eax, 2
	sub eax, 1
	mov DWORD PTR [edi+96], eax
	je 2371f
2372:
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	add esi, edx
	sub esi, 16
	add ebx, edx
	sub ebx, 16
	mov ecx, DWORD PTR [esi+4]
	and ecx, 1
	ror ecx, 1
	mov eax, DWORD PTR [esi]
	shr eax, 1
	or eax, ecx
	mov DWORD PTR [edi+80], eax
	mov ecx, DWORD PTR [ebx+4]
	and ecx, 1
	ror ecx, 1
	mov eax, DWORD PTR [ebx]
	shr eax, 1
	or eax, ecx
	mov DWORD PTR [edi+88], eax
	mov ecx, DWORD PTR [esi+12]
	and ecx, 1
	ror ecx, 1
	mov eax, DWORD PTR [esi+8]
	shr eax, 1
	or eax, ecx
	mov DWORD PTR [edi+84], eax
	mov edx, eax
	mov ecx, DWORD PTR [esi+8]
	and ecx, 1
	ror ecx, 1
	mov eax, DWORD PTR [esi+4]
	shr eax, 1
	or eax, ecx
	mov ebp, eax
	mov eax, edx
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+68], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+68]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+76], ecx
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	mov ecx, DWORD PTR [edi+76]
	mov DWORD PTR [ebx], ecx
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebp, eax, 14
	add ebp, edi
	add ebp, 160
	mov eax, 0
	mov DWORD PTR [ebp], eax
	mov edi, edx
2373:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2373b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	mov eax, DWORD PTR [ebx]
	add eax, eax
	mov edx, DWORD PTR [ebx+4]
	adc edx, 0
	sub eax, 1
	sbb edx, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], edx
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebp, eax, 14
	add ebp, edi
	add ebp, 160
	mov eax, ebp
	add eax, edx
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov DWORD PTR [edi+48], ecx
	mov esi, 0
	mov edi, edx
	add edi, 4
2374:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2374b
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	mov ecx, DWORD PTR [edi+48]
	and ecx, 2
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebx+4]
	sub eax, ecx
	sbb edx, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], edx
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebp, eax, 14
	add ebp, edi
	add ebp, 160
	mov eax, ebp
	add eax, edx
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov DWORD PTR [edi+48], ecx
	mov esi, 0
	mov edi, edx
	add edi, 4
2375:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2375b
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	mov ecx, DWORD PTR [edi+48]
	and ecx, 2
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebx+4]
	sub eax, ecx
	sbb edx, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], edx
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebp, eax, 14
	add ebp, edi
	add ebp, 160
	mov eax, ebp
	add eax, edx
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov DWORD PTR [edi+48], ecx
	mov esi, 0
	mov edi, edx
	add edi, 4
2376:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2376b
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	mov ecx, DWORD PTR [edi+48]
	and ecx, 2
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebx+4]
	sub eax, ecx
	sbb edx, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], edx
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebx+4]
	add eax, 1
	adc edx, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], edx
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	add esi, eax
	add esi, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add ebx, eax
	mov edx, DWORD PTR [esp+24]
	add edx, 3
	shr edx, 2
	add edx, edx
	add edx, edx
	sub edx, eax
	add edx, 8
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebp, eax, 14
	add ebp, edi
	add ebp, 160
	add edx, 4
2377:
	mov eax, DWORD PTR [ebp]
	mov DWORD PTR [esi], eax
	add ebp, 4
	add esi, 4
	sub edx, 4
	jne 2377b
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	mov DWORD PTR [edi+96], eax
	jne 2372b
2371:
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 20
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov ecx, 0
2378:
	or ecx, DWORD PTR [esi]
	add esi, 4
	sub edx, 4
	jne 2378b
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov eax, DWORD PTR [edi+112]
	mov DWORD PTR [edi+52], eax
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
2379:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 2379b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov eax, 512
	mov DWORD PTR [edi+120], eax
2380:
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [edi+120]
	cmp ecx, eax
	jb 2381f
	jmp 2382f
2381:
	mov eax, DWORD PTR [edi+104]
	shr eax, 1
	mov edx, DWORD PTR [edi+120]
	shr edx, 2
	and eax, edx
	cmp eax, 1
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2383:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2383b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 7
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [edi+120]
	add esi, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
2384:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 2384b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2385f
	jmp 2386f
2385:
2387:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2387b
2386:
	and edi, 15
	jne 2388f
	jmp 2389f
2388:
2390:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2390b
2389:
	mov edi, DWORD PTR [esp+44]
2382:
	mov eax, DWORD PTR [edi+120]
	shr eax, 1
	mov DWORD PTR [edi+120], eax
	cmp eax, 4
	jae 2380b
	mov eax, DWORD PTR [edi+104]
	and eax, 1
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov edx, DWORD PTR [edi+108]
	shr edx, 1
	add eax, edx
	mov DWORD PTR [edi+108], eax
	mov eax, 16
	mov DWORD PTR [edi+128], eax
2391:
	mov eax, DWORD PTR [edi+108]
	and eax, DWORD PTR [edi+128]
	cmp eax, 1
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2392f
	jmp 2393f
2392:
2394:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2394b
2393:
	and edi, 15
	jne 2395f
	jmp 2396f
2395:
2397:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2397b
2396:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2398:
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
2399:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 2399b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2398b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, edi
	add edi, 24
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2400f
	jmp 2401f
2400:
2402:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2402b
2401:
	and edi, 15
	jne 2403f
	jmp 2404f
2403:
2405:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2405b
2404:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	shr eax, 1
	mov DWORD PTR [edi+128], eax
	cmp eax, 1
	jae 2391b
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul esi, edx, 7
	add esi, edi
	add esi, 160
	mov eax, DWORD PTR [esi]
	sub eax, DWORD PTR [edi+124]
	mov DWORD PTR [esi], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2406f
	jmp 2407f
2406:
2408:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2408b
2407:
	and edi, 15
	jne 2409f
	jmp 2410f
2409:
2411:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2411b
2410:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul edx, edx, 5
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+44]
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
2412:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 2412b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 30
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul edx, edx, 6
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
2413:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 2413b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [edi+144]
	and eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+132], eax
	mov eax, DWORD PTR [edi+132]
	and eax, DWORD PTR [edi+20]
	mov DWORD PTR [edi+132], eax
	mov eax, DWORD PTR [edi+132]
	and eax, DWORD PTR [edi+32]
	mov DWORD PTR [edi+132], eax
	mov eax, DWORD PTR [edi+132]
	and eax, DWORD PTR [edi+52]
	mov DWORD PTR [edi+132], eax
	mov ecx, DWORD PTR [edi+132]
	sub ecx, 1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2414f
	jmp 2415f
2414:
2416:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2416b
2415:
	and edi, 15
	jne 2417f
	jmp 2418f
2417:
2419:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2419b
2418:
	mov edi, DWORD PTR [esp+44]
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul esi, edx, 5
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2420:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2420b
	mov ecx, DWORD PTR [edi+132]
	sub ecx, 1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 6
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2421f
	jmp 2422f
2421:
2423:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2423b
2422:
	and edi, 15
	jne 2424f
	jmp 2425f
2424:
2426:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2426b
2425:
	mov edi, DWORD PTR [esp+44]
	mov ebx, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul esi, edx, 6
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2427:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2427b
	mov eax, DWORD PTR [edi+132]
21:
	mov ebx, DWORD PTR [edi]
	mov ebp, DWORD PTR [edi+4]
	mov esi, DWORD PTR [edi+8]
	mov edi, DWORD PTR [edi+12]
	pxor xmm0, xmm0
	lea esp, [esp-96]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	lea esp, [esp+96]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6

vg_rsa_check_key:
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], ebp
	mov DWORD PTR [eax+8], esi
	mov DWORD PTR [eax+12], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	movzx eax, BYTE PTR [esi]
	mov ebx, esi
	add ebx, ecx
	sub ebx, 1
	movzx edx, BYTE PTR [ebx]
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov ebp, ecx
	sub ebp, 64
	ror ebp, 24
	add ebp, eax
	sub ebp, 128
	shr ebp, 31
	and edx, 1
	xor edx, 1
	or ebx, edx
	or ebx, ebp
	cmp ebx, 0
	je 20f
	mov eax, 0
	jmp 21f
20:
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	mov ebx, 0
	mov edx, 0
22:
	movzx eax, BYTE PTR [esi]
	mov ebp, ebx
	shr ebp, 24
	ror edx, 24
	and edx, -256
	add edx, ebp
	ror ebx, 24
	and ebx, -256
	add ebx, eax
	mov ebp, edx
	shr ebp, 1
	cmp ebp, 0
	je 23f
	mov edx, 2
23:
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 22b
	mov ebp, edx
	shr ebp, 1
	mov eax, ebx
	and eax, 1
	xor eax, 1
	or ebp, eax
	cmp ebp, 0
	je 24f
	mov eax, 0
	jmp 25f
24:
	mov ebp, ebx
	xor ebp, 1
	or ebp, edx
	cmp ebp, 0
	je 26f
	mov eax, 1
	jmp 27f
26:
	mov eax, 0
27:
25:
	cmp eax, 0
	je 28f
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	imul ecx, edx, 24
	mov eax, 0
210:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 210b
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	add esi, ecx
	sub esi, 1
211:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 211b
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 3
	add ebx, edi
	add ebx, 160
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
	mov esi, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	add esi, ecx
	sub esi, 1
213:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 213b
	mov esi, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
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
	mov esi, DWORD PTR [esp+36]
	mov ecx, DWORD PTR [esp+40]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 160
	add esi, ecx
	sub esi, 1
215:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 215b
	mov esi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+48]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 6
	add ebx, edi
	add ebx, 160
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
	mov esi, DWORD PTR [esp+52]
	mov ecx, DWORD PTR [esp+56]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	add esi, ecx
	sub esi, 1
217:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 217b
	mov esi, DWORD PTR [esp+60]
	mov ecx, DWORD PTR [esp+64]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	add esi, ecx
	sub esi, 1
218:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 218b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, edi
	add eax, 160
	add eax, edx
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 4
	add eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+120], eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, eax
	and ecx, 7
	mov edx, DWORD PTR [esp+32]
	add edx, edx
	sub edx, eax
	or ecx, edx
	mov edx, DWORD PTR [esp+40]
	add edx, edx
	sub edx, eax
	or ecx, edx
	cmp eax, 128
	sbb edx, edx
	or ecx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add ebx, eax
	sub ebx, 4
	mov eax, DWORD PTR [ebx]
	xor eax, -1
	shr eax, 31
	or ecx, eax
	mov DWORD PTR [edi+144], ecx
	mov eax, DWORD PTR [edi+144]
	cmp eax, 0
	je 219f
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
221:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 221b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
222:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 222b
	mov eax, 0
	mov DWORD PTR [edi+96], eax
223:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+96]
	add eax, eax
	add eax, eax
	add ebx, eax
	mov ecx, DWORD PTR [ebx]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	add ebp, eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 4
	add esi, edi
	add esi, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov ebx, 0
224:
	mov eax, DWORD PTR [esi]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 224b
	mov DWORD PTR [ebp], ebx
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+96]
	add eax, 1
	mov DWORD PTR [edi+96], eax
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	shr ecx, 2
	cmp eax, ecx
	jne 223b
	jmp 220f
219:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
225:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 225b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
226:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 226b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 12
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add eax, ecx
	mov ecx, 0
	mov DWORD PTR [eax+4], ecx
	mov eax, 0
	mov DWORD PTR [edi+96], eax
227:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+96]
	add eax, eax
	add eax, eax
	add ebx, eax
	mov ecx, DWORD PTR [ebx]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	add ebp, eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 4
	add esi, edi
	add esi, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	shr edi, 1
	mov ebx, 0
228:
	mov eax, DWORD PTR [esi]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 228b
	mov DWORD PTR [ebp], ebx
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+96]
	add eax, 1
	mov DWORD PTR [edi+96], eax
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	shr ecx, 2
	shr ecx, 1
	cmp eax, ecx
	jne 227b
220:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
229:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	or ecx, eax
	add ebp, 4
	add ebx, 4
	sub edx, 4
	jne 229b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
230:
	or ecx, DWORD PTR [ebp]
	add ebp, 4
	sub edx, 4
	jne 230b
	mov eax, 0
	sub eax, ecx
	or eax, ecx
	shr eax, 31
	xor eax, 1
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 4
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 231f
	jmp 232f
231:
233:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 233b
232:
	and edi, 15
	jne 234f
	jmp 235f
234:
236:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 236b
235:
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 10
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	or ecx, 1
	xor ecx, 1
	mov DWORD PTR [eax], ecx
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 237f
	jmp 238f
237:
239:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 239b
238:
	and edi, 15
	jne 240f
	jmp 241f
240:
242:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 242b
241:
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 11
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	or ecx, 1
	xor ecx, 1
	mov DWORD PTR [eax], ecx
	mov eax, DWORD PTR [esp+8]
	mov ecx, eax
	and ecx, 7
	mov edx, DWORD PTR [esp+32]
	add edx, edx
	sub edx, eax
	or ecx, edx
	mov edx, DWORD PTR [esp+40]
	add edx, edx
	sub edx, eax
	or ecx, edx
	cmp eax, 128
	sbb edx, edx
	or ecx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add ebx, eax
	sub ebx, 4
	mov eax, DWORD PTR [ebx]
	xor eax, -1
	shr eax, 31
	or ecx, eax
	mov DWORD PTR [edi+144], ecx
	mov eax, DWORD PTR [edi+144]
	cmp eax, 0
	je 243f
	mov esi, 3
245:
	cmp esi, 3
	je 246f
	cmp esi, 2
	je 248f
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 250f
	jmp 251f
250:
252:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 252b
251:
	and edi, 15
	jne 253f
	jmp 254f
253:
255:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 255b
254:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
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
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 258b
257:
	and edi, 15
	jne 259f
	jmp 260f
259:
261:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 261b
260:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 4
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 262f
	jmp 263f
262:
264:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 264b
263:
	and edi, 15
	jne 265f
	jmp 266f
265:
267:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 267b
266:
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [esp+40]
	ror eax, 13
	add esi, eax
	jmp 249f
248:
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 268f
	jmp 269f
268:
270:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 270b
269:
	and edi, 15
	jne 271f
	jmp 272f
271:
273:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 273b
272:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 274f
	jmp 275f
274:
276:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 276b
275:
	and edi, 15
	jne 277f
	jmp 278f
277:
279:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 279b
278:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 280f
	jmp 281f
280:
282:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 282b
281:
	and edi, 15
	jne 283f
	jmp 284f
283:
285:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 285b
284:
	mov edi, DWORD PTR [esp+68]
	add esi, 2162688
249:
	jmp 247f
246:
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 286f
	jmp 287f
286:
288:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 288b
287:
	and edi, 15
	jne 289f
	jmp 290f
289:
291:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 291b
290:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 292f
	jmp 293f
292:
294:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 294b
293:
	and edi, 15
	jne 295f
	jmp 296f
295:
297:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 297b
296:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 298f
	jmp 299f
298:
2100:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2100b
299:
	and edi, 15
	jne 2101f
	jmp 2102f
2101:
2103:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2103b
2102:
	mov edi, DWORD PTR [esp+68]
	add esi, 2162688
247:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2104f
	jmp 2105f
2104:
2106:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2106b
2105:
	and edi, 15
	jne 2107f
	jmp 2108f
2107:
2109:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2109b
2108:
	mov edi, DWORD PTR [esp+68]
2110:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 16
	add eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+104], eax
	mov ecx, 0
	sub ecx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 19
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2111f
	jmp 2112f
2111:
2113:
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
	jne 2113b
2112:
	and edx, 15
	jne 2114f
	jmp 2115f
2114:
2116:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 2116b
2115:
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 20
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 21
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 22
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+108], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 21
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 18
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2117f
	jmp 2118f
2117:
2119:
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
	jne 2119b
2118:
	and edx, 15
	jne 2120f
	jmp 2121f
2120:
2122:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 2122b
2121:
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 20
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 21
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 22
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+108], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 21
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 17
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2123f
	jmp 2124f
2123:
2125:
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
	jne 2125b
2124:
	and edx, 15
	jne 2126f
	jmp 2127f
2126:
2128:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 2128b
2127:
	mov edi, DWORD PTR [esp+68]
	mov ebx, 0
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add ebp, edx
	mov DWORD PTR [ebp], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
2129:
	mov eax, DWORD PTR [ebp+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [ebp]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [ebp], ecx
	add ebp, 4
	sub edx, 4
	jne 2129b
	mov eax, DWORD PTR [ebp]
	shr eax, 1
	mov DWORD PTR [ebp], eax
	sub esi, 65536
	cmp esi, 65536
	jae 2110b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	sub esi, 1
	cmp esi, 0
	jne 245b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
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
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2132b
2131:
	and edi, 15
	jne 2133f
	jmp 2134f
2133:
2135:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2135b
2134:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2136f
	jmp 2137f
2136:
2138:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2138b
2137:
	and edi, 15
	jne 2139f
	jmp 2140f
2139:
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
2140:
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2142:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2142b
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
2143:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
2144:
	cmp edx, 32
	jae 2145f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2146f
2145:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	adc eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	adc eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	adc eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	adc eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	adc eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	adc eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	adc eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2146:
	cmp edx, 0
	jne 2144b
	mov edi, DWORD PTR [esp+68]
	mov eax, ecx
	and eax, 1
	mov DWORD PTR [edi+136], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 13
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 4
	mov ecx, 0
2147:
	cmp edx, 32
	jae 2148f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2149f
2148:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	adc eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	adc eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	adc eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	adc eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	adc eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	adc eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	adc eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2149:
	cmp edx, 0
	jne 2147b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 13
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+136]
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 15
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 4
	mov ecx, 0
2150:
	cmp edx, 32
	jae 2151f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2152f
2151:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	sbb eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	sbb eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	sbb eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	sbb eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	sbb eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	sbb eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	sbb eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2152:
	cmp edx, 0
	jne 2150b
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov DWORD PTR [edi+140], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2153f
	jmp 2154f
2153:
2155:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2155b
2154:
	and edi, 15
	jne 2156f
	jmp 2157f
2156:
2158:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2158b
2157:
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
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
	jne 2143b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 6
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2159f
	jmp 2160f
2159:
2161:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2161b
2160:
	and edi, 15
	jne 2162f
	jmp 2163f
2162:
2164:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2164b
2163:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2165f
	jmp 2166f
2165:
2167:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2167b
2166:
	and edi, 15
	jne 2168f
	jmp 2169f
2168:
2170:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2170b
2169:
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2171:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2171b
	mov esi, DWORD PTR [esp+8]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
2172:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
2173:
	cmp edx, 32
	jae 2174f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2175f
2174:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	adc eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	adc eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	adc eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	adc eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	adc eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	adc eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	adc eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2175:
	cmp edx, 0
	jne 2173b
	mov edi, DWORD PTR [esp+68]
	mov eax, ecx
	and eax, 1
	mov DWORD PTR [edi+136], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 13
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 4
	mov ecx, 0
2176:
	cmp edx, 32
	jae 2177f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2178f
2177:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	adc eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	adc eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	adc eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	adc eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	adc eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	adc eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	adc eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2178:
	cmp edx, 0
	jne 2176b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 13
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+136]
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 15
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 4
	mov ecx, 0
2179:
	cmp edx, 32
	jae 2180f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2181f
2180:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	sbb eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	sbb eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	sbb eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	sbb eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	sbb eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	sbb eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	sbb eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2181:
	cmp edx, 0
	jne 2179b
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov DWORD PTR [edi+140], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2182f
	jmp 2183f
2182:
2184:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2184b
2183:
	and edi, 15
	jne 2185f
	jmp 2186f
2185:
2187:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2187b
2186:
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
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
	jne 2172b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	jmp 244f
243:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2188:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2188b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2189:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2189b
	mov eax, 0
	mov DWORD PTR [edi+96], eax
2190:
	mov edx, DWORD PTR [esp+8]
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
	mov ecx, DWORD PTR [ebx]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	add ebp, eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 6
	add esi, edi
	add esi, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov ebx, 0
2191:
	mov eax, DWORD PTR [esi]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2191b
	mov DWORD PTR [ebp], ebx
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+96]
	add eax, 1
	mov DWORD PTR [edi+96], eax
	cmp eax, 2
	jne 2190b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 10
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+32]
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
2192:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 2192b
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+64], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2193:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2193b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 16
	add esi, edi
	add esi, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ecx, 8
	add esi, ecx
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	sub ecx, 4
	sub esi, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2194f
2195:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2195b
2194:
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [esp+32]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	add eax, 8
	shr eax, 2
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	shr ecx, 2
	sub eax, ecx
	add eax, 1
	mov DWORD PTR [edi+72], eax
2196:
	mov edx, DWORD PTR [esp+8]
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
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 18
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+80], eax
	mov ebp, DWORD PTR [ebx+4]
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+84], eax
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+68], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+68]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+76], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 18
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [edi+92]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ebp, 4
2197:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2197b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, ebp
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
2198:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2198b
	mov eax, DWORD PTR [ebp]
	sub eax, esi
	mov DWORD PTR [ebp], eax
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 19
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2199:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2199b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2196b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2200:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2200b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2201:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2201b
	mov eax, 0
	mov DWORD PTR [edi+96], eax
2202:
	mov edx, DWORD PTR [esp+8]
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
	mov ecx, DWORD PTR [ebx]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	add ebp, eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 7
	add esi, edi
	add esi, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov ebx, 0
2203:
	mov eax, DWORD PTR [esi]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2203b
	mov DWORD PTR [ebp], ebx
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+96]
	add eax, 1
	mov DWORD PTR [edi+96], eax
	cmp eax, 2
	jne 2202b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 11
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+32]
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
2204:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 2204b
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+64], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2205:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2205b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 16
	add esi, edi
	add esi, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ecx, 8
	add esi, ecx
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	sub ecx, 4
	sub esi, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2206f
2207:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2207b
2206:
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [esp+32]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	add eax, 8
	shr eax, 2
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	shr ecx, 2
	sub eax, ecx
	add eax, 1
	mov DWORD PTR [edi+72], eax
2208:
	mov edx, DWORD PTR [esp+8]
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
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 18
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+80], eax
	mov ebp, DWORD PTR [ebx+4]
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+84], eax
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+68], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+68]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+76], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 18
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [edi+92]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ebp, 4
2209:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2209b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, ebp
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
2210:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2210b
	mov eax, DWORD PTR [ebp]
	sub eax, esi
	mov DWORD PTR [ebp], eax
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 19
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2211:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2211b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2208b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2212:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2212b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2213:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2213b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 16
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add eax, ecx
	mov ecx, 0
	mov DWORD PTR [eax+4], ecx
	mov eax, 0
	mov DWORD PTR [edi+96], eax
2214:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+96]
	add eax, eax
	add eax, eax
	add ebx, eax
	mov ecx, DWORD PTR [ebx]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 160
	add ebp, eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 5
	add esi, edi
	add esi, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	shr edi, 1
	mov ebx, 0
2215:
	mov eax, DWORD PTR [esi]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2215b
	mov DWORD PTR [ebp], ebx
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+96]
	add eax, 1
	mov DWORD PTR [edi+96], eax
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	shr ecx, 2
	shr ecx, 1
	cmp eax, ecx
	jne 2214b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 4
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+32]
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
2216:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 2216b
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+64], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2217:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2217b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 16
	add esi, edi
	add esi, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add esi, ecx
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	sub ecx, 4
	sub esi, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2218f
2219:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2219b
2218:
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	shr eax, 2
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	shr ecx, 2
	sub eax, ecx
	add eax, 1
	mov DWORD PTR [edi+72], eax
2220:
	mov edx, DWORD PTR [esp+8]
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
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 18
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+80], eax
	mov ebp, DWORD PTR [ebx+4]
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+84], eax
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+68], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+68]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+76], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 18
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [edi+92]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ebp, 4
2221:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2221b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, ebp
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
2222:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2222b
	mov eax, DWORD PTR [ebp]
	sub eax, esi
	mov DWORD PTR [ebp], eax
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 19
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2223:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2223b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2220b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 18
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 10
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+32]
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
2224:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 2224b
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+64], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2225:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2225b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 9
	add esi, edi
	add esi, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add esi, ecx
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	sub ecx, 4
	sub esi, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2226f
2227:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2227b
2226:
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	shr eax, 2
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	shr ecx, 2
	sub eax, ecx
	add eax, 1
	mov DWORD PTR [edi+72], eax
2228:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+92], eax
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 13
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+80], eax
	mov ebp, DWORD PTR [ebx+4]
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+84], eax
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+68], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+68]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+76], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 13
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [edi+92]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ebp, 4
2229:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2229b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, ebp
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
2230:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2230b
	mov eax, DWORD PTR [ebp]
	sub eax, esi
	mov DWORD PTR [ebp], eax
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 19
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2231:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2231b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2228b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 6
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 11
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+32]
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
2232:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 2232b
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+64], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2233:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2233b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 9
	add esi, edi
	add esi, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add esi, ecx
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	sub ecx, 4
	sub esi, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2234f
2235:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2235b
2234:
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	shr eax, 2
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	shr ecx, 2
	sub eax, ecx
	add eax, 1
	mov DWORD PTR [edi+72], eax
2236:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+92], eax
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 13
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+80], eax
	mov ebp, DWORD PTR [ebx+4]
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+84], eax
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+68], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+68]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+76], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 13
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [edi+92]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ebp, 4
2237:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2237b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, ebp
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
2238:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2238b
	mov eax, DWORD PTR [ebp]
	sub eax, esi
	mov DWORD PTR [ebp], eax
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 19
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2239:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2239b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2236b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
244:
	mov eax, DWORD PTR [edi+120]
	jmp 29f
28:
	mov eax, 0
29:
21:
	mov ebx, DWORD PTR [edi]
	mov ebp, DWORD PTR [edi+4]
	mov esi, DWORD PTR [edi+8]
	mov edi, DWORD PTR [edi+12]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-20]
	movdqu XMMWORD PTR [esp], xmm0
	mov DWORD PTR [esp+16], ecx
	lea esp, [esp+20]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6

vg_rsa_crt_values:
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], ebp
	mov DWORD PTR [eax+8], esi
	mov DWORD PTR [eax+12], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
	movzx eax, BYTE PTR [esi]
	mov ebx, esi
	add ebx, ecx
	sub ebx, 1
	movzx edx, BYTE PTR [ebx]
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov ebp, ecx
	sub ebp, 64
	ror ebp, 24
	add ebp, eax
	sub ebp, 128
	shr ebp, 31
	and edx, 1
	xor edx, 1
	or ebx, edx
	or ebx, ebp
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
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	mov eax, 0
23:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 23b
	mov esi, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	mov eax, 0
24:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 24b
	jmp 21f
20:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	imul ecx, edx, 25
	mov eax, 0
25:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 25b
	mov esi, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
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
	mov esi, DWORD PTR [esp+36]
	mov ecx, DWORD PTR [esp+40]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	add esi, ecx
	sub esi, 1
27:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 27b
	mov esi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+48]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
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
	mov esi, DWORD PTR [esp+52]
	mov ecx, DWORD PTR [esp+56]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 24
	add ebx, edi
	add ebx, 160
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
	imul eax, edx, 17
	add eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [esp+32]
	mov ecx, eax
	and ecx, 7
	mov edx, DWORD PTR [esp+40]
	add edx, edx
	sub edx, eax
	or ecx, edx
	mov edx, DWORD PTR [esp+48]
	add edx, edx
	sub edx, eax
	or ecx, edx
	cmp eax, 128
	sbb edx, edx
	or ecx, edx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add ebx, eax
	sub ebx, 4
	mov eax, DWORD PTR [ebx]
	xor eax, -1
	shr eax, 31
	or ecx, eax
	mov DWORD PTR [edi+144], ecx
	mov eax, DWORD PTR [edi+144]
	cmp eax, 0
	je 210f
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
212:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 212b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 23
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
213:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 213b
	mov eax, 0
	mov DWORD PTR [edi+96], eax
214:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+96]
	add eax, eax
	add eax, eax
	add ebx, eax
	mov ecx, DWORD PTR [ebx]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	add ebp, eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 17
	add esi, edi
	add esi, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov ebx, 0
215:
	mov eax, DWORD PTR [esi]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 215b
	mov DWORD PTR [ebp], ebx
	mov edi, DWORD PTR [esp+60]
	mov eax, DWORD PTR [edi+96]
	add eax, 1
	mov DWORD PTR [edi+96], eax
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	shr ecx, 2
	cmp eax, ecx
	jne 214b
	jmp 211f
210:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
216:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 216b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 23
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
217:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 217b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 22
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add eax, ecx
	mov ecx, 0
	mov DWORD PTR [eax+4], ecx
	mov eax, 0
	mov DWORD PTR [edi+96], eax
218:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+96]
	add eax, eax
	add eax, eax
	add ebx, eax
	mov ecx, DWORD PTR [ebx]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	add ebp, eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 17
	add esi, edi
	add esi, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	shr edi, 1
	mov ebx, 0
219:
	mov eax, DWORD PTR [esi]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp], eax
	mov ebx, edx
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 219b
	mov DWORD PTR [ebp], ebx
	mov edi, DWORD PTR [esp+60]
	mov eax, DWORD PTR [edi+96]
	add eax, 1
	mov DWORD PTR [edi+96], eax
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	shr ecx, 2
	shr ecx, 1
	cmp eax, ecx
	jne 218b
211:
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
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
220:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	or ecx, eax
	add ebp, 4
	add ebx, 4
	sub edx, 4
	jne 220b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
221:
	or ecx, DWORD PTR [ebp]
	add ebp, 4
	sub edx, 4
	jne 221b
	mov eax, 0
	sub eax, ecx
	or eax, ecx
	shr eax, 31
	xor eax, 1
	mov DWORD PTR [edi+120], eax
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
	mov ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 222f
	jmp 223f
222:
224:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 224b
223:
	and edi, 15
	jne 225f
	jmp 226f
225:
227:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 227b
226:
	mov edi, DWORD PTR [esp+60]
	mov ecx, -1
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
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 228f
	jmp 229f
228:
230:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 230b
229:
	and edi, 15
	jne 231f
	jmp 232f
231:
233:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 233b
232:
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 8
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	or ecx, 1
	mov DWORD PTR [eax], ecx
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
	jne 234f
	jmp 235f
234:
236:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 236b
235:
	and edi, 15
	jne 237f
	jmp 238f
237:
239:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 239b
238:
	mov edi, DWORD PTR [esp+60]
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
	imul eax, edx, 15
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
	mov edi, DWORD PTR [esp+60]
	mov ebx, ecx
	and ebx, 1
	mov eax, DWORD PTR [esp+32]
	and eax, 15
	je 240f
	cmp eax, eax
	jmp 241f
240:
	mov eax, DWORD PTR [esp+32]
	cmp eax, 128
	jae 242f
	cmp eax, eax
	jmp 243f
242:
	mov eax, DWORD PTR [esp+32]
	shr eax, 1
	add eax, 1
	mov ecx, DWORD PTR [esp+40]
	cmp ecx, eax
	jb 244f
	cmp eax, eax
	jmp 245f
244:
	mov ecx, DWORD PTR [esp+48]
	cmp ecx, eax
245:
243:
241:
	jb 246f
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
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
248:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	or ecx, eax
	add ebp, 4
	add ebx, 4
	sub edx, 4
	jne 248b
	mov eax, 0
	sub eax, ecx
	or eax, ecx
	shr eax, 31
	xor eax, 1
	mov DWORD PTR [edi+16], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 8
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+16]
	add ecx, DWORD PTR [edi+16]
	mov DWORD PTR [eax], ecx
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
	jne 249f
	jmp 250f
249:
251:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 251b
250:
	and edi, 15
	jne 252f
	jmp 253f
252:
254:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 254b
253:
	mov edi, DWORD PTR [esp+60]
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
	mov edi, DWORD PTR [esp+60]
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
	jmp 247f
246:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, edi
	add eax, 160
	mov DWORD PTR [edi+52], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, edi
	add eax, 160
	add eax, edx
	mov DWORD PTR [edi+56], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 2
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+60], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 4
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+64], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 5
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+68], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 6
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+72], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 7
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+76], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 11
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+80], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 12
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+84], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 13
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+88], eax
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 14
	add eax, edi
	add eax, 160
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	shr eax, 1
	mov DWORD PTR [edi+96], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 160
	mov ebx, DWORD PTR [edi+60]
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 255f
	jmp 256f
255:
257:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 257b
256:
	and edi, 15
	jne 258f
	jmp 259f
258:
260:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 260b
259:
	mov edi, DWORD PTR [esp+60]
	mov ebp, DWORD PTR [edi+60]
	mov eax, DWORD PTR [ebp]
	xor eax, 1
	mov ebx, ebp
	add ebx, 4
	mov esi, DWORD PTR [edi+96]
	sub esi, 4
261:
	or eax, DWORD PTR [ebx]
	add ebx, 4
	sub esi, 4
	jne 261b
	sub eax, 1
	sbb eax, eax
	and eax, 2
	mov ecx, DWORD PTR [ebp]
	or ecx, eax
	mov DWORD PTR [ebp], ecx
	mov ebx, DWORD PTR [edi+60]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov ecx, -1
	mov ebp, DWORD PTR [edi+52]
	mov ebx, DWORD PTR [edi+76]
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 262f
	jmp 263f
262:
264:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 264b
263:
	and edi, 15
	jne 265f
	jmp 266f
265:
267:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 267b
266:
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov ebp, DWORD PTR [edi+84]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	mov eax, 0
268:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 268b
	mov ecx, DWORD PTR [edi+160]
	and ecx, 1
	sub ecx, 1
	mov ebp, DWORD PTR [edi+60]
	mov ebx, DWORD PTR [edi+84]
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 269f
	jmp 270f
269:
271:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 271b
270:
	and edi, 15
	jne 272f
	jmp 273f
272:
274:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 274b
273:
	mov edi, DWORD PTR [esp+60]
	mov ebp, DWORD PTR [edi+76]
	mov ebx, DWORD PTR [edi+84]
	mov edx, DWORD PTR [edi+96]
	add edx, 4
	mov edi, DWORD PTR [edi+76]
	mov ecx, 0
275:
	cmp edx, 32
	jae 276f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 277f
276:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	adc eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	adc eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	adc eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	adc eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	adc eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	adc eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	adc eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
277:
	cmp edx, 0
	jne 275b
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov ebp, DWORD PTR [edi+60]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
278:
	mov eax, DWORD PTR [ebp]
	mov DWORD PTR [esi], eax
	add ebp, 4
	add esi, 16
	sub ecx, 1
	jne 278b
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov ebp, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
279:
	mov eax, DWORD PTR [ebp]
	mov DWORD PTR [esi+4], eax
	add ebp, 4
	add esi, 16
	sub ecx, 1
	jne 279b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	mov eax, 0
280:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 280b
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
281:
	mov eax, DWORD PTR [ebp]
	mov DWORD PTR [esi], eax
	add ebp, 4
	add esi, 20
	sub ecx, 1
	jne 281b
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
282:
	mov eax, DWORD PTR [ebp]
	mov DWORD PTR [esi+4], eax
	add ebp, 4
	add esi, 20
	sub ecx, 1
	jne 282b
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov ebp, DWORD PTR [edi+60]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
283:
	mov eax, DWORD PTR [ebp]
	mov DWORD PTR [esi+16], eax
	add ebp, 4
	add esi, 20
	sub ecx, 1
	jne 283b
	mov eax, DWORD PTR [edi+80]
	add eax, 20
	mov ecx, 1
	mov DWORD PTR [eax+4], ecx
	mov eax, 1
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [edi+60]
	mov ebx, DWORD PTR [eax]
	mov ecx, ebx
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+44], eax
	mov eax, DWORD PTR [edi+96]
	add eax, 0
	shr eax, 2
	mov ecx, eax
	add eax, ecx
	add eax, ecx
	add eax, 2
	shr eax, 1
	mov DWORD PTR [edi+100], eax
284:
	mov ebx, DWORD PTR [edi+64]
	add ebx, 16
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+24], eax
	mov eax, 1
	mov DWORD PTR [edi+28], eax
	mov eax, 0
	mov DWORD PTR [edi+32], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov eax, 1
	mov DWORD PTR [edi+40], eax
	mov esi, 30
285:
	sub esi, 1
	mov eax, DWORD PTR [edi+24]
	mov edx, DWORD PTR [edi+16]
	mov ebx, edx
	and eax, 1
	mov ecx, 0
	sub ecx, eax
	shr edx, 31
	sub edx, 1
	and edx, ecx
	mov eax, ebx
	xor eax, edx
	sub eax, edx
	add eax, 2
	mov DWORD PTR [edi+16], eax
	mov ebx, DWORD PTR [edi+20]
	mov eax, DWORD PTR [edi+24]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+32], ebx
	mov DWORD PTR [edi+40], eax
	test esi, esi
	jne 285b
	mov eax, DWORD PTR [edi+28]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+32]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+164], eax
	mov eax, DWORD PTR [edi+36]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+168], eax
	mov eax, DWORD PTR [edi+40]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+172], eax
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
286:
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 286b
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+28]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967284]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+32]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967288], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
287:
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 287b
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+36]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967284]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+40]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967292], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov ebx, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, edx
	add esi, eax
	mov eax, DWORD PTR [esi]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+184], eax
	mov eax, DWORD PTR [esi+4]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+188], eax
	mov esi, DWORD PTR [edi+28]
	and esi, DWORD PTR [edi+184]
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+188]
	add esi, eax
	mov eax, DWORD PTR [edi+28]
	mul ebx
	mov ebp, eax
	mov eax, DWORD PTR [edi+32]
	mul ecx
	add ebp, eax
	mov eax, DWORD PTR [edi+44]
	mul ebp
	mov edx, esi
	sub edx, eax
	and edx, 1073741823
	sub esi, edx
	mov DWORD PTR [edi+192], esi
	mov esi, DWORD PTR [edi+36]
	and esi, DWORD PTR [edi+184]
	mov eax, DWORD PTR [edi+40]
	and eax, DWORD PTR [edi+188]
	add esi, eax
	mov eax, DWORD PTR [edi+36]
	mul ebx
	mov ebp, eax
	mov eax, DWORD PTR [edi+40]
	mul ecx
	add ebp, eax
	mov eax, DWORD PTR [edi+44]
	mul ebp
	mov edx, esi
	sub edx, eax
	and edx, 1073741823
	sub esi, edx
	mov DWORD PTR [edi+196], esi
	mov eax, DWORD PTR [edi+192]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+200], eax
	mov eax, DWORD PTR [edi+196]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+204], eax
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, edx
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
	mov DWORD PTR [edi+176], ebx
288:
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+200]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+36]
	and eax, DWORD PTR [edi+200]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 288b
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+200]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 20
	mov eax, DWORD PTR [esi+4294967276]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+28]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+32]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, edx
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
	mov DWORD PTR [edi+176], ebx
289:
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+204]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+36]
	and eax, DWORD PTR [edi+204]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 289b
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+204]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 20
	mov eax, DWORD PTR [esi+4294967276]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+36]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+40]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], ebx
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+64]
	add ebx, 16
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+24], eax
	mov eax, 1
	mov DWORD PTR [edi+28], eax
	mov eax, 0
	mov DWORD PTR [edi+32], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov eax, 1
	mov DWORD PTR [edi+40], eax
	mov esi, 30
290:
	sub esi, 1
	mov eax, DWORD PTR [edi+24]
	mov edx, DWORD PTR [edi+16]
	mov ebx, edx
	and eax, 1
	mov ecx, 0
	sub ecx, eax
	shr edx, 31
	sub edx, 1
	and edx, ecx
	mov eax, ebx
	xor eax, edx
	sub eax, edx
	add eax, 2
	mov DWORD PTR [edi+16], eax
	mov ebx, DWORD PTR [edi+20]
	mov eax, DWORD PTR [edi+24]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+32], ebx
	mov DWORD PTR [edi+40], eax
	test esi, esi
	jne 290b
	mov eax, DWORD PTR [edi+28]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+32]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+164], eax
	mov eax, DWORD PTR [edi+36]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+168], eax
	mov eax, DWORD PTR [edi+40]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+172], eax
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
291:
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+28]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+28]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 291b
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967288]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+28]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967292]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+32]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967280], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
292:
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+28]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+28]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 292b
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967288]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+36]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967292]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+40]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967284], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov ebx, DWORD PTR [esi+8]
	mov ecx, DWORD PTR [esi+12]
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, edx
	add esi, eax
	mov eax, DWORD PTR [esi+8]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+184], eax
	mov eax, DWORD PTR [esi+12]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+188], eax
	mov esi, DWORD PTR [edi+28]
	and esi, DWORD PTR [edi+184]
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+188]
	add esi, eax
	mov eax, DWORD PTR [edi+28]
	mul ebx
	mov ebp, eax
	mov eax, DWORD PTR [edi+32]
	mul ecx
	add ebp, eax
	mov eax, DWORD PTR [edi+44]
	mul ebp
	mov edx, esi
	sub edx, eax
	and edx, 1073741823
	sub esi, edx
	mov DWORD PTR [edi+192], esi
	mov esi, DWORD PTR [edi+36]
	and esi, DWORD PTR [edi+184]
	mov eax, DWORD PTR [edi+40]
	and eax, DWORD PTR [edi+188]
	add esi, eax
	mov eax, DWORD PTR [edi+36]
	mul ebx
	mov ebp, eax
	mov eax, DWORD PTR [edi+40]
	mul ecx
	add ebp, eax
	mov eax, DWORD PTR [edi+44]
	mul ebp
	mov edx, esi
	sub edx, eax
	and edx, 1073741823
	sub esi, edx
	mov DWORD PTR [edi+196], esi
	mov eax, DWORD PTR [edi+192]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+200], eax
	mov eax, DWORD PTR [edi+196]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+204], eax
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, edx
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
	mov DWORD PTR [edi+176], ebx
293:
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+200]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967276], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+28]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+28]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+32]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+32]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+36]
	and eax, DWORD PTR [edi+200]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 293b
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+200]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967276], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 20
	mov eax, DWORD PTR [esi+4294967284]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+28]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	mov eax, DWORD PTR [esi+4294967288]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+32]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967276], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, edx
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
	mov DWORD PTR [edi+176], ebx
294:
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+204]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+28]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+28]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+32]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+32]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+36]
	and eax, DWORD PTR [edi+204]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 294b
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+8]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+8]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+12]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+12]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+204]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 20
	mov eax, DWORD PTR [esi+4294967284]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+36]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	mov eax, DWORD PTR [esi+4294967288]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+40]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967280], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+100]
	sub esi, 1
	mov DWORD PTR [edi+100], esi
	test esi, esi
	jne 284b
	mov ebx, DWORD PTR [edi+64]
	add ebx, 16
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+24], eax
	mov eax, 1
	mov DWORD PTR [edi+28], eax
	mov eax, 0
	mov DWORD PTR [edi+32], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov eax, 1
	mov DWORD PTR [edi+40], eax
	mov esi, 30
295:
	sub esi, 1
	mov eax, DWORD PTR [edi+24]
	mov edx, DWORD PTR [edi+16]
	mov ebx, edx
	and eax, 1
	mov ecx, 0
	sub ecx, eax
	shr edx, 31
	sub edx, 1
	and edx, ecx
	mov eax, ebx
	xor eax, edx
	sub eax, edx
	add eax, 2
	mov DWORD PTR [edi+16], eax
	mov ebx, DWORD PTR [edi+20]
	mov eax, DWORD PTR [edi+24]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+32], ebx
	mov DWORD PTR [edi+40], eax
	test esi, esi
	jne 295b
	mov eax, DWORD PTR [edi+28]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+32]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+164], eax
	mov eax, DWORD PTR [edi+36]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+168], eax
	mov eax, DWORD PTR [edi+40]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+172], eax
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
296:
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 296b
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+28]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967284]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+32]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967288], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
297:
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 297b
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, ebp
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov ebp, ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 16
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+36]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	mov eax, DWORD PTR [esi+4294967284]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+40]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebp
	mov DWORD PTR [esi+4294967292], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov ebx, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, edx
	add esi, eax
	mov eax, DWORD PTR [esi]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+184], eax
	mov eax, DWORD PTR [esi+4]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+188], eax
	mov esi, DWORD PTR [edi+28]
	and esi, DWORD PTR [edi+184]
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+188]
	add esi, eax
	mov eax, DWORD PTR [edi+28]
	mul ebx
	mov ebp, eax
	mov eax, DWORD PTR [edi+32]
	mul ecx
	add ebp, eax
	mov eax, DWORD PTR [edi+44]
	mul ebp
	mov edx, esi
	sub edx, eax
	and edx, 1073741823
	sub esi, edx
	mov DWORD PTR [edi+192], esi
	mov esi, DWORD PTR [edi+36]
	and esi, DWORD PTR [edi+184]
	mov eax, DWORD PTR [edi+40]
	and eax, DWORD PTR [edi+188]
	add esi, eax
	mov eax, DWORD PTR [edi+36]
	mul ebx
	mov ebp, eax
	mov eax, DWORD PTR [edi+40]
	mul ecx
	add ebp, eax
	mov eax, DWORD PTR [edi+44]
	mul ebp
	mov edx, esi
	sub edx, eax
	and edx, 1073741823
	sub esi, edx
	mov DWORD PTR [edi+196], esi
	mov eax, DWORD PTR [edi+192]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+200], eax
	mov eax, DWORD PTR [edi+196]
	add eax, eax
	sbb eax, eax
	mov DWORD PTR [edi+204], eax
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, edx
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
	mov DWORD PTR [edi+176], ebx
298:
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+200]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+36]
	and eax, DWORD PTR [edi+200]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 298b
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+200]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 20
	mov eax, DWORD PTR [esi+4294967276]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+28]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+32]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov eax, DWORD PTR [edi+96]
	mov edx, eax
	add eax, eax
	add eax, eax
	add eax, edx
	add eax, esi
	mov DWORD PTR [edi+180], eax
	mov ebx, 0
	mov ecx, 0
	mov ebp, 0
	mov DWORD PTR [edi+176], ebx
299:
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+204]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+36]
	and eax, DWORD PTR [edi+204]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 299b
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+4]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+4]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	sbb ebp, 0
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc ebp, 0
	mov eax, DWORD PTR [esi+16]
	and eax, DWORD PTR [edi+204]
	sub ecx, eax
	sbb ebp, 0
	mov eax, ebx
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	mov ecx, ebp
	add ebp, ebp
	sbb ebp, ebp
	add esi, 20
	mov eax, DWORD PTR [esi+4294967276]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+36]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	mov eax, DWORD PTR [esi+4294967280]
	add eax, eax
	sbb eax, eax
	and eax, DWORD PTR [edi+40]
	mov edx, eax
	add edx, edx
	sbb edx, edx
	sub ebx, eax
	sbb ecx, edx
	sbb ebp, edx
	add ebx, ebx
	add ebx, ebx
	add ebx, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov ebp, DWORD PTR [edi+92]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
2100:
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebp], eax
	add ebp, 4
	add esi, 16
	sub ecx, 1
	jne 2100b
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov ebp, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
2101:
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebp], eax
	add ebp, 4
	add esi, 20
	sub ecx, 1
	jne 2101b
	mov ebp, DWORD PTR [edi+84]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	mov eax, 0
2102:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2102b
	mov ebp, DWORD PTR [edi+84]
	mov ebx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+96]
	add edx, 4
	mov edi, DWORD PTR [edi+84]
	mov ecx, 0
2103:
	cmp edx, 32
	jae 2104f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2105f
2104:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	sbb eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	sbb eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	sbb eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	sbb eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	sbb eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	sbb eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	sbb eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2105:
	cmp edx, 0
	jne 2103b
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, DWORD PTR [edi+84]
	mov ebx, DWORD PTR [edi+76]
	mov edi, DWORD PTR [edi+96]
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2106f
	jmp 2107f
2106:
2108:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2108b
2107:
	and edi, 15
	jne 2109f
	jmp 2110f
2109:
2111:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2111b
2110:
	mov edi, DWORD PTR [esp+60]
	mov ebp, DWORD PTR [edi+76]
	mov ebx, DWORD PTR [edi+60]
	mov edx, DWORD PTR [edi+96]
	add edx, 4
	mov edi, DWORD PTR [edi+84]
	mov ecx, 0
2112:
	cmp edx, 32
	jae 2113f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2114f
2113:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	adc eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	adc eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	adc eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	adc eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	adc eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	adc eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	adc eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2114:
	cmp edx, 0
	jne 2112b
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, DWORD PTR [edi+84]
	mov ebx, DWORD PTR [edi+76]
	mov edi, DWORD PTR [edi+96]
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2115f
	jmp 2116f
2115:
2117:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2117b
2116:
	and edi, 15
	jne 2118f
	jmp 2119f
2118:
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
2119:
	mov edi, DWORD PTR [esp+60]
	mov ebp, DWORD PTR [edi+76]
	mov ebx, DWORD PTR [edi+60]
	mov edx, DWORD PTR [edi+96]
	add edx, 4
	mov edi, DWORD PTR [edi+84]
	mov ecx, 0
2121:
	cmp edx, 32
	jae 2122f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2123f
2122:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	adc eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	adc eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	adc eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	adc eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	adc eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	adc eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	adc eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	adc eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2123:
	cmp edx, 0
	jne 2121b
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, DWORD PTR [edi+84]
	mov ebx, DWORD PTR [edi+76]
	mov edi, DWORD PTR [edi+96]
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2124f
	jmp 2125f
2124:
2126:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2126b
2125:
	and edi, 15
	jne 2127f
	jmp 2128f
2127:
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
2128:
	mov edi, DWORD PTR [esp+60]
	mov ebp, DWORD PTR [edi+76]
	mov ebx, DWORD PTR [edi+60]
	mov edx, DWORD PTR [edi+96]
	add edx, 0
	mov edi, DWORD PTR [edi+84]
	mov ecx, 0
2130:
	cmp edx, 32
	jae 2131f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2132f
2131:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	sbb eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	sbb eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	sbb eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	sbb eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	sbb eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	sbb eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	sbb eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2132:
	cmp edx, 0
	jne 2130b
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, DWORD PTR [edi+84]
	mov ebx, DWORD PTR [edi+76]
	mov edi, DWORD PTR [edi+96]
	add edi, 0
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
	mov edi, DWORD PTR [esp+60]
	mov ebp, DWORD PTR [edi+56]
	mov ecx, DWORD PTR [edi+96]
	add ecx, ecx
	mov eax, 0
2139:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2139b
	mov ebp, DWORD PTR [edi+56]
	mov ebx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+96]
	add edx, 0
	mov edi, DWORD PTR [edi+56]
	mov ecx, 0
2140:
	cmp edx, 32
	jae 2141f
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jmp 2142f
2141:
	add ecx, ecx
	mov eax, DWORD PTR [ebp]
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebp+4]
	sbb eax, DWORD PTR [ebx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebp+8]
	sbb eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebp+12]
	sbb eax, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebp+16]
	sbb eax, DWORD PTR [ebx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebp+20]
	sbb eax, DWORD PTR [ebx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebp+24]
	sbb eax, DWORD PTR [ebx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebp+28]
	sbb eax, DWORD PTR [ebx+28]
	mov DWORD PTR [edi+28], eax
	sbb ecx, ecx
	add ebp, 32
	add ebx, 32
	add edi, 32
	sub edx, 32
2142:
	cmp edx, 0
	jne 2140b
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	xor ecx, -1
	mov ebp, DWORD PTR [edi+92]
	mov ebx, DWORD PTR [edi+56]
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2143f
	jmp 2144f
2143:
2145:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2145b
2144:
	and edi, 15
	jne 2146f
	jmp 2147f
2146:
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
2147:
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+96]
	add ecx, ecx
	mov eax, 0
2149:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2149b
	mov ecx, -1
	mov ebp, DWORD PTR [edi+76]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 3
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2150f
	jmp 2151f
2150:
2152:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2152b
2151:
	and edi, 15
	jne 2153f
	jmp 2154f
2153:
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
2154:
	mov edi, DWORD PTR [esp+60]
247:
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
	mov edi, DWORD PTR [esp+60]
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
	mov edi, DWORD PTR [esp+60]
	mov ebx, ecx
	and ebx, 1
	or ebx, DWORD PTR [edi+112]
	xor ebx, 1
	mov DWORD PTR [edi+128], ebx
	mov eax, DWORD PTR [edi+116]
	and eax, DWORD PTR [edi+120]
	mov DWORD PTR [edi+132], eax
	mov eax, DWORD PTR [edi+132]
	and eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+132], eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 24
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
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
	mov edi, DWORD PTR [esp+60]
	mov ecx, -1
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
	jne 2162f
	jmp 2163f
2162:
2164:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2164b
2163:
	and edi, 15
	jne 2165f
	jmp 2166f
2165:
2167:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2167b
2166:
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 20
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	or ecx, 1
	xor ecx, 1
	mov DWORD PTR [eax], ecx
	mov eax, DWORD PTR [edi+144]
	cmp eax, 0
	je 2168f
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2170:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2170b
	mov esi, DWORD PTR [esp+32]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
2171:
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
	imul ebx, edx, 18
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
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+60]
	mov eax, ecx
	and eax, 1
	mov DWORD PTR [edi+136], eax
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
	imul ebx, edx, 22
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
	add edx, 4
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 22
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+136]
	mov DWORD PTR [eax], ecx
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
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 21
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 4
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+60]
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov DWORD PTR [edi+140], ebx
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
	imul ebx, edx, 22
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2172f
	jmp 2173f
2172:
2174:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2174b
2173:
	and edi, 15
	jne 2175f
	jmp 2176f
2175:
2177:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2177b
2176:
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 18
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+140]
	mov DWORD PTR [eax], ecx
	sub esi, 1
	cmp esi, 0
	jne 2171b
	mov ecx, -1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 24
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2178f
	jmp 2179f
2178:
2180:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2180b
2179:
	and edi, 15
	jne 2181f
	jmp 2182f
2181:
2183:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2183b
2182:
	mov edi, DWORD PTR [esp+60]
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
	jne 2184f
	jmp 2185f
2184:
2186:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2186b
2185:
	and edi, 15
	jne 2187f
	jmp 2188f
2187:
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
2188:
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 20
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	or ecx, 1
	xor ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 23
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2190:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2190b
	mov esi, DWORD PTR [esp+32]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
2191:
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
	imul ebx, edx, 18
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
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+60]
	mov eax, ecx
	and eax, 1
	mov DWORD PTR [edi+136], eax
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
	add edx, 8
	imul ebx, edx, 23
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 23
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 4
	mov ecx, 0
	call {vg_rsa_chain_adc}
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 23
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+136]
	mov DWORD PTR [eax], ecx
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
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 21
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 4
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+60]
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov DWORD PTR [edi+140], ebx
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
	imul ebx, edx, 23
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2192f
	jmp 2193f
2192:
2194:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2194b
2193:
	and edi, 15
	jne 2195f
	jmp 2196f
2195:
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
2196:
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 18
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	add ecx, DWORD PTR [edi+140]
	mov DWORD PTR [eax], ecx
	sub esi, 1
	cmp esi, 0
	jne 2191b
	jmp 2169f
2168:
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 20
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+40]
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
2198:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 2198b
	mov edi, DWORD PTR [esp+60]
	mov DWORD PTR [edi+64], ecx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2199:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2199b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 18
	add esi, edi
	add esi, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add esi, ecx
	mov ecx, DWORD PTR [esp+40]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	sub ecx, 4
	sub esi, ecx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2200f
2201:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2201b
2200:
	mov edi, DWORD PTR [esp+60]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	shr eax, 2
	mov ecx, DWORD PTR [esp+40]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	shr ecx, 2
	sub eax, ecx
	add eax, 1
	mov DWORD PTR [edi+72], eax
2202:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+92], eax
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 22
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+40]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+80], eax
	mov ebp, DWORD PTR [ebx+4]
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+84], eax
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+68], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+68]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+76], ecx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 22
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [edi+92]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ebp, 4
2203:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2203b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, ebp
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
2204:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2204b
	mov eax, DWORD PTR [ebp]
	sub eax, esi
	mov DWORD PTR [ebp], eax
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 21
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 22
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2205:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2205b
	mov edi, DWORD PTR [esp+60]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2202b
	mov ecx, -1
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 24
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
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
	mov edi, DWORD PTR [esp+60]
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
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 20
	add eax, edi
	add eax, 160
	mov ecx, DWORD PTR [eax]
	or ecx, 1
	xor ecx, 1
	mov DWORD PTR [eax], ecx
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 20
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+40]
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
2218:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
	mov eax, esi
	and eax, ebx
	sub edx, eax
	add ecx, ecx
	sub ecx, ebx
	sub edi, 1
	jne 2218b
	mov edi, DWORD PTR [esp+60]
	mov DWORD PTR [edi+64], ecx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 23
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2219:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 2219b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 18
	add esi, edi
	add esi, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add esi, ecx
	mov ecx, DWORD PTR [esp+40]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	sub ecx, 4
	sub esi, ecx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 23
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2220f
2221:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2221b
2220:
	mov edi, DWORD PTR [esp+60]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	shr eax, 2
	mov ecx, DWORD PTR [esp+40]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	shr ecx, 2
	sub eax, ecx
	add eax, 1
	mov DWORD PTR [edi+72], eax
2222:
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 18
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+92], eax
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul ebx, ecx, 23
	add ebx, edi
	add ebx, 160
	mov ecx, DWORD PTR [esp+40]
	add ecx, 3
	shr ecx, 2
	add ecx, ecx
	add ecx, ecx
	add ebx, ecx
	sub ebx, 12
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+80], eax
	mov ebp, DWORD PTR [ebx+4]
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [edi+84], eax
	mov ecx, DWORD PTR [edi+60]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+68], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+64]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+60]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+68]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+84]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+60]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+76], ecx
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 23
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov ecx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [edi+92]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ebp, 4
2223:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2223b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 21
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, ebp
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
2224:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 2224b
	mov eax, DWORD PTR [ebp]
	sub eax, esi
	mov DWORD PTR [ebp], eax
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 21
	add esi, edi
	add esi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 23
	add ebp, edi
	add ebp, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2225:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 2225b
	mov edi, DWORD PTR [esp+60]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2222b
2169:
	mov ecx, DWORD PTR [edi+132]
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
	jne 2226f
	jmp 2227f
2226:
2228:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2228b
2227:
	and edi, 15
	jne 2229f
	jmp 2230f
2229:
2231:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2231b
2230:
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 22
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2232:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2232b
	mov ecx, DWORD PTR [edi+132]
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
	jne 2233f
	jmp 2234f
2233:
2235:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2235b
2234:
	and edi, 15
	jne 2236f
	jmp 2237f
2236:
2238:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2238b
2237:
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 23
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2239:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2239b
	mov ecx, DWORD PTR [edi+132]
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
	imul ebx, edx, 3
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2240f
	jmp 2241f
2240:
2242:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [ebp]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add ebp, 16
	add ebx, 16
	sub eax, 1
	jne 2242b
2241:
	and edi, 15
	jne 2243f
	jmp 2244f
2243:
2245:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2245b
2244:
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul esi, edx, 3
	add esi, edi
	add esi, 160
	add esi, ecx
	sub esi, 1
2246:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2246b
	mov eax, DWORD PTR [edi+132]
21:
	mov ebx, DWORD PTR [edi]
	mov ebp, DWORD PTR [edi+4]
	mov esi, DWORD PTR [edi+8]
	mov edi, DWORD PTR [edi+12]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-52]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6

vg_rsa_public_precompute:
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
	mov ebp, ecx
	sub ebp, 64
	ror ebp, 24
	add ebp, eax
	sub ebp, 128
	shr ebp, 31
	and edx, 1
	xor edx, 1
	or ebx, edx
	or ebx, ebp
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
	mov ebp, edi
	add ebp, 256
	mov eax, 0
23:
	mov DWORD PTR [ebp], eax
	add ebp, 4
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
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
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
	mov ebp, eax
	and ebp, ecx
	add eax, ebp
	mov ebp, esi
	and ebp, ecx
	add esi, ebp
	sub edx, 1
	jne 25b
	mov DWORD PTR [edi+160], esi
	mov ecx, eax
	mov eax, DWORD PTR [ebx+4]
	mul esi
	add ecx, edx
	mov DWORD PTR [edi+164], ecx
	mov ebp, eax
	mov eax, DWORD PTR [ebx]
	mul esi
	add ebp, edx
	mov DWORD PTR [edi+192], ebp
	mov esi, DWORD PTR [edi+164]
	mov edx, esi
	xor edx, -1
	mov ecx, 0
	mov edi, 32
26:
	add edx, edx
	sbb ebp, ebp
	add edx, 1
	mov eax, edx
	sub eax, esi
	sbb ebx, ebx
	xor ebx, -1
	or ebx, ebp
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
	imul ebp, ecx, 4
	add ebp, edi
	add ebp, 256
	mov eax, 0
27:
	mov DWORD PTR [ebp], eax
	add ebp, 4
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
	mov ebp, eax
	mov ecx, edx
	mov eax, DWORD PTR [ebx+8]
	mul esi
	add eax, ecx
	mov ecx, edx
	mov ebx, DWORD PTR [ebx+12]
	mov DWORD PTR [edi+184], ebp
	mov ebp, eax
	mov eax, ebx
	mul esi
	add eax, ecx
	mov DWORD PTR [edi+188], eax
	mov ecx, DWORD PTR [edi+164]
	sub ecx, eax
	cmp ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+172], ecx
	xor ecx, -1
	and eax, ecx
	mov ecx, eax
	mov eax, DWORD PTR [edi+168]
	mul ecx
	add eax, ebp
	adc edx, ecx
	mov ebx, edx
	add ebx, 1
	mov ecx, eax
	mov eax, ebx
	mov esi, DWORD PTR [edi+164]
	mul esi
	mov edx, ebp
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
	or ebx, DWORD PTR [edi+172]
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
	sbb ebp, eax
	mov eax, DWORD PTR [edi+188]
	sbb eax, edx
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+192]
	and edx, DWORD PTR [edi+164]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov edx, eax
	add edx, edx
	sbb edx, edx
	add ecx, edx
	mov ebx, edx
	and ebx, DWORD PTR [edi+192]
	and edx, DWORD PTR [edi+164]
	add esi, ebx
	adc ebp, edx
	adc eax, 0
	mov DWORD PTR [edi+180], ecx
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
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 256
	mov ecx, DWORD PTR [edi+180]
	mov eax, DWORD PTR [ebx]
	mul ecx
	mov DWORD PTR [ebp+4], edx
	mov edx, 0
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	mov edi, DWORD PTR [esp+8]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ebp, 4
29:
	mov eax, DWORD PTR [ebx]
	mul ecx
	add eax, DWORD PTR [ebp]
	adc edx, 0
	mov DWORD PTR [ebp+4], edx
	mov edx, DWORD PTR [esi]
	sub edx, eax
	mov DWORD PTR [ebp], edx
	sbb eax, eax
	mov edx, DWORD PTR [ebp+4]
	sub edx, eax
	mov DWORD PTR [ebp+4], edx
	add ebx, 4
	add esi, 4
	add ebp, 4
	sub edi, 4
	jne 29b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ebp]
	mov DWORD PTR [ebp], edx
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ebx, edi
	add ebx, 256
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 256
	mov edi, DWORD PTR [esp+8]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	mov eax, ebp
	add eax, edi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov esi, 0
210:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	sbb esi, esi
	add ebx, 4
	add ebp, 4
	sub edi, 4
	jne 210b
	mov eax, DWORD PTR [ebp]
	sub eax, esi
	mov DWORD PTR [ebp], eax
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
	imul ebp, edx, 4
	add ebp, edi
	add ebp, 256
	mov edi, DWORD PTR [esp+8]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
211:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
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
	je 212f
213:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 256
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
	mov DWORD PTR [ebp], eax
	sbb ecx, ecx
	add ebx, 4
	add ebp, 4
	sub edx, 4
	jne 214b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [ebp], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul eax, edx, 4
	add eax, edi
	add eax, 256
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 256
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ebx, edi
	add ebx, 256
	mov edi, eax
	mov ecx, 0
215:
	mov eax, DWORD PTR [ebp]
	add ecx, ecx
	sbb eax, DWORD PTR [ebx]
	mov DWORD PTR [edi], eax
	sbb ecx, ecx
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 215b
	mov eax, DWORD PTR [ebp]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	mov ecx, eax
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 256
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 256
	mov edi, edx
216:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 216b
	mov edi, DWORD PTR [esp+20]
	sub esi, 1
	jne 213b
212:
	mov esi, 2
217:
	lea esp, [esp-36]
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
	mov ebp, DWORD PTR [esp+4]
218:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub ecx, 4
	jne 218b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	imul esi, ecx, 4
	add esi, edi
	add esi, 256
	mov ebp, DWORD PTR [esp+4]
	add ebp, ecx
219:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub ecx, 4
	jne 219b
	mov eax, 1
21:
	mov ebx, DWORD PTR [edi]
	mov ebp, DWORD PTR [edi+4]
	mov esi, DWORD PTR [edi+8]
	mov edi, DWORD PTR [edi+12]
	pxor xmm0, xmm0
	lea esp, [esp-96]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	lea esp, [esp+96]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6

vg_rsa_private_precompute:
	lea esp, [esp-96]
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+112]
	add eax, 7
	shr eax, 3
	add eax, eax
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+132]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+20], eax
	call {vg_rsa_public_precompute_core}
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+132]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+112]
	add eax, 7
	shr eax, 3
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+16], eax
	call {vg_rsa_private_precompute_primes}
	and eax, DWORD PTR [esp+80]
	and eax, 1
	mov DWORD PTR [esp+80], eax
	mov DWORD PTR [esp+88], esi
	mov DWORD PTR [esp+92], ebp
	mov ebp, DWORD PTR [esp+112]
	add ebp, 7
	shr ebp, 3
	add ebp, ebp
	add ebp, ebp
	add ebp, ebp
	add ebp, ebp
	add ebp, DWORD PTR [esp+100]
	mov ecx, DWORD PTR [esp+112]
	add ecx, 7
	shr ecx, 3
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, 32
	mov esi, DWORD PTR [esp+132]
	add esi, 3336
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	mov ecx, DWORD PTR [esp+120]
	add ecx, 7
	shr ecx, 3
	mov eax, ecx
	sub eax, 2
	shr eax, 31
	add ecx, eax
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
20:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub ecx, 4
	jne 20b
	mov ebp, DWORD PTR [esp+112]
	add ebp, 7
	shr ebp, 3
	add ebp, ebp
	add ebp, ebp
	add ebp, ebp
	add ebp, ebp
	add ebp, DWORD PTR [esp+100]
	mov eax, DWORD PTR [esp+120]
	add eax, 7
	shr eax, 3
	mov ecx, eax
	sub ecx, 2
	shr ecx, 31
	add eax, ecx
	add eax, eax
	add eax, eax
	add eax, eax
	add ebp, eax
	mov ecx, DWORD PTR [esp+112]
	add ecx, 7
	shr ecx, 3
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, 32
	mov esi, DWORD PTR [esp+132]
	add esi, 3336
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	add esi, ecx
	mov ecx, DWORD PTR [esp+128]
	add ecx, 7
	shr ecx, 3
	mov eax, ecx
	sub eax, 2
	shr eax, 31
	add ecx, eax
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
21:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebp], eax
	add esi, 4
	add ebp, 4
	sub ecx, 4
	jne 21b
	mov esi, DWORD PTR [esp+88]
	mov ebp, DWORD PTR [esp+92]
	mov eax, DWORD PTR [esp+80]
	mov ecx, 0
	sub ecx, eax
	mov DWORD PTR [esp+84], ecx
	mov edx, DWORD PTR [esp+100]
	mov ecx, DWORD PTR [esp+104]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
22:
	movzx eax, BYTE PTR [edx]
	and eax, DWORD PTR [esp+84]
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	cmp ecx, 0
	jne 22b
	mov eax, DWORD PTR [esp+80]
	lea esp, [esp+96]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-196]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	movdqu XMMWORD PTR [esp+128], xmm0
	movdqu XMMWORD PTR [esp+144], xmm0
	movdqu XMMWORD PTR [esp+160], xmm0
	movdqu XMMWORD PTR [esp+176], xmm0
	mov DWORD PTR [esp+192], ecx
	lea esp, [esp+196]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6
