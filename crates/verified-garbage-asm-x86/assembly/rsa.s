// The functions of `src/rsa.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_recover_primes_det:
	push ebp
	mov ebp, esp
	lea esp, [esp-60]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax], ebx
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
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 8
	mov edx, edi
	add edx, 160
	imul ecx, ecx, 44
	mov eax, 0
24:
	mov DWORD PTR [edx], eax
	add edx, 4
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
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	mov edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 2
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul eax, eax, 5
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 29f
	jmp 210f
29:
211:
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
	jne 211b
210:
	and edx, 15
	jne 212f
	jmp 213f
212:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
213:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 5
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 3
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 6
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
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
	imul ecx, edx, 4
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+108], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 7
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul eax, eax, 3
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 214f
	jmp 215f
214:
216:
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
	jne 216b
215:
	and edx, 15
	jne 217f
	jmp 218f
217:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
218:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 2
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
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
	imul ecx, edx, 6
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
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
	imul ecx, edx, 4
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+108], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 7
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul eax, eax, 2
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 219f
	jmp 220f
219:
221:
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
	jne 221b
220:
	and edx, 15
	jne 222f
	jmp 223f
222:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
223:
	mov edi, DWORD PTR [esp+44]
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov eax, edi
	add eax, 160
	add eax, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add eax, edx
	mov DWORD PTR [eax], ebx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	mov edi, edi
	add edi, 160
	add edi, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
224:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 224b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+44]
	sub esi, 1
	cmp esi, 0
	jne 28b
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 9
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
225:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 225b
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
	imul ebx, edx, 3
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 9
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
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
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 9
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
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
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	mov edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 22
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
	jne 226f
	jmp 227f
226:
228:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 228b
227:
	and edi, 15
	jne 229f
	jmp 230f
229:
231:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 231b
230:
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
	imul ebx, edx, 32
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ecx, edx, 22
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 13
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
	jne 232f
	jmp 233f
232:
234:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 234b
233:
	and edi, 15
	jne 235f
	jmp 236f
235:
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
236:
	mov edi, DWORD PTR [esp+44]
	mov eax, 512
	mov DWORD PTR [edi+120], eax
238:
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	mov ecx, DWORD PTR [edi+120]
	cmp ecx, eax
	jb 239f
	jmp 240f
239:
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
	imul eax, edx, 20
	add eax, edi
	add eax, 160
	mov ecx, 0
	mov edx, DWORD PTR [edi+120]
241:
	or ecx, DWORD PTR [esi]
	or ecx, DWORD PTR [eax]
	add esi, 4
	add eax, 4
	sub edx, 4
	jne 241b
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 8
	imul edx, ecx, 30
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
242:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 242b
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
	imul ecx, edx, 30
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
243:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edx, 4
	jne 243b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 30
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 24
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
	jne 244f
	jmp 245f
244:
246:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 246b
245:
	and edi, 15
	jne 247f
	jmp 248f
247:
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
248:
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 8
	imul edx, ecx, 30
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
250:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 250b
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
	imul ecx, edx, 30
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
251:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edx, 4
	jne 251b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 30
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 20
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
	jne 252f
	jmp 253f
252:
254:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 254b
253:
	and edi, 15
	jne 255f
	jmp 256f
255:
257:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 257b
256:
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 14
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
258:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 258b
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [edi+120]
	add ecx, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
259:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edx, 4
	jne 259b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 13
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
	jne 260f
	jmp 261f
260:
262:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 262b
261:
	and edi, 15
	jne 263f
	jmp 264f
263:
265:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 265b
264:
	mov edi, DWORD PTR [esp+44]
240:
	mov eax, DWORD PTR [edi+120]
	shr eax, 1
	mov DWORD PTR [edi+120], eax
	cmp eax, 4
	jae 238b
	mov eax, 16
	mov DWORD PTR [edi+128], eax
266:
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
	imul ecx, edx, 20
	add ecx, edi
	add ecx, 160
	mov eax, DWORD PTR [esi]
	or eax, DWORD PTR [ecx]
	mov ecx, eax
	mov edx, DWORD PTR [edi+128]
267:
	shr eax, 1
	sub edx, 1
	jne 267b
	mov edx, DWORD PTR [edi+128]
268:
	add eax, eax
	sub edx, 1
	jne 268b
	xor ecx, eax
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 24
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 30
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
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
275:
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul eax, edx, 30
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add eax, edx
	mov DWORD PTR [eax], ebx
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
276:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 276b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 275b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 30
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 24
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
	jne 277f
	jmp 278f
277:
279:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 279b
278:
	and edi, 15
	jne 280f
	jmp 281f
280:
282:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 282b
281:
	mov edi, DWORD PTR [esp+44]
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 20
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 30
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
	jne 283f
	jmp 284f
283:
285:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 285b
284:
	and edi, 15
	jne 286f
	jmp 287f
286:
288:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 288b
287:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
289:
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul eax, edx, 30
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add eax, edx
	mov DWORD PTR [eax], ebx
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
290:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 290b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 289b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 30
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 20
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
	jne 291f
	jmp 292f
291:
293:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 293b
292:
	and edi, 15
	jne 294f
	jmp 295f
294:
296:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 296b
295:
	mov edi, DWORD PTR [esp+44]
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 13
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 14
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
	jne 297f
	jmp 298f
297:
299:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 299b
298:
	and edi, 15
	jne 2100f
	jmp 2101f
2100:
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
2101:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2103:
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov edi, 0
	call {vg_rsa_chain_adc_i}
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2103b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 13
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
	jne 2104f
	jmp 2105f
2104:
2106:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2106b
2105:
	and edi, 15
	jne 2107f
	jmp 2108f
2107:
2109:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2109b
2108:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	shr eax, 1
	mov DWORD PTR [edi+128], eax
	cmp eax, 1
	jae 266b
	mov eax, 512
	mov DWORD PTR [edi+120], eax
2110:
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	mov ecx, DWORD PTR [edi+120]
	cmp ecx, eax
	jb 2111f
	jmp 2112f
2111:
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
	imul eax, edx, 24
	add eax, edi
	add eax, 160
	mov ecx, 0
	mov edx, DWORD PTR [edi+120]
2113:
	or ecx, DWORD PTR [esi]
	or ecx, DWORD PTR [eax]
	add esi, 4
	add eax, 4
	sub edx, 4
	jne 2113b
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 8
	imul edx, ecx, 30
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
2114:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2114b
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
	imul ecx, edx, 30
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
2115:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edx, 4
	jne 2115b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 30
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 24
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
	jne 2116f
	jmp 2117f
2116:
2118:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2118b
2117:
	and edi, 15
	jne 2119f
	jmp 2120f
2119:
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
2120:
	mov edi, DWORD PTR [esp+44]
2112:
	mov eax, DWORD PTR [edi+120]
	shr eax, 1
	mov DWORD PTR [edi+120], eax
	cmp eax, 4
	jae 2110b
	mov eax, 16
	mov DWORD PTR [edi+128], eax
2122:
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
	imul ecx, edx, 24
	add ecx, edi
	add ecx, 160
	mov eax, DWORD PTR [esi]
	or eax, DWORD PTR [ecx]
	mov ecx, eax
	mov edx, DWORD PTR [edi+128]
2123:
	shr eax, 1
	sub edx, 1
	jne 2123b
	mov edx, DWORD PTR [edi+128]
2124:
	add eax, eax
	sub edx, 1
	jne 2124b
	xor ecx, eax
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 24
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 30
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
	jne 2125f
	jmp 2126f
2125:
2127:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2127b
2126:
	and edi, 15
	jne 2128f
	jmp 2129f
2128:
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
2129:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2131:
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul eax, edx, 30
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add eax, edx
	mov DWORD PTR [eax], ebx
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
2132:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 2132b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2131b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 30
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 24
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
	jne 2133f
	jmp 2134f
2133:
2135:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2135b
2134:
	and edi, 15
	jne 2136f
	jmp 2137f
2136:
2138:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2138b
2137:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	shr eax, 1
	mov DWORD PTR [edi+128], eax
	cmp eax, 1
	jae 2122b
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 24
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 8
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
	jne 2139f
	jmp 2140f
2139:
2141:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2141b
2140:
	and edi, 15
	jne 2142f
	jmp 2143f
2142:
2144:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2144b
2143:
	mov edi, DWORD PTR [esp+44]
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 20
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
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
	jne 2145f
	jmp 2146f
2145:
2147:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2147b
2146:
	and edi, 15
	jne 2148f
	jmp 2149f
2148:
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
2149:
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
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 7
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2151:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2151b
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 14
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
	jne 2152f
	jmp 2153f
2152:
2154:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2154b
2153:
	and edi, 15
	jne 2155f
	jmp 2156f
2155:
2157:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2157b
2156:
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 8
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2158:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2158b
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	mov edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 16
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
	jne 2159f
	jmp 2160f
2159:
2161:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2161b
2160:
	and edi, 15
	jne 2162f
	jmp 2163f
2162:
2164:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2164b
2163:
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 9
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2165:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2165b
	mov ecx, DWORD PTR [edi+160]
	and ecx, 1
	sub ecx, 1
	mov edx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 9
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2166f
	jmp 2167f
2166:
2168:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2168b
2167:
	and edi, 15
	jne 2169f
	jmp 2170f
2169:
2171:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2171b
2170:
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
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 9
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [edi+96]
	add edx, 4
	mov edi, 0
2172:
	cmp edx, 32
	jae 2173f
	add edi, edi
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	sbb edi, edi
	add ebx, 4
	add ecx, 4
	sub edx, 4
	jmp 2174f
2173:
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
2174:
	cmp edx, 0
	jne 2172b
	mov ecx, edi
	mov edi, DWORD PTR [esp+44]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov edx, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
2175:
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [esi], eax
	add edx, 4
	add esi, 16
	sub ecx, 1
	jne 2175b
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
2176:
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [esi+4], eax
	add edx, 4
	add esi, 16
	sub ecx, 1
	jne 2176b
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
2177:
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
2178:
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
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+20]
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+28]
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+32]
	add ebx, ebx
	mov DWORD PTR [edi+32], ebx
	mov DWORD PTR [edi+40], eax
	test esi, esi
	jne 2178b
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
	mov DWORD PTR [edi+176], ebx
2179:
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2179b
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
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
	mov DWORD PTR [edi+176], ebx
2180:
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2180b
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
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
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+20]
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+28]
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+32]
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
	mov DWORD PTR [edi+176], ebx
2182:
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2182b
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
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
	mov DWORD PTR [edi+176], ebx
2183:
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2183b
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], ebx
	mov edi, DWORD PTR [esp+44]
	mov esi, DWORD PTR [edi+100]
	sub esi, 1
	mov DWORD PTR [edi+100], esi
	test esi, esi
	jne 2177b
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
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+20]
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+28]
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+32]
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
	mov DWORD PTR [edi+176], ebx
2185:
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2185b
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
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
	mov DWORD PTR [edi+176], ebx
2186:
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, ecx
	add ecx, ecx
	sbb ecx, ecx
	add esi, 32
	cmp esi, DWORD PTR [edi+180]
	jne 2186b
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967292], ebx
	mov edi, DWORD PTR [esp+44]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov edx, DWORD PTR [edi+92]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
2187:
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edx], eax
	add edx, 4
	add esi, 16
	sub ecx, 1
	jne 2187b
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 12
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2188:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2188b
	mov ebx, DWORD PTR [edi+84]
	mov ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+96]
	add edx, 0
	mov edi, 0
2189:
	cmp edx, 32
	jae 2190f
	add edi, edi
	mov eax, DWORD PTR [ebx]
	sbb eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	sbb edi, edi
	add ebx, 4
	add ecx, 4
	sub edx, 4
	jmp 2191f
2190:
	add edi, edi
	mov eax, DWORD PTR [ebx]
	sbb eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [ebx+4]
	sbb eax, DWORD PTR [ecx+4]
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [ebx+8]
	sbb eax, DWORD PTR [ecx+8]
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [ebx+12]
	sbb eax, DWORD PTR [ecx+12]
	mov DWORD PTR [ebx+12], eax
	mov eax, DWORD PTR [ebx+16]
	sbb eax, DWORD PTR [ecx+16]
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [ebx+20]
	sbb eax, DWORD PTR [ecx+20]
	mov DWORD PTR [ebx+20], eax
	mov eax, DWORD PTR [ebx+24]
	sbb eax, DWORD PTR [ecx+24]
	mov DWORD PTR [ebx+24], eax
	mov eax, DWORD PTR [ebx+28]
	sbb eax, DWORD PTR [ecx+28]
	mov DWORD PTR [ebx+28], eax
	sbb edi, edi
	add ebx, 32
	add ecx, 32
	sub edx, 32
2191:
	cmp edx, 0
	jne 2189b
	mov ecx, edi
	mov edi, DWORD PTR [esp+44]
	mov ebx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	xor ecx, -1
	mov edx, DWORD PTR [edi+92]
	mov ebx, DWORD PTR [edi+84]
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2192f
	jmp 2193f
2192:
2194:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2194b
2193:
	and edi, 15
	jne 2195f
	jmp 2196f
2195:
2197:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2197b
2196:
	mov edi, DWORD PTR [esp+44]
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 24
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	mov ebx, edi
	add ebx, 160
	add ebx, eax
	mov edi, DWORD PTR [esp+24]
	add edi, 7
	and edi, -8
	add edi, 8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2198f
	jmp 2199f
2198:
2200:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2200b
2199:
	and edi, 15
	jne 2201f
	jmp 2202f
2201:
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
2202:
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 8
	imul edx, ecx, 10
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
2204:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2204b
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 14
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2205:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2205b
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	mov edx, edi
	add edx, 160
	add edx, eax
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 28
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
	jne 2206f
	jmp 2207f
2206:
2208:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2208b
2207:
	and edi, 15
	jne 2209f
	jmp 2210f
2209:
2211:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2211b
2210:
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 17
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2212:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2212b
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 18
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2213:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2213b
	mov eax, 0
	mov DWORD PTR [edi+96], eax
2214:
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
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 17
	add ecx, edi
	add ecx, 160
	add ecx, eax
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
	mov edx, DWORD PTR [ebx]
	movd xmm7, edx
	mov ebx, 0
2215:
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
	jne 2215b
	mov DWORD PTR [ecx], ebx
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
	jne 2214b
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 18
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2216:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2216b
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
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 19
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2217:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2217b
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 32
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 38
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
	jne 2218f
	jmp 2219f
2218:
2220:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2220b
2219:
	and edi, 15
	jne 2221f
	jmp 2222f
2221:
2223:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2223b
2222:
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
	jne 2224f
2225:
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
	imul ecx, edx, 19
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov edi, 0
	call {vg_rsa_chain_adc_i}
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
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 17
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 4
	mov edi, 0
	call {vg_rsa_chain_adc_i}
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
	je 2225b
2224:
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
2226:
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
	jne 2226b
	mov edi, DWORD PTR [esp+44]
	mov DWORD PTR [edi+64], ecx
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 20
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2227:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2227b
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
	imul ecx, edx, 20
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2228f
2229:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 2229b
2228:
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
2230:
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
	imul ecx, edx, 21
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
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ecx, 4
2231:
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
	jne 2231b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ecx]
	mov DWORD PTR [ecx], edx
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 21
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [ebx]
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
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 21
	add edx, edi
	add edx, 160
	mov edi, DWORD PTR [esp+24]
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
2232:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	sbb esi, esi
	add ebx, 4
	add edx, 4
	sub edi, 4
	jne 2232b
	mov eax, DWORD PTR [edx]
	sub eax, esi
	mov DWORD PTR [edx], eax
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
	imul ecx, edx, 20
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2233:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 2233b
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
2234:
	mov eax, 0
	mov DWORD PTR [esi], eax
	add esi, 4
	sub edx, 4
	jne 2234b
	mov eax, DWORD PTR [edi+104]
	test eax, eax
	je 2235f
2236:
	mov ebx, 0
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
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add eax, edx
	mov DWORD PTR [eax], ebx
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
2237:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 2237b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+104]
	sub eax, 1
	mov DWORD PTR [edi+104], eax
	jne 2236b
2235:
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 19
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2238:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2238b
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 32
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 38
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
	jne 2239f
	jmp 2240f
2239:
2241:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2241b
2240:
	and edi, 15
	jne 2242f
	jmp 2243f
2242:
2244:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2244b
2243:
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
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 19
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+16], ebx
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 26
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
	jne 2245f
	jmp 2246f
2245:
2247:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2247b
2246:
	and edi, 15
	jne 2248f
	jmp 2249f
2248:
2250:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2250b
2249:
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
	imul ebx, edx, 32
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ecx, edx, 40
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 34
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ecx, edx, 26
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_adc_s}
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 7
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2251:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2251b
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 28
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 14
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
	jne 2252f
	jmp 2253f
2252:
2254:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2254b
2253:
	and edi, 15
	jne 2255f
	jmp 2256f
2255:
2257:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2257b
2256:
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 8
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2258:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2258b
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 30
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 16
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
	jne 2259f
	jmp 2260f
2259:
2261:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2261b
2260:
	and edi, 15
	jne 2262f
	jmp 2263f
2262:
2264:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2264b
2263:
	mov edi, DWORD PTR [esp+44]
	mov eax, 512
	mov DWORD PTR [edi+120], eax
2265:
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [edi+120]
	cmp ecx, eax
	jb 2266f
	jmp 2267f
2266:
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
2268:
	or ecx, DWORD PTR [esi]
	add esi, 4
	sub edx, 4
	jne 2268b
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 14
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2269:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2269b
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [edi+120]
	add ecx, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
2270:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edx, 4
	jne 2270b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 7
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
	jne 2271f
	jmp 2272f
2271:
2273:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2273b
2272:
	and edi, 15
	jne 2274f
	jmp 2275f
2274:
2276:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2276b
2275:
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 14
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2277:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2277b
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [edi+120]
	add ecx, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
2278:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edx, 4
	jne 2278b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 8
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
	jne 2279f
	jmp 2280f
2279:
2281:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2281b
2280:
	and edi, 15
	jne 2282f
	jmp 2283f
2282:
2284:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2284b
2283:
	mov edi, DWORD PTR [esp+44]
2267:
	mov eax, DWORD PTR [edi+120]
	shr eax, 1
	mov DWORD PTR [edi+120], eax
	cmp eax, 4
	jae 2265b
	mov eax, 16
	mov DWORD PTR [edi+128], eax
2285:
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
2286:
	add eax, eax
	sub edx, 1
	jne 2286b
	mov edx, DWORD PTR [edi+128]
2287:
	shr eax, 1
	sub edx, 1
	jne 2287b
	xor ecx, eax
	mov eax, 0
	sub eax, ecx
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 7
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 14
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
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2294:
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov edi, 0
	call {vg_rsa_chain_adc_i}
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2294b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 7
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
	mov edi, DWORD PTR [esp+44]
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 14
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
	jne 2301f
	jmp 2302f
2301:
2303:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2303b
2302:
	and edi, 15
	jne 2304f
	jmp 2305f
2304:
2306:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2306b
2305:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2307:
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov edi, 0
	call {vg_rsa_chain_adc_i}
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2307b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 8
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
	jne 2308f
	jmp 2309f
2308:
2310:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2310b
2309:
	and edi, 15
	jne 2311f
	jmp 2312f
2311:
2313:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2313b
2312:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	shr eax, 1
	mov DWORD PTR [edi+128], eax
	cmp eax, 1
	jae 2285b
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
2314:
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
	jne 2314b
	mov edi, DWORD PTR [esp+44]
	mov DWORD PTR [edi+64], ecx
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 6
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2315:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2315b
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
	imul ecx, edx, 6
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2316f
2317:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 2317b
2316:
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
2318:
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
	imul ecx, edx, 21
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
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ecx, 4
2319:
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
	jne 2319b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ecx]
	mov DWORD PTR [ecx], edx
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ebx, edx, 21
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	add ebx, eax
	mov eax, DWORD PTR [ebx]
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
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 21
	add edx, edi
	add edx, 160
	mov edi, DWORD PTR [esp+24]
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
2320:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	sbb esi, esi
	add ebx, 4
	add edx, 4
	sub edi, 4
	jne 2320b
	mov eax, DWORD PTR [edx]
	sub eax, esi
	mov DWORD PTR [edx], eax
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
	imul ecx, edx, 6
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+24]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2321:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 2321b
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
	jne 2318b
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 16
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 30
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
	jne 2322f
	jmp 2323f
2322:
2324:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2324b
2323:
	and edi, 15
	jne 2325f
	jmp 2326f
2325:
2327:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2327b
2326:
	mov edi, DWORD PTR [esp+44]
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
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, 0
2328:
	mov eax, DWORD PTR [edi]
	xor eax, DWORD PTR [ebx]
	or ecx, eax
	add edi, 4
	add ebx, 4
	sub edx, 4
	jne 2328b
	mov edi, DWORD PTR [esp+44]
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
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ecx, edx, 26
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	mov edi, 0
	call {vg_rsa_chain_adc_i}
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 8
	imul edx, ecx, 34
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
2329:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2329b
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 8
	imul edx, ecx, 35
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	add ecx, 4
	mov eax, 0
2330:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2330b
	mov eax, 0
	mov DWORD PTR [edi+96], eax
2331:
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
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ecx, edx, 34
	add ecx, edi
	add ecx, 160
	add ecx, eax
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
	mov edx, DWORD PTR [ebx]
	movd xmm7, edx
	mov ebx, 0
2332:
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
	jne 2332b
	mov DWORD PTR [ecx], ebx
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
	jne 2331b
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
	imul ecx, edx, 19
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov edi, 0
	call {vg_rsa_chain_adc_i}
	mov edi, DWORD PTR [esp+44]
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
	imul ecx, edx, 19
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov edi, 0
	call {vg_rsa_chain_adc_i}
	mov edi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 21
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2333:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2333b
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
	imul ebx, edx, 17
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 19
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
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
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul ecx, edx, 21
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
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
	je 2334f
2335:
	mov eax, 0
	mov DWORD PTR [esi], eax
	add esi, 4
	sub edx, 4
	jne 2335b
2334:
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
2336:
	or ecx, DWORD PTR [esi]
	add esi, 4
	sub edx, 4
	jne 2336b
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
2337:
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [edi+120]
	cmp ecx, eax
	jb 2338f
	jmp 2339f
2338:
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
2340:
	or ecx, DWORD PTR [esi]
	add esi, 4
	sub edx, 4
	jne 2340b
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
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 14
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2341:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2341b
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [edi+120]
	add ecx, edx
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
2342:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edx, 4
	jne 2342b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 20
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
	jne 2343f
	jmp 2344f
2343:
2345:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2345b
2344:
	and edi, 15
	jne 2346f
	jmp 2347f
2346:
2348:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2348b
2347:
	mov edi, DWORD PTR [esp+44]
2339:
	mov eax, DWORD PTR [edi+120]
	shr eax, 1
	mov DWORD PTR [edi+120], eax
	cmp eax, 4
	jae 2337b
	mov eax, 16
	mov DWORD PTR [edi+128], eax
2349:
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
2350:
	add eax, eax
	sub edx, 1
	jne 2350b
	mov edx, DWORD PTR [edi+128]
2351:
	shr eax, 1
	sub edx, 1
	jne 2351b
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
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 20
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 14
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
	jne 2352f
	jmp 2353f
2352:
2354:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2354b
2353:
	and edi, 15
	jne 2355f
	jmp 2356f
2355:
2357:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2357b
2356:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2358:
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov edi, 0
	call {vg_rsa_chain_adc_i}
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2358b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 20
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
	jne 2359f
	jmp 2360f
2359:
2361:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2361b
2360:
	and edi, 15
	jne 2362f
	jmp 2363f
2362:
2364:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2364b
2363:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	shr eax, 1
	mov DWORD PTR [edi+128], eax
	cmp eax, 2
	jae 2349b
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 7
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2365:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2365b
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
	mov edx, DWORD PTR [eax]
	mov DWORD PTR [edi+136], edx
	sub eax, 4
	mov edx, DWORD PTR [eax]
	mov DWORD PTR [edi+36], edx
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, 32
	mov DWORD PTR [edi+48], eax
2366:
	mov eax, ecx
	shr eax, 30
	add esi, esi
	add esi, esi
	add esi, eax
	mov edx, DWORD PTR [edi+136]
	mov eax, edx
	shr eax, 30
	add ecx, ecx
	add ecx, ecx
	add ecx, eax
	mov eax, DWORD PTR [edi+36]
	shr eax, 30
	add edx, edx
	add edx, edx
	add edx, eax
	mov DWORD PTR [edi+136], edx
	mov edx, DWORD PTR [edi+36]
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
	jne 2366b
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
2367:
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
	jne 2367b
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
	je 2368f
2369:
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
	mov DWORD PTR [edi+68], eax
	mov eax, edx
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
	movd xmm7, ecx
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ecx, eax, 14
	add ecx, edi
	add ecx, 160
	mov eax, 0
	mov DWORD PTR [ecx], eax
	mov edi, edx
2370:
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
	jne 2370b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ecx]
	mov DWORD PTR [ecx], edx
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
	mov esi, edx
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, edx
	add eax, esi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov DWORD PTR [edi+48], ecx
	mov edi, esi
	add edi, 4
	mov esi, 0
2371:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	sbb esi, esi
	add ebx, 4
	add edx, 4
	sub edi, 4
	jne 2371b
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
	mov esi, edx
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, edx
	add eax, esi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov DWORD PTR [edi+48], ecx
	mov edi, esi
	add edi, 4
	mov esi, 0
2372:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	sbb esi, esi
	add ebx, 4
	add edx, 4
	sub edi, 4
	jne 2372b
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
	mov esi, edx
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, edx
	add eax, esi
	mov eax, DWORD PTR [eax]
	add eax, eax
	sbb ecx, ecx
	mov DWORD PTR [edi+48], ecx
	mov edi, esi
	add edi, 4
	mov esi, 0
2373:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	sbb esi, esi
	add ebx, 4
	add edx, 4
	sub edi, 4
	jne 2373b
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
	imul ebx, eax, 14
	add ebx, edi
	add ebx, 160
	add edx, 4
2374:
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [esi], eax
	add ebx, 4
	add esi, 4
	sub edx, 4
	jne 2374b
	mov eax, DWORD PTR [edi+96]
	sub eax, 1
	mov DWORD PTR [edi+96], eax
	jne 2369b
2368:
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
2375:
	or ecx, DWORD PTR [esi]
	add esi, 4
	sub edx, 4
	jne 2375b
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
	imul eax, edx, 7
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add eax, edx
	mov DWORD PTR [eax], ebx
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
2376:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 2376b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+44]
	mov eax, 512
	mov DWORD PTR [edi+120], eax
2377:
	mov eax, DWORD PTR [esp+24]
	add eax, 3
	shr eax, 2
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [edi+120]
	cmp ecx, eax
	jb 2378f
	jmp 2379f
2378:
	mov eax, DWORD PTR [edi+104]
	shr eax, 1
	mov edx, DWORD PTR [edi+120]
	shr edx, 2
	and eax, edx
	cmp eax, 1
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 8
	imul edx, ecx, 14
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+24]
	add ecx, 7
	and ecx, -8
	add ecx, ecx
	add ecx, 24
	add ecx, 4
	mov eax, 0
2380:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2380b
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	mov eax, DWORD PTR [edi+120]
	sub edx, eax
2381:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edx, 4
	jne 2381b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 7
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
	jne 2382f
	jmp 2383f
2382:
2384:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2384b
2383:
	and edi, 15
	jne 2385f
	jmp 2386f
2385:
2387:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2387b
2386:
	mov edi, DWORD PTR [esp+44]
2379:
	mov eax, DWORD PTR [edi+120]
	shr eax, 1
	mov DWORD PTR [edi+120], eax
	cmp eax, 4
	jae 2377b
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
2388:
	mov eax, DWORD PTR [edi+108]
	and eax, DWORD PTR [edi+128]
	cmp eax, 1
	sbb eax, eax
	add eax, 1
	mov DWORD PTR [edi+112], eax
	mov ecx, -1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 7
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 14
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
	jne 2389f
	jmp 2390f
2389:
2391:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2391b
2390:
	and edi, 15
	jne 2392f
	jmp 2393f
2392:
2394:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2394b
2393:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+100], eax
2395:
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add edx, 8
	imul eax, edx, 14
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 24
	add eax, edx
	mov DWORD PTR [eax], ebx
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
2396:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 2396b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+100]
	sub eax, 1
	mov DWORD PTR [edi+100], eax
	jne 2395b
	mov ecx, 0
	sub ecx, DWORD PTR [edi+112]
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, eax
	add eax, 24
	add eax, 8
	imul ebx, eax, 7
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
	jne 2397f
	jmp 2398f
2397:
2399:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2399b
2398:
	and edi, 15
	jne 2400f
	jmp 2401f
2400:
2402:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2402b
2401:
	mov edi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [edi+128]
	shr eax, 1
	mov DWORD PTR [edi+128], eax
	cmp eax, 1
	jae 2388b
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
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 14
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 4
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
	jne 2403f
	jmp 2404f
2403:
2405:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2405b
2404:
	and edi, 15
	jne 2406f
	jmp 2407f
2406:
2408:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2408b
2407:
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ecx, edx, 4
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_adc_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul eax, edx, 5
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add eax, edx
	mov DWORD PTR [eax], ebx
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
2409:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 2409b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+44]
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ebx, edx, 30
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul ecx, edx, 4
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+44]
	mov ebx, ecx
	and ebx, 1
	mov ebx, 0
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add edx, 8
	imul eax, edx, 6
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+24]
	add edx, 7
	and edx, -8
	add edx, 8
	add eax, edx
	mov DWORD PTR [eax], ebx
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
2410:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 2410b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+44]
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
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 5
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
	jne 2411f
	jmp 2412f
2411:
2413:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2413b
2412:
	and edi, 15
	jne 2414f
	jmp 2415f
2414:
2416:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2416b
2415:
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
2417:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2417b
	mov ecx, DWORD PTR [edi+132]
	sub ecx, 1
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+24]
	add eax, 7
	and eax, -8
	add eax, 8
	add eax, 8
	imul ebx, eax, 6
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
	jne 2418f
	jmp 2419f
2418:
2420:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2420b
2419:
	and edi, 15
	jne 2421f
	jmp 2422f
2421:
2423:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2423b
2422:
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
2424:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2424b
	mov eax, DWORD PTR [edi+132]
21:
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+8]
	mov edi, DWORD PTR [edi+12]
	pxor xmm0, xmm0
	lea esp, [esp-96]
	test byte ptr [esp], 0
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	mov DWORD PTR [esp+44], ecx
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+60]
	pop ebp
	ret
	.p2align 6

vg_rsa_check_key:
	push ebp
	mov ebp, esp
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
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [eax], ebx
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
	mov eax, 0
	jmp 21f
20:
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	mov ebx, 0
	mov edx, 0
22:
	mov eax, ebx
	shr eax, 24
	ror edx, 24
	and edx, -256
	add edx, eax
	movzx eax, BYTE PTR [esi]
	ror ebx, 24
	and ebx, -256
	add ebx, eax
	mov eax, edx
	shr eax, 1
	cmp eax, 0
	je 23f
	mov edx, 2
23:
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 22b
	mov ecx, edx
	shr ecx, 1
	mov eax, ebx
	and eax, 1
	xor eax, 1
	or ecx, eax
	cmp ecx, 0
	je 24f
	mov eax, 0
	jmp 25f
24:
	mov ecx, ebx
	xor ecx, 1
	or ecx, edx
	cmp ecx, 0
	je 26f
	mov eax, 1
	jmp 27f
26:
	mov eax, 0
27:
25:
	cmp eax, 0
	je 28f
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov edx, edi
	add edx, 160
	imul ecx, ecx, 24
	mov eax, 0
210:
	mov DWORD PTR [edx], eax
	add edx, 4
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
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 12
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
221:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 221b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 13
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
222:
	mov DWORD PTR [edx], eax
	add edx, 4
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
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 12
	add ecx, edi
	add ecx, 160
	add ecx, eax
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
	mov edx, DWORD PTR [ebx]
	movd xmm7, edx
	mov ebx, 0
224:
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
	jne 224b
	mov DWORD PTR [ecx], ebx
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
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 12
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
225:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 225b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 13
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
226:
	mov DWORD PTR [edx], eax
	add edx, 4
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
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 12
	add ecx, edi
	add ecx, 160
	add ecx, eax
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
	mov edx, DWORD PTR [ebx]
	movd xmm7, edx
	mov ebx, 0
228:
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
	jne 228b
	mov DWORD PTR [ecx], ebx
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
	imul ebx, edx, 2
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
229:
	mov eax, DWORD PTR [edi]
	xor eax, DWORD PTR [ebx]
	or ecx, eax
	add edi, 4
	add ebx, 4
	sub edx, 4
	jne 229b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
230:
	or ecx, DWORD PTR [edi]
	add edi, 4
	sub edx, 4
	jne 230b
	mov edi, DWORD PTR [esp+68]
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
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 4
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 10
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 233b
232:
	and edi, 15
	jne 234f
	jmp 235f
234:
236:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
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
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 5
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 11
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 239b
238:
	and edi, 15
	jne 240f
	jmp 241f
240:
242:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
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
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 5
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 16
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 252b
251:
	and edi, 15
	jne 253f
	jmp 254f
253:
255:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 255b
254:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 17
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
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 4
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 14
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 264b
263:
	and edi, 15
	jne 265f
	jmp 266f
265:
267:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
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
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 3
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 16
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 270b
269:
	and edi, 15
	jne 271f
	jmp 272f
271:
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
272:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 7
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 17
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 276b
275:
	and edi, 15
	jne 277f
	jmp 278f
277:
279:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 279b
278:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 11
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 14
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 282b
281:
	and edi, 15
	jne 283f
	jmp 284f
283:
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
284:
	mov edi, DWORD PTR [esp+68]
	add esi, 2162688
249:
	jmp 247f
246:
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 3
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 16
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 288b
287:
	and edi, 15
	jne 289f
	jmp 290f
289:
291:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 291b
290:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 6
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 17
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 294b
293:
	and edi, 15
	jne 295f
	jmp 296f
295:
297:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 297b
296:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 14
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2100b
299:
	and edi, 15
	jne 2101f
	jmp 2102f
2101:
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
2102:
	mov edi, DWORD PTR [esp+68]
	add esi, 2162688
247:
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	mov edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 18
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2106b
2105:
	and edi, 15
	jne 2107f
	jmp 2108f
2107:
2109:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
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
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	mov edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 17
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 19
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 2111f
	jmp 2112f
2111:
2113:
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
	jne 2113b
2112:
	and edx, 15
	jne 2114f
	jmp 2115f
2114:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
2115:
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 19
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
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
	imul ecx, edx, 20
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+108], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 22
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 21
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 18
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 2116f
	jmp 2117f
2116:
2118:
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
	jne 2118b
2117:
	and edx, 15
	jne 2119f
	jmp 2120f
2119:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
2120:
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 17
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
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
	imul ecx, edx, 20
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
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
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+108], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 22
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 21
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 17
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 2121f
	jmp 2122f
2121:
2123:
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
	jne 2123b
2122:
	and edx, 15
	jne 2124f
	jmp 2125f
2124:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
2125:
	mov edi, DWORD PTR [esp+68]
	mov ebx, 0
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 16
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add eax, edx
	mov DWORD PTR [eax], ebx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 16
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
2126:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 2126b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+68]
	sub esi, 65536
	cmp esi, 65536
	jae 2110b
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
	mov ecx, edi
	add ecx, 160
	add ecx, edx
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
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
	imul ecx, edx, 18
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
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
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 2
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 9
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2127f
	jmp 2128f
2127:
2129:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2129b
2128:
	and edi, 15
	jne 2130f
	jmp 2131f
2130:
2132:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2132b
2131:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2135b
2134:
	and edi, 15
	jne 2136f
	jmp 2137f
2136:
2138:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2138b
2137:
	mov edi, DWORD PTR [esp+68]
	call {vg_rsa_check_key_div}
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
	imul ecx, edx, 6
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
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
	imul ecx, edx, 13
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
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
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 9
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2139f
	jmp 2140f
2139:
2141:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2141b
2140:
	and edi, 15
	jne 2142f
	jmp 2143f
2142:
2144:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2144b
2143:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 11
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 14
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2145f
	jmp 2146f
2145:
2147:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2147b
2146:
	and edi, 15
	jne 2148f
	jmp 2149f
2148:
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
2149:
	mov edi, DWORD PTR [esp+68]
	call {vg_rsa_check_key_div}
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
	imul ecx, edx, 7
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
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
	imul ecx, edx, 13
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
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
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 6
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2151f
	jmp 2152f
2151:
2153:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2153b
2152:
	and edi, 15
	jne 2154f
	jmp 2155f
2154:
2156:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2156b
2155:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 15
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2157f
	jmp 2158f
2157:
2159:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2159b
2158:
	and edi, 15
	jne 2160f
	jmp 2161f
2160:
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
2161:
	mov edi, DWORD PTR [esp+68]
	call {vg_rsa_check_key_eword}
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 7
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2163f
	jmp 2164f
2163:
2165:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2165b
2164:
	and edi, 15
	jne 2166f
	jmp 2167f
2166:
2168:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2168b
2167:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 11
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 15
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2169f
	jmp 2170f
2169:
2171:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2171b
2170:
	and edi, 15
	jne 2172f
	jmp 2173f
2172:
2174:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2174b
2173:
	mov edi, DWORD PTR [esp+68]
	call {vg_rsa_check_key_eword}
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 4
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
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
	imul edx, ecx, 16
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2175:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2175b
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 17
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2176:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2176b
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
2177:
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
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 16
	add ecx, edi
	add ecx, 160
	add ecx, eax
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
	mov edx, DWORD PTR [ebx]
	movd xmm7, edx
	mov ebx, 0
2178:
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
	jne 2178b
	mov DWORD PTR [ecx], ebx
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
	jne 2177b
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
2179:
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
	jne 2179b
	mov edi, DWORD PTR [esp+68]
	mov DWORD PTR [edi+64], ecx
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 18
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2180:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2180b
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
	imul ecx, edx, 18
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2181f
2182:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 2182b
2181:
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
2183:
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
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ecx, 4
2184:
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
	jne 2184b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ecx]
	mov DWORD PTR [ecx], edx
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 19
	add edx, edi
	add edx, 160
	mov edi, DWORD PTR [esp+32]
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
2185:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	sbb esi, esi
	add ebx, 4
	add edx, 4
	sub edi, 4
	jne 2185b
	mov eax, DWORD PTR [edx]
	sub eax, esi
	mov DWORD PTR [edx], eax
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
	imul ecx, edx, 18
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2186:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 2186b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2183b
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
	mov ecx, edi
	add ecx, 160
	add ecx, edx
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+112], ebx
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
	imul ecx, edx, 18
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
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
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 2
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+68]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+116], ebx
	mov eax, DWORD PTR [edi+120]
	and eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+120], eax
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 15
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2187f
	jmp 2188f
2187:
2189:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2189b
2188:
	and edi, 15
	jne 2190f
	jmp 2191f
2190:
2192:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2192b
2191:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 6
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2193f
	jmp 2194f
2193:
2195:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2195b
2194:
	and edi, 15
	jne 2196f
	jmp 2197f
2196:
2198:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2198b
2197:
	mov edi, DWORD PTR [esp+68]
	call {vg_rsa_check_key_dword}
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 11
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 15
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2201b
2200:
	and edi, 15
	jne 2202f
	jmp 2203f
2202:
2204:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2204b
2203:
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 7
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2205f
	jmp 2206f
2205:
2207:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2207b
2206:
	and edi, 15
	jne 2208f
	jmp 2209f
2208:
2210:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2210b
2209:
	mov edi, DWORD PTR [esp+68]
	call {vg_rsa_check_key_dword}
244:
	mov eax, DWORD PTR [edi+120]
	jmp 29f
28:
	mov eax, 0
29:
21:
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+8]
	mov edi, DWORD PTR [edi+12]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-24]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	lea esp, [esp+24]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	mov DWORD PTR [esp+44], ecx
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	mov DWORD PTR [esp+56], ecx
	mov DWORD PTR [esp+60], ecx
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	mov DWORD PTR [esp+72], ecx
	lea esp, [esp+76]
	pop ebp
	ret
	.p2align 6

vg_rsa_crt_values:
	push ebp
	mov ebp, esp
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
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [eax], ebx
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
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	mov edx, edi
	add edx, 160
	imul ecx, ecx, 25
	mov eax, 0
25:
	mov DWORD PTR [edx], eax
	add edx, 4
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
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 22
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
212:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 212b
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 23
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
213:
	mov DWORD PTR [edx], eax
	add edx, 4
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 22
	add ecx, edi
	add ecx, 160
	add ecx, eax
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
	mov edx, DWORD PTR [ebx]
	movd xmm7, edx
	mov ebx, 0
215:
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
	jne 215b
	mov DWORD PTR [ecx], ebx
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
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 22
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
216:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 216b
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 23
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
217:
	mov DWORD PTR [edx], eax
	add edx, 4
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
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 22
	add ecx, edi
	add ecx, 160
	add ecx, eax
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
	mov edx, DWORD PTR [ebx]
	movd xmm7, edx
	mov ebx, 0
219:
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
	jne 219b
	mov DWORD PTR [ecx], ebx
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
	imul ebx, edx, 18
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
220:
	mov eax, DWORD PTR [edi]
	xor eax, DWORD PTR [ebx]
	or ecx, eax
	add edi, 4
	add ebx, 4
	sub edx, 4
	jne 220b
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
221:
	or ecx, DWORD PTR [edi]
	add edi, 4
	sub edx, 4
	jne 221b
	mov edi, DWORD PTR [esp+60]
	mov eax, 0
	sub eax, ecx
	or eax, ecx
	shr eax, 31
	xor eax, 1
	mov DWORD PTR [edi+120], eax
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 224b
223:
	and edi, 15
	jne 225f
	jmp 226f
225:
227:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 227b
226:
	mov edi, DWORD PTR [esp+60]
	mov ecx, -1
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
	imul ebx, eax, 8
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 230b
229:
	and edi, 15
	jne 231f
	jmp 232f
231:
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
	jne 234f
	jmp 235f
234:
236:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 236b
235:
	and edi, 15
	jne 237f
	jmp 238f
237:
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
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 8
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov ecx, 0
248:
	mov eax, DWORD PTR [edi]
	xor eax, DWORD PTR [ebx]
	or ecx, eax
	add edi, 4
	add ebx, 4
	sub edx, 4
	jne 248b
	mov edi, DWORD PTR [esp+60]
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
	mov edi, DWORD PTR [esp+60]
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
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 8
	add edx, edi
	add edx, 160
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 257b
256:
	and edi, 15
	jne 258f
	jmp 259f
258:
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
259:
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [edi+60]
	mov eax, DWORD PTR [edx]
	xor eax, 1
	mov ebx, edx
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
	mov ecx, DWORD PTR [edx]
	or ecx, eax
	mov DWORD PTR [edx], ecx
	mov ebx, DWORD PTR [edi+60]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov ecx, -1
	mov edx, DWORD PTR [edi+52]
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 264b
263:
	and edi, 15
	jne 265f
	jmp 266f
265:
267:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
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
	mov edx, DWORD PTR [edi+84]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	mov eax, 0
268:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 268b
	mov ecx, DWORD PTR [edi+160]
	and ecx, 1
	sub ecx, 1
	mov edx, DWORD PTR [edi+60]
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
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+84]
	mov edx, DWORD PTR [edi+96]
	add edx, 4
	mov edi, 0
275:
	cmp edx, 32
	jae 276f
	add edi, edi
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	sbb edi, edi
	add ebx, 4
	add ecx, 4
	sub edx, 4
	jmp 277f
276:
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
277:
	cmp edx, 0
	jne 275b
	mov ecx, edi
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov edx, DWORD PTR [edi+60]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
278:
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [esi], eax
	add edx, 4
	add esi, 16
	sub ecx, 1
	jne 278b
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov edx, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
279:
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [esi+4], eax
	add edx, 4
	add esi, 16
	sub ecx, 1
	jne 279b
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 3
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	mov eax, 0
280:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 280b
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 3
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
281:
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [esi], eax
	add edx, 4
	add esi, 20
	sub ecx, 1
	jne 281b
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 3
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
282:
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [esi+4], eax
	add edx, 4
	add esi, 20
	sub ecx, 1
	jne 282b
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov edx, DWORD PTR [edi+60]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
283:
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [esi+16], eax
	add edx, 4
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
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+20]
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+28]
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+32]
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
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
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
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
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
	mov eax, DWORD PTR [edi+28]
	mul ebx
	mov esi, eax
	mov eax, DWORD PTR [edi+32]
	mul ecx
	add esi, eax
	mov eax, DWORD PTR [edi+44]
	mul esi
	mov esi, DWORD PTR [edi+28]
	and esi, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+32]
	and edx, DWORD PTR [edi+188]
	add esi, edx
	mov edx, esi
	sub edx, eax
	and edx, 1073741823
	sub esi, edx
	mov DWORD PTR [edi+192], esi
	mov eax, DWORD PTR [edi+36]
	mul ebx
	mov esi, eax
	mov eax, DWORD PTR [edi+40]
	mul ecx
	add esi, eax
	mov eax, DWORD PTR [edi+44]
	mul esi
	mov esi, DWORD PTR [edi+36]
	and esi, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+40]
	and edx, DWORD PTR [edi+188]
	add esi, edx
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
	mov DWORD PTR [edi+176], ebx
288:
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
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+200]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+36]
	and ebx, DWORD PTR [edi+200]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 288b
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
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+200]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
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
	mov eax, DWORD PTR [esi+4294967280]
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
	mov DWORD PTR [edi+176], ebx
289:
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
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+204]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+36]
	and ebx, DWORD PTR [edi+204]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 289b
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
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+204]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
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
	mov eax, DWORD PTR [esi+4294967280]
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
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+20]
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+28]
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+32]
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
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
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
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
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
	mov eax, DWORD PTR [edi+28]
	mul ebx
	mov esi, eax
	mov eax, DWORD PTR [edi+32]
	mul ecx
	add esi, eax
	mov eax, DWORD PTR [edi+44]
	mul esi
	mov esi, DWORD PTR [edi+28]
	and esi, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+32]
	and edx, DWORD PTR [edi+188]
	add esi, edx
	mov edx, esi
	sub edx, eax
	and edx, 1073741823
	sub esi, edx
	mov DWORD PTR [edi+192], esi
	mov eax, DWORD PTR [edi+36]
	mul ebx
	mov esi, eax
	mov eax, DWORD PTR [edi+40]
	mul ecx
	add esi, eax
	mov eax, DWORD PTR [edi+44]
	mul esi
	mov esi, DWORD PTR [edi+36]
	and esi, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+40]
	and edx, DWORD PTR [edi+188]
	add esi, edx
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
	mov DWORD PTR [edi+176], ebx
293:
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
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+200]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967276], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+28]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+28]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+32]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+32]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+36]
	and ebx, DWORD PTR [edi+200]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 293b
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
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+200]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967276], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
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
	mov eax, DWORD PTR [esi+4294967288]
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
	mov DWORD PTR [edi+176], ebx
294:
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
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+204]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+28]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+28]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+32]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+32]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+36]
	and ebx, DWORD PTR [edi+204]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 294b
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
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+204]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967280], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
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
	mov eax, DWORD PTR [esi+4294967288]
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
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+20]
	shr eax, 1
	mov DWORD PTR [edi+20], ebx
	mov DWORD PTR [edi+24], eax
	mov ebx, DWORD PTR [edi+28]
	mov eax, DWORD PTR [edi+36]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+28]
	add ebx, ebx
	mov DWORD PTR [edi+28], ebx
	mov DWORD PTR [edi+36], eax
	mov ebx, DWORD PTR [edi+32]
	mov eax, DWORD PTR [edi+40]
	xor ebx, edx
	sub ebx, edx
	and ebx, ecx
	add eax, ebx
	mov ebx, eax
	and ebx, edx
	add ebx, DWORD PTR [edi+32]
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
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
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
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967292], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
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
	add ebx, DWORD PTR [edi+176]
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
	mov eax, DWORD PTR [edi+28]
	mul ebx
	mov esi, eax
	mov eax, DWORD PTR [edi+32]
	mul ecx
	add esi, eax
	mov eax, DWORD PTR [edi+44]
	mul esi
	mov esi, DWORD PTR [edi+28]
	and esi, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+32]
	and edx, DWORD PTR [edi+188]
	add esi, edx
	mov edx, esi
	sub edx, eax
	and edx, 1073741823
	sub esi, edx
	mov DWORD PTR [edi+192], esi
	mov eax, DWORD PTR [edi+36]
	mul ebx
	mov esi, eax
	mov eax, DWORD PTR [edi+40]
	mul ecx
	add esi, eax
	mov eax, DWORD PTR [edi+44]
	mul esi
	mov esi, DWORD PTR [edi+36]
	and esi, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+40]
	and edx, DWORD PTR [edi+188]
	add esi, edx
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
	mov DWORD PTR [edi+176], ebx
298:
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
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+200]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	mov eax, DWORD PTR [edi+28]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+160]
	sub ecx, eax
	mov eax, DWORD PTR [edi+32]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+164]
	sub ecx, eax
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+36]
	and ebx, DWORD PTR [edi+200]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+8], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 298b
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
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+200]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967284], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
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
	mov eax, DWORD PTR [esi+4294967280]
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
	mov DWORD PTR [edi+176], ebx
299:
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
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+204]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	mov eax, DWORD PTR [edi+36]
	mov edx, DWORD PTR [esi+20]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+20]
	and eax, DWORD PTR [edi+168]
	sub ecx, eax
	mov eax, DWORD PTR [edi+40]
	mov edx, DWORD PTR [esi+24]
	mul edx
	add ebx, eax
	adc ecx, edx
	mov eax, DWORD PTR [esi+24]
	and eax, DWORD PTR [edi+172]
	sub ecx, eax
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+36]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+36]
	and ebx, DWORD PTR [edi+204]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+12], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
	add esi, 40
	cmp esi, DWORD PTR [edi+180]
	jne 299b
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
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [esi+16]
	mul edx
	add eax, ebx
	adc edx, ecx
	mov ebx, 0
	adc ebx, 0
	add ecx, ecx
	sbb ecx, ecx
	add ecx, ebx
	mov ebx, DWORD PTR [esi+16]
	and ebx, DWORD PTR [edi+204]
	sub edx, ebx
	sbb ecx, 0
	mov ebx, eax
	add eax, eax
	add eax, eax
	add eax, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], eax
	shr ebx, 30
	mov DWORD PTR [edi+176], ebx
	mov ebx, edx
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
	mov eax, DWORD PTR [esi+4294967280]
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
	add ebx, DWORD PTR [edi+176]
	mov DWORD PTR [esi+4294967288], ebx
	mov edi, DWORD PTR [esp+60]
	mov esi, DWORD PTR [edi+64]
	add esi, 16
	mov edx, DWORD PTR [edi+92]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
2100:
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edx], eax
	add edx, 4
	add esi, 16
	sub ecx, 1
	jne 2100b
	mov esi, DWORD PTR [edi+80]
	add esi, 20
	mov edx, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	shr ecx, 2
2101:
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edx], eax
	add edx, 4
	add esi, 20
	sub ecx, 1
	jne 2101b
	mov edx, DWORD PTR [edi+84]
	mov ecx, DWORD PTR [edi+96]
	add ecx, 4
	mov eax, 0
2102:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2102b
	mov ebx, DWORD PTR [edi+84]
	mov ecx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+96]
	add edx, 4
	mov edi, 0
2103:
	cmp edx, 32
	jae 2104f
	add edi, edi
	mov eax, DWORD PTR [ebx]
	sbb eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	sbb edi, edi
	add ebx, 4
	add ecx, 4
	sub edx, 4
	jmp 2105f
2104:
	add edi, edi
	mov eax, DWORD PTR [ebx]
	sbb eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [ebx+4]
	sbb eax, DWORD PTR [ecx+4]
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [ebx+8]
	sbb eax, DWORD PTR [ecx+8]
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [ebx+12]
	sbb eax, DWORD PTR [ecx+12]
	mov DWORD PTR [ebx+12], eax
	mov eax, DWORD PTR [ebx+16]
	sbb eax, DWORD PTR [ecx+16]
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [ebx+20]
	sbb eax, DWORD PTR [ecx+20]
	mov DWORD PTR [ebx+20], eax
	mov eax, DWORD PTR [ebx+24]
	sbb eax, DWORD PTR [ecx+24]
	mov DWORD PTR [ebx+24], eax
	mov eax, DWORD PTR [ebx+28]
	sbb eax, DWORD PTR [ecx+28]
	mov DWORD PTR [ebx+28], eax
	sbb edi, edi
	add ebx, 32
	add ecx, 32
	sub edx, 32
2105:
	cmp edx, 0
	jne 2103b
	mov ecx, edi
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, DWORD PTR [edi+84]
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2108b
2107:
	and edi, 15
	jne 2109f
	jmp 2110f
2109:
2111:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2111b
2110:
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+60]
	mov edx, DWORD PTR [edi+96]
	add edx, 4
	mov edi, DWORD PTR [edi+84]
	mov eax, 0
	mov DWORD PTR [edi], eax
2112:
	cmp edx, 32
	jae 2113f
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
	jmp 2114f
2113:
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
2114:
	cmp edx, 0
	jne 2115f
	jmp 2116f
2115:
	mov DWORD PTR [edi], eax
2116:
	jne 2112b
	mov ecx, eax
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, DWORD PTR [edi+84]
	mov ebx, DWORD PTR [edi+76]
	mov edi, DWORD PTR [edi+96]
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2117f
	jmp 2118f
2117:
2119:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2119b
2118:
	and edi, 15
	jne 2120f
	jmp 2121f
2120:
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
2121:
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+60]
	mov edx, DWORD PTR [edi+96]
	add edx, 4
	mov edi, DWORD PTR [edi+84]
	mov eax, 0
	mov DWORD PTR [edi], eax
2123:
	cmp edx, 32
	jae 2124f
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
	jmp 2125f
2124:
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
2125:
	cmp edx, 0
	jne 2126f
	jmp 2127f
2126:
	mov DWORD PTR [edi], eax
2127:
	jne 2123b
	mov ecx, eax
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, DWORD PTR [edi+84]
	mov ebx, DWORD PTR [edi+76]
	mov edi, DWORD PTR [edi+96]
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2128f
	jmp 2129f
2128:
2130:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2130b
2129:
	and edi, 15
	jne 2131f
	jmp 2132f
2131:
2133:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2133b
2132:
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+60]
	mov edx, DWORD PTR [edi+96]
	add edx, 0
	mov edi, DWORD PTR [edi+84]
	mov eax, 0
	mov DWORD PTR [edi], eax
2134:
	cmp edx, 32
	jae 2135f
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
	jmp 2136f
2135:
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
2136:
	cmp edx, 0
	jne 2137f
	jmp 2138f
2137:
	mov DWORD PTR [edi], eax
2138:
	jne 2134b
	mov ecx, eax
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
	mov edx, DWORD PTR [edi+84]
	mov ebx, DWORD PTR [edi+76]
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2139f
	jmp 2140f
2139:
2141:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2141b
2140:
	and edi, 15
	jne 2142f
	jmp 2143f
2142:
2144:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2144b
2143:
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [edi+56]
	mov ecx, DWORD PTR [edi+96]
	add ecx, ecx
	mov eax, 0
2145:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2145b
	mov ebx, DWORD PTR [edi+56]
	mov ecx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+96]
	add edx, 0
	mov edi, 0
2146:
	cmp edx, 32
	jae 2147f
	add edi, edi
	mov eax, DWORD PTR [ebx]
	sbb eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	sbb edi, edi
	add ebx, 4
	add ecx, 4
	sub edx, 4
	jmp 2148f
2147:
	add edi, edi
	mov eax, DWORD PTR [ebx]
	sbb eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [ebx+4]
	sbb eax, DWORD PTR [ecx+4]
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [ebx+8]
	sbb eax, DWORD PTR [ecx+8]
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [ebx+12]
	sbb eax, DWORD PTR [ecx+12]
	mov DWORD PTR [ebx+12], eax
	mov eax, DWORD PTR [ebx+16]
	sbb eax, DWORD PTR [ecx+16]
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [ebx+20]
	sbb eax, DWORD PTR [ecx+20]
	mov DWORD PTR [ebx+20], eax
	mov eax, DWORD PTR [ebx+24]
	sbb eax, DWORD PTR [ecx+24]
	mov DWORD PTR [ebx+24], eax
	mov eax, DWORD PTR [ebx+28]
	sbb eax, DWORD PTR [ecx+28]
	mov DWORD PTR [ebx+28], eax
	sbb edi, edi
	add ebx, 32
	add ecx, 32
	sub edx, 32
2148:
	cmp edx, 0
	jne 2146b
	mov ecx, edi
	mov edi, DWORD PTR [esp+60]
	mov ebx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+96]
	add ebx, edx
	mov eax, DWORD PTR [ebx]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	xor ecx, -1
	mov edx, DWORD PTR [edi+92]
	mov ebx, DWORD PTR [edi+56]
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2149f
	jmp 2150f
2149:
2151:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2151b
2150:
	and edi, 15
	jne 2152f
	jmp 2153f
2152:
2154:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2154b
2153:
	mov edi, DWORD PTR [esp+60]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 3
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [edi+96]
	add ecx, ecx
	mov eax, 0
2155:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2155b
	mov ecx, -1
	mov edx, DWORD PTR [edi+76]
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 3
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [edi+96]
	add edi, 0
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2156f
	jmp 2157f
2156:
2158:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2158b
2157:
	and edi, 15
	jne 2159f
	jmp 2160f
2159:
2161:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2161b
2160:
	mov edi, DWORD PTR [esp+60]
247:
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
	mov edi, DWORD PTR [esp+60]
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
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 24
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 18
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2164b
2163:
	and edi, 15
	jne 2165f
	jmp 2166f
2165:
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
2166:
	mov edi, DWORD PTR [esp+60]
	mov ecx, -1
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
	jne 2168f
	jmp 2169f
2168:
2170:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2170b
2169:
	and edi, 15
	jne 2171f
	jmp 2172f
2171:
2173:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2173b
2172:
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
	je 2174f
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 22
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2176:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2176b
	mov esi, DWORD PTR [esp+32]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
2177:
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
	imul ecx, edx, 18
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov edi, 0
	call {vg_rsa_chain_adc_i}
	mov edi, DWORD PTR [esp+60]
	mov eax, ecx
	and eax, 1
	mov DWORD PTR [edi+136], eax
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
	imul ecx, edx, 22
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 4
	mov edi, 0
	call {vg_rsa_chain_adc_i}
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
	imul ebx, edx, 22
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 20
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+60]
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov DWORD PTR [edi+140], ebx
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 21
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
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2178f
	jmp 2179f
2178:
2180:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2180b
2179:
	and edi, 15
	jne 2181f
	jmp 2182f
2181:
2183:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2183b
2182:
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
	jne 2177b
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 24
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 18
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2186b
2185:
	and edi, 15
	jne 2187f
	jmp 2188f
2187:
2189:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2189b
2188:
	mov edi, DWORD PTR [esp+60]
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
	jne 2190f
	jmp 2191f
2190:
2192:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2192b
2191:
	and edi, 15
	jne 2193f
	jmp 2194f
2193:
2195:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2195b
2194:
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
	imul edx, ecx, 23
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2196:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2196b
	mov esi, DWORD PTR [esp+32]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
2197:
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
	imul ecx, edx, 18
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	mov edi, 0
	call {vg_rsa_chain_adc_i}
	mov edi, DWORD PTR [esp+60]
	mov eax, ecx
	and eax, 1
	mov DWORD PTR [edi+136], eax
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
	imul ecx, edx, 23
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 4
	mov edi, 0
	call {vg_rsa_chain_adc_i}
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
	imul ebx, edx, 23
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 20
	add ecx, edi
	add ecx, 160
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
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+60]
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov DWORD PTR [edi+140], ebx
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 21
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
	add edi, 4
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2198f
	jmp 2199f
2198:
2200:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2200b
2199:
	and edi, 15
	jne 2201f
	jmp 2202f
2201:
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
2202:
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
	jne 2197b
	jmp 2175f
2174:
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
2204:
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
	jne 2204b
	mov edi, DWORD PTR [esp+60]
	mov DWORD PTR [edi+64], ecx
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 22
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2205:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2205b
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
	imul ecx, edx, 22
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2206f
2207:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 2207b
2206:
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
2208:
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
	imul ecx, edx, 21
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
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ecx, 4
2209:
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
	jne 2209b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ecx]
	mov DWORD PTR [ecx], edx
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 21
	add edx, edi
	add edx, 160
	mov edi, DWORD PTR [esp+40]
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
2210:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	sbb esi, esi
	add ebx, 4
	add edx, 4
	sub edi, 4
	jne 2210b
	mov eax, DWORD PTR [edx]
	sub eax, esi
	mov DWORD PTR [edx], eax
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
	imul ecx, edx, 22
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2211:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 2211b
	mov edi, DWORD PTR [esp+60]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2208b
	mov ecx, -1
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 24
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 18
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
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2214b
2213:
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
	mov edi, DWORD PTR [esp+60]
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
	jne 2218f
	jmp 2219f
2218:
2220:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2220b
2219:
	and edi, 15
	jne 2221f
	jmp 2222f
2221:
2223:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2223b
2222:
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
2224:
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
	jne 2224b
	mov edi, DWORD PTR [esp+60]
	mov DWORD PTR [edi+64], ecx
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 8
	imul edx, ecx, 23
	add edx, edi
	add edx, 160
	mov ecx, DWORD PTR [esp+32]
	add ecx, 7
	and ecx, -8
	add ecx, 4
	mov eax, 0
2225:
	mov DWORD PTR [edx], eax
	add edx, 4
	sub ecx, 4
	jne 2225b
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
	imul ecx, edx, 23
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	je 2226f
2227:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 2227b
2226:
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
2228:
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
	imul ecx, edx, 21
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
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
	sub edi, 4
	add ebx, 4
	add ecx, 4
2229:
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
	jne 2229b
	mov edx, DWORD PTR [esi]
	sub edx, DWORD PTR [ecx]
	mov DWORD PTR [ecx], edx
	mov edi, DWORD PTR [esp+60]
	mov edx, DWORD PTR [esp+32]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 20
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+32]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 21
	add edx, edi
	add edx, 160
	mov edi, DWORD PTR [esp+40]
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
2230:
	mov eax, DWORD PTR [ebx]
	and eax, ecx
	add esi, esi
	adc eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	sbb esi, esi
	add ebx, 4
	add edx, 4
	sub edi, 4
	jne 2230b
	mov eax, DWORD PTR [edx]
	sub eax, esi
	mov DWORD PTR [edx], eax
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
	imul ecx, edx, 23
	add ecx, edi
	add ecx, 160
	mov edi, DWORD PTR [esp+40]
	add edi, 3
	shr edi, 2
	add edi, edi
	add edi, edi
2231:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ecx], eax
	add esi, 4
	add ecx, 4
	sub edi, 4
	jne 2231b
	mov edi, DWORD PTR [esp+60]
	mov eax, DWORD PTR [edi+72]
	sub eax, 1
	mov DWORD PTR [edi+72], eax
	jne 2228b
2175:
	mov ecx, DWORD PTR [edi+132]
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
	jne 2232f
	jmp 2233f
2232:
2234:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2234b
2233:
	and edi, 15
	jne 2235f
	jmp 2236f
2235:
2237:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2237b
2236:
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
2238:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2238b
	mov ecx, DWORD PTR [edi+132]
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
	jne 2239f
	jmp 2240f
2239:
2241:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2241b
2240:
	and edi, 15
	jne 2242f
	jmp 2243f
2242:
2244:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2244b
2243:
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
2245:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2245b
	mov ecx, DWORD PTR [edi+132]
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
	imul ebx, eax, 3
	add ebx, edi
	add ebx, 160
	mov edi, DWORD PTR [esp+32]
	add edi, 7
	and edi, -8
	mov eax, edi
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2246f
	jmp 2247f
2246:
2248:
	movdqu xmm0, XMMWORD PTR [ebx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ebx], xmm0
	add edx, 16
	add ebx, 16
	sub eax, 1
	jne 2248b
2247:
	and edi, 15
	jne 2249f
	jmp 2250f
2249:
2251:
	mov eax, DWORD PTR [edx]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	add edx, 4
	add ebx, 4
	sub edi, 4
	jne 2251b
2250:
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
2252:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2252b
	mov eax, DWORD PTR [edi+132]
21:
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+8]
	mov edi, DWORD PTR [edi+12]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-52]
	test byte ptr [esp], 0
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	mov DWORD PTR [esp+44], ecx
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	mov DWORD PTR [esp+56], ecx
	mov DWORD PTR [esp+60], ecx
	mov DWORD PTR [esp+64], ecx
	lea esp, [esp+76]
	pop ebp
	ret
	.p2align 6

vg_rsa_public_precompute:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax], ebx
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
	mov esi, DWORD PTR [edi+8]
	mov edi, DWORD PTR [edi+12]
	pxor xmm0, xmm0
	lea esp, [esp-96]
	test byte ptr [esp], 0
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_rsa_private_precompute:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-96]
	test byte ptr [esp], 0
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
	mov edx, DWORD PTR [esp+112]
	add edx, 7
	shr edx, 3
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, DWORD PTR [esp+100]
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
	mov DWORD PTR [edx], eax
	add esi, 4
	add edx, 4
	sub ecx, 4
	jne 20b
	mov edx, DWORD PTR [esp+112]
	add edx, 7
	shr edx, 3
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, DWORD PTR [esp+100]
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
	add edx, eax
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
	mov DWORD PTR [edx], eax
	add esi, 4
	add edx, 4
	sub ecx, 4
	jne 21b
	mov esi, DWORD PTR [esp+88]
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
	test byte ptr [esp], 0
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6
