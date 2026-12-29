// The functions of `src/md5.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_md5_init:
	mov eax, DWORD PTR [esp+4]
	mov ecx, 1732584193
	mov DWORD PTR [eax], ecx
	mov ecx, -271733879
	mov DWORD PTR [eax+4], ecx
	mov ecx, -1732584194
	mov DWORD PTR [eax+8], ecx
	mov ecx, 271733878
	mov DWORD PTR [eax+12], ecx
	mov eax, 0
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

vg_md5_update:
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
	lea esp, [esp-140]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+152]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+156]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+160]
	mov DWORD PTR [esp+20], eax
	mov eax, esp
	add eax, 28
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+64], ebx
	mov DWORD PTR [eax+68], esi
	mov DWORD PTR [eax+72], edi
	mov ebx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+16]
	mov esi, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+8]
	and edi, 63
20:
	test edi, edi
	je 21f
	mov eax, 64
	sub eax, edi
	cmp esi, eax
	jb 23f
	jmp 24f
23:
	mov eax, esi
24:
	sub esi, eax
	add edi, ebx
	test eax, eax
	je 25f
26:
	movzx ecx, BYTE PTR [edx]
	mov BYTE PTR [edi+16], cl
	add edx, 1
	add edi, 1
	sub eax, 1
	jne 26b
25:
	sub edi, ebx
	mov ecx, 0
	cmp edi, 64
	je 27f
	jmp 28f
27:
	mov eax, ebx
	add eax, 16
	mov edi, 0
	mov ecx, 1
28:
	jmp 22f
21:
	cmp esi, 64
	jae 29f
	mov eax, 64
	sub eax, edi
	cmp esi, eax
	jb 211f
	jmp 212f
211:
	mov eax, esi
212:
	sub esi, eax
	add edi, ebx
	test eax, eax
	je 213f
214:
	movzx ecx, BYTE PTR [edx]
	mov BYTE PTR [edi+16], cl
	add edx, 1
	add edi, 1
	sub eax, 1
	jne 214b
213:
	sub edi, ebx
	mov ecx, 0
	cmp edi, 64
	je 215f
	jmp 216f
215:
	mov eax, ebx
	add eax, 16
	mov edi, 0
	mov ecx, 1
216:
	jmp 210f
29:
	mov eax, edx
	mov ecx, esi
	and ecx, 63
	mov edi, esi
	sub edi, ecx
	add edx, edi
	mov esi, ecx
	mov ecx, edi
	shr ecx, 6
	mov edi, 0
210:
22:
	test ecx, ecx
	jne 217f
	jmp 218f
217:
	mov edi, edx
	mov edx, DWORD PTR [esp+24]
	push edx
	push ecx
	push eax
	push ebx
	call {vg_md5_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, edi
	mov edi, 0
	mov ecx, 1
	test ecx, ecx
218:
	jne 20b
	mov eax, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [eax+64]
	mov esi, DWORD PTR [eax+68]
	mov edi, DWORD PTR [eax+72]
	lea esp, [esp+140]
	pxor xmm0, xmm0
	lea esp, [esp-160]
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
	lea esp, [esp+160]
	mov eax, 0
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_md5_finalize:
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
	lea esp, [esp-136]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+152]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+64], ebx
	mov DWORD PTR [eax+68], esi
	mov DWORD PTR [eax+72], edi
	mov ebx, DWORD PTR [esp+4]
	mov edi, DWORD PTR [esp+8]
	and edi, 63
	mov edx, ebx
	add edx, edi
	mov ecx, 128
	mov BYTE PTR [edx+16], cl
	add edi, 1
	mov esi, 0
	cmp edi, 57
	jae 20f
	jmp 21f
20:
	mov esi, 1
21:
22:
	mov eax, 64
	test esi, esi
	je 23f
	jmp 24f
23:
	mov eax, 56
24:
	mov ecx, 0
	sub eax, edi
	je 25f
26:
	mov edx, ebx
	add edx, edi
	mov BYTE PTR [edx+16], cl
	add edi, 1
	sub eax, 1
	jne 26b
25:
	test esi, esi
	je 27f
	jmp 28f
27:
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], ecx
28:
	mov eax, ebx
	add eax, 16
	mov edx, DWORD PTR [esp+20]
	mov ecx, 1
	push edx
	push ecx
	push eax
	push ebx
	call {vg_md5_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, 0
	sub esi, 1
	je 22b
	mov eax, DWORD PTR [esp+16]
	mov ecx, DWORD PTR [ebx]
	mov DWORD PTR [eax], ecx
	mov ecx, DWORD PTR [ebx+4]
	mov DWORD PTR [eax+4], ecx
	mov ecx, DWORD PTR [ebx+8]
	mov DWORD PTR [eax+8], ecx
	mov ecx, DWORD PTR [ebx+12]
	mov DWORD PTR [eax+12], ecx
	mov eax, DWORD PTR [esp+20]
	mov ebx, DWORD PTR [eax+64]
	mov esi, DWORD PTR [eax+68]
	mov edi, DWORD PTR [eax+72]
	lea esp, [esp+136]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-156]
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
	mov DWORD PTR [esp+144], ecx
	mov DWORD PTR [esp+148], ecx
	mov DWORD PTR [esp+152], ecx
	lea esp, [esp+156]
	mov eax, 0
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6
