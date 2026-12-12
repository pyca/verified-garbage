// The functions of `src/rc2.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_cbc_init_ssse3:
	lea esp, [esp-608]
	mov eax, DWORD PTR [esp+612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+632]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, 1
	mov ecx, DWORD PTR [esp+8]
	sub ecx, 1
	cmp ecx, 128
	jae 20f
	mov eax, 2
	mov ecx, DWORD PTR [esp+12]
	sub ecx, 1
	cmp ecx, 1024
	jae 21f
	mov eax, 3
	mov ecx, DWORD PTR [esp+20]
	cmp ecx, 8
	jne 22f
	mov eax, 0
22:
21:
20:
	test eax, eax
	jne 23f
	mov eax, DWORD PTR [esp+16]
	mov ecx, DWORD PTR [esp+24]
	mov edx, DWORD PTR [eax]
	mov DWORD PTR [ecx+128], edx
	mov edx, DWORD PTR [eax+4]
	mov DWORD PTR [ecx+132], edx
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+512], ebx
	mov DWORD PTR [eax+516], esi
	mov ebx, eax
	mov esi, ecx
	mov edx, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	push ebx
	push esi
	push edx
	push ecx
	push eax
	call {vg_rc2_expand_key_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [ebx+516]
	mov ebx, DWORD PTR [ebx+512]
	mov eax, 0
23:
	lea esp, [esp+608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-636]
	movdqu XMMWORD PTR [esp+576], xmm0
	movdqu XMMWORD PTR [esp+592], xmm0
	movdqu XMMWORD PTR [esp+608], xmm0
	mov DWORD PTR [esp+624], ecx
	mov DWORD PTR [esp+628], ecx
	mov DWORD PTR [esp+632], ecx
	mov ecx, esp
	add ecx, 576
24:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 24b
	mov ecx, 0
	lea esp, [esp+636]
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

vg_rc2_cbc_init:
	lea esp, [esp-608]
	mov eax, DWORD PTR [esp+612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+632]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, 1
	mov ecx, DWORD PTR [esp+8]
	sub ecx, 1
	cmp ecx, 128
	jae 20f
	mov eax, 2
	mov ecx, DWORD PTR [esp+12]
	sub ecx, 1
	cmp ecx, 1024
	jae 21f
	mov eax, 3
	mov ecx, DWORD PTR [esp+20]
	cmp ecx, 8
	jne 22f
	mov eax, 0
22:
21:
20:
	test eax, eax
	jne 23f
	mov eax, DWORD PTR [esp+16]
	mov ecx, DWORD PTR [esp+24]
	mov edx, DWORD PTR [eax]
	mov DWORD PTR [ecx+128], edx
	mov edx, DWORD PTR [eax+4]
	mov DWORD PTR [ecx+132], edx
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+512], ebx
	mov DWORD PTR [eax+516], esi
	mov ebx, eax
	mov esi, ecx
	mov edx, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	push ebx
	push esi
	push edx
	push ecx
	push eax
	call {vg_rc2_expand_key}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [ebx+516]
	mov ebx, DWORD PTR [ebx+512]
	mov eax, 0
23:
	lea esp, [esp+608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-632]
	movdqu XMMWORD PTR [esp+576], xmm0
	movdqu XMMWORD PTR [esp+592], xmm0
	movdqu XMMWORD PTR [esp+608], xmm0
	mov DWORD PTR [esp+624], ecx
	mov DWORD PTR [esp+628], ecx
	mov ecx, esp
	add ecx, 576
24:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 24b
	mov ecx, 0
	lea esp, [esp+632]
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
