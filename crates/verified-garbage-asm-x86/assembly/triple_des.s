// The functions of `src/triple_des.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_expand_key:
	lea esp, [esp-532]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+536]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+540]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+544]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov edx, eax
	mov ecx, DWORD PTR [esp+12]
	mov DWORD PTR [edx+16], ecx
20:
	mov ecx, DWORD PTR [edx+16]
	sub ecx, DWORD PTR [esp+12]
	shr ecx, 4
	add ecx, DWORD PTR [esp+4]
	mov edi, DWORD PTR [ecx]
	mov esi, DWORD PTR [ecx+4]
	bswap edi
	bswap esi
	mov eax, 0
	mov ebx, 0
	mov ecx, esi
	shr ecx, 7
	and ecx, 1
	ror ecx, 5
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 15
	and ecx, 1
	ror ecx, 6
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 23
	and ecx, 1
	ror ecx, 7
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 31
	and ecx, 1
	ror ecx, 8
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 7
	and ecx, 1
	ror ecx, 9
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 15
	and ecx, 1
	ror ecx, 10
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 23
	and ecx, 1
	ror ecx, 11
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 31
	and ecx, 1
	ror ecx, 12
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 6
	and ecx, 1
	ror ecx, 13
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 14
	and ecx, 1
	ror ecx, 14
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 22
	and ecx, 1
	ror ecx, 15
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 30
	and ecx, 1
	ror ecx, 16
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 6
	and ecx, 1
	ror ecx, 17
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 14
	and ecx, 1
	ror ecx, 18
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 22
	and ecx, 1
	ror ecx, 19
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 30
	and ecx, 1
	ror ecx, 20
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 5
	and ecx, 1
	ror ecx, 21
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 13
	and ecx, 1
	ror ecx, 22
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 21
	and ecx, 1
	ror ecx, 23
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 29
	and ecx, 1
	ror ecx, 24
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 5
	and ecx, 1
	ror ecx, 25
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 13
	and ecx, 1
	ror ecx, 26
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 21
	and ecx, 1
	ror ecx, 27
	xor ebx, ecx
	mov ecx, edi
	shr ecx, 29
	and ecx, 1
	ror ecx, 28
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 4
	and ecx, 1
	ror ecx, 29
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 12
	and ecx, 1
	ror ecx, 30
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 20
	and ecx, 1
	ror ecx, 31
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 28
	and ecx, 1
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 1
	and ecx, 1
	ror ecx, 5
	xor eax, ecx
	mov ecx, esi
	shr ecx, 9
	and ecx, 1
	ror ecx, 6
	xor eax, ecx
	mov ecx, esi
	shr ecx, 17
	and ecx, 1
	ror ecx, 7
	xor eax, ecx
	mov ecx, esi
	shr ecx, 25
	and ecx, 1
	ror ecx, 8
	xor eax, ecx
	mov ecx, edi
	shr ecx, 1
	and ecx, 1
	ror ecx, 9
	xor eax, ecx
	mov ecx, edi
	shr ecx, 9
	and ecx, 1
	ror ecx, 10
	xor eax, ecx
	mov ecx, edi
	shr ecx, 17
	and ecx, 1
	ror ecx, 11
	xor eax, ecx
	mov ecx, edi
	shr ecx, 25
	and ecx, 1
	ror ecx, 12
	xor eax, ecx
	mov ecx, esi
	shr ecx, 2
	and ecx, 1
	ror ecx, 13
	xor eax, ecx
	mov ecx, esi
	shr ecx, 10
	and ecx, 1
	ror ecx, 14
	xor eax, ecx
	mov ecx, esi
	shr ecx, 18
	and ecx, 1
	ror ecx, 15
	xor eax, ecx
	mov ecx, esi
	shr ecx, 26
	and ecx, 1
	ror ecx, 16
	xor eax, ecx
	mov ecx, edi
	shr ecx, 2
	and ecx, 1
	ror ecx, 17
	xor eax, ecx
	mov ecx, edi
	shr ecx, 10
	and ecx, 1
	ror ecx, 18
	xor eax, ecx
	mov ecx, edi
	shr ecx, 18
	and ecx, 1
	ror ecx, 19
	xor eax, ecx
	mov ecx, edi
	shr ecx, 26
	and ecx, 1
	ror ecx, 20
	xor eax, ecx
	mov ecx, esi
	shr ecx, 3
	and ecx, 1
	ror ecx, 21
	xor eax, ecx
	mov ecx, esi
	shr ecx, 11
	and ecx, 1
	ror ecx, 22
	xor eax, ecx
	mov ecx, esi
	shr ecx, 19
	and ecx, 1
	ror ecx, 23
	xor eax, ecx
	mov ecx, esi
	shr ecx, 27
	and ecx, 1
	ror ecx, 24
	xor eax, ecx
	mov ecx, edi
	shr ecx, 3
	and ecx, 1
	ror ecx, 25
	xor eax, ecx
	mov ecx, edi
	shr ecx, 11
	and ecx, 1
	ror ecx, 26
	xor eax, ecx
	mov ecx, edi
	shr ecx, 19
	and ecx, 1
	ror ecx, 27
	xor eax, ecx
	mov ecx, edi
	shr ecx, 27
	and ecx, 1
	ror ecx, 28
	xor eax, ecx
	mov ecx, edi
	shr ecx, 4
	and ecx, 1
	ror ecx, 29
	xor eax, ecx
	mov ecx, edi
	shr ecx, 12
	and ecx, 1
	ror ecx, 30
	xor eax, ecx
	mov ecx, edi
	shr ecx, 20
	and ecx, 1
	ror ecx, 31
	xor eax, ecx
	mov ecx, edi
	shr ecx, 28
	and ecx, 1
	xor eax, ecx
	mov esi, ebx
	mov edi, eax
	mov eax, 0
	mov DWORD PTR [edx+20], eax
21:
	mov eax, DWORD PTR [edx+20]
	cmp eax, 2
	jb 22f
	cmp eax, 8
	je 24f
	cmp eax, 15
	je 26f
	mov eax, esi
	shr eax, 26
	ror esi, 30
	xor esi, eax
	and esi, 268435455
	mov eax, edi
	shr eax, 26
	ror edi, 30
	xor edi, eax
	and edi, 268435455
	jmp 27f
26:
	mov eax, esi
	shr eax, 27
	ror esi, 31
	xor esi, eax
	and esi, 268435455
	mov eax, edi
	shr eax, 27
	ror edi, 31
	xor edi, eax
	and edi, 268435455
27:
	jmp 25f
24:
	mov eax, esi
	shr eax, 27
	ror esi, 31
	xor esi, eax
	and esi, 268435455
	mov eax, edi
	shr eax, 27
	ror edi, 31
	xor edi, eax
	and edi, 268435455
25:
	jmp 23f
22:
	mov eax, esi
	shr eax, 27
	ror esi, 31
	xor esi, eax
	and esi, 268435455
	mov eax, edi
	shr eax, 27
	ror edi, 31
	xor edi, eax
	and edi, 268435455
23:
	mov eax, 0
	mov ebx, 0
	mov ecx, esi
	shr ecx, 14
	and ecx, 1
	ror ecx, 17
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 11
	and ecx, 1
	ror ecx, 18
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 17
	and ecx, 1
	ror ecx, 19
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 4
	and ecx, 1
	ror ecx, 20
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 27
	and ecx, 1
	ror ecx, 21
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 23
	and ecx, 1
	ror ecx, 22
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 25
	and ecx, 1
	ror ecx, 23
	xor ebx, ecx
	mov ecx, esi
	and ecx, 1
	ror ecx, 24
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 13
	and ecx, 1
	ror ecx, 25
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 22
	and ecx, 1
	ror ecx, 26
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 7
	and ecx, 1
	ror ecx, 27
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 18
	and ecx, 1
	ror ecx, 28
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 5
	and ecx, 1
	ror ecx, 29
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 9
	and ecx, 1
	ror ecx, 30
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 16
	and ecx, 1
	ror ecx, 31
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 24
	and ecx, 1
	xor ebx, ecx
	mov ecx, esi
	shr ecx, 2
	and ecx, 1
	ror ecx, 1
	xor eax, ecx
	mov ecx, esi
	shr ecx, 20
	and ecx, 1
	ror ecx, 2
	xor eax, ecx
	mov ecx, esi
	shr ecx, 12
	and ecx, 1
	ror ecx, 3
	xor eax, ecx
	mov ecx, esi
	shr ecx, 21
	and ecx, 1
	ror ecx, 4
	xor eax, ecx
	mov ecx, esi
	shr ecx, 1
	and ecx, 1
	ror ecx, 5
	xor eax, ecx
	mov ecx, esi
	shr ecx, 8
	and ecx, 1
	ror ecx, 6
	xor eax, ecx
	mov ecx, esi
	shr ecx, 15
	and ecx, 1
	ror ecx, 7
	xor eax, ecx
	mov ecx, esi
	shr ecx, 26
	and ecx, 1
	ror ecx, 8
	xor eax, ecx
	mov ecx, edi
	shr ecx, 15
	and ecx, 1
	ror ecx, 9
	xor eax, ecx
	mov ecx, edi
	shr ecx, 4
	and ecx, 1
	ror ecx, 10
	xor eax, ecx
	mov ecx, edi
	shr ecx, 25
	and ecx, 1
	ror ecx, 11
	xor eax, ecx
	mov ecx, edi
	shr ecx, 19
	and ecx, 1
	ror ecx, 12
	xor eax, ecx
	mov ecx, edi
	shr ecx, 9
	and ecx, 1
	ror ecx, 13
	xor eax, ecx
	mov ecx, edi
	shr ecx, 1
	and ecx, 1
	ror ecx, 14
	xor eax, ecx
	mov ecx, edi
	shr ecx, 26
	and ecx, 1
	ror ecx, 15
	xor eax, ecx
	mov ecx, edi
	shr ecx, 16
	and ecx, 1
	ror ecx, 16
	xor eax, ecx
	mov ecx, edi
	shr ecx, 5
	and ecx, 1
	ror ecx, 17
	xor eax, ecx
	mov ecx, edi
	shr ecx, 11
	and ecx, 1
	ror ecx, 18
	xor eax, ecx
	mov ecx, edi
	shr ecx, 23
	and ecx, 1
	ror ecx, 19
	xor eax, ecx
	mov ecx, edi
	shr ecx, 8
	and ecx, 1
	ror ecx, 20
	xor eax, ecx
	mov ecx, edi
	shr ecx, 12
	and ecx, 1
	ror ecx, 21
	xor eax, ecx
	mov ecx, edi
	shr ecx, 7
	and ecx, 1
	ror ecx, 22
	xor eax, ecx
	mov ecx, edi
	shr ecx, 17
	and ecx, 1
	ror ecx, 23
	xor eax, ecx
	mov ecx, edi
	and ecx, 1
	ror ecx, 24
	xor eax, ecx
	mov ecx, edi
	shr ecx, 22
	and ecx, 1
	ror ecx, 25
	xor eax, ecx
	mov ecx, edi
	shr ecx, 3
	and ecx, 1
	ror ecx, 26
	xor eax, ecx
	mov ecx, edi
	shr ecx, 10
	and ecx, 1
	ror ecx, 27
	xor eax, ecx
	mov ecx, edi
	shr ecx, 14
	and ecx, 1
	ror ecx, 28
	xor eax, ecx
	mov ecx, edi
	shr ecx, 6
	and ecx, 1
	ror ecx, 29
	xor eax, ecx
	mov ecx, edi
	shr ecx, 20
	and ecx, 1
	ror ecx, 30
	xor eax, ecx
	mov ecx, edi
	shr ecx, 27
	and ecx, 1
	ror ecx, 31
	xor eax, ecx
	mov ecx, edi
	shr ecx, 24
	and ecx, 1
	xor eax, ecx
	mov ecx, DWORD PTR [edx+16]
	mov DWORD PTR [ecx], eax
	mov DWORD PTR [ecx+4], ebx
	add ecx, 8
	mov DWORD PTR [edx+16], ecx
	mov eax, ecx
	sub eax, DWORD PTR [esp+12]
	shr eax, 3
	and eax, 15
	mov DWORD PTR [edx+20], eax
	jne 21b
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [edx+16]
	sub ecx, DWORD PTR [esp+12]
	shr ecx, 4
	cmp eax, ecx
	jne 20b
	mov eax, DWORD PTR [esp+8]
	cmp eax, 16
	je 28f
	jmp 29f
28:
	mov ecx, DWORD PTR [esp+12]
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [ecx+256], eax
	mov eax, DWORD PTR [ecx+4]
	mov DWORD PTR [ecx+260], eax
	mov eax, DWORD PTR [ecx+8]
	mov DWORD PTR [ecx+264], eax
	mov eax, DWORD PTR [ecx+12]
	mov DWORD PTR [ecx+268], eax
	mov eax, DWORD PTR [ecx+16]
	mov DWORD PTR [ecx+272], eax
	mov eax, DWORD PTR [ecx+20]
	mov DWORD PTR [ecx+276], eax
	mov eax, DWORD PTR [ecx+24]
	mov DWORD PTR [ecx+280], eax
	mov eax, DWORD PTR [ecx+28]
	mov DWORD PTR [ecx+284], eax
	mov eax, DWORD PTR [ecx+32]
	mov DWORD PTR [ecx+288], eax
	mov eax, DWORD PTR [ecx+36]
	mov DWORD PTR [ecx+292], eax
	mov eax, DWORD PTR [ecx+40]
	mov DWORD PTR [ecx+296], eax
	mov eax, DWORD PTR [ecx+44]
	mov DWORD PTR [ecx+300], eax
	mov eax, DWORD PTR [ecx+48]
	mov DWORD PTR [ecx+304], eax
	mov eax, DWORD PTR [ecx+52]
	mov DWORD PTR [ecx+308], eax
	mov eax, DWORD PTR [ecx+56]
	mov DWORD PTR [ecx+312], eax
	mov eax, DWORD PTR [ecx+60]
	mov DWORD PTR [ecx+316], eax
	mov eax, DWORD PTR [ecx+64]
	mov DWORD PTR [ecx+320], eax
	mov eax, DWORD PTR [ecx+68]
	mov DWORD PTR [ecx+324], eax
	mov eax, DWORD PTR [ecx+72]
	mov DWORD PTR [ecx+328], eax
	mov eax, DWORD PTR [ecx+76]
	mov DWORD PTR [ecx+332], eax
	mov eax, DWORD PTR [ecx+80]
	mov DWORD PTR [ecx+336], eax
	mov eax, DWORD PTR [ecx+84]
	mov DWORD PTR [ecx+340], eax
	mov eax, DWORD PTR [ecx+88]
	mov DWORD PTR [ecx+344], eax
	mov eax, DWORD PTR [ecx+92]
	mov DWORD PTR [ecx+348], eax
	mov eax, DWORD PTR [ecx+96]
	mov DWORD PTR [ecx+352], eax
	mov eax, DWORD PTR [ecx+100]
	mov DWORD PTR [ecx+356], eax
	mov eax, DWORD PTR [ecx+104]
	mov DWORD PTR [ecx+360], eax
	mov eax, DWORD PTR [ecx+108]
	mov DWORD PTR [ecx+364], eax
	mov eax, DWORD PTR [ecx+112]
	mov DWORD PTR [ecx+368], eax
	mov eax, DWORD PTR [ecx+116]
	mov DWORD PTR [ecx+372], eax
	mov eax, DWORD PTR [ecx+120]
	mov DWORD PTR [ecx+376], eax
	mov eax, DWORD PTR [ecx+124]
	mov DWORD PTR [ecx+380], eax
29:
	mov eax, edx
	mov ebx, DWORD PTR [eax]
	mov esi, DWORD PTR [eax+4]
	mov edi, DWORD PTR [eax+8]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+20], xmm0
	movdqu XMMWORD PTR [esp+36], xmm0
	movdqu XMMWORD PTR [esp+52], xmm0
	movdqu XMMWORD PTR [esp+68], xmm0
	movdqu XMMWORD PTR [esp+84], xmm0
	movdqu XMMWORD PTR [esp+100], xmm0
	movdqu XMMWORD PTR [esp+116], xmm0
	movdqu XMMWORD PTR [esp+132], xmm0
	movdqu XMMWORD PTR [esp+148], xmm0
	movdqu XMMWORD PTR [esp+164], xmm0
	movdqu XMMWORD PTR [esp+180], xmm0
	movdqu XMMWORD PTR [esp+196], xmm0
	movdqu XMMWORD PTR [esp+212], xmm0
	movdqu XMMWORD PTR [esp+228], xmm0
	movdqu XMMWORD PTR [esp+244], xmm0
	movdqu XMMWORD PTR [esp+260], xmm0
	movdqu XMMWORD PTR [esp+276], xmm0
	movdqu XMMWORD PTR [esp+292], xmm0
	movdqu XMMWORD PTR [esp+308], xmm0
	movdqu XMMWORD PTR [esp+324], xmm0
	movdqu XMMWORD PTR [esp+340], xmm0
	movdqu XMMWORD PTR [esp+356], xmm0
	movdqu XMMWORD PTR [esp+372], xmm0
	movdqu XMMWORD PTR [esp+388], xmm0
	movdqu XMMWORD PTR [esp+404], xmm0
	movdqu XMMWORD PTR [esp+420], xmm0
	movdqu XMMWORD PTR [esp+436], xmm0
	movdqu XMMWORD PTR [esp+452], xmm0
	movdqu XMMWORD PTR [esp+468], xmm0
	movdqu XMMWORD PTR [esp+484], xmm0
	movdqu XMMWORD PTR [esp+500], xmm0
	movdqu XMMWORD PTR [esp+516], xmm0
	lea esp, [esp+532]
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

vg_triple_des_ecb_encrypt:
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
	lea esp, [esp-1044]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1048]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1052]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1056]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+512], ebx
	mov DWORD PTR [eax+516], esi
	mov DWORD PTR [eax+520], edi
	mov ebx, DWORD PTR [esp+4]
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+12]
	cmp edi, 0
	je 20f
21:
	mov ecx, edi
	cmp edi, 32
	jb 22f
	mov ecx, 32
22:
	mov edx, DWORD PTR [esp+16]
	add edx, 528
23:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edx+4], eax
	add esi, 8
	add edx, 8
	sub ecx, 1
	jne 23b
	mov ecx, edi
	cmp edi, 32
	jb 24f
	mov ecx, 32
24:
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	sub esi, ecx
	mov eax, DWORD PTR [esp+16]
	push ebx
	push eax
	call {vg_triple_des_encrypt_batch}
	pop eax
	pop eax
	mov ecx, edi
	cmp edi, 32
	jb 25f
	mov ecx, 32
25:
	mov edx, DWORD PTR [esp+16]
	add edx, 528
26:
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edx+4]
	mov DWORD PTR [esi+4], eax
	add edx, 8
	add esi, 8
	sub ecx, 1
	jne 26b
	mov ecx, edi
	cmp edi, 32
	jb 27f
	mov ecx, 32
27:
	sub edi, ecx
	jne 21b
20:
	mov eax, DWORD PTR [esp+16]
	mov ebx, DWORD PTR [eax+512]
	mov esi, DWORD PTR [eax+516]
	mov edi, DWORD PTR [eax+520]
	pxor xmm0, xmm0
	mov ecx, 0
	mov ecx, esp
	add ecx, 1024
28:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx+20], xmm0
	movdqu XMMWORD PTR [ecx+36], xmm0
	movdqu XMMWORD PTR [ecx+52], xmm0
	movdqu XMMWORD PTR [ecx+68], xmm0
	cmp ecx, esp
	jne 28b
	mov ecx, 0
	lea esp, [esp+1044]
	lea esp, [esp-1060]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp], ecx
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+1060]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_triple_des_ecb_decrypt:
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
	lea esp, [esp-1044]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1048]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1052]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1056]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+512], ebx
	mov DWORD PTR [eax+516], esi
	mov DWORD PTR [eax+520], edi
	mov ebx, DWORD PTR [esp+4]
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+12]
	cmp edi, 0
	je 20f
21:
	mov ecx, edi
	cmp edi, 32
	jb 22f
	mov ecx, 32
22:
	mov edx, DWORD PTR [esp+16]
	add edx, 528
23:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edx+4], eax
	add esi, 8
	add edx, 8
	sub ecx, 1
	jne 23b
	mov ecx, edi
	cmp edi, 32
	jb 24f
	mov ecx, 32
24:
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	sub esi, ecx
	mov eax, DWORD PTR [esp+16]
	push ebx
	push eax
	call {vg_triple_des_decrypt_batch}
	pop eax
	pop eax
	mov ecx, edi
	cmp edi, 32
	jb 25f
	mov ecx, 32
25:
	mov edx, DWORD PTR [esp+16]
	add edx, 528
26:
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edx+4]
	mov DWORD PTR [esi+4], eax
	add edx, 8
	add esi, 8
	sub ecx, 1
	jne 26b
	mov ecx, edi
	cmp edi, 32
	jb 27f
	mov ecx, 32
27:
	sub edi, ecx
	jne 21b
20:
	mov eax, DWORD PTR [esp+16]
	mov ebx, DWORD PTR [eax+512]
	mov esi, DWORD PTR [eax+516]
	mov edi, DWORD PTR [eax+520]
	pxor xmm0, xmm0
	mov ecx, 0
	mov ecx, esp
	add ecx, 1024
28:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx+20], xmm0
	movdqu XMMWORD PTR [ecx+36], xmm0
	movdqu XMMWORD PTR [ecx+52], xmm0
	movdqu XMMWORD PTR [ecx+68], xmm0
	cmp ecx, esp
	jne 28b
	mov ecx, 0
	lea esp, [esp+1044]
	lea esp, [esp-1060]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp], ecx
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+1060]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6
