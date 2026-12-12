// The functions of `src/rc2_cbc.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_cbc_encrypt_chained:
	lea esp, [esp-544]
	mov eax, DWORD PTR [esp+548]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+552]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+556]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+560]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+264], ebp
	mov DWORD PTR [eax+268], ebx
	mov DWORD PTR [eax+272], esi
	mov DWORD PTR [eax+276], edi
	mov ebp, eax
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov esi, DWORD PTR [esp+12]
	mov edi, DWORD PTR [esp+16]
	cmp edi, 0
	je 20f
21:
	mov eax, DWORD PTR [esi]
	mov edx, DWORD PTR [esi+4]
	xor eax, DWORD PTR [ecx]
	xor edx, DWORD PTR [ecx+4]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], edx
	push ebp
	push esi
	push ebx
	call {vg_rc2_encrypt_block}
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esi]
	mov edx, DWORD PTR [esi+4]
	mov DWORD PTR [ecx], eax
	mov DWORD PTR [ecx+4], edx
	add esi, 8
	sub edi, 1
	jne 21b
20:
	mov eax, ebp
	mov ebp, DWORD PTR [eax+264]
	mov ebx, DWORD PTR [eax+268]
	mov esi, DWORD PTR [eax+272]
	mov edi, DWORD PTR [eax+276]
	lea esp, [esp+544]
	pxor xmm0, xmm0
	lea esp, [esp-560]
	movdqu XMMWORD PTR [esp+512], xmm0
	movdqu XMMWORD PTR [esp+528], xmm0
	movdqu XMMWORD PTR [esp+544], xmm0
	mov ecx, esp
	add ecx, 512
22:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 22b
	mov ecx, 0
	lea esp, [esp+560]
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

vg_rc2_cbc_decrypt_chained:
	lea esp, [esp-544]
	mov eax, DWORD PTR [esp+548]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+552]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+556]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+560]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+264], ebp
	mov DWORD PTR [eax+268], ebx
	mov DWORD PTR [eax+272], esi
	mov DWORD PTR [eax+276], edi
	mov ebp, eax
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov esi, DWORD PTR [esp+12]
	mov edi, DWORD PTR [esp+16]
	cmp edi, 0
	je 20f
21:
	mov eax, DWORD PTR [esi]
	mov edx, DWORD PTR [esi+4]
	mov DWORD PTR [ebp+256], eax
	mov DWORD PTR [ebp+260], edx
	push ebp
	push esi
	push ebx
	call {vg_rc2_decrypt_block}
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esi]
	mov edx, DWORD PTR [esi+4]
	xor eax, DWORD PTR [ecx]
	xor edx, DWORD PTR [ecx+4]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], edx
	mov eax, DWORD PTR [ebp+256]
	mov edx, DWORD PTR [ebp+260]
	mov DWORD PTR [ecx], eax
	mov DWORD PTR [ecx+4], edx
	add esi, 8
	sub edi, 1
	jne 21b
20:
	mov eax, ebp
	mov ebp, DWORD PTR [eax+264]
	mov ebx, DWORD PTR [eax+268]
	mov esi, DWORD PTR [eax+272]
	mov edi, DWORD PTR [eax+276]
	lea esp, [esp+544]
	pxor xmm0, xmm0
	lea esp, [esp-560]
	movdqu XMMWORD PTR [esp+512], xmm0
	movdqu XMMWORD PTR [esp+528], xmm0
	movdqu XMMWORD PTR [esp+544], xmm0
	mov ecx, esp
	add ecx, 512
22:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 22b
	mov ecx, 0
	lea esp, [esp+560]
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
