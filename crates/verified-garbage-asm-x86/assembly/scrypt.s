// The functions of `src/scrypt.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_scrypt_shani:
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
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+52], eax
	push eax
	push eax
	push eax
	push eax
	push eax
	push eax
	push eax
	push eax
	push eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+12], eax
	mov eax, 1
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+64]
	ror eax, 25
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	call {vg_pbkdf2_hmac_sha256_scratch_shani}
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+32], eax
20:
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+56]
	add eax, 2
	mov DWORD PTR [esp+20], eax
	call {vg_scrypt_romix}
	mov ecx, DWORD PTR [esp+56]
	ror ecx, 25
	mov eax, DWORD PTR [esp+32]
	add eax, ecx
	mov edx, DWORD PTR [esp+64]
	ror edx, 25
	add edx, DWORD PTR [esp+60]
	mov DWORD PTR [esp+32], eax
	cmp eax, edx
	jne 20b
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+64]
	ror eax, 25
	mov DWORD PTR [esp+12], eax
	mov eax, 1
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	call {vg_pbkdf2_hmac_sha256_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-116]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	mov DWORD PTR [esp+112], ecx
	lea esp, [esp+116]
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
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	mov DWORD PTR [esp+44], ecx
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+60]
	pop ebp
	ret
	.p2align 6

vg_scrypt:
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
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+52], eax
	push eax
	push eax
	push eax
	push eax
	push eax
	push eax
	push eax
	push eax
	push eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+12], eax
	mov eax, 1
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+64]
	ror eax, 25
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	call {vg_pbkdf2_hmac_sha256_scratch}
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+32], eax
20:
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+56]
	add eax, 2
	mov DWORD PTR [esp+20], eax
	call {vg_scrypt_romix}
	mov ecx, DWORD PTR [esp+56]
	ror ecx, 25
	mov eax, DWORD PTR [esp+32]
	add eax, ecx
	mov edx, DWORD PTR [esp+64]
	ror edx, 25
	add edx, DWORD PTR [esp+60]
	mov DWORD PTR [esp+32], eax
	cmp eax, edx
	jne 20b
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+64]
	ror eax, 25
	mov DWORD PTR [esp+12], eax
	mov eax, 1
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	call {vg_pbkdf2_hmac_sha256_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-116]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	mov DWORD PTR [esp+112], ecx
	lea esp, [esp+116]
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
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	mov DWORD PTR [esp+44], ecx
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+60]
	pop ebp
	ret
	.p2align 6
