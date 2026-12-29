// The functions of `src/slhdsa_sha2_128s.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen_shani:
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
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_compress_shani}
	pop ecx
	mov DWORD PTR [esp+32], eax
	call {vg_slhdsa_sha2_128s_keygen_shared}
	lea esp, [esp+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-184]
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
	mov DWORD PTR [esp+176], ecx
	mov DWORD PTR [esp+180], ecx
	lea esp, [esp+184]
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

vg_slhdsa_sha2_128s_sign_shani:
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
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp], eax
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
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_compress_shani}
	pop ecx
	mov DWORD PTR [esp+32], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_update_scratch_shani}
	pop ecx
	mov DWORD PTR [esp+36], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_finalize_scratch_shani}
	pop ecx
	mov DWORD PTR [esp+40], eax
	call {vg_slhdsa_sha2_128s_sign_shared}
	lea esp, [esp+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-184]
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
	mov DWORD PTR [esp+176], ecx
	mov DWORD PTR [esp+180], ecx
	lea esp, [esp+184]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic_shani:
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
	lea esp, [esp-32]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+36]
	add eax, 32
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+28], eax
	call {vg_slhdsa_sha2_128s_sign_shani}
	lea esp, [esp+32]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-268]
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
	movdqu XMMWORD PTR [esp+192], xmm0
	movdqu XMMWORD PTR [esp+208], xmm0
	movdqu XMMWORD PTR [esp+224], xmm0
	movdqu XMMWORD PTR [esp+240], xmm0
	mov DWORD PTR [esp+256], ecx
	mov DWORD PTR [esp+260], ecx
	mov DWORD PTR [esp+264], ecx
	lea esp, [esp+268]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_verify_shani:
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
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp], eax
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
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_compress_shani}
	pop ecx
	mov DWORD PTR [esp+32], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_update_scratch_shani}
	pop ecx
	mov DWORD PTR [esp+36], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_finalize_scratch_shani}
	pop ecx
	mov DWORD PTR [esp+40], eax
	call {vg_slhdsa_sha2_128s_verify_shared}
	lea esp, [esp+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-148]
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
	lea esp, [esp+148]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_keygen:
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
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_compress}
	pop ecx
	mov DWORD PTR [esp+32], eax
	call {vg_slhdsa_sha2_128s_keygen_shared}
	lea esp, [esp+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-184]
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
	mov DWORD PTR [esp+176], ecx
	mov DWORD PTR [esp+180], ecx
	lea esp, [esp+184]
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

vg_slhdsa_sha2_128s_sign:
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
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp], eax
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
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_compress}
	pop ecx
	mov DWORD PTR [esp+32], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_update_scratch}
	pop ecx
	mov DWORD PTR [esp+36], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_finalize_scratch}
	pop ecx
	mov DWORD PTR [esp+40], eax
	call {vg_slhdsa_sha2_128s_sign_shared}
	lea esp, [esp+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-184]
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
	mov DWORD PTR [esp+176], ecx
	mov DWORD PTR [esp+180], ecx
	lea esp, [esp+184]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic:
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
	lea esp, [esp-32]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+36]
	add eax, 32
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+28], eax
	call {vg_slhdsa_sha2_128s_sign}
	lea esp, [esp+32]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-268]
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
	movdqu XMMWORD PTR [esp+192], xmm0
	movdqu XMMWORD PTR [esp+208], xmm0
	movdqu XMMWORD PTR [esp+224], xmm0
	movdqu XMMWORD PTR [esp+240], xmm0
	mov DWORD PTR [esp+256], ecx
	mov DWORD PTR [esp+260], ecx
	mov DWORD PTR [esp+264], ecx
	lea esp, [esp+268]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_verify:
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
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp], eax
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
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_compress}
	pop ecx
	mov DWORD PTR [esp+32], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_update_scratch}
	pop ecx
	mov DWORD PTR [esp+36], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {vg_sha256_finalize_scratch}
	pop ecx
	mov DWORD PTR [esp+40], eax
	call {vg_slhdsa_sha2_128s_verify_shared}
	lea esp, [esp+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-148]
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
	lea esp, [esp+148]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_slhdsa_sha2_128s_public_key:
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	movdqu xmm1, XMMWORD PTR [ecx+32]
	movdqu XMMWORD PTR [edx], xmm1
	movdqu xmm1, XMMWORD PTR [ecx+48]
	movdqu XMMWORD PTR [edx+16], xmm1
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
