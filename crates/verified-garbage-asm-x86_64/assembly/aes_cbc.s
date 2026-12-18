// The functions of `src/aes_cbc.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_cbc_decrypt_vaes_avx512:
	.cfi_startproc
	sub rsp, 16
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp+8], r9
	call {vg_aes_cbc_decrypt_unwiped_vaes_avx512}
	mov QWORD PTR [rsp], rax
	mov rdi, QWORD PTR [rsp+8]
	mov esi, 224
	call {vg_zeroize_avx_core}
	mov rax, QWORD PTR [rsp]
	add rsp, 16
	.cfi_def_cfa_offset 8
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 16
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 16
	mov QWORD PTR [rsp], r11
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	add rsp, 8
	.cfi_def_cfa_offset 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.cfi_endproc
	.p2align 6

vg_aes_cbc_decrypt_vaes:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov QWORD PTR [rsp+8], r9
	call {vg_aes_cbc_decrypt_unwiped_vaes}
	mov QWORD PTR [rsp], rax
	mov rdi, QWORD PTR [rsp+8]
	mov esi, 224
	call {vg_zeroize_avx_core}
	mov rax, QWORD PTR [rsp]
	add rsp, 16
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 24
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_aes_cbc_decrypt_aesni_avx:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov QWORD PTR [rsp+8], r9
	call {vg_aes_cbc_decrypt_unwiped_aesni}
	mov QWORD PTR [rsp], rax
	mov rdi, QWORD PTR [rsp+8]
	mov esi, 224
	call {vg_zeroize_avx_core}
	mov rax, QWORD PTR [rsp]
	add rsp, 16
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 24
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_aes_cbc_encrypt_aesni:
	.cfi_startproc
	test r8, r8
	je 20f
	movdqu xmm0, XMMWORD PTR [rdx]
	cmp rsi, 10
	je 21f
	cmp rsi, 12
	je 23f
25:
	movdqu xmm1, XMMWORD PTR [rcx]
	movdqu xmm2, XMMWORD PTR [rdi]
	pxor xmm1, xmm2
	pxor xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+224]
	aesenclast xmm0, xmm1
	movdqu XMMWORD PTR [rcx], xmm0
	add rcx, 16
	sub r8, 1
	jne 25b
	jmp 24f
23:
26:
	movdqu xmm1, XMMWORD PTR [rcx]
	movdqu xmm2, XMMWORD PTR [rdi]
	pxor xmm1, xmm2
	pxor xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+192]
	aesenclast xmm0, xmm1
	movdqu XMMWORD PTR [rcx], xmm0
	add rcx, 16
	sub r8, 1
	jne 26b
24:
	jmp 22f
21:
27:
	movdqu xmm1, XMMWORD PTR [rcx]
	movdqu xmm2, XMMWORD PTR [rdi]
	pxor xmm1, xmm2
	pxor xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rdi+160]
	aesenclast xmm0, xmm1
	movdqu XMMWORD PTR [rcx], xmm0
	add rcx, 16
	sub r8, 1
	jne 27b
22:
	movdqu XMMWORD PTR [rdx], xmm0
20:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	ret
	.cfi_endproc
	.p2align 6

vg_aes_cbc_decrypt_aesni:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov QWORD PTR [rsp+8], r9
	call {vg_aes_cbc_decrypt_unwiped_aesni}
	mov QWORD PTR [rsp], rax
	mov rdi, QWORD PTR [rsp+8]
	mov esi, 224
	call {vg_zeroize_core}
	mov rax, QWORD PTR [rsp]
	add rsp, 16
	.cfi_def_cfa_offset 16
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 24
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_aes_cbc_encrypt_avx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov QWORD PTR [rsp+8], r9
	call {vg_aes_cbc_encrypt_unwiped}
	mov QWORD PTR [rsp], rax
	mov rdi, QWORD PTR [rsp+8]
	mov esi, 2176
	call {vg_zeroize_avx_core}
	mov rax, QWORD PTR [rsp]
	add rsp, 16
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 24
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_aes_cbc_decrypt_avx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov QWORD PTR [rsp+8], r9
	call {vg_aes_cbc_decrypt_unwiped}
	mov QWORD PTR [rsp], rax
	mov rdi, QWORD PTR [rsp+8]
	mov esi, 2176
	call {vg_zeroize_avx_core}
	mov rax, QWORD PTR [rsp]
	add rsp, 16
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 24
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_aes_cbc_encrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov QWORD PTR [rsp+8], r9
	call {vg_aes_cbc_encrypt_unwiped}
	mov QWORD PTR [rsp], rax
	mov rdi, QWORD PTR [rsp+8]
	mov esi, 2176
	call {vg_zeroize_core}
	mov rax, QWORD PTR [rsp]
	add rsp, 16
	.cfi_def_cfa_offset 16
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 24
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_aes_cbc_decrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov QWORD PTR [rsp+8], r9
	call {vg_aes_cbc_decrypt_unwiped}
	mov QWORD PTR [rsp], rax
	mov rdi, QWORD PTR [rsp+8]
	mov esi, 2176
	call {vg_zeroize_core}
	mov rax, QWORD PTR [rsp]
	add rsp, 16
	.cfi_def_cfa_offset 16
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 24
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
