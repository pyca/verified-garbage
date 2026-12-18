// The functions of `src/blowfish_cfb.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_cfb64_encrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 96
	.cfi_def_cfa_offset 112
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 112
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+24], rbx
	mov QWORD PTR [r9+32], rbp
	mov QWORD PTR [r9+40], r12
	mov QWORD PTR [r9+48], r13
	mov QWORD PTR [r9+56], r14
	mov QWORD PTR [r9+64], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9], rbp
	test r13, r13
	je 20f
21:
	mov r11, 4
	movq xmm5, r11
	mov eax, 0
	call {vg_blowfish_mode_crypt}
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r9], rax
	add r12, 8
	sub r13, 1
	jne 21b
20:
	movq rax, xmm15
	mov rbp, QWORD PTR [r9]
	mov QWORD PTR [rax], rbp
	mov rbx, QWORD PTR [r9+24]
	mov rbp, QWORD PTR [r9+32]
	mov r12, QWORD PTR [r9+40]
	mov r13, QWORD PTR [r9+48]
	mov r14, QWORD PTR [r9+56]
	mov r15, QWORD PTR [r9+64]
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	mov QWORD PTR [rsp+88], r11
	add rsp, 96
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
	sub rsp, 96
	.cfi_def_cfa_offset 120
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 120
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 96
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

vg_blowfish_cfb64_decrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 96
	.cfi_def_cfa_offset 112
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 112
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+24], rbx
	mov QWORD PTR [r9+32], rbp
	mov QWORD PTR [r9+40], r12
	mov QWORD PTR [r9+48], r13
	mov QWORD PTR [r9+56], r14
	mov QWORD PTR [r9+64], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9], rbp
	test r13, r13
	je 20f
21:
	mov r11, 4
	movq xmm5, r11
	mov eax, 0
	call {vg_blowfish_mode_crypt}
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r9]
	xor rax, QWORD PTR [r12]
	mov QWORD PTR [r9], rax
	add r12, 8
	sub r13, 1
	jne 21b
20:
	movq rax, xmm15
	mov rbp, QWORD PTR [r9]
	mov QWORD PTR [rax], rbp
	mov rbx, QWORD PTR [r9+24]
	mov rbp, QWORD PTR [r9+32]
	mov r12, QWORD PTR [r9+40]
	mov r13, QWORD PTR [r9+48]
	mov r14, QWORD PTR [r9+56]
	mov r15, QWORD PTR [r9+64]
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	mov QWORD PTR [rsp+88], r11
	add rsp, 96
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
	sub rsp, 96
	.cfi_def_cfa_offset 120
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 120
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 96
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

vg_blowfish_cfb64_encrypt_final:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 96
	.cfi_def_cfa_offset 112
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 112
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+24], rbx
	mov QWORD PTR [r9+32], rbp
	mov QWORD PTR [r9+40], r12
	mov QWORD PTR [r9+48], r13
	mov QWORD PTR [r9+56], r14
	mov QWORD PTR [r9+64], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9], rbp
	test r13, r13
	je 20f
21:
	mov r11, 4
	movq xmm5, r11
	mov eax, 0
	call {vg_blowfish_mode_crypt}
	cmp r13, 8
	jb 22f
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r9], rax
	add r12, 8
	sub r13, 8
	jmp 23f
22:
	mov rax, r9
	add rax, 0
24:
	movzx r10d, BYTE PTR [rax]
	movzx ecx, BYTE PTR [r12]
	xor rcx, r10
	mov BYTE PTR [r12], cl
	add rax, 1
	add r12, 1
	sub r13, 1
	jne 24b
23:
	jne 21b
20:
	movq rax, xmm15
	mov rbp, QWORD PTR [r9]
	mov QWORD PTR [rax], rbp
	mov rbx, QWORD PTR [r9+24]
	mov rbp, QWORD PTR [r9+32]
	mov r12, QWORD PTR [r9+40]
	mov r13, QWORD PTR [r9+48]
	mov r14, QWORD PTR [r9+56]
	mov r15, QWORD PTR [r9+64]
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	mov QWORD PTR [rsp+88], r11
	add rsp, 96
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
	sub rsp, 96
	.cfi_def_cfa_offset 120
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 120
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 96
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

vg_blowfish_cfb64_decrypt_final:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 96
	.cfi_def_cfa_offset 112
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 112
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+24], rbx
	mov QWORD PTR [r9+32], rbp
	mov QWORD PTR [r9+40], r12
	mov QWORD PTR [r9+48], r13
	mov QWORD PTR [r9+56], r14
	mov QWORD PTR [r9+64], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9], rbp
	test r13, r13
	je 20f
21:
	mov r11, 4
	movq xmm5, r11
	mov eax, 0
	call {vg_blowfish_mode_crypt}
	cmp r13, 8
	jb 22f
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r9]
	xor rax, QWORD PTR [r12]
	mov QWORD PTR [r9], rax
	add r12, 8
	sub r13, 8
	jmp 23f
22:
	mov rax, r9
	add rax, 0
24:
	movzx r10d, BYTE PTR [rax]
	movzx ecx, BYTE PTR [r12]
	xor rcx, r10
	mov BYTE PTR [r12], cl
	add rax, 1
	add r12, 1
	sub r13, 1
	jne 24b
23:
	jne 21b
20:
	movq rax, xmm15
	mov rbp, QWORD PTR [r9]
	mov QWORD PTR [rax], rbp
	mov rbx, QWORD PTR [r9+24]
	mov rbp, QWORD PTR [r9+32]
	mov r12, QWORD PTR [r9+40]
	mov r13, QWORD PTR [r9+48]
	mov r14, QWORD PTR [r9+56]
	mov r15, QWORD PTR [r9+64]
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	mov QWORD PTR [rsp+88], r11
	add rsp, 96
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
	sub rsp, 96
	.cfi_def_cfa_offset 120
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 120
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 96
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
