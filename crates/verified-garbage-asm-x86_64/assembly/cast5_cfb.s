// The functions of `src/cast5_cfb.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cast5_cfb64_encrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 240
	.cfi_def_cfa_offset 256
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 256
	mov r9, rsp
	add r9, 8
	mov r9, r9
	mov QWORD PTR [r9+168], rbx
	mov QWORD PTR [r9+176], rbp
	mov QWORD PTR [r9+184], r12
	mov QWORD PTR [r9+192], r13
	mov QWORD PTR [r9+200], r14
	mov QWORD PTR [r9+208], r15
	movq xmm15, rdx
	mov r12, rcx
	mov r13, r8
	call {vg_cast5_mode_prepare}
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9+16], rbp
	test r13, r13
	je 20f
21:
	call {vg_cast5_mode_encrypt}
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9+16]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r9+16], rax
	add r12, 8
	sub r13, 1
	jne 21b
20:
	movq rax, xmm15
	mov rbp, QWORD PTR [r9+16]
	mov QWORD PTR [rax], rbp
	mov rbx, QWORD PTR [r9+168]
	mov rbp, QWORD PTR [r9+176]
	mov r12, QWORD PTR [r9+184]
	mov r13, QWORD PTR [r9+192]
	mov r14, QWORD PTR [r9+200]
	mov r15, QWORD PTR [r9+208]
	pxor xmm0, xmm0
	mov r11d, 0
	add rsp, 240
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
	sub rsp, 240
	.cfi_def_cfa_offset 264
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 264
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 240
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

vg_cast5_cfb64_decrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 240
	.cfi_def_cfa_offset 256
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 256
	mov r9, rsp
	add r9, 8
	mov r9, r9
	mov QWORD PTR [r9+168], rbx
	mov QWORD PTR [r9+176], rbp
	mov QWORD PTR [r9+184], r12
	mov QWORD PTR [r9+192], r13
	mov QWORD PTR [r9+200], r14
	mov QWORD PTR [r9+208], r15
	movq xmm15, rdx
	mov r12, rcx
	mov r13, r8
	call {vg_cast5_mode_prepare}
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9+16], rbp
	test r13, r13
	je 20f
21:
	call {vg_cast5_mode_encrypt}
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9+16]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r9+16]
	xor rax, QWORD PTR [r12]
	mov QWORD PTR [r9+16], rax
	add r12, 8
	sub r13, 1
	jne 21b
20:
	movq rax, xmm15
	mov rbp, QWORD PTR [r9+16]
	mov QWORD PTR [rax], rbp
	mov rbx, QWORD PTR [r9+168]
	mov rbp, QWORD PTR [r9+176]
	mov r12, QWORD PTR [r9+184]
	mov r13, QWORD PTR [r9+192]
	mov r14, QWORD PTR [r9+200]
	mov r15, QWORD PTR [r9+208]
	pxor xmm0, xmm0
	mov r11d, 0
	add rsp, 240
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
	sub rsp, 240
	.cfi_def_cfa_offset 264
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 264
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 240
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

vg_cast5_cfb64_encrypt_final:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 240
	.cfi_def_cfa_offset 256
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 256
	mov r9, rsp
	add r9, 8
	mov r9, r9
	mov QWORD PTR [r9+168], rbx
	mov QWORD PTR [r9+176], rbp
	mov QWORD PTR [r9+184], r12
	mov QWORD PTR [r9+192], r13
	mov QWORD PTR [r9+200], r14
	mov QWORD PTR [r9+208], r15
	movq xmm15, rdx
	mov r12, rcx
	mov r13, r8
	call {vg_cast5_mode_prepare}
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9+16], rbp
	test r13, r13
	je 20f
21:
	call {vg_cast5_mode_encrypt}
	cmp r13, 8
	jb 22f
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9+16]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r9+16], rax
	add r12, 8
	sub r13, 8
	jmp 23f
22:
	mov rax, r9
	add rax, 16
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
	mov rbp, QWORD PTR [r9+16]
	mov QWORD PTR [rax], rbp
	mov rbx, QWORD PTR [r9+168]
	mov rbp, QWORD PTR [r9+176]
	mov r12, QWORD PTR [r9+184]
	mov r13, QWORD PTR [r9+192]
	mov r14, QWORD PTR [r9+200]
	mov r15, QWORD PTR [r9+208]
	pxor xmm0, xmm0
	mov r11d, 0
	add rsp, 240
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
	sub rsp, 240
	.cfi_def_cfa_offset 264
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 264
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 240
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

vg_cast5_cfb64_decrypt_final:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 240
	.cfi_def_cfa_offset 256
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 256
	mov r9, rsp
	add r9, 8
	mov r9, r9
	mov QWORD PTR [r9+168], rbx
	mov QWORD PTR [r9+176], rbp
	mov QWORD PTR [r9+184], r12
	mov QWORD PTR [r9+192], r13
	mov QWORD PTR [r9+200], r14
	mov QWORD PTR [r9+208], r15
	movq xmm15, rdx
	mov r12, rcx
	mov r13, r8
	call {vg_cast5_mode_prepare}
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9+16], rbp
	test r13, r13
	je 20f
21:
	call {vg_cast5_mode_encrypt}
	cmp r13, 8
	jb 22f
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9+16]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r9+16]
	xor rax, QWORD PTR [r12]
	mov QWORD PTR [r9+16], rax
	add r12, 8
	sub r13, 8
	jmp 23f
22:
	mov rax, r9
	add rax, 16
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
	mov rbp, QWORD PTR [r9+16]
	mov QWORD PTR [rax], rbp
	mov rbx, QWORD PTR [r9+168]
	mov rbp, QWORD PTR [r9+176]
	mov r12, QWORD PTR [r9+184]
	mov r13, QWORD PTR [r9+192]
	mov r14, QWORD PTR [r9+200]
	mov r15, QWORD PTR [r9+208]
	pxor xmm0, xmm0
	mov r11d, 0
	add rsp, 240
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
	sub rsp, 240
	.cfi_def_cfa_offset 264
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 264
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 240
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
