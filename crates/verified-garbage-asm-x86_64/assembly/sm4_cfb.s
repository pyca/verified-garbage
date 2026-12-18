// The functions of `src/sm4_cfb.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_cfb128_encrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 3208
	.cfi_def_cfa_offset 3224
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3224
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+3136], rbx
	mov QWORD PTR [r9+3144], rbp
	mov QWORD PTR [r9+3152], r12
	mov QWORD PTR [r9+3160], r13
	mov QWORD PTR [r9+3168], r14
	mov QWORD PTR [r9+3176], r15
	movq xmm15, rsi
	mov rdx, rdx
	mov r8, rcx
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+384], r14
	movabs r14, -71777214294589696
	mov QWORD PTR [r9+392], r14
	movabs r14, 281470681808895
	mov QWORD PTR [r9+400], r14
	call {vg_sm4_table_encrypt}
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9+768], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [r9+776], rbp
	test r8, r8
	je 20f
21:
	mov rdi, r9
	mov rsi, 390
	call {vg_sm4_crypt_prepared}
	mov rax, QWORD PTR [rdx]
	xor rax, QWORD PTR [r9+768]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdx+8]
	xor rax, QWORD PTR [r9+776]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdx]
	mov QWORD PTR [r9+768], rax
	mov rax, QWORD PTR [rdx+8]
	mov QWORD PTR [r9+776], rax
	add rdx, 16
	sub r8, 1
	jne 21b
20:
	movq rax, xmm15
	mov rbp, QWORD PTR [r9+768]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [r9+776]
	mov QWORD PTR [rax+8], rbp
	mov rbx, QWORD PTR [r9+3136]
	mov rbp, QWORD PTR [r9+3144]
	mov r12, QWORD PTR [r9+3152]
	mov r13, QWORD PTR [r9+3160]
	mov r14, QWORD PTR [r9+3168]
	mov r15, QWORD PTR [r9+3176]
	add rsp, 3208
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
	sub rsp, 3216
	.cfi_def_cfa_offset 3240
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3240
	mov ecx, 3200
22:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 22b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 3216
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

vg_sm4_cfb128_decrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 3208
	.cfi_def_cfa_offset 3224
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3224
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+3136], rbx
	mov QWORD PTR [r9+3144], rbp
	mov QWORD PTR [r9+3152], r12
	mov QWORD PTR [r9+3160], r13
	mov QWORD PTR [r9+3168], r14
	mov QWORD PTR [r9+3176], r15
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [r9+3184], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [r9+3192], rax
	test rcx, rcx
	je 20f
	mov rax, rcx
	sub rax, 1
	shl rax, 4
	add rax, rdx
	mov rbx, QWORD PTR [rax]
	mov QWORD PTR [rsi], rbx
	mov rbx, QWORD PTR [rax+8]
	mov QWORD PTR [rsi+8], rbx
20:
	mov rdx, rdx
	mov r8, rcx
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+384], r14
	movabs r14, -71777214294589696
	mov QWORD PTR [r9+392], r14
	movabs r14, 281470681808895
	mov QWORD PTR [r9+400], r14
	call {vg_sm4_table_encrypt}
	test r8, r8
	je 21f
22:
	mov rcx, 16
	cmp r8, 16
	jb 23f
	jmp 24f
23:
	mov rcx, r8
24:
	mov rbp, QWORD PTR [r9+3184]
	mov QWORD PTR [r9+768], rbp
	mov rbp, QWORD PTR [r9+3192]
	mov QWORD PTR [r9+776], rbp
	mov rax, r9
	add rax, 784
	mov rbx, rdx
	sub rcx, 1
	je 25f
26:
	mov rbp, QWORD PTR [rbx]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [rbx+8]
	mov QWORD PTR [rax+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 26b
25:
	mov rbp, QWORD PTR [rbx]
	mov QWORD PTR [r9+3184], rbp
	mov rbp, QWORD PTR [rbx+8]
	mov QWORD PTR [r9+3192], rbp
	mov rdi, r9
	mov rsi, 390
	call {vg_sm4_crypt_prepared}
	mov rcx, 16
	cmp r8, 16
	jb 27f
	jmp 28f
27:
	mov rcx, r8
28:
	mov rax, r9
	add rax, 768
	mov rbx, rdx
	mov r10, rcx
29:
	mov rbp, QWORD PTR [rax]
	xor rbp, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rbp
	mov rbp, QWORD PTR [rax+8]
	xor rbp, QWORD PTR [rbx+8]
	mov QWORD PTR [rbx+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 29b
	mov rdx, rbx
	sub r8, r10
	jne 22b
21:
	mov rbx, QWORD PTR [r9+3136]
	mov rbp, QWORD PTR [r9+3144]
	mov r12, QWORD PTR [r9+3152]
	mov r13, QWORD PTR [r9+3160]
	mov r14, QWORD PTR [r9+3168]
	mov r15, QWORD PTR [r9+3176]
	add rsp, 3208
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
	sub rsp, 3216
	.cfi_def_cfa_offset 3240
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3240
	mov ecx, 3200
210:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 210b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 3216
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

vg_sm4_cfb128_encrypt_final:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 3208
	.cfi_def_cfa_offset 3224
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3224
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+3136], rbx
	mov QWORD PTR [r9+3144], rbp
	mov QWORD PTR [r9+3152], r12
	mov QWORD PTR [r9+3160], r13
	mov QWORD PTR [r9+3168], r14
	mov QWORD PTR [r9+3176], r15
	movq xmm15, rsi
	mov rdx, rdx
	mov r8, rcx
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+384], r14
	movabs r14, -71777214294589696
	mov QWORD PTR [r9+392], r14
	movabs r14, 281470681808895
	mov QWORD PTR [r9+400], r14
	call {vg_sm4_table_encrypt}
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9+768], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [r9+776], rbp
	test r8, r8
	je 20f
21:
	mov rdi, r9
	mov rsi, 390
	call {vg_sm4_crypt_prepared}
	cmp r8, 16
	jb 22f
	mov rax, QWORD PTR [rdx]
	xor rax, QWORD PTR [r9+768]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdx+8]
	xor rax, QWORD PTR [r9+776]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdx]
	mov QWORD PTR [r9+768], rax
	mov rax, QWORD PTR [rdx+8]
	mov QWORD PTR [r9+776], rax
	add rdx, 16
	sub r8, 16
	jmp 23f
22:
	mov rax, r9
	add rax, 768
24:
	movzx r10d, BYTE PTR [rax]
	movzx ecx, BYTE PTR [rdx]
	xor rcx, r10
	mov BYTE PTR [rdx], cl
	add rax, 1
	add rdx, 1
	sub r8, 1
	jne 24b
23:
	jne 21b
20:
	movq rax, xmm15
	mov rbp, QWORD PTR [r9+768]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [r9+776]
	mov QWORD PTR [rax+8], rbp
	mov rbx, QWORD PTR [r9+3136]
	mov rbp, QWORD PTR [r9+3144]
	mov r12, QWORD PTR [r9+3152]
	mov r13, QWORD PTR [r9+3160]
	mov r14, QWORD PTR [r9+3168]
	mov r15, QWORD PTR [r9+3176]
	add rsp, 3208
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
	sub rsp, 3216
	.cfi_def_cfa_offset 3240
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3240
	mov ecx, 3200
25:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 25b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 3216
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

vg_sm4_cfb128_decrypt_final:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 3208
	.cfi_def_cfa_offset 3224
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3224
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+3136], rbx
	mov QWORD PTR [r9+3144], rbp
	mov QWORD PTR [r9+3152], r12
	mov QWORD PTR [r9+3160], r13
	mov QWORD PTR [r9+3168], r14
	mov QWORD PTR [r9+3176], r15
	movq xmm15, rsi
	mov rdx, rdx
	mov r8, rcx
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+384], r14
	movabs r14, -71777214294589696
	mov QWORD PTR [r9+392], r14
	movabs r14, 281470681808895
	mov QWORD PTR [r9+400], r14
	call {vg_sm4_table_encrypt}
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9+768], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [r9+776], rbp
	test r8, r8
	je 20f
21:
	mov rdi, r9
	mov rsi, 390
	call {vg_sm4_crypt_prepared}
	cmp r8, 16
	jb 22f
	mov rax, QWORD PTR [rdx]
	xor rax, QWORD PTR [r9+768]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdx+8]
	xor rax, QWORD PTR [r9+776]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [r9+768]
	xor rax, QWORD PTR [rdx]
	mov QWORD PTR [r9+768], rax
	mov rax, QWORD PTR [r9+776]
	xor rax, QWORD PTR [rdx+8]
	mov QWORD PTR [r9+776], rax
	add rdx, 16
	sub r8, 16
	jmp 23f
22:
	mov rax, r9
	add rax, 768
24:
	movzx r10d, BYTE PTR [rax]
	movzx ecx, BYTE PTR [rdx]
	xor rcx, r10
	mov BYTE PTR [rdx], cl
	add rax, 1
	add rdx, 1
	sub r8, 1
	jne 24b
23:
	jne 21b
20:
	movq rax, xmm15
	mov rbp, QWORD PTR [r9+768]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [r9+776]
	mov QWORD PTR [rax+8], rbp
	mov rbx, QWORD PTR [r9+3136]
	mov rbp, QWORD PTR [r9+3144]
	mov r12, QWORD PTR [r9+3152]
	mov r13, QWORD PTR [r9+3160]
	mov r14, QWORD PTR [r9+3168]
	mov r15, QWORD PTR [r9+3176]
	add rsp, 3208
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
	sub rsp, 3216
	.cfi_def_cfa_offset 3240
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3240
	mov ecx, 3200
25:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 25b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 3216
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
