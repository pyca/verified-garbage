// The functions of `src/sm4_ctr.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_ctr:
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
	bswap rax
	mov rbx, QWORD PTR [rsi+8]
	bswap rbx
	mov QWORD PTR [r9+3184], rax
	mov QWORD PTR [r9+3192], rbx
	add rbx, rcx
	adc rax, 0
	bswap rax
	bswap rbx
	mov QWORD PTR [rsi+8], rbx
	mov QWORD PTR [rsi], rax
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
	je 20f
21:
	mov rax, QWORD PTR [r9+3184]
	mov rbx, QWORD PTR [r9+3192]
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+768], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+776], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+784], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+792], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+800], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+808], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+816], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+824], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+832], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+840], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+848], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+856], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+864], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+872], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+880], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+888], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+896], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+904], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+912], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+920], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+928], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+936], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+944], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+952], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+960], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+968], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+976], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+984], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+992], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+1000], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+1008], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+1016], rcx
	add rbx, 1
	adc rax, 0
	mov QWORD PTR [r9+3184], rax
	mov QWORD PTR [r9+3192], rbx
	mov rdi, r9
	mov rsi, 390
	call {vg_sm4_crypt_prepared}
	mov rcx, 16
	cmp r8, 16
	jb 22f
	jmp 23f
22:
	mov rcx, r8
23:
	mov rax, r9
	add rax, 768
	mov rbx, rdx
	mov r10, rcx
24:
	mov rbp, QWORD PTR [rax]
	xor rbp, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rbp
	mov rbp, QWORD PTR [rax+8]
	xor rbp, QWORD PTR [rbx+8]
	mov QWORD PTR [rbx+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 24b
	mov rdx, rbx
	sub r8, r10
	jne 21b
20:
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

vg_sm4_ctr_final:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 72
	.cfi_def_cfa_offset 88
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 88
	mov r8, rsp
	add r8, 8
	mov rax, r8
	mov QWORD PTR [rax], rbx
	mov QWORD PTR [rax+8], rbp
	mov QWORD PTR [rax+16], r12
	mov QWORD PTR [rax+24], r13
	mov QWORD PTR [rax+32], r14
	mov QWORD PTR [rax+40], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, rax
	mov r14, rcx
	and r14, 15
	mov r13, rcx
	sub r13, r14
	add r13, rdx
	shr rcx, 4
	call {vg_sm4_ctr_core}
	test r14, r14
	je 20f
	mov rax, r15
	xor r10d, r10d
	mov QWORD PTR [rax+48], r10
	mov QWORD PTR [rax+56], r10
	mov rdi, rbx
	mov rsi, r12
	mov rdx, rax
	add rdx, 48
	mov ecx, 1
	call {vg_sm4_ctr_core}
	mov rax, r15
	add rax, 48
21:
	movzx r10d, BYTE PTR [rax]
	movzx ecx, BYTE PTR [r13]
	xor rcx, r10
	mov BYTE PTR [r13], cl
	add rax, 1
	add r13, 1
	sub r14, 1
	jne 21b
20:
	mov rax, r15
	mov rbx, QWORD PTR [rax]
	mov rbp, QWORD PTR [rax+8]
	mov r12, QWORD PTR [rax+16]
	mov r13, QWORD PTR [rax+24]
	mov r14, QWORD PTR [rax+32]
	mov r15, QWORD PTR [rax+40]
	add rsp, 72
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
	sub rsp, 3296
	.cfi_def_cfa_offset 3320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3320
	mov ecx, 3264
22:
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	sub ecx, 64
	jne 22b
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 3296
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
