// The functions of `src/camellia_ctr.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_ctr:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 3280
	.cfi_def_cfa_offset 3296
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3296
	mov r9, rsp
	add r9, 8
	mov r9, r9
	mov QWORD PTR [r9+3208], rbx
	mov QWORD PTR [r9+3216], rbp
	mov QWORD PTR [r9+3224], r12
	mov QWORD PTR [r9+3232], r13
	mov QWORD PTR [r9+3240], r14
	mov QWORD PTR [r9+3248], r15
	mov rax, QWORD PTR [rdx]
	bswap rax
	mov rbx, QWORD PTR [rdx+8]
	bswap rbx
	mov QWORD PTR [r9+3256], rax
	mov QWORD PTR [r9+3264], rbx
	add rbx, r8
	adc rax, 0
	bswap rax
	bswap rbx
	mov QWORD PTR [rdx+8], rbx
	mov QWORD PTR [rdx], rax
	mov rdx, rcx
	mov r8, r8
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+384], r14
	movabs r14, -71777214294589696
	mov QWORD PTR [r9+392], r14
	movabs r14, 72056494526300160
	mov QWORD PTR [r9+400], r14
	mov r14, 16776960
	mov QWORD PTR [r9+408], r14
	movabs r14, 1099494850560
	mov QWORD PTR [r9+416], r14
	cmp rsi, 18
	je 20f
	call {vg_camellia_table_encrypt_24}
	mov rdi, 24
	jmp 21f
20:
	call {vg_camellia_table_encrypt_18}
	mov rdi, 18
21:
	test r8, r8
	je 22f
23:
	mov rax, QWORD PTR [r9+3256]
	mov rbx, QWORD PTR [r9+3264]
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3016], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3024], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3032], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3040], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3048], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3056], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3064], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3072], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3080], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3088], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3096], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3104], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3112], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3120], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3128], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3136], rcx
	add rbx, 1
	adc rax, 0
	mov QWORD PTR [r9+3256], rax
	mov QWORD PTR [r9+3264], rbx
	mov r12, rdx
	mov r13, r8
	mov r14, rdi
	mov rsi, r9
	mov rdx, 401
	call {vg_camellia_crypt_prepared}
	mov rdx, r12
	mov r8, r13
	mov rdi, r14
	mov rcx, 8
	cmp r8, 8
	jb 24f
	jmp 25f
24:
	mov rcx, r8
25:
	mov rax, r9
	add rax, 3016
	mov rbx, rdx
	mov r10, rcx
26:
	mov rbp, QWORD PTR [rax]
	xor rbp, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rbp
	mov rbp, QWORD PTR [rax+8]
	xor rbp, QWORD PTR [rbx+8]
	mov QWORD PTR [rbx+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 26b
	mov rdx, rbx
	sub r8, r10
	jne 23b
22:
	mov rbx, QWORD PTR [r9+3208]
	mov rbp, QWORD PTR [r9+3216]
	mov r12, QWORD PTR [r9+3224]
	mov r13, QWORD PTR [r9+3232]
	mov r14, QWORD PTR [r9+3240]
	mov r15, QWORD PTR [r9+3248]
	add rsp, 3280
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
	sub rsp, 3280
	.cfi_def_cfa_offset 3304
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3304
	mov ecx, 3264
27:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 27b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 3280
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

vg_camellia_ctr_final:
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
	mov r9, rsp
	add r9, 8
	mov rax, r9
	mov QWORD PTR [rax], rbx
	mov QWORD PTR [rax+8], rbp
	mov QWORD PTR [rax+16], r12
	mov QWORD PTR [rax+24], r13
	mov QWORD PTR [rax+32], r14
	mov QWORD PTR [rax+40], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r15, rax
	mov r14, r8
	and r14, 15
	mov r13, r8
	sub r13, r14
	add r13, rcx
	shr r8, 4
	call {vg_camellia_ctr_core}
	test r14, r14
	je 20f
	mov rax, r15
	xor r10d, r10d
	mov QWORD PTR [rax+48], r10
	mov QWORD PTR [rax+56], r10
	mov rdi, rbx
	mov rsi, rbp
	mov rdx, r12
	mov rcx, rax
	add rcx, 48
	mov r8d, 1
	call {vg_camellia_ctr_core}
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
	sub rsp, 3360
	.cfi_def_cfa_offset 3384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3384
	mov ecx, 3328
22:
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	sub ecx, 64
	jne 22b
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 3360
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
