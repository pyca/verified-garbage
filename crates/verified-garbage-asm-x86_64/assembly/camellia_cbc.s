// The functions of `src/camellia_cbc.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_cbc_encrypt_chained:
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
	movq xmm15, rdx
	test r8, r8
	je 20f
	mov rax, QWORD PTR [rcx]
	xor rax, QWORD PTR [rdx]
	mov QWORD PTR [rcx], rax
	mov rax, QWORD PTR [rcx+8]
	xor rax, QWORD PTR [rdx+8]
	mov QWORD PTR [rcx+8], rax
20:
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
	je 21f
	call {vg_camellia_table_encrypt_24}
	mov rdi, 24
	jmp 22f
21:
	call {vg_camellia_table_encrypt_18}
	mov rdi, 18
22:
	test r8, r8
	je 23f
24:
	mov rax, QWORD PTR [rdx]
	mov QWORD PTR [r9+3016], rax
	mov rax, QWORD PTR [rdx+8]
	mov QWORD PTR [r9+3024], rax
	mov r12, rdx
	mov r13, r8
	mov r14, rdi
	mov rsi, r9
	mov rdx, 401
	call {vg_camellia_crypt_prepared}
	mov rdx, r12
	mov r8, r13
	mov rdi, r14
	mov rax, QWORD PTR [r9+3016]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [r9+3024]
	mov QWORD PTR [rdx+8], rax
	sub r8, 1
	je 25f
	mov rax, QWORD PTR [rdx+16]
	xor rax, QWORD PTR [r9+3016]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdx+24]
	xor rax, QWORD PTR [r9+3024]
	mov QWORD PTR [rdx+24], rax
25:
	add rdx, 16
	test r8, r8
	jne 24b
	movq rax, xmm15
	mov rbp, QWORD PTR [r9+3016]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [r9+3024]
	mov QWORD PTR [rax+8], rbp
23:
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
26:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 26b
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

vg_camellia_cbc_decrypt_chained:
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
	mov QWORD PTR [r9+3256], rax
	mov rax, QWORD PTR [rdx+8]
	mov QWORD PTR [r9+3264], rax
	test r8, r8
	je 20f
	mov rax, r8
	sub rax, 1
	shl rax, 4
	add rax, rcx
	mov rbx, QWORD PTR [rax]
	mov QWORD PTR [rdx], rbx
	mov rbx, QWORD PTR [rax+8]
	mov QWORD PTR [rdx+8], rbx
20:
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
	je 21f
	call {vg_camellia_table_decrypt_24}
	mov rdi, 24
	jmp 22f
21:
	call {vg_camellia_table_decrypt_18}
	mov rdi, 18
22:
	test r8, r8
	je 23f
24:
	mov rcx, 8
	cmp r8, 8
	jb 25f
	jmp 26f
25:
	mov rcx, r8
26:
	mov rax, r9
	add rax, 3016
	mov rbx, rdx
	mov r10, rcx
27:
	mov rbp, QWORD PTR [rbx]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [rbx+8]
	mov QWORD PTR [rax+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 27b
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
	jb 28f
	jmp 29f
28:
	mov rcx, r8
29:
	mov rax, r9
	add rax, 3016
	mov rbx, rdx
	mov r10, rcx
210:
	mov rbp, QWORD PTR [rax]
	xor rbp, QWORD PTR [r9+3256]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [rax+8]
	xor rbp, QWORD PTR [r9+3264]
	mov QWORD PTR [rax+8], rbp
	mov rbp, QWORD PTR [rbx]
	mov QWORD PTR [r9+3256], rbp
	mov rbp, QWORD PTR [rbx+8]
	mov QWORD PTR [r9+3264], rbp
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [rbx], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [rbx+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 210b
	mov rdx, rbx
	sub r8, r10
	jne 24b
23:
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
211:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 211b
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
