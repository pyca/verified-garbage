// The functions of `src/sm4.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_expand_key:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 8
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	call {vg_sm4_expand_key_core}
	add rsp, 8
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
	sub rsp, 3160
	.cfi_def_cfa_offset 3184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3184
	mov ecx, 3136
20:
	movdqu XMMWORD PTR [rsp+rcx*1+8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 3160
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

vg_sm4_ecb_encrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 3128
	.cfi_def_cfa_offset 3144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3144
	mov rcx, rsp
	add rcx, 8
	mov r9, rcx
	mov r8, rdx
	mov rdx, rsi
	mov QWORD PTR [r9+3072], rbx
	mov QWORD PTR [r9+3080], rbp
	mov QWORD PTR [r9+3088], r12
	mov QWORD PTR [r9+3096], r13
	mov QWORD PTR [r9+3104], r14
	mov QWORD PTR [r9+3112], r15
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
	mov rcx, 16
	cmp r8, 16
	jb 22f
	jmp 23f
22:
	mov rcx, r8
23:
	mov rax, rdx
	mov rbx, r9
	add rbx, 768
24:
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [rbx], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [rbx+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 24b
	mov rbx, QWORD PTR [r9+3072]
	mov rbp, QWORD PTR [r9+3080]
	mov r12, QWORD PTR [r9+3088]
	mov r13, QWORD PTR [r9+3096]
	mov r14, QWORD PTR [r9+3104]
	mov r15, QWORD PTR [r9+3112]
	mov rdi, r9
	mov rsi, 390
	call {vg_sm4_crypt_prepared}
	mov rdi, r9
	add rdi, 3072
	mov rcx, 16
	cmp r8, 16
	jb 25f
	jmp 26f
25:
	mov rcx, r8
26:
	mov rax, r9
	add rax, 768
	mov rbx, rdx
27:
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [rbx], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [rbx+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 27b
	cmp r8, 16
	jb 28f
	add rdx, 256
	sub r8, 16
	jmp 29f
28:
	sub r8, r8
29:
	jne 21b
20:
	mov rbx, QWORD PTR [r9+3072]
	mov rbp, QWORD PTR [r9+3080]
	mov r12, QWORD PTR [r9+3088]
	mov r13, QWORD PTR [r9+3096]
	mov r14, QWORD PTR [r9+3104]
	mov r15, QWORD PTR [r9+3112]
	add rsp, 3128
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
	sub rsp, 3136
	.cfi_def_cfa_offset 3160
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3160
	mov ecx, 3136
210:
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-64], xmm0
	sub ecx, 64
	jne 210b
	add rsp, 3136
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

vg_sm4_ecb_decrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 3128
	.cfi_def_cfa_offset 3144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3144
	mov rcx, rsp
	add rcx, 8
	mov r9, rcx
	mov r8, rdx
	mov rdx, rsi
	mov QWORD PTR [r9+3072], rbx
	mov QWORD PTR [r9+3080], rbp
	mov QWORD PTR [r9+3088], r12
	mov QWORD PTR [r9+3096], r13
	mov QWORD PTR [r9+3104], r14
	mov QWORD PTR [r9+3112], r15
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+384], r14
	movabs r14, -71777214294589696
	mov QWORD PTR [r9+392], r14
	movabs r14, 281470681808895
	mov QWORD PTR [r9+400], r14
	call {vg_sm4_table_decrypt}
	test r8, r8
	je 20f
21:
	mov rcx, 16
	cmp r8, 16
	jb 22f
	jmp 23f
22:
	mov rcx, r8
23:
	mov rax, rdx
	mov rbx, r9
	add rbx, 768
24:
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [rbx], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [rbx+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 24b
	mov rbx, QWORD PTR [r9+3072]
	mov rbp, QWORD PTR [r9+3080]
	mov r12, QWORD PTR [r9+3088]
	mov r13, QWORD PTR [r9+3096]
	mov r14, QWORD PTR [r9+3104]
	mov r15, QWORD PTR [r9+3112]
	mov rdi, r9
	mov rsi, 390
	call {vg_sm4_crypt_prepared}
	mov rdi, r9
	add rdi, 3072
	mov rcx, 16
	cmp r8, 16
	jb 25f
	jmp 26f
25:
	mov rcx, r8
26:
	mov rax, r9
	add rax, 768
	mov rbx, rdx
27:
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [rbx], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [rbx+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 27b
	cmp r8, 16
	jb 28f
	add rdx, 256
	sub r8, 16
	jmp 29f
28:
	sub r8, r8
29:
	jne 21b
20:
	mov rbx, QWORD PTR [r9+3072]
	mov rbp, QWORD PTR [r9+3080]
	mov r12, QWORD PTR [r9+3088]
	mov r13, QWORD PTR [r9+3096]
	mov r14, QWORD PTR [r9+3104]
	mov r15, QWORD PTR [r9+3112]
	add rsp, 3128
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
	sub rsp, 3136
	.cfi_def_cfa_offset 3160
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3160
	mov ecx, 3136
210:
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-64], xmm0
	sub ecx, 64
	jne 210b
	add rsp, 3136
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
