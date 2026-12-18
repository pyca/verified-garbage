// The functions of `src/cmac_aes.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cmac_aes_absorb_aesni:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 56
	.cfi_def_cfa_offset 72
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 72
	mov r9, rsp
	add r9, 8
	sub r9, 2176
	mov QWORD PTR [r9+2176], rbx
	mov QWORD PTR [r9+2184], rbp
	mov QWORD PTR [r9+2192], r12
	mov QWORD PTR [r9+2200], r13
	mov QWORD PTR [r9+2208], r14
	mov QWORD PTR [r9+2216], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test rdx, rdx
	je 20f
	mov rax, rdx
	sub rax, 1
	and rax, 15
	add rax, 1
	jmp 21f
20:
	xor eax, eax
21:
	mov ecx, 16
	sub rcx, rax
	cmp r14, rcx
	jb 22f
	jmp 23f
22:
	mov rcx, r14
23:
	mov rdx, rbx
	add rdx, 288
	add rdx, rax
	xor r10d, r10d
	test rcx, rcx
	je 24f
25:
	movzx eax, BYTE PTR [r13+r10*1]
	mov BYTE PTR [rdx+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 25b
24:
	add r13, rcx
	xor r8d, r8d
	sub r14, rcx
	je 26f
	mov r8d, 1
26:
	mov rdi, rbx
	mov rsi, rbp
	mov rdx, rbx
	add rdx, 272
	mov rcx, rbx
	add rcx, 288
	mov r9, r15
	call {vg_cmac_aes_update_aesni}
	xor r12d, r12d
	test r14, r14
	je 27f
	mov r12, r14
	sub r12, 1
	mov rax, r12
	and rax, 15
	sub r12, rax
27:
	mov r8, r12
	shr r8, 4
	mov rdi, rbx
	mov rsi, rbp
	mov rdx, rbx
	add rdx, 272
	mov rcx, r13
	mov r9, r15
	call {vg_cmac_aes_update_aesni}
	add r13, r12
	sub r14, r12
	mov rdx, rbx
	add rdx, 288
	mov rcx, r14
	xor r10d, r10d
	test rcx, rcx
	je 28f
29:
	movzx eax, BYTE PTR [r13+r10*1]
	mov BYTE PTR [rdx+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 29b
28:
	mov rbx, QWORD PTR [r15+2176]
	mov rbp, QWORD PTR [r15+2184]
	mov r12, QWORD PTR [r15+2192]
	mov r13, QWORD PTR [r15+2200]
	mov r14, QWORD PTR [r15+2208]
	mov r15, QWORD PTR [r15+2216]
	add rsp, 56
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
	sub rsp, 64
	.cfi_def_cfa_offset 88
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 88
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 64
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

vg_cmac_aes_absorb:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1800
	.cfi_def_cfa_offset 1816
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1816
	mov r9, rsp
	add r9, 8
	sub r9, 512
	mov QWORD PTR [r9+2176], rbx
	mov QWORD PTR [r9+2184], rbp
	mov QWORD PTR [r9+2192], r12
	mov QWORD PTR [r9+2200], r13
	mov QWORD PTR [r9+2208], r14
	mov QWORD PTR [r9+2216], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test rdx, rdx
	je 20f
	mov rax, rdx
	sub rax, 1
	and rax, 15
	add rax, 1
	jmp 21f
20:
	xor eax, eax
21:
	mov ecx, 16
	sub rcx, rax
	cmp r14, rcx
	jb 22f
	jmp 23f
22:
	mov rcx, r14
23:
	mov rdx, rbx
	add rdx, 288
	add rdx, rax
	xor r10d, r10d
	test rcx, rcx
	je 24f
25:
	movzx eax, BYTE PTR [r13+r10*1]
	mov BYTE PTR [rdx+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 25b
24:
	add r13, rcx
	xor r8d, r8d
	sub r14, rcx
	je 26f
	mov r8d, 1
26:
	mov rdi, rbx
	mov rsi, rbp
	mov rdx, rbx
	add rdx, 272
	mov rcx, rbx
	add rcx, 288
	mov r9, r15
	call {vg_cmac_aes_update}
	xor r12d, r12d
	test r14, r14
	je 27f
	mov r12, r14
	sub r12, 1
	mov rax, r12
	and rax, 15
	sub r12, rax
27:
	mov r8, r12
	shr r8, 4
	mov rdi, rbx
	mov rsi, rbp
	mov rdx, rbx
	add rdx, 272
	mov rcx, r13
	mov r9, r15
	call {vg_cmac_aes_update}
	add r13, r12
	sub r14, r12
	mov rdx, rbx
	add rdx, 288
	mov rcx, r14
	xor r10d, r10d
	test rcx, rcx
	je 28f
29:
	movzx eax, BYTE PTR [r13+r10*1]
	mov BYTE PTR [rdx+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 29b
28:
	mov rbx, QWORD PTR [r15+2176]
	mov rbp, QWORD PTR [r15+2184]
	mov r12, QWORD PTR [r15+2192]
	mov r13, QWORD PTR [r15+2200]
	mov r14, QWORD PTR [r15+2208]
	mov r15, QWORD PTR [r15+2216]
	add rsp, 1800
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
	sub rsp, 1808
	.cfi_def_cfa_offset 1832
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1832
	mov ecx, 1792
210:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 210b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1808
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

vg_cmac_aes_init_vaes:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rcx, rsp
	add rcx, 8
	sub rcx, 2048
	mov QWORD PTR [rcx+2176], rbx
	mov QWORD PTR [rcx+2184], rbp
	mov QWORD PTR [rcx+2192], r12
	mov rbx, rdi
	mov rbp, rcx
	mov r12, rdx
	shr r12, 2
	add r12, 6
	mov rdi, rsi
	mov rsi, rdx
	mov rdx, rbx
	call {vg_aes_expand_key_scratch_aesni}
	mov rdi, rbx
	mov rsi, r12
	mov rdx, rbx
	add rdx, 240
	mov rcx, rbp
	call {vg_cmac_aes_subkeys_vaes}
	xor eax, eax
	mov QWORD PTR [rbx+272], rax
	mov QWORD PTR [rbx+280], rax
	mov rbx, QWORD PTR [rbp+2176]
	mov r12, QWORD PTR [rbp+2192]
	mov rbp, QWORD PTR [rbp+2184]
	add rsp, 168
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
	sub rsp, 176
	.cfi_def_cfa_offset 200
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 200
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 176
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

vg_cmac_aes_finish_vaes:
	.cfi_startproc
	sub rsp, 24
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov r8, rsp
	add r8, 8
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [rcx], rax
	mov rax, QWORD PTR [rdi+280]
	mov QWORD PTR [rcx+8], rax
	mov r9, r8
	sub r9, 2048
	mov r8, rdx
	mov rdx, rcx
	mov rcx, rdi
	add rcx, 288
	test r8, r8
	je 20f
	sub r8, 1
	and r8, 15
	add r8, 1
20:
	call {vg_cmac_aes_finalize_vaes}
	add rsp, 24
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
	sub rsp, 32
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 32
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

vg_cmac_aes_init_aesni:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rcx, rsp
	add rcx, 8
	sub rcx, 2048
	mov QWORD PTR [rcx+2176], rbx
	mov QWORD PTR [rcx+2184], rbp
	mov QWORD PTR [rcx+2192], r12
	mov rbx, rdi
	mov rbp, rcx
	mov r12, rdx
	shr r12, 2
	add r12, 6
	mov rdi, rsi
	mov rsi, rdx
	mov rdx, rbx
	call {vg_aes_expand_key_scratch_aesni}
	mov rdi, rbx
	mov rsi, r12
	mov rdx, rbx
	add rdx, 240
	mov rcx, rbp
	call {vg_cmac_aes_subkeys_aesni}
	xor eax, eax
	mov QWORD PTR [rbx+272], rax
	mov QWORD PTR [rbx+280], rax
	mov rbx, QWORD PTR [rbp+2176]
	mov r12, QWORD PTR [rbp+2192]
	mov rbp, QWORD PTR [rbp+2184]
	add rsp, 168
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
	sub rsp, 176
	.cfi_def_cfa_offset 200
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 200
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
	add rsp, 176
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

vg_cmac_aes_finish_aesni:
	.cfi_startproc
	sub rsp, 24
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov r8, rsp
	add r8, 8
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [rcx], rax
	mov rax, QWORD PTR [rdi+280]
	mov QWORD PTR [rcx+8], rax
	mov r9, r8
	sub r9, 2048
	mov r8, rdx
	mov rdx, rcx
	mov rcx, rdi
	add rcx, 288
	test r8, r8
	je 20f
	sub r8, 1
	and r8, 15
	add r8, 1
20:
	call {vg_cmac_aes_finalize_aesni}
	add rsp, 24
	.cfi_def_cfa_offset 8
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
	.cfi_def_cfa_offset 16
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 16
	mov QWORD PTR [rsp], r11
	sub rsp, 32
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 32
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

vg_cmac_aes_init:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1800
	.cfi_def_cfa_offset 1816
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1816
	mov rcx, rsp
	add rcx, 8
	sub rcx, 512
	mov QWORD PTR [rcx+2176], rbx
	mov QWORD PTR [rcx+2184], rbp
	mov QWORD PTR [rcx+2192], r12
	mov rbx, rdi
	mov rbp, rcx
	mov r12, rdx
	shr r12, 2
	add r12, 6
	mov rdi, rsi
	mov rsi, rdx
	mov rdx, rbx
	add rcx, 512
	call {vg_aes_expand_key_scratch}
	mov rdi, rbx
	mov rsi, r12
	mov rdx, rbx
	add rdx, 240
	mov rcx, rbp
	call {vg_cmac_aes_subkeys}
	xor eax, eax
	mov QWORD PTR [rbx+272], rax
	mov QWORD PTR [rbx+280], rax
	mov rbx, QWORD PTR [rbp+2176]
	mov r12, QWORD PTR [rbp+2192]
	mov rbp, QWORD PTR [rbp+2184]
	add rsp, 1800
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
	sub rsp, 1808
	.cfi_def_cfa_offset 1832
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1832
	mov ecx, 1792
20:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1808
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

vg_cmac_aes_finish:
	.cfi_startproc
	sub rsp, 1800
	.cfi_def_cfa_offset 1808
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1808
	mov r8, rsp
	add r8, 8
	sub r8, 512
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [rcx], rax
	mov rax, QWORD PTR [rdi+280]
	mov QWORD PTR [rcx+8], rax
	mov r9, r8
	mov r8, rdx
	mov rdx, rcx
	mov rcx, rdi
	add rcx, 288
	test r8, r8
	je 20f
	sub r8, 1
	and r8, 15
	add r8, 1
20:
	call {vg_cmac_aes_finalize}
	add rsp, 1800
	.cfi_def_cfa_offset 8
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
	.cfi_def_cfa_offset 16
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 16
	mov QWORD PTR [rsp], r11
	sub rsp, 1808
	.cfi_def_cfa_offset 1824
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1824
	mov ecx, 1792
21:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 21b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1808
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
