// The functions of `src/seed_cfb.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_cfb128_encrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1544
	.cfi_def_cfa_offset 1560
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1560
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+1472], rbx
	mov QWORD PTR [r9+1480], rbp
	mov QWORD PTR [r9+1488], r12
	mov QWORD PTR [r9+1496], r13
	mov QWORD PTR [r9+1504], r14
	mov QWORD PTR [r9+1512], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r9+1344], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r9+1352], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r9+1360], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r9+1368], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [r9+1376], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [r9+1384], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [r9+1392], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [r9+1400], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [r9+1408], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [r9+1416], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [r9+1424], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [r9+1432], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [r9+1440], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [r9+1448], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [r9+1456], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [r9+1464], rax
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9+1088], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [r9+1096], rbp
	test r13, r13
	je 20f
21:
	movq xmm12, r9
	movq xmm13, r12
	movq xmm14, r13
	mov rdi, r9
	add rdi, 1344
	mov rsi, r9
	add rsi, 1088
	mov rdx, 16
	mov rcx, r9
	call {vg_seed_encrypt_blocks}
	movq r9, xmm12
	movq r12, xmm13
	movq r13, xmm14
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9+1088]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r12+8]
	xor rax, QWORD PTR [r9+1096]
	mov QWORD PTR [r12+8], rax
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r9+1088], rax
	mov rax, QWORD PTR [r12+8]
	mov QWORD PTR [r9+1096], rax
	add r12, 16
	sub r13, 1
	jne 21b
20:
	movq rax, xmm15
	mov rbp, QWORD PTR [r9+1088]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [r9+1096]
	mov QWORD PTR [rax+8], rbp
	mov rbx, QWORD PTR [r9+1472]
	mov rbp, QWORD PTR [r9+1480]
	mov r12, QWORD PTR [r9+1488]
	mov r13, QWORD PTR [r9+1496]
	mov r14, QWORD PTR [r9+1504]
	mov r15, QWORD PTR [r9+1512]
	add rsp, 1544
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
	sub rsp, 1552
	.cfi_def_cfa_offset 1576
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1576
	mov ecx, 1536
22:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 22b
	add rsp, 1552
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

vg_seed_cfb128_decrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1544
	.cfi_def_cfa_offset 1560
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1560
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+1472], rbx
	mov QWORD PTR [r9+1480], rbp
	mov QWORD PTR [r9+1488], r12
	mov QWORD PTR [r9+1496], r13
	mov QWORD PTR [r9+1504], r14
	mov QWORD PTR [r9+1512], r15
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [r9+1520], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [r9+1528], rax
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
	mov r12, rdx
	mov r13, rcx
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r9+1344], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r9+1352], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r9+1360], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r9+1368], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [r9+1376], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [r9+1384], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [r9+1392], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [r9+1400], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [r9+1408], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [r9+1416], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [r9+1424], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [r9+1432], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [r9+1440], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [r9+1448], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [r9+1456], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [r9+1464], rax
	test r13, r13
	je 21f
22:
	mov rcx, 16
	cmp r13, 16
	jb 23f
	jmp 24f
23:
	mov rcx, r13
24:
	mov rbp, QWORD PTR [r9+1520]
	mov QWORD PTR [r9+1088], rbp
	mov rbp, QWORD PTR [r9+1528]
	mov QWORD PTR [r9+1096], rbp
	mov rax, r9
	add rax, 1104
	mov rbx, r12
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
	mov QWORD PTR [r9+1520], rbp
	mov rbp, QWORD PTR [rbx+8]
	mov QWORD PTR [r9+1528], rbp
	movq xmm12, r9
	movq xmm13, r12
	movq xmm14, r13
	mov rdi, r9
	add rdi, 1344
	mov rsi, r9
	add rsi, 1088
	mov rdx, 16
	mov rcx, r9
	call {vg_seed_encrypt_blocks}
	movq r9, xmm12
	movq r12, xmm13
	movq r13, xmm14
	mov rcx, 16
	cmp r13, 16
	jb 27f
	jmp 28f
27:
	mov rcx, r13
28:
	mov rax, r9
	add rax, 1088
	mov rbx, r12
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
	mov r12, rbx
	sub r13, r10
	jne 22b
21:
	mov rbx, QWORD PTR [r9+1472]
	mov rbp, QWORD PTR [r9+1480]
	mov r12, QWORD PTR [r9+1488]
	mov r13, QWORD PTR [r9+1496]
	mov r14, QWORD PTR [r9+1504]
	mov r15, QWORD PTR [r9+1512]
	add rsp, 1544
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
	sub rsp, 1552
	.cfi_def_cfa_offset 1576
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1576
	mov ecx, 1536
210:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 210b
	add rsp, 1552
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

vg_seed_cfb128_encrypt_final:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1544
	.cfi_def_cfa_offset 1560
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1560
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+1472], rbx
	mov QWORD PTR [r9+1480], rbp
	mov QWORD PTR [r9+1488], r12
	mov QWORD PTR [r9+1496], r13
	mov QWORD PTR [r9+1504], r14
	mov QWORD PTR [r9+1512], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r9+1344], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r9+1352], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r9+1360], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r9+1368], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [r9+1376], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [r9+1384], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [r9+1392], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [r9+1400], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [r9+1408], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [r9+1416], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [r9+1424], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [r9+1432], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [r9+1440], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [r9+1448], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [r9+1456], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [r9+1464], rax
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9+1088], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [r9+1096], rbp
	test r13, r13
	je 20f
21:
	movq xmm12, r9
	movq xmm13, r12
	movq xmm14, r13
	mov rdi, r9
	add rdi, 1344
	mov rsi, r9
	add rsi, 1088
	mov rdx, 16
	mov rcx, r9
	call {vg_seed_encrypt_blocks}
	movq r9, xmm12
	movq r12, xmm13
	movq r13, xmm14
	cmp r13, 16
	jb 22f
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9+1088]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r12+8]
	xor rax, QWORD PTR [r9+1096]
	mov QWORD PTR [r12+8], rax
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r9+1088], rax
	mov rax, QWORD PTR [r12+8]
	mov QWORD PTR [r9+1096], rax
	add r12, 16
	sub r13, 16
	jmp 23f
22:
	mov rax, r9
	add rax, 1088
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
	mov rbp, QWORD PTR [r9+1088]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [r9+1096]
	mov QWORD PTR [rax+8], rbp
	mov rbx, QWORD PTR [r9+1472]
	mov rbp, QWORD PTR [r9+1480]
	mov r12, QWORD PTR [r9+1488]
	mov r13, QWORD PTR [r9+1496]
	mov r14, QWORD PTR [r9+1504]
	mov r15, QWORD PTR [r9+1512]
	add rsp, 1544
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
	sub rsp, 1552
	.cfi_def_cfa_offset 1576
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1576
	mov ecx, 1536
25:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 25b
	add rsp, 1552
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

vg_seed_cfb128_decrypt_final:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1544
	.cfi_def_cfa_offset 1560
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1560
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+1472], rbx
	mov QWORD PTR [r9+1480], rbp
	mov QWORD PTR [r9+1488], r12
	mov QWORD PTR [r9+1496], r13
	mov QWORD PTR [r9+1504], r14
	mov QWORD PTR [r9+1512], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r9+1344], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r9+1352], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r9+1360], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r9+1368], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [r9+1376], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [r9+1384], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [r9+1392], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [r9+1400], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [r9+1408], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [r9+1416], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [r9+1424], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [r9+1432], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [r9+1440], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [r9+1448], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [r9+1456], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [r9+1464], rax
	movq rax, xmm15
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [r9+1088], rbp
	mov rbp, QWORD PTR [rax+8]
	mov QWORD PTR [r9+1096], rbp
	test r13, r13
	je 20f
21:
	movq xmm12, r9
	movq xmm13, r12
	movq xmm14, r13
	mov rdi, r9
	add rdi, 1344
	mov rsi, r9
	add rsi, 1088
	mov rdx, 16
	mov rcx, r9
	call {vg_seed_encrypt_blocks}
	movq r9, xmm12
	movq r12, xmm13
	movq r13, xmm14
	cmp r13, 16
	jb 22f
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9+1088]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r12+8]
	xor rax, QWORD PTR [r9+1096]
	mov QWORD PTR [r12+8], rax
	mov rax, QWORD PTR [r9+1088]
	xor rax, QWORD PTR [r12]
	mov QWORD PTR [r9+1088], rax
	mov rax, QWORD PTR [r9+1096]
	xor rax, QWORD PTR [r12+8]
	mov QWORD PTR [r9+1096], rax
	add r12, 16
	sub r13, 16
	jmp 23f
22:
	mov rax, r9
	add rax, 1088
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
	mov rbp, QWORD PTR [r9+1088]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [r9+1096]
	mov QWORD PTR [rax+8], rbp
	mov rbx, QWORD PTR [r9+1472]
	mov rbp, QWORD PTR [r9+1480]
	mov r12, QWORD PTR [r9+1488]
	mov r13, QWORD PTR [r9+1496]
	mov r14, QWORD PTR [r9+1504]
	mov r15, QWORD PTR [r9+1512]
	add rsp, 1544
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
	sub rsp, 1552
	.cfi_def_cfa_offset 1576
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1576
	mov ecx, 1536
25:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 25b
	add rsp, 1552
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
