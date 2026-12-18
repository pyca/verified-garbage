// The functions of `src/rsa_keygen.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_generate_init:
	.cfi_startproc
	xor r9d, r9d
	xor r10d, r10d
	test rcx, rcx
	je 20f
21:
	movzx eax, BYTE PTR [rdx]
	shl r9, 8
	add r9, rax
	mov rax, r9
	shr rax, 32
	or r10, rax
	mov r9d, r9d
	add rdx, 1
	sub rcx, 1
	jne 21b
20:
	mov eax, 1
	mov r8d, 2
	cmp rsi, 512
	cmovb rax, r8
	cmp rsi, 8193
	cmovae rax, r8
	xor r8d, r8d
	test r10, r10
	cmovne rax, r8
	mov r11, r9
	and r11, 1
	cmove rax, r8
	cmp r9, 1
	cmove rax, r8
	mov rcx, rsi
	shr rcx, 7
	shl rcx, 3
	mov rdx, rcx
	shl rdx, 3
	mov r11, rdx
	shl rdx, 2
	add rdx, r11
	mov r11, rcx
	shl r11, 6
	cmp r9, 3
	cmove rdx, r11
	mov rsi, rcx
	shl rsi, 15
	add rsi, rcx
	mov r8, rcx
	shl r8, 5
	mov r10d, 4
	bswap r9
	xor r11d, r11d
	cmp rax, 1
	cmovne rcx, r11
	cmovne rdx, r11
	cmovne rsi, r11
	cmovne r8, r11
	cmovne r10, r11
	cmovne r9, r11
	mov QWORD PTR [rdi], rdx
	mov QWORD PTR [rdi+8], rcx
	mov QWORD PTR [rdi+16], rsi
	mov QWORD PTR [rdi+24], r8
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r10
	mov QWORD PTR [rdi+48], r9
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
	mov eax, eax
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

vg_rsa_generate_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+16], rax
	xor eax, eax
	sub rsp, 40
	.cfi_def_cfa_offset 80
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 80
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_rsa_mont_mul_adx}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_miller_rabin_round_ifma}
	mov QWORD PTR [rsp+24], rax
	call {vg_rsa_generate_shared}
	add rsp, 40
	.cfi_def_cfa_offset 40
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
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 592
	.cfi_def_cfa_offset 640
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 640
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 592
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_generate_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+16], rax
	xor eax, eax
	sub rsp, 40
	.cfi_def_cfa_offset 80
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 80
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_rsa_mont_mul_adx}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_miller_rabin_round_adx}
	mov QWORD PTR [rsp+24], rax
	call {vg_rsa_generate_shared}
	add rsp, 40
	.cfi_def_cfa_offset 40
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 592
	.cfi_def_cfa_offset 640
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 640
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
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
	add rsp, 592
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_generate:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+16], rax
	xor eax, eax
	sub rsp, 40
	.cfi_def_cfa_offset 80
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 80
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_rsa_mont_mul}
	mov QWORD PTR [rsp+16], rax
	lea rax, {vg_miller_rabin_round}
	mov QWORD PTR [rsp+24], rax
	call {vg_rsa_generate_shared}
	add rsp, 40
	.cfi_def_cfa_offset 40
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 592
	.cfi_def_cfa_offset 640
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 640
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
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
	add rsp, 592
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
