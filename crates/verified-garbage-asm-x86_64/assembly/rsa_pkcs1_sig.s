// The functions of `src/rsa_pkcs1_sig.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_sign_precomputed_ifma512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 152
	.cfi_def_cfa_offset 168
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 168
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+136], rax
	xor eax, eax
	sub rsp, 152
	.cfi_def_cfa_offset 320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 320
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma512}
	mov QWORD PTR [rsp+136], rax
	call {vg_rsa_pkcs1_sign_precomputed_shared}
	add rsp, 152
	.cfi_def_cfa_offset 168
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
	.cfi_def_cfa_offset 176
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 176
	mov QWORD PTR [rsp], r11
	sub rsp, 2576
	.cfi_def_cfa_offset 2752
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2752
	mov ecx, 2560
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-112], ymm0
	add ecx, -128
	jne 20b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2576
	.cfi_def_cfa_offset 176
	add rsp, 8
	.cfi_def_cfa_offset 168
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	add rsp, 152
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_sign_precomputed_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 152
	.cfi_def_cfa_offset 168
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 168
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+136], rax
	xor eax, eax
	sub rsp, 152
	.cfi_def_cfa_offset 320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 320
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma}
	mov QWORD PTR [rsp+136], rax
	call {vg_rsa_pkcs1_sign_precomputed_shared}
	add rsp, 152
	.cfi_def_cfa_offset 168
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
	.cfi_def_cfa_offset 176
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 176
	mov QWORD PTR [rsp], r11
	sub rsp, 2576
	.cfi_def_cfa_offset 2752
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2752
	mov ecx, 2560
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-112], ymm0
	add ecx, -128
	jne 20b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2576
	.cfi_def_cfa_offset 176
	add rsp, 8
	.cfi_def_cfa_offset 168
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	add rsp, 152
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_sign_precomputed_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 152
	.cfi_def_cfa_offset 168
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 168
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+136], rax
	xor eax, eax
	sub rsp, 152
	.cfi_def_cfa_offset 320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 320
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_rsa_private_checked_precomputed_adx}
	mov QWORD PTR [rsp+136], rax
	call {vg_rsa_pkcs1_sign_precomputed_shared}
	add rsp, 152
	.cfi_def_cfa_offset 168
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
	.cfi_def_cfa_offset 176
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 176
	mov QWORD PTR [rsp], r11
	sub rsp, 2576
	.cfi_def_cfa_offset 2752
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2752
	mov ecx, 2560
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-112], ymm0
	add ecx, -128
	jne 20b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2576
	.cfi_def_cfa_offset 176
	add rsp, 8
	.cfi_def_cfa_offset 168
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	add rsp, 152
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_sign_precomputed:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 152
	.cfi_def_cfa_offset 168
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 168
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+136], rax
	xor eax, eax
	sub rsp, 152
	.cfi_def_cfa_offset 320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 320
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+128], rax
	lea rax, {vg_rsa_private_checked_precomputed}
	mov QWORD PTR [rsp+136], rax
	call {vg_rsa_pkcs1_sign_precomputed_shared}
	add rsp, 152
	.cfi_def_cfa_offset 168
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
	.cfi_def_cfa_offset 176
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 176
	mov QWORD PTR [rsp], r11
	sub rsp, 2576
	.cfi_def_cfa_offset 2752
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2752
	mov ecx, 2560
20:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2576
	.cfi_def_cfa_offset 176
	add rsp, 8
	.cfi_def_cfa_offset 168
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	add rsp, 152
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_verify_precomputed_ifma:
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
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+56], rax
	xor eax, eax
	sub rsp, 72
	.cfi_def_cfa_offset 160
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 160
	mov rax, QWORD PTR [rsp+80]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_rsa_public_precomputed_checked_ifma}
	mov QWORD PTR [rsp+56], rax
	call {vg_rsa_pkcs1_verify_precomputed_shared}
	add rsp, 72
	.cfi_def_cfa_offset 88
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
	.cfi_def_cfa_offset 96
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 96
	mov QWORD PTR [rsp], r11
	sub rsp, 2224
	.cfi_def_cfa_offset 2320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2320
	mov ecx, 2176
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-80], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2224
	.cfi_def_cfa_offset 96
	add rsp, 8
	.cfi_def_cfa_offset 88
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	add rsp, 72
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_recover_precomputed_ifma:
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
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+56], rax
	xor eax, eax
	sub rsp, 72
	.cfi_def_cfa_offset 160
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 160
	mov rax, QWORD PTR [rsp+80]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_rsa_public_precomputed_checked_ifma}
	mov QWORD PTR [rsp+56], rax
	call {vg_rsa_pkcs1_recover_precomputed_shared}
	add rsp, 72
	.cfi_def_cfa_offset 88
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
	.cfi_def_cfa_offset 96
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 96
	mov QWORD PTR [rsp], r11
	sub rsp, 2224
	.cfi_def_cfa_offset 2320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2320
	mov ecx, 2176
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-80], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2224
	.cfi_def_cfa_offset 96
	add rsp, 8
	.cfi_def_cfa_offset 88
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	add rsp, 72
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_verify_precomputed_adx:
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
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+56], rax
	xor eax, eax
	sub rsp, 72
	.cfi_def_cfa_offset 160
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 160
	mov rax, QWORD PTR [rsp+80]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_rsa_public_precomputed_checked_adx}
	mov QWORD PTR [rsp+56], rax
	call {vg_rsa_pkcs1_verify_precomputed_shared}
	add rsp, 72
	.cfi_def_cfa_offset 88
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
	.cfi_def_cfa_offset 96
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 96
	mov QWORD PTR [rsp], r11
	sub rsp, 2224
	.cfi_def_cfa_offset 2320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2320
	mov ecx, 2176
20:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2224
	.cfi_def_cfa_offset 96
	add rsp, 8
	.cfi_def_cfa_offset 88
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	add rsp, 72
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_recover_precomputed_adx:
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
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+56], rax
	xor eax, eax
	sub rsp, 72
	.cfi_def_cfa_offset 160
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 160
	mov rax, QWORD PTR [rsp+80]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_rsa_public_precomputed_checked_adx}
	mov QWORD PTR [rsp+56], rax
	call {vg_rsa_pkcs1_recover_precomputed_shared}
	add rsp, 72
	.cfi_def_cfa_offset 88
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
	.cfi_def_cfa_offset 96
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 96
	mov QWORD PTR [rsp], r11
	sub rsp, 2224
	.cfi_def_cfa_offset 2320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2320
	mov ecx, 2176
20:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2224
	.cfi_def_cfa_offset 96
	add rsp, 8
	.cfi_def_cfa_offset 88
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	add rsp, 72
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_verify_precomputed:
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
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+56], rax
	xor eax, eax
	sub rsp, 72
	.cfi_def_cfa_offset 160
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 160
	mov rax, QWORD PTR [rsp+80]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_rsa_public_precomputed_checked}
	mov QWORD PTR [rsp+56], rax
	call {vg_rsa_pkcs1_verify_precomputed_shared}
	add rsp, 72
	.cfi_def_cfa_offset 88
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
	.cfi_def_cfa_offset 96
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 96
	mov QWORD PTR [rsp], r11
	sub rsp, 2224
	.cfi_def_cfa_offset 2320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2320
	mov ecx, 2176
20:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2224
	.cfi_def_cfa_offset 96
	add rsp, 8
	.cfi_def_cfa_offset 88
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	add rsp, 72
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_recover_precomputed:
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
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+56], rax
	xor eax, eax
	sub rsp, 72
	.cfi_def_cfa_offset 160
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 160
	mov rax, QWORD PTR [rsp+80]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	lea rax, {vg_rsa_public_precomputed_checked}
	mov QWORD PTR [rsp+56], rax
	call {vg_rsa_pkcs1_recover_precomputed_shared}
	add rsp, 72
	.cfi_def_cfa_offset 88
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
	.cfi_def_cfa_offset 96
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 96
	mov QWORD PTR [rsp], r11
	sub rsp, 2224
	.cfi_def_cfa_offset 2320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2320
	mov ecx, 2176
20:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2224
	.cfi_def_cfa_offset 96
	add rsp, 8
	.cfi_def_cfa_offset 88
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	add rsp, 72
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
