// The functions of `src/slhdsa_shake_256s.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_keygen_avx512vl:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 120
	.cfi_def_cfa_offset 136
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 136
	lea rax, {vg_slhdsa_shake_thash4_n32_avx512vl}
	mov QWORD PTR [rsp+112], rax
	call {vg_slhdsa_shake_256s_keygen_shared}
	add rsp, 120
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
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 168
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	vmovdqu YMMWORD PTR [rsp+136], ymm0
	vmovdqu YMMWORD PTR [rsp+104], ymm0
	vmovdqu YMMWORD PTR [rsp+72], ymm0
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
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

vg_slhdsa_shake_256s_sign_avx512vl:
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
	sub rsp, 24
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_shake_thash4_n32_avx512vl}
	mov QWORD PTR [rsp+16], rax
	call {vg_slhdsa_shake_256s_sign_shared}
	add rsp, 24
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
	sub rsp, 168
	.cfi_def_cfa_offset 216
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 216
	vmovdqu YMMWORD PTR [rsp+136], ymm0
	vmovdqu YMMWORD PTR [rsp+104], ymm0
	vmovdqu YMMWORD PTR [rsp+72], ymm0
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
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

vg_slhdsa_shake_256s_sign_deterministic_avx512vl:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 24
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	lea rax, {vg_slhdsa_shake_256s_sign_body_s48}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_shake_thash4_n32_avx512vl}
	mov QWORD PTR [rsp+16], rax
	call {vg_slhdsa_shake_256s_sign_deterministic_shared}
	add rsp, 24
	.cfi_def_cfa_offset 32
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
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov QWORD PTR [rsp], r11
	sub rsp, 168
	.cfi_def_cfa_offset 208
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 208
	vmovdqu YMMWORD PTR [rsp+136], ymm0
	vmovdqu YMMWORD PTR [rsp+104], ymm0
	vmovdqu YMMWORD PTR [rsp+72], ymm0
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
	.cfi_def_cfa_offset 40
	add rsp, 8
	.cfi_def_cfa_offset 32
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
	add rsp, 16
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_shake_256s_verify_avx512vl:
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
	sub rsp, 24
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_shake_thash4_n32_avx512vl}
	mov QWORD PTR [rsp+16], rax
	call {vg_slhdsa_shake_256s_verify_shared}
	add rsp, 24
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
	sub rsp, 136
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	vmovdqu YMMWORD PTR [rsp+104], ymm0
	vmovdqu YMMWORD PTR [rsp+72], ymm0
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 136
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

vg_slhdsa_shake_256s_keygen_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 120
	.cfi_def_cfa_offset 136
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 136
	lea rax, {vg_slhdsa_shake_thash4_n32_avx2}
	mov QWORD PTR [rsp+112], rax
	call {vg_slhdsa_shake_256s_keygen_shared}
	add rsp, 120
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
	sub rsp, 168
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	vmovdqu YMMWORD PTR [rsp+136], ymm0
	vmovdqu YMMWORD PTR [rsp+104], ymm0
	vmovdqu YMMWORD PTR [rsp+72], ymm0
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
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

vg_slhdsa_shake_256s_sign_avx2:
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
	sub rsp, 24
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_shake_thash4_n32_avx2}
	mov QWORD PTR [rsp+16], rax
	call {vg_slhdsa_shake_256s_sign_shared}
	add rsp, 24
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
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 168
	.cfi_def_cfa_offset 216
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 216
	vmovdqu YMMWORD PTR [rsp+136], ymm0
	vmovdqu YMMWORD PTR [rsp+104], ymm0
	vmovdqu YMMWORD PTR [rsp+72], ymm0
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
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

vg_slhdsa_shake_256s_sign_deterministic_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 24
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	lea rax, {vg_slhdsa_shake_256s_sign_body_s48}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_shake_thash4_n32_avx2}
	mov QWORD PTR [rsp+16], rax
	call {vg_slhdsa_shake_256s_sign_deterministic_shared}
	add rsp, 24
	.cfi_def_cfa_offset 32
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
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov QWORD PTR [rsp], r11
	sub rsp, 168
	.cfi_def_cfa_offset 208
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 208
	vmovdqu YMMWORD PTR [rsp+136], ymm0
	vmovdqu YMMWORD PTR [rsp+104], ymm0
	vmovdqu YMMWORD PTR [rsp+72], ymm0
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
	.cfi_def_cfa_offset 40
	add rsp, 8
	.cfi_def_cfa_offset 32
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
	add rsp, 16
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_shake_256s_verify_avx2:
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
	sub rsp, 24
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_shake_thash4_n32_avx2}
	mov QWORD PTR [rsp+16], rax
	call {vg_slhdsa_shake_256s_verify_shared}
	add rsp, 24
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
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 136
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	vmovdqu YMMWORD PTR [rsp+104], ymm0
	vmovdqu YMMWORD PTR [rsp+72], ymm0
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 136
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

vg_slhdsa_shake_256s_keygen:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 120
	.cfi_def_cfa_offset 136
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 136
	lea rax, {vg_slhdsa_shake_thash4_n32}
	mov QWORD PTR [rsp+112], rax
	call {vg_slhdsa_shake_256s_keygen_shared}
	add rsp, 120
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
	sub rsp, 168
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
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

vg_slhdsa_shake_256s_sign:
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
	sub rsp, 24
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_shake_thash4_n32}
	mov QWORD PTR [rsp+16], rax
	call {vg_slhdsa_shake_256s_sign_shared}
	add rsp, 24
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
	sub rsp, 168
	.cfi_def_cfa_offset 216
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 216
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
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

vg_slhdsa_shake_256s_sign_deterministic:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 32
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 24
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	lea rax, {vg_slhdsa_shake_256s_sign_body_s48}
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_shake_thash4_n32}
	mov QWORD PTR [rsp+16], rax
	call {vg_slhdsa_shake_256s_sign_deterministic_shared}
	add rsp, 24
	.cfi_def_cfa_offset 32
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
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov QWORD PTR [rsp], r11
	sub rsp, 168
	.cfi_def_cfa_offset 208
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 208
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
	.cfi_def_cfa_offset 40
	add rsp, 8
	.cfi_def_cfa_offset 32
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
	add rsp, 16
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_shake_256s_verify:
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
	sub rsp, 24
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_slhdsa_shake_thash4_n32}
	mov QWORD PTR [rsp+16], rax
	call {vg_slhdsa_shake_256s_verify_shared}
	add rsp, 24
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
	sub rsp, 136
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 136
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

vg_slhdsa_shake_256s_public_key:
	.cfi_startproc
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rsi+48], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rsi+56], rax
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
	xor eax, eax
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
