// The functions of `src/internal/vg_mlkem_prf8_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_prf8_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	vpxorq zmm15, zmm15, zmm15
	vmovdqa64 zmm19, zmm15
	vmovdqa64 zmm20, zmm15
	vmovdqa64 zmm2, zmm15
	vmovdqa64 zmm3, zmm15
	vmovdqa64 zmm21, zmm15
	vmovdqa64 zmm5, zmm15
	vmovdqa64 zmm22, zmm15
	vmovdqa64 zmm23, zmm15
	vmovdqa64 zmm24, zmm15
	vmovdqa64 zmm4, zmm15
	vmovdqa64 zmm25, zmm15
	vmovdqa64 zmm7, zmm15
	vmovdqa64 zmm26, zmm15
	vmovdqa64 zmm27, zmm15
	vmovdqa64 zmm28, zmm15
	vmovdqa64 zmm29, zmm15
	vmovdqa64 zmm30, zmm15
	vmovdqa64 zmm8, zmm15
	vmovdqa64 zmm9, zmm15
	vmovq xmm10, QWORD PTR [rsi]
	vpbroadcastq zmm10, xmm10
	vmovdqa64 zmm0, zmm10
	vmovq xmm10, QWORD PTR [rsi+8]
	vpbroadcastq zmm10, xmm10
	vmovdqa64 zmm1, zmm10
	vmovq xmm10, QWORD PTR [rsi+16]
	vpbroadcastq zmm10, xmm10
	vmovdqa64 zmm16, zmm10
	vmovq xmm10, QWORD PTR [rsi+24]
	vpbroadcastq zmm10, xmm10
	vmovdqa64 zmm17, zmm10
	movabs rax, -9223372036854775808
	vmovq xmm10, rax
	vpbroadcastq zmm10, xmm10
	vmovdqa64 zmm6, zmm10
	mov eax, 1
	vmovq xmm10, rax
	vpbroadcastq zmm10, xmm10
	vpunpcklqdq zmm11, zmm15, zmm10
	vshufi32x4 zmm13, zmm15, zmm10, 136
	vshufi32x4 zmm12, zmm13, zmm13, 136
	vpaddq zmm13, zmm13, zmm13
	vpaddq zmm12, zmm12, zmm13
	vpaddq zmm12, zmm12, zmm12
	vpaddq zmm11, zmm11, zmm12
	mov rax, r9
	vmovq xmm10, rax
	vpbroadcastq zmm10, xmm10
	vpaddq zmm18, zmm10, zmm11
	mov r10, rdx
	mov r11, r8
	mov r8, rdi
	call {vg_keccak_rounds8_avx512}
	vpunpcklqdq zmm10, zmm0, zmm1
	vmovdqa64 zmm14, zmm16
	vmovdqa64 zmm15, zmm17
	vpunpcklqdq zmm11, zmm14, zmm15
	vmovdqa64 zmm14, zmm18
	vmovdqa64 zmm15, zmm19
	vpunpcklqdq zmm12, zmm14, zmm15
	vmovdqa64 zmm14, zmm20
	vpunpcklqdq zmm13, zmm14, zmm2
	vshufi32x4 zmm14, zmm10, zmm11, 136
	vshufi32x4 zmm10, zmm10, zmm11, 221
	vshufi32x4 zmm15, zmm12, zmm13, 136
	vshufi32x4 zmm11, zmm12, zmm13, 221
	vshufi32x4 zmm12, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [r8], zmm12
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+512], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+256], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+768], zmm12
	vpunpckhqdq zmm10, zmm0, zmm1
	vmovdqa64 zmm14, zmm16
	vmovdqa64 zmm15, zmm17
	vpunpckhqdq zmm11, zmm14, zmm15
	vmovdqa64 zmm14, zmm18
	vmovdqa64 zmm15, zmm19
	vpunpckhqdq zmm12, zmm14, zmm15
	vmovdqa64 zmm14, zmm20
	vpunpckhqdq zmm13, zmm14, zmm2
	vshufi32x4 zmm14, zmm10, zmm11, 136
	vshufi32x4 zmm10, zmm10, zmm11, 221
	vshufi32x4 zmm15, zmm12, zmm13, 136
	vshufi32x4 zmm11, zmm12, zmm13, 221
	vshufi32x4 zmm12, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [r8+128], zmm12
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+640], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+384], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+896], zmm12
	vmovdqa64 zmm15, zmm21
	vpunpcklqdq zmm10, zmm3, zmm15
	vmovdqa64 zmm15, zmm22
	vpunpcklqdq zmm11, zmm5, zmm15
	vmovdqa64 zmm14, zmm23
	vmovdqa64 zmm15, zmm24
	vpunpcklqdq zmm12, zmm14, zmm15
	vmovdqa64 zmm15, zmm25
	vpunpcklqdq zmm13, zmm4, zmm15
	vshufi32x4 zmm14, zmm10, zmm11, 136
	vshufi32x4 zmm10, zmm10, zmm11, 221
	vshufi32x4 zmm15, zmm12, zmm13, 136
	vshufi32x4 zmm11, zmm12, zmm13, 221
	vshufi32x4 zmm12, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [r8+64], zmm12
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+576], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+320], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+832], zmm12
	vmovdqa64 zmm15, zmm21
	vpunpckhqdq zmm10, zmm3, zmm15
	vmovdqa64 zmm15, zmm22
	vpunpckhqdq zmm11, zmm5, zmm15
	vmovdqa64 zmm14, zmm23
	vmovdqa64 zmm15, zmm24
	vpunpckhqdq zmm12, zmm14, zmm15
	vmovdqa64 zmm15, zmm25
	vpunpckhqdq zmm13, zmm4, zmm15
	vshufi32x4 zmm14, zmm10, zmm11, 136
	vshufi32x4 zmm10, zmm10, zmm11, 221
	vshufi32x4 zmm15, zmm12, zmm13, 136
	vshufi32x4 zmm11, zmm12, zmm13, 221
	vshufi32x4 zmm12, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [r8+192], zmm12
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+704], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+448], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+960], zmm12
20:
	vmovdqu64 zmm10, ZMMWORD PTR [rdi]
	vmovdqu64 ZMMWORD PTR [r11], zmm10
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+64]
	vmovdqu64 ZMMWORD PTR [r11+64], zmm10
	add rdi, 128
	add r11, 128
	sub r10, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
