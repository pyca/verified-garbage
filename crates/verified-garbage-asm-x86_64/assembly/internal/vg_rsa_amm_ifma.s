// The functions of `src/internal/vg_rsa_amm_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_amm_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	mov r10, rbx
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm8, ymm8, ymm8
	vpxorq ymm9, ymm9, ymm9
	vpxorq ymm26, ymm26, ymm26
	mov rax, QWORD PTR [r9]
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r8]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm0, YMMWORD PTR [r10+160]
	vpbroadcastq ymm12, xmm14
	mov rax, QWORD PTR [r9+3712]
	vmovq xmm18, rax
	vpbroadcastq ymm18, xmm18
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r8+3712]
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm5, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm20, xmm22
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm12, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm12, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+32]
	vmovq xmm11, rax
	vpbroadcastq ymm11, xmm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm17
	vpaddq ymm1, ymm1, ymm15
	vpaddq ymm1, ymm1, ymm16
	vpsrlq ymm14, ymm0, 52
	vmovq xmm14, xmm14
	vpaddq ymm1, ymm1, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm1, YMMWORD PTR [r10+160]
	vpbroadcastq ymm13, xmm14
	valignq ymm0, ymm26, ymm0, 1
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm20, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3744]
	vmovq xmm19, rax
	vpbroadcastq ymm19, xmm19
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm6, ymm6, ymm25
	vpaddq ymm6, ymm6, ymm23
	vpaddq ymm6, ymm6, ymm24
	vpsrlq ymm22, ymm5, 52
	vmovq xmm22, xmm22
	vpaddq ymm6, ymm6, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm6, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm21, xmm22
	valignq ymm5, ymm26, ymm5, 1
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm8, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm8, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm9, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm9, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm1, ymm13, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm13, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm13, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+64]
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm10, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm17
	vpaddq ymm2, ymm2, ymm15
	vpaddq ymm2, ymm2, ymm16
	vpsrlq ymm14, ymm1, 52
	vmovq xmm14, xmm14
	vpaddq ymm2, ymm2, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm2, YMMWORD PTR [r10+160]
	vpbroadcastq ymm12, xmm14
	valignq ymm1, ymm26, ymm1, 1
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm13, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm13, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm13, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm13, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm13, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm21, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm21, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm7, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm7, ymm19, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3776]
	vmovq xmm18, rax
	vpbroadcastq ymm18, xmm18
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm18, YMMWORD PTR [r8+3712]
	vpaddq ymm7, ymm7, ymm25
	vpaddq ymm7, ymm7, ymm23
	vpaddq ymm7, ymm7, ymm24
	vpsrlq ymm22, ymm6, 52
	vmovq xmm22, xmm22
	vpaddq ymm7, ymm7, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm7, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm20, xmm22
	valignq ymm6, ymm26, ymm6, 1
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm5, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm5, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm6, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm12, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm12, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+96]
	vmovq xmm11, rax
	vpbroadcastq ymm11, xmm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm17
	vpaddq ymm3, ymm3, ymm15
	vpaddq ymm3, ymm3, ymm16
	vpsrlq ymm14, ymm2, 52
	vmovq xmm14, xmm14
	vpaddq ymm3, ymm3, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm3, YMMWORD PTR [r10+160]
	vpbroadcastq ymm13, xmm14
	valignq ymm2, ymm26, ymm2, 1
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm20, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm8, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm8, ymm18, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3808]
	vmovq xmm19, rax
	vpbroadcastq ymm19, xmm19
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm8, ymm8, ymm25
	vpaddq ymm8, ymm8, ymm23
	vpaddq ymm8, ymm8, ymm24
	vpsrlq ymm22, ymm7, 52
	vmovq xmm22, xmm22
	vpaddq ymm8, ymm8, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm8, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm21, xmm22
	valignq ymm7, ymm26, ymm7, 1
	vpmadd52luq ymm9, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm9, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm3, ymm13, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm13, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm13, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+128]
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm10, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm17
	vpaddq ymm4, ymm4, ymm15
	vpaddq ymm4, ymm4, ymm16
	vpsrlq ymm14, ymm3, 52
	vmovq xmm14, xmm14
	vpaddq ymm4, ymm4, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm4, YMMWORD PTR [r10+160]
	vpbroadcastq ymm12, xmm14
	valignq ymm3, ymm26, ymm3, 1
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm13, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm13, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm13, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm13, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm13, YMMWORD PTR [r10+128]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm21, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm21, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3840]
	vmovq xmm18, rax
	vpbroadcastq ymm18, xmm18
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm18, YMMWORD PTR [r8+3712]
	vpaddq ymm9, ymm9, ymm25
	vpaddq ymm9, ymm9, ymm23
	vpaddq ymm9, ymm9, ymm24
	vpsrlq ymm22, ymm8, 52
	vmovq xmm22, xmm22
	vpaddq ymm9, ymm9, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm9, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm20, xmm22
	valignq ymm8, ymm26, ymm8, 1
	vpmadd52luq ymm5, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm5, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm6, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm6, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm7, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm7, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm12, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm12, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+8]
	vmovq xmm11, rax
	vpbroadcastq ymm11, xmm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm17
	vpaddq ymm0, ymm0, ymm15
	vpaddq ymm0, ymm0, ymm16
	vpsrlq ymm14, ymm4, 52
	vmovq xmm14, xmm14
	vpaddq ymm0, ymm0, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm0, YMMWORD PTR [r10+160]
	vpbroadcastq ymm13, xmm14
	valignq ymm4, ymm26, ymm4, 1
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r10+128]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm20, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3720]
	vmovq xmm19, rax
	vpbroadcastq ymm19, xmm19
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm5, ymm5, ymm25
	vpaddq ymm5, ymm5, ymm23
	vpaddq ymm5, ymm5, ymm24
	vpsrlq ymm22, ymm9, 52
	vmovq xmm22, xmm22
	vpaddq ymm5, ymm5, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm5, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm21, xmm22
	valignq ymm9, ymm26, ymm9, 1
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm8, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm8, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm9, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm0, ymm13, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm13, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm13, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+40]
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm10, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm17
	vpaddq ymm1, ymm1, ymm15
	vpaddq ymm1, ymm1, ymm16
	vpsrlq ymm14, ymm0, 52
	vmovq xmm14, xmm14
	vpaddq ymm1, ymm1, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm1, YMMWORD PTR [r10+160]
	vpbroadcastq ymm12, xmm14
	valignq ymm0, ymm26, ymm0, 1
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm13, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm13, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm13, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm13, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm13, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm21, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm21, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm6, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm6, ymm19, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3752]
	vmovq xmm18, rax
	vpbroadcastq ymm18, xmm18
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm18, YMMWORD PTR [r8+3712]
	vpaddq ymm6, ymm6, ymm25
	vpaddq ymm6, ymm6, ymm23
	vpaddq ymm6, ymm6, ymm24
	vpsrlq ymm22, ymm5, 52
	vmovq xmm22, xmm22
	vpaddq ymm6, ymm6, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm6, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm20, xmm22
	valignq ymm5, ymm26, ymm5, 1
	vpmadd52luq ymm7, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm7, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm5, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm12, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm12, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+72]
	vmovq xmm11, rax
	vpbroadcastq ymm11, xmm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm17
	vpaddq ymm2, ymm2, ymm15
	vpaddq ymm2, ymm2, ymm16
	vpsrlq ymm14, ymm1, 52
	vmovq xmm14, xmm14
	vpaddq ymm2, ymm2, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm2, YMMWORD PTR [r10+160]
	vpbroadcastq ymm13, xmm14
	valignq ymm1, ymm26, ymm1, 1
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm20, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3784]
	vmovq xmm19, rax
	vpbroadcastq ymm19, xmm19
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm7, ymm7, ymm25
	vpaddq ymm7, ymm7, ymm23
	vpaddq ymm7, ymm7, ymm24
	vpsrlq ymm22, ymm6, 52
	vmovq xmm22, xmm22
	vpaddq ymm7, ymm7, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm7, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm21, xmm22
	valignq ymm6, ymm26, ymm6, 1
	vpmadd52luq ymm8, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm8, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm9, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm9, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm2, ymm13, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm13, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm13, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+104]
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm10, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm17
	vpaddq ymm3, ymm3, ymm15
	vpaddq ymm3, ymm3, ymm16
	vpsrlq ymm14, ymm2, 52
	vmovq xmm14, xmm14
	vpaddq ymm3, ymm3, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm3, YMMWORD PTR [r10+160]
	vpbroadcastq ymm12, xmm14
	valignq ymm2, ymm26, ymm2, 1
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm13, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm13, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm13, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm13, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm13, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm21, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm21, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3816]
	vmovq xmm18, rax
	vpbroadcastq ymm18, xmm18
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm18, YMMWORD PTR [r8+3712]
	vpaddq ymm8, ymm8, ymm25
	vpaddq ymm8, ymm8, ymm23
	vpaddq ymm8, ymm8, ymm24
	vpsrlq ymm22, ymm7, 52
	vmovq xmm22, xmm22
	vpaddq ymm8, ymm8, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm8, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm20, xmm22
	valignq ymm7, ymm26, ymm7, 1
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm5, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm5, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm6, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm6, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm7, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm12, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm12, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+136]
	vmovq xmm11, rax
	vpbroadcastq ymm11, xmm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm17
	vpaddq ymm4, ymm4, ymm15
	vpaddq ymm4, ymm4, ymm16
	vpsrlq ymm14, ymm3, 52
	vmovq xmm14, xmm14
	vpaddq ymm4, ymm4, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm4, YMMWORD PTR [r10+160]
	vpbroadcastq ymm13, xmm14
	valignq ymm3, ymm26, ymm3, 1
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r10+128]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm20, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm9, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm9, ymm18, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3848]
	vmovq xmm19, rax
	vpbroadcastq ymm19, xmm19
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm9, ymm9, ymm25
	vpaddq ymm9, ymm9, ymm23
	vpaddq ymm9, ymm9, ymm24
	vpsrlq ymm22, ymm8, 52
	vmovq xmm22, xmm22
	vpaddq ymm9, ymm9, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm9, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm21, xmm22
	valignq ymm8, ymm26, ymm8, 1
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm8, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm4, ymm13, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm13, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm13, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+16]
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm10, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm17
	vpaddq ymm0, ymm0, ymm15
	vpaddq ymm0, ymm0, ymm16
	vpsrlq ymm14, ymm4, 52
	vmovq xmm14, xmm14
	vpaddq ymm0, ymm0, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm0, YMMWORD PTR [r10+160]
	vpbroadcastq ymm12, xmm14
	valignq ymm4, ymm26, ymm4, 1
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm13, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm13, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm13, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm13, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm13, YMMWORD PTR [r10+128]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm21, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm21, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm5, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm5, ymm19, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3728]
	vmovq xmm18, rax
	vpbroadcastq ymm18, xmm18
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm18, YMMWORD PTR [r8+3712]
	vpaddq ymm5, ymm5, ymm25
	vpaddq ymm5, ymm5, ymm23
	vpaddq ymm5, ymm5, ymm24
	vpsrlq ymm22, ymm9, 52
	vmovq xmm22, xmm22
	vpaddq ymm5, ymm5, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm5, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm20, xmm22
	valignq ymm9, ymm26, ymm9, 1
	vpmadd52luq ymm6, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm6, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm7, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm7, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm12, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm12, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+48]
	vmovq xmm11, rax
	vpbroadcastq ymm11, xmm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm17
	vpaddq ymm1, ymm1, ymm15
	vpaddq ymm1, ymm1, ymm16
	vpsrlq ymm14, ymm0, 52
	vmovq xmm14, xmm14
	vpaddq ymm1, ymm1, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm1, YMMWORD PTR [r10+160]
	vpbroadcastq ymm13, xmm14
	valignq ymm0, ymm26, ymm0, 1
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm20, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3760]
	vmovq xmm19, rax
	vpbroadcastq ymm19, xmm19
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm6, ymm6, ymm25
	vpaddq ymm6, ymm6, ymm23
	vpaddq ymm6, ymm6, ymm24
	vpsrlq ymm22, ymm5, 52
	vmovq xmm22, xmm22
	vpaddq ymm6, ymm6, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm6, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm21, xmm22
	valignq ymm5, ymm26, ymm5, 1
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm8, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm8, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm9, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm9, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm1, ymm13, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm13, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm13, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+80]
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm10, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm17
	vpaddq ymm2, ymm2, ymm15
	vpaddq ymm2, ymm2, ymm16
	vpsrlq ymm14, ymm1, 52
	vmovq xmm14, xmm14
	vpaddq ymm2, ymm2, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm2, YMMWORD PTR [r10+160]
	vpbroadcastq ymm12, xmm14
	valignq ymm1, ymm26, ymm1, 1
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm13, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm13, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm13, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm13, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm13, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm21, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm21, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm7, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm7, ymm19, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3792]
	vmovq xmm18, rax
	vpbroadcastq ymm18, xmm18
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm18, YMMWORD PTR [r8+3712]
	vpaddq ymm7, ymm7, ymm25
	vpaddq ymm7, ymm7, ymm23
	vpaddq ymm7, ymm7, ymm24
	vpsrlq ymm22, ymm6, 52
	vmovq xmm22, xmm22
	vpaddq ymm7, ymm7, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm7, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm20, xmm22
	valignq ymm6, ymm26, ymm6, 1
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm5, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm5, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm6, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm12, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm12, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+112]
	vmovq xmm11, rax
	vpbroadcastq ymm11, xmm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm17
	vpaddq ymm3, ymm3, ymm15
	vpaddq ymm3, ymm3, ymm16
	vpsrlq ymm14, ymm2, 52
	vmovq xmm14, xmm14
	vpaddq ymm3, ymm3, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm3, YMMWORD PTR [r10+160]
	vpbroadcastq ymm13, xmm14
	valignq ymm2, ymm26, ymm2, 1
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm20, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm8, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm8, ymm18, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3824]
	vmovq xmm19, rax
	vpbroadcastq ymm19, xmm19
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm8, ymm8, ymm25
	vpaddq ymm8, ymm8, ymm23
	vpaddq ymm8, ymm8, ymm24
	vpsrlq ymm22, ymm7, 52
	vmovq xmm22, xmm22
	vpaddq ymm8, ymm8, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm8, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm21, xmm22
	valignq ymm7, ymm26, ymm7, 1
	vpmadd52luq ymm9, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm9, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm3, ymm13, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm13, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm13, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+144]
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm10, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm17
	vpaddq ymm4, ymm4, ymm15
	vpaddq ymm4, ymm4, ymm16
	vpsrlq ymm14, ymm3, 52
	vmovq xmm14, xmm14
	vpaddq ymm4, ymm4, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm4, YMMWORD PTR [r10+160]
	vpbroadcastq ymm12, xmm14
	valignq ymm3, ymm26, ymm3, 1
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm13, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm13, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm13, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm13, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm13, YMMWORD PTR [r10+128]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm21, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm21, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3856]
	vmovq xmm18, rax
	vpbroadcastq ymm18, xmm18
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm18, YMMWORD PTR [r8+3712]
	vpaddq ymm9, ymm9, ymm25
	vpaddq ymm9, ymm9, ymm23
	vpaddq ymm9, ymm9, ymm24
	vpsrlq ymm22, ymm8, 52
	vmovq xmm22, xmm22
	vpaddq ymm9, ymm9, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm9, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm20, xmm22
	valignq ymm8, ymm26, ymm8, 1
	vpmadd52luq ymm5, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm5, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm6, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm6, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm7, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm7, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm12, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm12, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+24]
	vmovq xmm11, rax
	vpbroadcastq ymm11, xmm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm17
	vpaddq ymm0, ymm0, ymm15
	vpaddq ymm0, ymm0, ymm16
	vpsrlq ymm14, ymm4, 52
	vmovq xmm14, xmm14
	vpaddq ymm0, ymm0, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm0, YMMWORD PTR [r10+160]
	vpbroadcastq ymm13, xmm14
	valignq ymm4, ymm26, ymm4, 1
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r10+128]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm20, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3736]
	vmovq xmm19, rax
	vpbroadcastq ymm19, xmm19
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm5, ymm5, ymm25
	vpaddq ymm5, ymm5, ymm23
	vpaddq ymm5, ymm5, ymm24
	vpsrlq ymm22, ymm9, 52
	vmovq xmm22, xmm22
	vpaddq ymm5, ymm5, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm5, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm21, xmm22
	valignq ymm9, ymm26, ymm9, 1
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm8, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm8, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm9, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm0, ymm13, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm13, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm13, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+56]
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm10, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm17
	vpaddq ymm1, ymm1, ymm15
	vpaddq ymm1, ymm1, ymm16
	vpsrlq ymm14, ymm0, 52
	vmovq xmm14, xmm14
	vpaddq ymm1, ymm1, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm1, YMMWORD PTR [r10+160]
	vpbroadcastq ymm12, xmm14
	valignq ymm0, ymm26, ymm0, 1
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm13, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm13, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm13, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm13, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm13, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm21, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm21, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm6, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm6, ymm19, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3768]
	vmovq xmm18, rax
	vpbroadcastq ymm18, xmm18
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm18, YMMWORD PTR [r8+3712]
	vpaddq ymm6, ymm6, ymm25
	vpaddq ymm6, ymm6, ymm23
	vpaddq ymm6, ymm6, ymm24
	vpsrlq ymm22, ymm5, 52
	vmovq xmm22, xmm22
	vpaddq ymm6, ymm6, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm6, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm20, xmm22
	valignq ymm5, ymm26, ymm5, 1
	vpmadd52luq ymm7, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm7, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm5, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm12, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm12, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+88]
	vmovq xmm11, rax
	vpbroadcastq ymm11, xmm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm17
	vpaddq ymm2, ymm2, ymm15
	vpaddq ymm2, ymm2, ymm16
	vpsrlq ymm14, ymm1, 52
	vmovq xmm14, xmm14
	vpaddq ymm2, ymm2, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm2, YMMWORD PTR [r10+160]
	vpbroadcastq ymm13, xmm14
	valignq ymm1, ymm26, ymm1, 1
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm20, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3800]
	vmovq xmm19, rax
	vpbroadcastq ymm19, xmm19
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm7, ymm7, ymm25
	vpaddq ymm7, ymm7, ymm23
	vpaddq ymm7, ymm7, ymm24
	vpsrlq ymm22, ymm6, 52
	vmovq xmm22, xmm22
	vpaddq ymm7, ymm7, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm7, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm21, xmm22
	valignq ymm6, ymm26, ymm6, 1
	vpmadd52luq ymm8, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm8, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm9, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm9, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm2, ymm13, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm13, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm13, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+120]
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm10, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm17
	vpaddq ymm3, ymm3, ymm15
	vpaddq ymm3, ymm3, ymm16
	vpsrlq ymm14, ymm2, 52
	vmovq xmm14, xmm14
	vpaddq ymm3, ymm3, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm3, YMMWORD PTR [r10+160]
	vpbroadcastq ymm12, xmm14
	valignq ymm2, ymm26, ymm2, 1
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm13, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm13, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm13, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm13, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm13, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm21, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm21, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3832]
	vmovq xmm18, rax
	vpbroadcastq ymm18, xmm18
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm18, YMMWORD PTR [r8+3712]
	vpaddq ymm8, ymm8, ymm25
	vpaddq ymm8, ymm8, ymm23
	vpaddq ymm8, ymm8, ymm24
	vpsrlq ymm22, ymm7, 52
	vmovq xmm22, xmm22
	vpaddq ymm8, ymm8, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm8, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm20, xmm22
	valignq ymm7, ymm26, ymm7, 1
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm5, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm5, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm6, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm6, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm7, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm12, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm12, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+152]
	vmovq xmm11, rax
	vpbroadcastq ymm11, xmm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm17
	vpaddq ymm4, ymm4, ymm15
	vpaddq ymm4, ymm4, ymm16
	vpsrlq ymm14, ymm3, 52
	vmovq xmm14, xmm14
	vpaddq ymm4, ymm4, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm4, YMMWORD PTR [r10+160]
	vpbroadcastq ymm13, xmm14
	valignq ymm3, ymm26, ymm3, 1
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r10+128]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm20, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm9, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm9, ymm18, YMMWORD PTR [r8+3712]
	mov rax, QWORD PTR [r9+3864]
	vmovq xmm19, rax
	vpbroadcastq ymm19, xmm19
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm9, ymm9, ymm25
	vpaddq ymm9, ymm9, ymm23
	vpaddq ymm9, ymm9, ymm24
	vpsrlq ymm22, ymm8, 52
	vmovq xmm22, xmm22
	vpaddq ymm9, ymm9, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm9, YMMWORD PTR [r10+3872]
	vpbroadcastq ymm21, xmm22
	valignq ymm8, ymm26, ymm8, 1
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm8, ymm18, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r10+3840]
	vpmadd52luq ymm4, ymm13, YMMWORD PTR [r10]
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm13, YMMWORD PTR [r10+32]
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm13, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm15
	vpaddq ymm0, ymm0, ymm16
	vpsrlq ymm14, ymm4, 52
	vmovq xmm14, xmm14
	vpaddq ymm0, ymm0, ymm14
	valignq ymm4, ymm26, ymm4, 1
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm13, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm13, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm13, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm13, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm13, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm13, YMMWORD PTR [r10+128]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+3712]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm21, YMMWORD PTR [r10+3744]
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm21, YMMWORD PTR [r10+3712]
	vpmadd52luq ymm5, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52huq ymm5, ymm19, YMMWORD PTR [r8+3712]
	vpaddq ymm5, ymm5, ymm23
	vpaddq ymm5, ymm5, ymm24
	vpsrlq ymm22, ymm9, 52
	vmovq xmm22, xmm22
	vpaddq ymm5, ymm5, ymm22
	valignq ymm9, ymm26, ymm9, 1
	vpmadd52luq ymm6, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52huq ymm6, ymm19, YMMWORD PTR [r8+3744]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+3744]
	vpmadd52luq ymm7, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52huq ymm7, ymm19, YMMWORD PTR [r8+3776]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+3776]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r8+3808]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+3840]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+3808]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r8+3840]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+3840]
	vmovdqu64 YMMWORD PTR [r11], ymm0
	vmovdqu64 YMMWORD PTR [r11+32], ymm1
	vmovdqu64 YMMWORD PTR [r11+64], ymm2
	vmovdqu64 YMMWORD PTR [r11+96], ymm3
	vmovdqu64 YMMWORD PTR [r11+128], ymm4
	vmovdqu64 YMMWORD PTR [r11+3712], ymm5
	vmovdqu64 YMMWORD PTR [r11+3744], ymm6
	vmovdqu64 YMMWORD PTR [r11+3776], ymm7
	vmovdqu64 YMMWORD PTR [r11+3808], ymm8
	vmovdqu64 YMMWORD PTR [r11+3840], ymm9
	movabs r12, 4503599627370495
	mov edx, 0
	mov esi, 0
	add rdx, QWORD PTR [r11]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3712]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3712], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+32]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+32], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3744]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3744], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+64]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+64], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3776]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3776], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+96]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+96], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3808]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3808], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+128]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+128], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3840]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3840], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+8], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3720]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3720], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+40]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+40], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3752]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3752], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+72]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+72], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3784]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3784], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+104]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+104], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3816]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3816], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+136]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+136], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3848]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3848], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+16]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+16], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3728]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3728], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+48]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+48], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3760]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3760], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+80]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+80], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3792]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3792], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+112]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+112], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3824]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3824], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+144]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+144], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3856]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3856], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+24]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+24], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3736]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3736], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+56]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+56], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3768]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3768], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+88]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+88], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3800]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3800], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+120]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+120], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3832]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3832], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+152]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+152], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+3864]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+3864], rcx
	shr rsi, 52
	ret
	.cfi_endproc
	.p2align 6
