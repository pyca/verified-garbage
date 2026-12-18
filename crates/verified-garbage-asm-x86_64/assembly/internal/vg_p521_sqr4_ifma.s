// The functions of `src/internal/vg_p521_sqr4_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_sqr4_ifma:
	.cfi_startproc
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10]
	vpaddq ymm24, ymm7, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10]
	vpaddq ymm23, ymm8, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+32]
	vpaddq ymm22, ymm9, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10]
	vpaddq ymm21, ymm10, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm31, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+64]
	vpandq ymm19, ymm30, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm29, ymm18
	vmovdqu64 ymm17, YMMWORD PTR [r10+64]
	vpandq ymm17, ymm28, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [r10+64]
	vpandq ymm16, ymm27, ymm16
	vmovdqu64 ymm15, YMMWORD PTR [r10+96]
	vpandq ymm15, ymm26, ymm15
	vmovdqu64 ymm14, YMMWORD PTR [r10+64]
	vpandq ymm14, ymm25, ymm14
	vmovdqu64 ymm13, YMMWORD PTR [r10+64]
	vpandq ymm13, ymm24, ymm13
	vmovdqu64 ymm12, YMMWORD PTR [r10+96]
	vpandq ymm12, ymm23, ymm12
	vmovdqu64 ymm11, YMMWORD PTR [r10+64]
	vpandq ymm11, ymm22, ymm11
	vmovdqu64 ymm10, YMMWORD PTR [r10+64]
	vpandq ymm10, ymm21, ymm10
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 47
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 47
	vpsrlq ymm27, ymm27, 47
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 47
	vpsrlq ymm24, ymm24, 47
	vpsrlq ymm23, ymm23, 48
	vpsrlq ymm22, ymm22, 47
	vpsrlq ymm21, ymm21, 47
	vpaddq ymm0, ymm20, ymm21
	vpaddq ymm1, ymm19, ymm31
	vpaddq ymm2, ymm18, ymm30
	vpaddq ymm3, ymm17, ymm29
	vpaddq ymm4, ymm16, ymm28
	vpaddq ymm5, ymm15, ymm27
	vpaddq ymm6, ymm14, ymm26
	vpaddq ymm7, ymm13, ymm25
	vpaddq ymm8, ymm12, ymm24
	vpaddq ymm9, ymm11, ymm23
	vpaddq ymm10, ymm10, ymm22
	vpaddq ymm31, ymm0, ymm0
	vpaddq ymm30, ymm1, ymm1
	vpaddq ymm29, ymm2, ymm2
	vpaddq ymm28, ymm3, ymm3
	vpaddq ymm27, ymm4, ymm4
	vpaddq ymm26, ymm5, ymm5
	vpaddq ymm25, ymm6, ymm6
	vpaddq ymm24, ymm7, ymm7
	vpaddq ymm23, ymm8, ymm8
	vpaddq ymm22, ymm9, ymm9
	vpaddq ymm21, ymm10, ymm10
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm0, ymm0
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm0, ymm0
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm31, ymm1
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm31, ymm1
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm31, ymm2
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm31, ymm2
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm31, ymm3
	vpxorq ymm13, ymm13, ymm13
	vpmadd52huq ymm13, ymm31, ymm3
	vpmadd52luq ymm20, ymm30, ymm21
	vpmadd52huq ymm19, ymm30, ymm21
	vpmadd52luq ymm16, ymm30, ymm1
	vpmadd52huq ymm15, ymm30, ymm1
	vpmadd52luq ymm14, ymm30, ymm2
	vpmadd52huq ymm13, ymm30, ymm2
	vpmadd52luq ymm20, ymm29, ymm22
	vpmadd52huq ymm19, ymm29, ymm22
	vpmadd52luq ymm18, ymm29, ymm10
	vpmadd52huq ymm17, ymm29, ymm10
	vpmadd52luq ymm20, ymm28, ymm23
	vpmadd52huq ymm19, ymm28, ymm23
	vpmadd52luq ymm18, ymm28, ymm22
	vpmadd52huq ymm17, ymm28, ymm22
	vpmadd52luq ymm16, ymm28, ymm21
	vpmadd52huq ymm15, ymm28, ymm21
	vpmadd52luq ymm20, ymm27, ymm24
	vpmadd52huq ymm19, ymm27, ymm24
	vpmadd52luq ymm18, ymm27, ymm8
	vpmadd52huq ymm17, ymm27, ymm8
	vpmadd52luq ymm16, ymm27, ymm22
	vpmadd52huq ymm15, ymm27, ymm22
	vpmadd52luq ymm14, ymm27, ymm10
	vpmadd52huq ymm13, ymm27, ymm10
	vpmadd52luq ymm20, ymm26, ymm25
	vpmadd52huq ymm19, ymm26, ymm25
	vpmadd52luq ymm18, ymm26, ymm7
	vpmadd52huq ymm17, ymm26, ymm7
	vpmadd52luq ymm16, ymm26, ymm8
	vpmadd52huq ymm15, ymm26, ymm8
	vpmadd52luq ymm14, ymm26, ymm9
	vpmadd52huq ymm13, ymm26, ymm9
	vpmadd52luq ymm18, ymm25, ymm6
	vpmadd52huq ymm17, ymm25, ymm6
	vpmadd52luq ymm16, ymm25, ymm24
	vpmadd52huq ymm15, ymm25, ymm24
	vpmadd52luq ymm14, ymm25, ymm8
	vpmadd52huq ymm13, ymm25, ymm8
	vpmadd52luq ymm14, ymm7, ymm7
	vpmadd52huq ymm13, ymm7, ymm7
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm31, ymm4
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm31, ymm4
	vpxorq ymm1, ymm1, ymm1
	vpmadd52luq ymm1, ymm31, ymm5
	vpxorq ymm0, ymm0, ymm0
	vpmadd52huq ymm0, ymm31, ymm5
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm13
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm31, ymm6
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm31, ymm6
	vpxorq ymm6, ymm6, ymm6
	vpmadd52luq ymm6, ymm31, ymm7
	vmovdqu64 YMMWORD PTR [rdi+4800], ymm15
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm31, ymm7
	vpmadd52luq ymm12, ymm30, ymm28
	vpmadd52huq ymm11, ymm30, ymm28
	vpmadd52luq ymm1, ymm30, ymm27
	vpmadd52huq ymm0, ymm30, ymm27
	vpmadd52luq ymm13, ymm30, ymm5
	vpmadd52huq ymm14, ymm30, ymm5
	vpmadd52luq ymm6, ymm30, ymm25
	vpmadd52huq ymm15, ymm30, ymm25
	vpmadd52luq ymm12, ymm2, ymm2
	vpmadd52huq ymm11, ymm2, ymm2
	vpmadd52luq ymm1, ymm29, ymm28
	vpmadd52huq ymm0, ymm29, ymm28
	vpmadd52luq ymm13, ymm29, ymm4
	vpmadd52huq ymm14, ymm29, ymm4
	vpmadd52luq ymm6, ymm29, ymm5
	vpmadd52huq ymm15, ymm29, ymm5
	vpmadd52luq ymm13, ymm28, ymm3
	vpmadd52huq ymm14, ymm28, ymm3
	vpmadd52luq ymm6, ymm28, ymm27
	vpmadd52huq ymm15, ymm28, ymm27
	vpmadd52luq ymm12, ymm26, ymm10
	vpmadd52huq ymm11, ymm26, ymm10
	vpmadd52luq ymm12, ymm25, ymm22
	vpmadd52huq ymm11, ymm25, ymm22
	vpmadd52luq ymm1, ymm25, ymm21
	vpmadd52huq ymm0, ymm25, ymm21
	vpmadd52luq ymm12, ymm24, ymm8
	vpmadd52huq ymm11, ymm24, ymm8
	vpmadd52luq ymm1, ymm24, ymm22
	vpmadd52huq ymm0, ymm24, ymm22
	vpmadd52luq ymm13, ymm24, ymm10
	vpmadd52huq ymm14, ymm24, ymm10
	vpmadd52luq ymm1, ymm8, ymm8
	vpmadd52huq ymm0, ymm8, ymm8
	vpmadd52luq ymm13, ymm23, ymm9
	vpmadd52huq ymm14, ymm23, ymm9
	vpmadd52luq ymm6, ymm23, ymm10
	vpmadd52huq ymm15, ymm23, ymm10
	vpmadd52luq ymm6, ymm22, ymm9
	vpmadd52huq ymm15, ymm22, ymm9
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm31, ymm8
	vpxorq ymm3, ymm3, ymm3
	vpmadd52huq ymm3, ymm31, ymm8
	vpxorq ymm2, ymm2, ymm2
	vpmadd52luq ymm2, ymm31, ymm9
	vmovdqu64 YMMWORD PTR [rdi+4832], ymm15
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm31, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm31, ymm10
	vmovdqu64 YMMWORD PTR [rdi+4864], ymm6
	vpxorq ymm6, ymm6, ymm6
	vpmadd52huq ymm6, ymm31, ymm10
	vpmadd52luq ymm23, ymm30, ymm24
	vpmadd52huq ymm3, ymm30, ymm24
	vpmadd52luq ymm2, ymm30, ymm8
	vpmadd52huq ymm15, ymm30, ymm8
	vpmadd52luq ymm9, ymm30, ymm22
	vpmadd52huq ymm6, ymm30, ymm22
	vpmadd52luq ymm23, ymm29, ymm25
	vpmadd52huq ymm3, ymm29, ymm25
	vpmadd52luq ymm2, ymm29, ymm7
	vpmadd52huq ymm15, ymm29, ymm7
	vpmadd52luq ymm9, ymm29, ymm8
	vpmadd52huq ymm6, ymm29, ymm8
	vpmadd52luq ymm23, ymm28, ymm26
	vpmadd52huq ymm3, ymm28, ymm26
	vpmadd52luq ymm2, ymm28, ymm25
	vpmadd52huq ymm15, ymm28, ymm25
	vpmadd52luq ymm9, ymm28, ymm24
	vpmadd52huq ymm6, ymm28, ymm24
	vpmadd52luq ymm23, ymm27, ymm4
	vpmadd52huq ymm3, ymm27, ymm4
	vpmadd52luq ymm2, ymm27, ymm5
	vpmadd52huq ymm15, ymm27, ymm5
	vpmadd52luq ymm9, ymm27, ymm25
	vpmadd52huq ymm6, ymm27, ymm25
	vpmadd52luq ymm9, ymm5, ymm5
	vpmadd52huq ymm6, ymm5, ymm5
	vpmadd52luq ymm23, ymm22, ymm21
	vpmadd52huq ymm3, ymm22, ymm21
	vpmadd52luq ymm2, ymm10, ymm10
	vpmadd52huq ymm15, ymm10, ymm10
	vpsllq ymm31, ymm6, 5
	vpaddq ymm31, ymm20, ymm31
	vpsllq ymm30, ymm19, 4
	vpaddq ymm30, ymm18, ymm30
	vpsllq ymm29, ymm17, 5
	vpaddq ymm29, ymm16, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [rdi+4800]
	vpsllq ymm28, ymm28, 4
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4768]
	vpaddq ymm28, ymm27, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4736]
	vpsllq ymm27, ymm27, 5
	vpaddq ymm4, ymm12, ymm27
	vpsllq ymm27, ymm11, 5
	vpaddq ymm5, ymm1, ymm27
	vpsllq ymm27, ymm0, 4
	vpaddq ymm6, ymm13, ymm27
	vpsllq ymm27, ymm14, 5
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4864]
	vpaddq ymm7, ymm26, ymm27
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4832]
	vpsllq ymm27, ymm27, 5
	vpaddq ymm8, ymm23, ymm27
	vpsllq ymm27, ymm3, 4
	vpaddq ymm27, ymm2, ymm27
	vpsllq ymm26, ymm15, 5
	vpaddq ymm10, ymm9, ymm26
	vmovdqa64 ymm0, ymm31
	vmovdqa64 ymm1, ymm30
	vmovdqa64 ymm2, ymm29
	vmovdqa64 ymm3, ymm28
	vmovdqa64 ymm9, ymm27
	ret
	.cfi_endproc
	.p2align 6
