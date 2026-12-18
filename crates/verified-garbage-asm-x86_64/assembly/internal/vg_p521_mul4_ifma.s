// The functions of `src/internal/vg_p521_mul4_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul4_ifma:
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
	vmovdqu64 ymm9, YMMWORD PTR [r10]
	vpaddq ymm9, ymm10, ymm9
	vmovdqu64 ymm10, YMMWORD PTR [r10+96]
	vpandq ymm10, ymm31, ymm10
	vmovdqu64 ymm8, YMMWORD PTR [r10+64]
	vpandq ymm8, ymm30, ymm8
	vmovdqu64 ymm7, YMMWORD PTR [r10+96]
	vpandq ymm7, ymm29, ymm7
	vmovdqu64 ymm6, YMMWORD PTR [r10+64]
	vpandq ymm6, ymm28, ymm6
	vmovdqu64 ymm5, YMMWORD PTR [r10+64]
	vpandq ymm5, ymm27, ymm5
	vmovdqu64 ymm4, YMMWORD PTR [r10+96]
	vpandq ymm4, ymm26, ymm4
	vmovdqu64 ymm3, YMMWORD PTR [r10+64]
	vpandq ymm3, ymm25, ymm3
	vmovdqu64 ymm2, YMMWORD PTR [r10+64]
	vpandq ymm2, ymm24, ymm2
	vmovdqu64 ymm1, YMMWORD PTR [r10+96]
	vpandq ymm1, ymm23, ymm1
	vmovdqu64 ymm0, YMMWORD PTR [r10+64]
	vpandq ymm0, ymm22, ymm0
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm21
	vmovdqu64 ymm21, YMMWORD PTR [r10+64]
	vpandq ymm21, ymm9, ymm21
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
	vpsrlq ymm9, ymm9, 47
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm31, ymm8, ymm31
	vpaddq ymm30, ymm7, ymm30
	vpaddq ymm29, ymm6, ymm29
	vpaddq ymm28, ymm5, ymm28
	vpaddq ymm5, ymm4, ymm27
	vpaddq ymm6, ymm3, ymm26
	vpaddq ymm7, ymm2, ymm25
	vpaddq ymm8, ymm1, ymm24
	vpaddq ymm9, ymm0, ymm23
	vpaddq ymm27, ymm21, ymm22
	vmovdqu64 ymm26, YMMWORD PTR [r10]
	vpaddq ymm26, ymm11, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm12, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10]
	vpaddq ymm24, ymm13, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+32]
	vpaddq ymm23, ymm14, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10]
	vpaddq ymm22, ymm15, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10]
	vpaddq ymm21, ymm16, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [r10+32]
	vpaddq ymm16, ymm17, ymm16
	vmovdqu64 ymm17, YMMWORD PTR [r10]
	vpaddq ymm17, ymm18, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [r10]
	vpaddq ymm18, ymm19, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+32]
	vpaddq ymm19, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+4736]
	vmovdqu64 ymm15, YMMWORD PTR [r10]
	vpaddq ymm15, ymm20, ymm15
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm26, ymm20
	vmovdqu64 ymm14, YMMWORD PTR [r10+64]
	vpandq ymm14, ymm25, ymm14
	vmovdqu64 ymm13, YMMWORD PTR [r10+96]
	vpandq ymm13, ymm24, ymm13
	vmovdqu64 ymm12, YMMWORD PTR [r10+64]
	vpandq ymm12, ymm23, ymm12
	vmovdqu64 ymm11, YMMWORD PTR [r10+64]
	vpandq ymm11, ymm22, ymm11
	vmovdqu64 ymm4, YMMWORD PTR [r10+96]
	vpandq ymm4, ymm21, ymm4
	vmovdqu64 ymm3, YMMWORD PTR [r10+64]
	vpandq ymm3, ymm16, ymm3
	vmovdqu64 ymm2, YMMWORD PTR [r10+64]
	vpandq ymm2, ymm17, ymm2
	vmovdqu64 ymm1, YMMWORD PTR [r10+96]
	vpandq ymm1, ymm18, ymm1
	vmovdqu64 ymm0, YMMWORD PTR [r10+64]
	vpandq ymm0, ymm19, ymm0
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm27
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vpandq ymm27, ymm15, ymm27
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 47
	vpsrlq ymm24, ymm24, 48
	vpsrlq ymm23, ymm23, 47
	vpsrlq ymm22, ymm22, 47
	vpsrlq ymm21, ymm21, 48
	vpsrlq ymm16, ymm16, 47
	vpsrlq ymm17, ymm17, 47
	vpsrlq ymm18, ymm18, 48
	vpsrlq ymm19, ymm19, 47
	vpsrlq ymm15, ymm15, 47
	vpaddq ymm20, ymm20, ymm15
	vpaddq ymm26, ymm14, ymm26
	vpaddq ymm13, ymm13, ymm25
	vpaddq ymm14, ymm12, ymm24
	vpaddq ymm15, ymm11, ymm23
	vpaddq ymm25, ymm4, ymm22
	vpaddq ymm24, ymm3, ymm21
	vpaddq ymm23, ymm2, ymm16
	vpaddq ymm22, ymm1, ymm17
	vpaddq ymm21, ymm0, ymm18
	vpaddq ymm27, ymm27, ymm19
	vmovdqu64 ymm19, YMMWORD PTR [rdi+4768]
	vmovdqa64 ymm0, ymm10
	vmovdqa64 ymm1, ymm31
	vmovdqa64 ymm2, ymm30
	vmovdqa64 ymm3, ymm29
	vmovdqa64 ymm4, ymm28
	vmovdqa64 ymm10, ymm19
	vmovdqa64 ymm11, ymm20
	vmovdqa64 ymm12, ymm26
	vmovdqa64 ymm16, ymm25
	vmovdqa64 ymm17, ymm24
	vmovdqa64 ymm18, ymm23
	vmovdqa64 ymm19, ymm22
	vmovdqa64 ymm20, ymm21
	vmovdqa64 ymm21, ymm27
	vpxorq ymm31, ymm31, ymm31
	vpmadd52luq ymm31, ymm0, ymm11
	vpxorq ymm30, ymm30, ymm30
	vpmadd52huq ymm30, ymm0, ymm11
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm0, ymm12
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm0, ymm12
	vpxorq ymm27, ymm27, ymm27
	vpmadd52luq ymm27, ymm0, ymm13
	vpxorq ymm26, ymm26, ymm26
	vpmadd52huq ymm26, ymm0, ymm13
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm0, ymm14
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm14
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm0, ymm15
	vpxorq ymm22, ymm22, ymm22
	vpmadd52huq ymm22, ymm0, ymm15
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm10
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm0, ymm16
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52huq ymm9, ymm0, ymm16
	vmovdqu64 YMMWORD PTR [rdi+4800], ymm0
	vpaddq ymm0, ymm1, ymm1
	vpmadd52luq ymm31, ymm0, ymm21
	vpmadd52huq ymm30, ymm0, ymm21
	vpmadd52luq ymm29, ymm1, ymm11
	vpmadd52huq ymm28, ymm1, ymm11
	vpmadd52luq ymm27, ymm0, ymm12
	vpmadd52huq ymm26, ymm0, ymm12
	vpmadd52luq ymm25, ymm1, ymm13
	vpmadd52huq ymm24, ymm1, ymm13
	vpmadd52luq ymm23, ymm0, ymm14
	vpmadd52huq ymm22, ymm0, ymm14
	vpmadd52luq ymm10, ymm0, ymm15
	vpmadd52huq ymm9, ymm0, ymm15
	vpaddq ymm0, ymm2, ymm2
	vpmadd52luq ymm31, ymm0, ymm20
	vpmadd52huq ymm30, ymm0, ymm20
	vpmadd52luq ymm29, ymm2, ymm21
	vpmadd52huq ymm28, ymm2, ymm21
	vpmadd52luq ymm27, ymm2, ymm11
	vpmadd52huq ymm26, ymm2, ymm11
	vpmadd52luq ymm25, ymm2, ymm12
	vpmadd52huq ymm24, ymm2, ymm12
	vpmadd52luq ymm23, ymm2, ymm13
	vpmadd52huq ymm22, ymm2, ymm13
	vpmadd52luq ymm10, ymm0, ymm14
	vpmadd52huq ymm9, ymm0, ymm14
	vpaddq ymm0, ymm3, ymm3
	vpmadd52luq ymm31, ymm0, ymm19
	vpmadd52huq ymm30, ymm0, ymm19
	vpmadd52luq ymm29, ymm0, ymm20
	vpmadd52huq ymm28, ymm0, ymm20
	vpmadd52luq ymm27, ymm0, ymm21
	vpmadd52huq ymm26, ymm0, ymm21
	vpmadd52luq ymm25, ymm3, ymm11
	vpmadd52huq ymm24, ymm3, ymm11
	vpmadd52luq ymm23, ymm0, ymm12
	vpmadd52huq ymm22, ymm0, ymm12
	vpmadd52luq ymm10, ymm0, ymm13
	vpmadd52huq ymm9, ymm0, ymm13
	vpaddq ymm0, ymm4, ymm4
	vpmadd52luq ymm31, ymm0, ymm18
	vpmadd52huq ymm30, ymm0, ymm18
	vpmadd52luq ymm29, ymm4, ymm19
	vpmadd52huq ymm28, ymm4, ymm19
	vpmadd52luq ymm27, ymm0, ymm20
	vpmadd52huq ymm26, ymm0, ymm20
	vpmadd52luq ymm25, ymm4, ymm21
	vpmadd52huq ymm24, ymm4, ymm21
	vpmadd52luq ymm23, ymm4, ymm11
	vpmadd52huq ymm22, ymm4, ymm11
	vpmadd52luq ymm10, ymm0, ymm12
	vpmadd52huq ymm9, ymm0, ymm12
	vpaddq ymm0, ymm5, ymm5
	vpmadd52luq ymm31, ymm0, ymm17
	vpmadd52huq ymm30, ymm0, ymm17
	vpmadd52luq ymm29, ymm5, ymm18
	vpmadd52huq ymm28, ymm5, ymm18
	vpmadd52luq ymm27, ymm5, ymm19
	vpmadd52huq ymm26, ymm5, ymm19
	vpmadd52luq ymm25, ymm5, ymm20
	vpmadd52huq ymm24, ymm5, ymm20
	vpmadd52luq ymm23, ymm5, ymm21
	vpmadd52huq ymm22, ymm5, ymm21
	vpmadd52luq ymm10, ymm5, ymm11
	vpmadd52huq ymm9, ymm5, ymm11
	vpaddq ymm0, ymm6, ymm6
	vpmadd52luq ymm31, ymm0, ymm16
	vpmadd52huq ymm30, ymm0, ymm16
	vpmadd52luq ymm29, ymm0, ymm17
	vpmadd52huq ymm28, ymm0, ymm17
	vpmadd52luq ymm27, ymm0, ymm18
	vpmadd52huq ymm26, ymm0, ymm18
	vpmadd52luq ymm25, ymm6, ymm19
	vpmadd52huq ymm24, ymm6, ymm19
	vpmadd52luq ymm23, ymm0, ymm20
	vpmadd52huq ymm22, ymm0, ymm20
	vpmadd52luq ymm10, ymm0, ymm21
	vpmadd52huq ymm9, ymm0, ymm21
	vpaddq ymm0, ymm7, ymm7
	vpmadd52luq ymm31, ymm0, ymm15
	vpmadd52huq ymm30, ymm0, ymm15
	vpmadd52luq ymm29, ymm7, ymm16
	vpmadd52huq ymm28, ymm7, ymm16
	vpmadd52luq ymm27, ymm0, ymm17
	vpmadd52huq ymm26, ymm0, ymm17
	vpmadd52luq ymm25, ymm7, ymm18
	vpmadd52huq ymm24, ymm7, ymm18
	vpmadd52luq ymm23, ymm7, ymm19
	vpmadd52huq ymm22, ymm7, ymm19
	vpmadd52luq ymm10, ymm0, ymm20
	vpmadd52huq ymm9, ymm0, ymm20
	vpaddq ymm0, ymm8, ymm8
	vpmadd52luq ymm31, ymm0, ymm14
	vpmadd52huq ymm30, ymm0, ymm14
	vpmadd52luq ymm29, ymm8, ymm15
	vpmadd52huq ymm28, ymm8, ymm15
	vpmadd52luq ymm27, ymm8, ymm16
	vpmadd52huq ymm26, ymm8, ymm16
	vpmadd52luq ymm25, ymm8, ymm17
	vpmadd52huq ymm24, ymm8, ymm17
	vpmadd52luq ymm23, ymm8, ymm18
	vpmadd52huq ymm22, ymm8, ymm18
	vpmadd52luq ymm10, ymm8, ymm19
	vpmadd52huq ymm9, ymm8, ymm19
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4768]
	vmovdqu64 YMMWORD PTR [rdi+4832], ymm8
	vpaddq ymm8, ymm0, ymm0
	vpmadd52luq ymm31, ymm8, ymm13
	vpmadd52huq ymm30, ymm8, ymm13
	vpmadd52luq ymm29, ymm8, ymm14
	vpmadd52huq ymm28, ymm8, ymm14
	vpmadd52luq ymm27, ymm8, ymm15
	vpmadd52huq ymm26, ymm8, ymm15
	vpmadd52luq ymm25, ymm0, ymm16
	vpmadd52huq ymm24, ymm0, ymm16
	vpmadd52luq ymm23, ymm8, ymm17
	vpmadd52huq ymm22, ymm8, ymm17
	vpmadd52luq ymm10, ymm8, ymm18
	vpmadd52huq ymm9, ymm8, ymm18
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4736]
	vpaddq ymm0, ymm8, ymm8
	vpmadd52luq ymm31, ymm0, ymm12
	vpmadd52huq ymm30, ymm0, ymm12
	vpmadd52luq ymm29, ymm8, ymm13
	vpmadd52huq ymm28, ymm8, ymm13
	vpmadd52luq ymm27, ymm0, ymm14
	vpmadd52huq ymm26, ymm0, ymm14
	vpmadd52luq ymm25, ymm8, ymm15
	vpmadd52huq ymm24, ymm8, ymm15
	vpmadd52luq ymm23, ymm8, ymm16
	vpmadd52huq ymm22, ymm8, ymm16
	vpmadd52luq ymm10, ymm0, ymm17
	vpmadd52huq ymm9, ymm0, ymm17
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4800]
	vmovdqu64 YMMWORD PTR [rdi+4864], ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm0, ymm17
	vmovdqu64 YMMWORD PTR [rdi+4896], ymm10
	vpxorq ymm10, ymm10, ymm10
	vpmadd52huq ymm10, ymm0, ymm17
	vmovdqu64 YMMWORD PTR [rdi+4928], ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm0, ymm18
	vmovdqu64 YMMWORD PTR [rdi+4960], ymm23
	vpxorq ymm23, ymm23, ymm23
	vpmadd52huq ymm23, ymm0, ymm18
	vmovdqu64 YMMWORD PTR [rdi+4992], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm0, ymm19
	vmovdqu64 YMMWORD PTR [rdi+5024], ymm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52huq ymm25, ymm0, ymm19
	vmovdqu64 YMMWORD PTR [rdi+5056], ymm26
	vpxorq ymm26, ymm26, ymm26
	vpmadd52luq ymm26, ymm0, ymm20
	vmovdqu64 YMMWORD PTR [rdi+5088], ymm27
	vpxorq ymm27, ymm27, ymm27
	vpmadd52huq ymm27, ymm0, ymm20
	vmovdqu64 YMMWORD PTR [rdi+5120], ymm28
	vpxorq ymm28, ymm28, ymm28
	vpmadd52luq ymm28, ymm0, ymm21
	vmovdqu64 YMMWORD PTR [rdi+5152], ymm29
	vpxorq ymm29, ymm29, ymm29
	vpmadd52huq ymm29, ymm0, ymm21
	vpaddq ymm0, ymm1, ymm1
	vpmadd52luq ymm9, ymm1, ymm16
	vpmadd52huq ymm10, ymm1, ymm16
	vpmadd52luq ymm22, ymm0, ymm17
	vpmadd52huq ymm23, ymm0, ymm17
	vpmadd52luq ymm24, ymm0, ymm18
	vpmadd52huq ymm25, ymm0, ymm18
	vpmadd52luq ymm26, ymm1, ymm19
	vpmadd52huq ymm27, ymm1, ymm19
	vpmadd52luq ymm28, ymm0, ymm20
	vpmadd52huq ymm29, ymm0, ymm20
	vpaddq ymm1, ymm2, ymm2
	vpmadd52luq ymm9, ymm2, ymm15
	vpmadd52huq ymm10, ymm2, ymm15
	vpmadd52luq ymm22, ymm2, ymm16
	vpmadd52huq ymm23, ymm2, ymm16
	vpmadd52luq ymm24, ymm1, ymm17
	vpmadd52huq ymm25, ymm1, ymm17
	vpmadd52luq ymm26, ymm2, ymm18
	vpmadd52huq ymm27, ymm2, ymm18
	vpmadd52luq ymm28, ymm2, ymm19
	vpmadd52huq ymm29, ymm2, ymm19
	vpaddq ymm3, ymm3, ymm3
	vpmadd52luq ymm9, ymm3, ymm14
	vpmadd52huq ymm10, ymm3, ymm14
	vpmadd52luq ymm22, ymm3, ymm15
	vpmadd52huq ymm23, ymm3, ymm15
	vpmadd52luq ymm24, ymm3, ymm16
	vpmadd52huq ymm25, ymm3, ymm16
	vpmadd52luq ymm26, ymm3, ymm17
	vpmadd52huq ymm27, ymm3, ymm17
	vpmadd52luq ymm28, ymm3, ymm18
	vpmadd52huq ymm29, ymm3, ymm18
	vpaddq ymm3, ymm4, ymm4
	vpmadd52luq ymm9, ymm4, ymm13
	vpmadd52huq ymm10, ymm4, ymm13
	vpmadd52luq ymm22, ymm3, ymm14
	vpmadd52huq ymm23, ymm3, ymm14
	vpmadd52luq ymm24, ymm3, ymm15
	vpmadd52huq ymm25, ymm3, ymm15
	vpmadd52luq ymm26, ymm4, ymm16
	vpmadd52huq ymm27, ymm4, ymm16
	vpmadd52luq ymm28, ymm3, ymm17
	vpmadd52huq ymm29, ymm3, ymm17
	vpaddq ymm17, ymm5, ymm5
	vpmadd52luq ymm9, ymm5, ymm12
	vpmadd52huq ymm10, ymm5, ymm12
	vpmadd52luq ymm22, ymm5, ymm13
	vpmadd52huq ymm23, ymm5, ymm13
	vpmadd52luq ymm24, ymm17, ymm14
	vpmadd52huq ymm25, ymm17, ymm14
	vpmadd52luq ymm26, ymm5, ymm15
	vpmadd52huq ymm27, ymm5, ymm15
	vpmadd52luq ymm28, ymm5, ymm16
	vpmadd52huq ymm29, ymm5, ymm16
	vpaddq ymm17, ymm6, ymm6
	vpmadd52luq ymm9, ymm6, ymm11
	vpmadd52huq ymm10, ymm6, ymm11
	vpmadd52luq ymm22, ymm17, ymm12
	vpmadd52huq ymm23, ymm17, ymm12
	vpmadd52luq ymm24, ymm17, ymm13
	vpmadd52huq ymm25, ymm17, ymm13
	vpmadd52luq ymm26, ymm17, ymm14
	vpmadd52huq ymm27, ymm17, ymm14
	vpmadd52luq ymm28, ymm17, ymm15
	vpmadd52huq ymm29, ymm17, ymm15
	vpaddq ymm17, ymm7, ymm7
	vpmadd52luq ymm9, ymm7, ymm21
	vpmadd52huq ymm10, ymm7, ymm21
	vpmadd52luq ymm22, ymm7, ymm11
	vpmadd52huq ymm23, ymm7, ymm11
	vpmadd52luq ymm24, ymm17, ymm12
	vpmadd52huq ymm25, ymm17, ymm12
	vpmadd52luq ymm26, ymm7, ymm13
	vpmadd52huq ymm27, ymm7, ymm13
	vpmadd52luq ymm28, ymm17, ymm14
	vpmadd52huq ymm29, ymm17, ymm14
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4832]
	vpmadd52luq ymm9, ymm17, ymm20
	vpmadd52huq ymm10, ymm17, ymm20
	vpmadd52luq ymm22, ymm17, ymm21
	vpmadd52huq ymm23, ymm17, ymm21
	vpmadd52luq ymm24, ymm17, ymm11
	vpmadd52huq ymm25, ymm17, ymm11
	vpmadd52luq ymm26, ymm17, ymm12
	vpmadd52huq ymm27, ymm17, ymm12
	vpmadd52luq ymm28, ymm17, ymm13
	vpmadd52huq ymm29, ymm17, ymm13
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4768]
	vpaddq ymm16, ymm17, ymm17
	vpmadd52luq ymm9, ymm17, ymm19
	vpmadd52huq ymm10, ymm17, ymm19
	vpmadd52luq ymm22, ymm16, ymm20
	vpmadd52huq ymm23, ymm16, ymm20
	vpmadd52luq ymm24, ymm16, ymm21
	vpmadd52huq ymm25, ymm16, ymm21
	vpmadd52luq ymm26, ymm17, ymm11
	vpmadd52huq ymm27, ymm17, ymm11
	vpmadd52luq ymm28, ymm16, ymm12
	vpmadd52huq ymm29, ymm16, ymm12
	vpaddq ymm17, ymm8, ymm8
	vpmadd52luq ymm9, ymm8, ymm18
	vpmadd52huq ymm10, ymm8, ymm18
	vpmadd52luq ymm22, ymm8, ymm19
	vpmadd52huq ymm23, ymm8, ymm19
	vpmadd52luq ymm24, ymm17, ymm20
	vpmadd52huq ymm25, ymm17, ymm20
	vpmadd52luq ymm26, ymm8, ymm21
	vpmadd52huq ymm27, ymm8, ymm21
	vpmadd52luq ymm28, ymm8, ymm11
	vpmadd52huq ymm29, ymm8, ymm11
	vpsllq ymm29, ymm29, 5
	vpaddq ymm0, ymm31, ymm29
	vpsllq ymm31, ymm30, 4
	vmovdqu64 ymm30, YMMWORD PTR [rdi+5152]
	vpaddq ymm1, ymm30, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5120]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm30, YMMWORD PTR [rdi+5088]
	vpaddq ymm2, ymm30, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5056]
	vpsllq ymm31, ymm31, 4
	vmovdqu64 ymm30, YMMWORD PTR [rdi+5024]
	vpaddq ymm3, ymm30, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4992]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm30, YMMWORD PTR [rdi+4960]
	vpaddq ymm4, ymm30, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4928]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm30, YMMWORD PTR [rdi+4896]
	vpaddq ymm5, ymm30, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4864]
	vpsllq ymm31, ymm31, 4
	vpaddq ymm6, ymm9, ymm31
	vpsllq ymm31, ymm10, 5
	vpaddq ymm7, ymm22, ymm31
	vpsllq ymm31, ymm23, 5
	vpaddq ymm8, ymm24, ymm31
	vpsllq ymm31, ymm25, 4
	vpaddq ymm9, ymm26, ymm31
	vpsllq ymm31, ymm27, 5
	vpaddq ymm10, ymm28, ymm31
	ret
	.cfi_endproc
	.p2align 6
