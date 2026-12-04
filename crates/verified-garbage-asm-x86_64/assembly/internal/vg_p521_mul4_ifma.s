// The functions of `src/internal/vg_p521_mul4_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul4_ifma:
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
	vpaddq ymm31, ymm11, ymm11
	vpaddq ymm31, ymm12, ymm12
	vpaddq ymm30, ymm13, ymm13
	vpaddq ymm29, ymm14, ymm14
	vpaddq ymm28, ymm15, ymm15
	vpaddq ymm27, ymm16, ymm16
	vpaddq ymm26, ymm17, ymm17
	vpaddq ymm25, ymm18, ymm18
	vpaddq ymm24, ymm19, ymm19
	vpaddq ymm23, ymm20, ymm20
	vpaddq ymm22, ymm21, ymm21
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm0, ymm11
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm0, ymm11
	vpmadd52luq ymm17, ymm1, ymm22
	vpmadd52huq ymm20, ymm1, ymm22
	vpmadd52luq ymm17, ymm2, ymm23
	vpmadd52huq ymm20, ymm2, ymm23
	vpmadd52luq ymm17, ymm3, ymm24
	vpmadd52huq ymm20, ymm3, ymm24
	vpmadd52luq ymm17, ymm4, ymm25
	vpmadd52huq ymm20, ymm4, ymm25
	vpmadd52luq ymm17, ymm5, ymm26
	vpmadd52huq ymm20, ymm5, ymm26
	vpmadd52luq ymm17, ymm6, ymm27
	vpmadd52huq ymm20, ymm6, ymm27
	vpmadd52luq ymm17, ymm7, ymm28
	vpmadd52huq ymm20, ymm7, ymm28
	vpmadd52luq ymm17, ymm8, ymm29
	vpmadd52huq ymm20, ymm8, ymm29
	vpmadd52luq ymm17, ymm9, ymm30
	vpmadd52huq ymm20, ymm9, ymm30
	vpmadd52luq ymm17, ymm10, ymm31
	vpmadd52huq ymm20, ymm10, ymm31
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm0, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4800], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm0, ymm12
	vpmadd52luq ymm24, ymm1, ymm11
	vpmadd52huq ymm20, ymm1, ymm11
	vpmadd52luq ymm24, ymm2, ymm21
	vpmadd52huq ymm20, ymm2, ymm21
	vpmadd52luq ymm24, ymm3, ymm23
	vpmadd52huq ymm20, ymm3, ymm23
	vpmadd52luq ymm24, ymm4, ymm19
	vpmadd52huq ymm20, ymm4, ymm19
	vpmadd52luq ymm24, ymm5, ymm18
	vpmadd52huq ymm20, ymm5, ymm18
	vpmadd52luq ymm24, ymm6, ymm26
	vpmadd52huq ymm20, ymm6, ymm26
	vpmadd52luq ymm24, ymm7, ymm16
	vpmadd52huq ymm20, ymm7, ymm16
	vpmadd52luq ymm24, ymm8, ymm15
	vpmadd52huq ymm20, ymm8, ymm15
	vpmadd52luq ymm24, ymm9, ymm29
	vpmadd52huq ymm20, ymm9, ymm29
	vpmadd52luq ymm24, ymm10, ymm13
	vpmadd52huq ymm20, ymm10, ymm13
	vmovdqu64 YMMWORD PTR [rdi+4832], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm0, ymm13
	vmovdqu64 YMMWORD PTR [rdi+4864], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm13
	vpmadd52luq ymm20, ymm1, ymm31
	vpmadd52huq ymm24, ymm1, ymm31
	vpmadd52luq ymm20, ymm2, ymm11
	vpmadd52huq ymm24, ymm2, ymm11
	vpmadd52luq ymm20, ymm3, ymm22
	vpmadd52huq ymm24, ymm3, ymm22
	vpmadd52luq ymm20, ymm4, ymm23
	vpmadd52huq ymm24, ymm4, ymm23
	vpmadd52luq ymm20, ymm5, ymm19
	vpmadd52huq ymm24, ymm5, ymm19
	vpmadd52luq ymm20, ymm6, ymm25
	vpmadd52huq ymm24, ymm6, ymm25
	vpmadd52luq ymm20, ymm7, ymm26
	vpmadd52huq ymm24, ymm7, ymm26
	vpmadd52luq ymm20, ymm8, ymm16
	vpmadd52huq ymm24, ymm8, ymm16
	vpmadd52luq ymm20, ymm9, ymm28
	vpmadd52huq ymm24, ymm9, ymm28
	vpmadd52luq ymm20, ymm10, ymm29
	vpmadd52huq ymm24, ymm10, ymm29
	vmovdqu64 YMMWORD PTR [rdi+4896], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm0, ymm14
	vmovdqu64 YMMWORD PTR [rdi+4928], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm0, ymm14
	vpmadd52luq ymm24, ymm1, ymm13
	vpmadd52huq ymm20, ymm1, ymm13
	vpmadd52luq ymm24, ymm2, ymm12
	vpmadd52huq ymm20, ymm2, ymm12
	vpmadd52luq ymm24, ymm3, ymm11
	vpmadd52huq ymm20, ymm3, ymm11
	vpmadd52luq ymm24, ymm4, ymm21
	vpmadd52huq ymm20, ymm4, ymm21
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4768]
	vpmadd52luq ymm24, ymm5, ymm14
	vpmadd52huq ymm20, ymm5, ymm14
	vpmadd52luq ymm24, ymm6, ymm19
	vpmadd52huq ymm20, ymm6, ymm19
	vpmadd52luq ymm24, ymm7, ymm18
	vpmadd52huq ymm20, ymm7, ymm18
	vmovdqu64 YMMWORD PTR [rdi+4960], ymm17
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4736]
	vpmadd52luq ymm24, ymm8, ymm17
	vpmadd52huq ymm20, ymm8, ymm17
	vpmadd52luq ymm24, ymm9, ymm16
	vpmadd52huq ymm20, ymm9, ymm16
	vpmadd52luq ymm24, ymm10, ymm15
	vpmadd52huq ymm20, ymm10, ymm15
	vmovdqu64 YMMWORD PTR [rdi+4992], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm0, ymm15
	vmovdqu64 YMMWORD PTR [rdi+5024], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm15
	vpmadd52luq ymm20, ymm1, ymm29
	vpmadd52huq ymm24, ymm1, ymm29
	vpmadd52luq ymm20, ymm2, ymm13
	vpmadd52huq ymm24, ymm2, ymm13
	vpmadd52luq ymm20, ymm3, ymm31
	vpmadd52huq ymm24, ymm3, ymm31
	vpmadd52luq ymm20, ymm4, ymm11
	vpmadd52huq ymm24, ymm4, ymm11
	vpmadd52luq ymm20, ymm5, ymm21
	vpmadd52huq ymm24, ymm5, ymm21
	vpmadd52luq ymm20, ymm6, ymm23
	vpmadd52huq ymm24, ymm6, ymm23
	vpmadd52luq ymm20, ymm7, ymm19
	vpmadd52huq ymm24, ymm7, ymm19
	vpmadd52luq ymm20, ymm8, ymm18
	vpmadd52huq ymm24, ymm8, ymm18
	vpmadd52luq ymm20, ymm9, ymm26
	vpmadd52huq ymm24, ymm9, ymm26
	vpmadd52luq ymm20, ymm10, ymm16
	vpmadd52huq ymm24, ymm10, ymm16
	vmovdqu64 YMMWORD PTR [rdi+5056], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm0, ymm16
	vmovdqu64 YMMWORD PTR [rdi+5088], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm0, ymm16
	vpmadd52luq ymm24, ymm1, ymm28
	vpmadd52huq ymm20, ymm1, ymm28
	vpmadd52luq ymm24, ymm2, ymm29
	vpmadd52huq ymm20, ymm2, ymm29
	vpmadd52luq ymm24, ymm3, ymm30
	vpmadd52huq ymm20, ymm3, ymm30
	vpmadd52luq ymm24, ymm4, ymm31
	vpmadd52huq ymm20, ymm4, ymm31
	vpmadd52luq ymm24, ymm5, ymm11
	vpmadd52huq ymm20, ymm5, ymm11
	vpmadd52luq ymm24, ymm6, ymm22
	vpmadd52huq ymm20, ymm6, ymm22
	vpmadd52luq ymm24, ymm7, ymm23
	vpmadd52huq ymm20, ymm7, ymm23
	vpmadd52luq ymm24, ymm8, ymm19
	vpmadd52huq ymm20, ymm8, ymm19
	vpmadd52luq ymm24, ymm9, ymm25
	vpmadd52huq ymm20, ymm9, ymm25
	vpmadd52luq ymm24, ymm10, ymm26
	vpmadd52huq ymm20, ymm10, ymm26
	vmovdqu64 YMMWORD PTR [rdi+5120], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm0, ymm17
	vmovdqu64 YMMWORD PTR [rdi+5152], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm17
	vpmadd52luq ymm20, ymm1, ymm16
	vpmadd52huq ymm24, ymm1, ymm16
	vpmadd52luq ymm20, ymm2, ymm15
	vpmadd52huq ymm24, ymm2, ymm15
	vpmadd52luq ymm20, ymm3, ymm29
	vpmadd52huq ymm24, ymm3, ymm29
	vpmadd52luq ymm20, ymm4, ymm13
	vpmadd52huq ymm24, ymm4, ymm13
	vpmadd52luq ymm20, ymm5, ymm12
	vpmadd52huq ymm24, ymm5, ymm12
	vpmadd52luq ymm20, ymm6, ymm11
	vpmadd52huq ymm24, ymm6, ymm11
	vpmadd52luq ymm20, ymm7, ymm21
	vpmadd52huq ymm24, ymm7, ymm21
	vpmadd52luq ymm20, ymm8, ymm14
	vpmadd52huq ymm24, ymm8, ymm14
	vpmadd52luq ymm20, ymm9, ymm19
	vpmadd52huq ymm24, ymm9, ymm19
	vpmadd52luq ymm20, ymm10, ymm18
	vpmadd52huq ymm24, ymm10, ymm18
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm0, ymm18
	vmovdqu64 YMMWORD PTR [rdi+5184], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm18
	vpmadd52luq ymm17, ymm1, ymm26
	vpmadd52huq ymm24, ymm1, ymm26
	vpmadd52luq ymm17, ymm2, ymm16
	vpmadd52huq ymm24, ymm2, ymm16
	vpmadd52luq ymm17, ymm3, ymm28
	vpmadd52huq ymm24, ymm3, ymm28
	vpmadd52luq ymm17, ymm4, ymm29
	vpmadd52huq ymm24, ymm4, ymm29
	vpmadd52luq ymm17, ymm5, ymm13
	vpmadd52huq ymm24, ymm5, ymm13
	vpmadd52luq ymm17, ymm6, ymm31
	vpmadd52huq ymm24, ymm6, ymm31
	vpmadd52luq ymm17, ymm7, ymm11
	vpmadd52huq ymm24, ymm7, ymm11
	vpmadd52luq ymm17, ymm8, ymm21
	vpmadd52huq ymm24, ymm8, ymm21
	vpmadd52luq ymm17, ymm9, ymm23
	vpmadd52huq ymm24, ymm9, ymm23
	vpmadd52luq ymm17, ymm10, ymm19
	vpmadd52huq ymm24, ymm10, ymm19
	vmovdqu64 YMMWORD PTR [rdi+5216], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm0, ymm19
	vmovdqu64 YMMWORD PTR [rdi+5248], ymm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm0, ymm19
	vpmadd52luq ymm24, ymm1, ymm25
	vpmadd52huq ymm17, ymm1, ymm25
	vpmadd52luq ymm24, ymm2, ymm26
	vpmadd52huq ymm17, ymm2, ymm26
	vpmadd52luq ymm24, ymm3, ymm27
	vpmadd52huq ymm17, ymm3, ymm27
	vpmadd52luq ymm24, ymm4, ymm28
	vpmadd52huq ymm17, ymm4, ymm28
	vpmadd52luq ymm24, ymm5, ymm29
	vpmadd52huq ymm17, ymm5, ymm29
	vpmadd52luq ymm24, ymm6, ymm30
	vpmadd52huq ymm17, ymm6, ymm30
	vpmadd52luq ymm24, ymm7, ymm31
	vpmadd52huq ymm17, ymm7, ymm31
	vpmadd52luq ymm24, ymm8, ymm11
	vpmadd52huq ymm17, ymm8, ymm11
	vpmadd52luq ymm24, ymm9, ymm22
	vpmadd52huq ymm17, ymm9, ymm22
	vpmadd52luq ymm24, ymm10, ymm23
	vpmadd52huq ymm17, ymm10, ymm23
	vpxorq ymm30, ymm30, ymm30
	vpmadd52luq ymm30, ymm0, ymm14
	vpxorq ymm27, ymm27, ymm27
	vpmadd52huq ymm27, ymm0, ymm14
	vpmadd52luq ymm30, ymm1, ymm19
	vpmadd52huq ymm27, ymm1, ymm19
	vpmadd52luq ymm30, ymm2, ymm18
	vpmadd52huq ymm27, ymm2, ymm18
	vpmadd52luq ymm30, ymm3, ymm26
	vpmadd52huq ymm27, ymm3, ymm26
	vpmadd52luq ymm30, ymm4, ymm16
	vpmadd52huq ymm27, ymm4, ymm16
	vpmadd52luq ymm30, ymm5, ymm15
	vpmadd52huq ymm27, ymm5, ymm15
	vpmadd52luq ymm30, ymm6, ymm29
	vpmadd52huq ymm27, ymm6, ymm29
	vpmadd52luq ymm30, ymm7, ymm13
	vpmadd52huq ymm27, ymm7, ymm13
	vpmadd52luq ymm30, ymm8, ymm12
	vpmadd52huq ymm27, ymm8, ymm12
	vpmadd52luq ymm30, ymm9, ymm11
	vpmadd52huq ymm27, ymm9, ymm11
	vpmadd52luq ymm30, ymm10, ymm21
	vpmadd52huq ymm27, ymm10, ymm21
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm0, ymm21
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm0, ymm21
	vpmadd52luq ymm22, ymm1, ymm23
	vpmadd52huq ymm18, ymm1, ymm23
	vpmadd52luq ymm22, ymm2, ymm19
	vpmadd52huq ymm18, ymm2, ymm19
	vpmadd52luq ymm22, ymm3, ymm25
	vpmadd52huq ymm18, ymm3, ymm25
	vpmadd52luq ymm22, ymm4, ymm26
	vpmadd52huq ymm18, ymm4, ymm26
	vpmadd52luq ymm22, ymm5, ymm16
	vpmadd52huq ymm18, ymm5, ymm16
	vpmadd52luq ymm22, ymm6, ymm28
	vpmadd52huq ymm18, ymm6, ymm28
	vpmadd52luq ymm22, ymm7, ymm29
	vpmadd52huq ymm18, ymm7, ymm29
	vpmadd52luq ymm22, ymm8, ymm13
	vpmadd52huq ymm18, ymm8, ymm13
	vpmadd52luq ymm22, ymm9, ymm31
	vpmadd52huq ymm18, ymm9, ymm31
	vpmadd52luq ymm22, ymm10, ymm11
	vpmadd52huq ymm18, ymm10, ymm11
	vpsllq ymm31, ymm18, 5
	vmovdqu64 ymm29, YMMWORD PTR [rdi+4960]
	vpaddq ymm0, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4800]
	vpsllq ymm31, ymm31, 4
	vmovdqu64 ymm29, YMMWORD PTR [rdi+4864]
	vpaddq ymm1, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4832]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm29, YMMWORD PTR [rdi+4928]
	vpaddq ymm2, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4896]
	vpsllq ymm31, ymm31, 4
	vmovdqu64 ymm29, YMMWORD PTR [rdi+5024]
	vpaddq ymm3, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4992]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm29, YMMWORD PTR [rdi+5088]
	vpaddq ymm4, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5056]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm29, YMMWORD PTR [rdi+5152]
	vpaddq ymm5, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5120]
	vpsllq ymm31, ymm31, 4
	vpaddq ymm6, ymm20, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5184]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm29, YMMWORD PTR [rdi+5248]
	vpaddq ymm7, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5216]
	vpsllq ymm31, ymm31, 5
	vpaddq ymm8, ymm24, ymm31
	vpsllq ymm31, ymm17, 4
	vpaddq ymm9, ymm30, ymm31
	vpsllq ymm31, ymm27, 5
	vpaddq ymm10, ymm22, ymm31
	ret
	.p2align 6
