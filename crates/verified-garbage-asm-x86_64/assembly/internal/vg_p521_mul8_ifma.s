// The functions of `src/internal/vg_p521_mul8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul8_ifma:
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10]
	vpaddq zmm31, zmm0, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+32]
	vpaddq zmm30, zmm1, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10]
	vpaddq zmm29, zmm2, zmm29
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+32]
	vpaddq zmm28, zmm3, zmm28
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10]
	vpaddq zmm27, zmm4, zmm27
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10]
	vpaddq zmm26, zmm5, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+32]
	vpaddq zmm25, zmm6, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10]
	vpaddq zmm24, zmm7, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10]
	vpaddq zmm23, zmm8, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+32]
	vpaddq zmm22, zmm9, zmm22
	vbroadcasti64x4 zmm9, YMMWORD PTR [r10]
	vpaddq zmm9, zmm10, zmm9
	vbroadcasti64x4 zmm10, YMMWORD PTR [r10+96]
	vpandq zmm10, zmm31, zmm10
	vbroadcasti64x4 zmm8, YMMWORD PTR [r10+64]
	vpandq zmm8, zmm30, zmm8
	vbroadcasti64x4 zmm7, YMMWORD PTR [r10+96]
	vpandq zmm7, zmm29, zmm7
	vbroadcasti64x4 zmm6, YMMWORD PTR [r10+64]
	vpandq zmm6, zmm28, zmm6
	vbroadcasti64x4 zmm5, YMMWORD PTR [r10+64]
	vpandq zmm5, zmm27, zmm5
	vbroadcasti64x4 zmm4, YMMWORD PTR [r10+96]
	vpandq zmm4, zmm26, zmm4
	vbroadcasti64x4 zmm3, YMMWORD PTR [r10+64]
	vpandq zmm3, zmm25, zmm3
	vbroadcasti64x4 zmm2, YMMWORD PTR [r10+64]
	vpandq zmm2, zmm24, zmm2
	vbroadcasti64x4 zmm1, YMMWORD PTR [r10+96]
	vpandq zmm1, zmm23, zmm1
	vbroadcasti64x4 zmm0, YMMWORD PTR [r10+64]
	vpandq zmm0, zmm22, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+6144], zmm21
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+64]
	vpandq zmm21, zmm9, zmm21
	vpsrlq zmm31, zmm31, 48
	vpsrlq zmm30, zmm30, 47
	vpsrlq zmm29, zmm29, 48
	vpsrlq zmm28, zmm28, 47
	vpsrlq zmm27, zmm27, 47
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 47
	vpsrlq zmm24, zmm24, 47
	vpsrlq zmm23, zmm23, 48
	vpsrlq zmm22, zmm22, 47
	vpsrlq zmm9, zmm9, 47
	vpaddq zmm10, zmm10, zmm9
	vpaddq zmm31, zmm8, zmm31
	vpaddq zmm30, zmm7, zmm30
	vpaddq zmm29, zmm6, zmm29
	vpaddq zmm28, zmm5, zmm28
	vpaddq zmm5, zmm4, zmm27
	vpaddq zmm6, zmm3, zmm26
	vpaddq zmm7, zmm2, zmm25
	vpaddq zmm8, zmm1, zmm24
	vpaddq zmm9, zmm0, zmm23
	vpaddq zmm27, zmm21, zmm22
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10]
	vpaddq zmm26, zmm11, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+32]
	vpaddq zmm25, zmm12, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10]
	vpaddq zmm24, zmm13, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+32]
	vpaddq zmm23, zmm14, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10]
	vpaddq zmm22, zmm15, zmm22
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10]
	vpaddq zmm21, zmm16, zmm21
	vbroadcasti64x4 zmm16, YMMWORD PTR [r10+32]
	vpaddq zmm16, zmm17, zmm16
	vbroadcasti64x4 zmm17, YMMWORD PTR [r10]
	vpaddq zmm17, zmm18, zmm17
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10]
	vpaddq zmm18, zmm19, zmm18
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+32]
	vpaddq zmm19, zmm20, zmm19
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+6144]
	vbroadcasti64x4 zmm15, YMMWORD PTR [r10]
	vpaddq zmm15, zmm20, zmm15
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+96]
	vpandq zmm20, zmm26, zmm20
	vbroadcasti64x4 zmm14, YMMWORD PTR [r10+64]
	vpandq zmm14, zmm25, zmm14
	vbroadcasti64x4 zmm13, YMMWORD PTR [r10+96]
	vpandq zmm13, zmm24, zmm13
	vbroadcasti64x4 zmm12, YMMWORD PTR [r10+64]
	vpandq zmm12, zmm23, zmm12
	vbroadcasti64x4 zmm11, YMMWORD PTR [r10+64]
	vpandq zmm11, zmm22, zmm11
	vbroadcasti64x4 zmm4, YMMWORD PTR [r10+96]
	vpandq zmm4, zmm21, zmm4
	vbroadcasti64x4 zmm3, YMMWORD PTR [r10+64]
	vpandq zmm3, zmm16, zmm3
	vbroadcasti64x4 zmm2, YMMWORD PTR [r10+64]
	vpandq zmm2, zmm17, zmm2
	vbroadcasti64x4 zmm1, YMMWORD PTR [r10+96]
	vpandq zmm1, zmm18, zmm1
	vbroadcasti64x4 zmm0, YMMWORD PTR [r10+64]
	vpandq zmm0, zmm19, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm27
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+64]
	vpandq zmm27, zmm15, zmm27
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 47
	vpsrlq zmm24, zmm24, 48
	vpsrlq zmm23, zmm23, 47
	vpsrlq zmm22, zmm22, 47
	vpsrlq zmm21, zmm21, 48
	vpsrlq zmm16, zmm16, 47
	vpsrlq zmm17, zmm17, 47
	vpsrlq zmm18, zmm18, 48
	vpsrlq zmm19, zmm19, 47
	vpsrlq zmm15, zmm15, 47
	vpaddq zmm20, zmm20, zmm15
	vpaddq zmm26, zmm14, zmm26
	vpaddq zmm13, zmm13, zmm25
	vpaddq zmm14, zmm12, zmm24
	vpaddq zmm15, zmm11, zmm23
	vpaddq zmm25, zmm4, zmm22
	vpaddq zmm24, zmm3, zmm21
	vpaddq zmm23, zmm2, zmm16
	vpaddq zmm22, zmm1, zmm17
	vpaddq zmm21, zmm0, zmm18
	vpaddq zmm27, zmm27, zmm19
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+6208]
	vmovdqa64 zmm0, zmm10
	vmovdqa64 zmm1, zmm31
	vmovdqa64 zmm2, zmm30
	vmovdqa64 zmm3, zmm29
	vmovdqa64 zmm4, zmm28
	vmovdqa64 zmm10, zmm19
	vmovdqa64 zmm11, zmm20
	vmovdqa64 zmm12, zmm26
	vmovdqa64 zmm16, zmm25
	vmovdqa64 zmm17, zmm24
	vmovdqa64 zmm18, zmm23
	vmovdqa64 zmm19, zmm22
	vmovdqa64 zmm20, zmm21
	vmovdqa64 zmm21, zmm27
	vpaddq zmm31, zmm11, zmm11
	vpaddq zmm31, zmm12, zmm12
	vpaddq zmm30, zmm13, zmm13
	vpaddq zmm29, zmm14, zmm14
	vpaddq zmm28, zmm15, zmm15
	vpaddq zmm27, zmm16, zmm16
	vpaddq zmm26, zmm17, zmm17
	vpaddq zmm25, zmm18, zmm18
	vpaddq zmm24, zmm19, zmm19
	vpaddq zmm23, zmm20, zmm20
	vpaddq zmm22, zmm21, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+6144], zmm17
	vpxorq zmm17, zmm17, zmm17
	vpmadd52luq zmm17, zmm0, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm0, zmm11
	vpmadd52luq zmm17, zmm1, zmm22
	vpmadd52huq zmm20, zmm1, zmm22
	vpmadd52luq zmm17, zmm2, zmm23
	vpmadd52huq zmm20, zmm2, zmm23
	vpmadd52luq zmm17, zmm3, zmm24
	vpmadd52huq zmm20, zmm3, zmm24
	vpmadd52luq zmm17, zmm4, zmm25
	vpmadd52huq zmm20, zmm4, zmm25
	vpmadd52luq zmm17, zmm5, zmm26
	vpmadd52huq zmm20, zmm5, zmm26
	vpmadd52luq zmm17, zmm6, zmm27
	vpmadd52huq zmm20, zmm6, zmm27
	vpmadd52luq zmm17, zmm7, zmm28
	vpmadd52huq zmm20, zmm7, zmm28
	vpmadd52luq zmm17, zmm8, zmm29
	vpmadd52huq zmm20, zmm8, zmm29
	vpmadd52luq zmm17, zmm9, zmm30
	vpmadd52huq zmm20, zmm9, zmm30
	vpmadd52luq zmm17, zmm10, zmm31
	vpmadd52huq zmm20, zmm10, zmm31
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm0, zmm12
	vmovdqu64 ZMMWORD PTR [rdi+6272], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm0, zmm12
	vpmadd52luq zmm24, zmm1, zmm11
	vpmadd52huq zmm20, zmm1, zmm11
	vpmadd52luq zmm24, zmm2, zmm21
	vpmadd52huq zmm20, zmm2, zmm21
	vpmadd52luq zmm24, zmm3, zmm23
	vpmadd52huq zmm20, zmm3, zmm23
	vpmadd52luq zmm24, zmm4, zmm19
	vpmadd52huq zmm20, zmm4, zmm19
	vpmadd52luq zmm24, zmm5, zmm18
	vpmadd52huq zmm20, zmm5, zmm18
	vpmadd52luq zmm24, zmm6, zmm26
	vpmadd52huq zmm20, zmm6, zmm26
	vpmadd52luq zmm24, zmm7, zmm16
	vpmadd52huq zmm20, zmm7, zmm16
	vpmadd52luq zmm24, zmm8, zmm15
	vpmadd52huq zmm20, zmm8, zmm15
	vpmadd52luq zmm24, zmm9, zmm29
	vpmadd52huq zmm20, zmm9, zmm29
	vpmadd52luq zmm24, zmm10, zmm13
	vpmadd52huq zmm20, zmm10, zmm13
	vmovdqu64 ZMMWORD PTR [rdi+6336], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52luq zmm20, zmm0, zmm13
	vmovdqu64 ZMMWORD PTR [rdi+6400], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm0, zmm13
	vpmadd52luq zmm20, zmm1, zmm31
	vpmadd52huq zmm24, zmm1, zmm31
	vpmadd52luq zmm20, zmm2, zmm11
	vpmadd52huq zmm24, zmm2, zmm11
	vpmadd52luq zmm20, zmm3, zmm22
	vpmadd52huq zmm24, zmm3, zmm22
	vpmadd52luq zmm20, zmm4, zmm23
	vpmadd52huq zmm24, zmm4, zmm23
	vpmadd52luq zmm20, zmm5, zmm19
	vpmadd52huq zmm24, zmm5, zmm19
	vpmadd52luq zmm20, zmm6, zmm25
	vpmadd52huq zmm24, zmm6, zmm25
	vpmadd52luq zmm20, zmm7, zmm26
	vpmadd52huq zmm24, zmm7, zmm26
	vpmadd52luq zmm20, zmm8, zmm16
	vpmadd52huq zmm24, zmm8, zmm16
	vpmadd52luq zmm20, zmm9, zmm28
	vpmadd52huq zmm24, zmm9, zmm28
	vpmadd52luq zmm20, zmm10, zmm29
	vpmadd52huq zmm24, zmm10, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+6464], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm0, zmm14
	vmovdqu64 ZMMWORD PTR [rdi+6528], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm0, zmm14
	vpmadd52luq zmm24, zmm1, zmm13
	vpmadd52huq zmm20, zmm1, zmm13
	vpmadd52luq zmm24, zmm2, zmm12
	vpmadd52huq zmm20, zmm2, zmm12
	vpmadd52luq zmm24, zmm3, zmm11
	vpmadd52huq zmm20, zmm3, zmm11
	vpmadd52luq zmm24, zmm4, zmm21
	vpmadd52huq zmm20, zmm4, zmm21
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+6208]
	vpmadd52luq zmm24, zmm5, zmm14
	vpmadd52huq zmm20, zmm5, zmm14
	vpmadd52luq zmm24, zmm6, zmm19
	vpmadd52huq zmm20, zmm6, zmm19
	vpmadd52luq zmm24, zmm7, zmm18
	vpmadd52huq zmm20, zmm7, zmm18
	vmovdqu64 ZMMWORD PTR [rdi+6592], zmm17
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+6144]
	vpmadd52luq zmm24, zmm8, zmm17
	vpmadd52huq zmm20, zmm8, zmm17
	vpmadd52luq zmm24, zmm9, zmm16
	vpmadd52huq zmm20, zmm9, zmm16
	vpmadd52luq zmm24, zmm10, zmm15
	vpmadd52huq zmm20, zmm10, zmm15
	vmovdqu64 ZMMWORD PTR [rdi+6656], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52luq zmm20, zmm0, zmm15
	vmovdqu64 ZMMWORD PTR [rdi+6720], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm0, zmm15
	vpmadd52luq zmm20, zmm1, zmm29
	vpmadd52huq zmm24, zmm1, zmm29
	vpmadd52luq zmm20, zmm2, zmm13
	vpmadd52huq zmm24, zmm2, zmm13
	vpmadd52luq zmm20, zmm3, zmm31
	vpmadd52huq zmm24, zmm3, zmm31
	vpmadd52luq zmm20, zmm4, zmm11
	vpmadd52huq zmm24, zmm4, zmm11
	vpmadd52luq zmm20, zmm5, zmm21
	vpmadd52huq zmm24, zmm5, zmm21
	vpmadd52luq zmm20, zmm6, zmm23
	vpmadd52huq zmm24, zmm6, zmm23
	vpmadd52luq zmm20, zmm7, zmm19
	vpmadd52huq zmm24, zmm7, zmm19
	vpmadd52luq zmm20, zmm8, zmm18
	vpmadd52huq zmm24, zmm8, zmm18
	vpmadd52luq zmm20, zmm9, zmm26
	vpmadd52huq zmm24, zmm9, zmm26
	vpmadd52luq zmm20, zmm10, zmm16
	vpmadd52huq zmm24, zmm10, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+6784], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm0, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+6848], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm0, zmm16
	vpmadd52luq zmm24, zmm1, zmm28
	vpmadd52huq zmm20, zmm1, zmm28
	vpmadd52luq zmm24, zmm2, zmm29
	vpmadd52huq zmm20, zmm2, zmm29
	vpmadd52luq zmm24, zmm3, zmm30
	vpmadd52huq zmm20, zmm3, zmm30
	vpmadd52luq zmm24, zmm4, zmm31
	vpmadd52huq zmm20, zmm4, zmm31
	vpmadd52luq zmm24, zmm5, zmm11
	vpmadd52huq zmm20, zmm5, zmm11
	vpmadd52luq zmm24, zmm6, zmm22
	vpmadd52huq zmm20, zmm6, zmm22
	vpmadd52luq zmm24, zmm7, zmm23
	vpmadd52huq zmm20, zmm7, zmm23
	vpmadd52luq zmm24, zmm8, zmm19
	vpmadd52huq zmm20, zmm8, zmm19
	vpmadd52luq zmm24, zmm9, zmm25
	vpmadd52huq zmm20, zmm9, zmm25
	vpmadd52luq zmm24, zmm10, zmm26
	vpmadd52huq zmm20, zmm10, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+6912], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52luq zmm20, zmm0, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+6976], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm0, zmm17
	vpmadd52luq zmm20, zmm1, zmm16
	vpmadd52huq zmm24, zmm1, zmm16
	vpmadd52luq zmm20, zmm2, zmm15
	vpmadd52huq zmm24, zmm2, zmm15
	vpmadd52luq zmm20, zmm3, zmm29
	vpmadd52huq zmm24, zmm3, zmm29
	vpmadd52luq zmm20, zmm4, zmm13
	vpmadd52huq zmm24, zmm4, zmm13
	vpmadd52luq zmm20, zmm5, zmm12
	vpmadd52huq zmm24, zmm5, zmm12
	vpmadd52luq zmm20, zmm6, zmm11
	vpmadd52huq zmm24, zmm6, zmm11
	vpmadd52luq zmm20, zmm7, zmm21
	vpmadd52huq zmm24, zmm7, zmm21
	vpmadd52luq zmm20, zmm8, zmm14
	vpmadd52huq zmm24, zmm8, zmm14
	vpmadd52luq zmm20, zmm9, zmm19
	vpmadd52huq zmm24, zmm9, zmm19
	vpmadd52luq zmm20, zmm10, zmm18
	vpmadd52huq zmm24, zmm10, zmm18
	vpxorq zmm17, zmm17, zmm17
	vpmadd52luq zmm17, zmm0, zmm18
	vmovdqu64 ZMMWORD PTR [rdi+7040], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm0, zmm18
	vpmadd52luq zmm17, zmm1, zmm26
	vpmadd52huq zmm24, zmm1, zmm26
	vpmadd52luq zmm17, zmm2, zmm16
	vpmadd52huq zmm24, zmm2, zmm16
	vpmadd52luq zmm17, zmm3, zmm28
	vpmadd52huq zmm24, zmm3, zmm28
	vpmadd52luq zmm17, zmm4, zmm29
	vpmadd52huq zmm24, zmm4, zmm29
	vpmadd52luq zmm17, zmm5, zmm13
	vpmadd52huq zmm24, zmm5, zmm13
	vpmadd52luq zmm17, zmm6, zmm31
	vpmadd52huq zmm24, zmm6, zmm31
	vpmadd52luq zmm17, zmm7, zmm11
	vpmadd52huq zmm24, zmm7, zmm11
	vpmadd52luq zmm17, zmm8, zmm21
	vpmadd52huq zmm24, zmm8, zmm21
	vpmadd52luq zmm17, zmm9, zmm23
	vpmadd52huq zmm24, zmm9, zmm23
	vpmadd52luq zmm17, zmm10, zmm19
	vpmadd52huq zmm24, zmm10, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+7104], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm0, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+7168], zmm17
	vpxorq zmm17, zmm17, zmm17
	vpmadd52huq zmm17, zmm0, zmm19
	vpmadd52luq zmm24, zmm1, zmm25
	vpmadd52huq zmm17, zmm1, zmm25
	vpmadd52luq zmm24, zmm2, zmm26
	vpmadd52huq zmm17, zmm2, zmm26
	vpmadd52luq zmm24, zmm3, zmm27
	vpmadd52huq zmm17, zmm3, zmm27
	vpmadd52luq zmm24, zmm4, zmm28
	vpmadd52huq zmm17, zmm4, zmm28
	vpmadd52luq zmm24, zmm5, zmm29
	vpmadd52huq zmm17, zmm5, zmm29
	vpmadd52luq zmm24, zmm6, zmm30
	vpmadd52huq zmm17, zmm6, zmm30
	vpmadd52luq zmm24, zmm7, zmm31
	vpmadd52huq zmm17, zmm7, zmm31
	vpmadd52luq zmm24, zmm8, zmm11
	vpmadd52huq zmm17, zmm8, zmm11
	vpmadd52luq zmm24, zmm9, zmm22
	vpmadd52huq zmm17, zmm9, zmm22
	vpmadd52luq zmm24, zmm10, zmm23
	vpmadd52huq zmm17, zmm10, zmm23
	vpxorq zmm30, zmm30, zmm30
	vpmadd52luq zmm30, zmm0, zmm14
	vpxorq zmm27, zmm27, zmm27
	vpmadd52huq zmm27, zmm0, zmm14
	vpmadd52luq zmm30, zmm1, zmm19
	vpmadd52huq zmm27, zmm1, zmm19
	vpmadd52luq zmm30, zmm2, zmm18
	vpmadd52huq zmm27, zmm2, zmm18
	vpmadd52luq zmm30, zmm3, zmm26
	vpmadd52huq zmm27, zmm3, zmm26
	vpmadd52luq zmm30, zmm4, zmm16
	vpmadd52huq zmm27, zmm4, zmm16
	vpmadd52luq zmm30, zmm5, zmm15
	vpmadd52huq zmm27, zmm5, zmm15
	vpmadd52luq zmm30, zmm6, zmm29
	vpmadd52huq zmm27, zmm6, zmm29
	vpmadd52luq zmm30, zmm7, zmm13
	vpmadd52huq zmm27, zmm7, zmm13
	vpmadd52luq zmm30, zmm8, zmm12
	vpmadd52huq zmm27, zmm8, zmm12
	vpmadd52luq zmm30, zmm9, zmm11
	vpmadd52huq zmm27, zmm9, zmm11
	vpmadd52luq zmm30, zmm10, zmm21
	vpmadd52huq zmm27, zmm10, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpmadd52luq zmm22, zmm0, zmm21
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm0, zmm21
	vpmadd52luq zmm22, zmm1, zmm23
	vpmadd52huq zmm18, zmm1, zmm23
	vpmadd52luq zmm22, zmm2, zmm19
	vpmadd52huq zmm18, zmm2, zmm19
	vpmadd52luq zmm22, zmm3, zmm25
	vpmadd52huq zmm18, zmm3, zmm25
	vpmadd52luq zmm22, zmm4, zmm26
	vpmadd52huq zmm18, zmm4, zmm26
	vpmadd52luq zmm22, zmm5, zmm16
	vpmadd52huq zmm18, zmm5, zmm16
	vpmadd52luq zmm22, zmm6, zmm28
	vpmadd52huq zmm18, zmm6, zmm28
	vpmadd52luq zmm22, zmm7, zmm29
	vpmadd52huq zmm18, zmm7, zmm29
	vpmadd52luq zmm22, zmm8, zmm13
	vpmadd52huq zmm18, zmm8, zmm13
	vpmadd52luq zmm22, zmm9, zmm31
	vpmadd52huq zmm18, zmm9, zmm31
	vpmadd52luq zmm22, zmm10, zmm11
	vpmadd52huq zmm18, zmm10, zmm11
	vpsllq zmm31, zmm18, 5
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+6592]
	vpaddq zmm0, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6272]
	vpsllq zmm31, zmm31, 4
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+6400]
	vpaddq zmm1, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6336]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+6528]
	vpaddq zmm2, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6464]
	vpsllq zmm31, zmm31, 4
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+6720]
	vpaddq zmm3, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6656]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+6848]
	vpaddq zmm4, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6784]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+6976]
	vpaddq zmm5, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6912]
	vpsllq zmm31, zmm31, 4
	vpaddq zmm6, zmm20, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+7040]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+7168]
	vpaddq zmm7, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+7104]
	vpsllq zmm31, zmm31, 5
	vpaddq zmm8, zmm24, zmm31
	vpsllq zmm31, zmm17, 4
	vpaddq zmm9, zmm30, zmm31
	vpsllq zmm31, zmm27, 5
	vpaddq zmm10, zmm22, zmm31
	ret
	.p2align 6
