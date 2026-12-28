// The functions of `src/internal/vg_p384_mulni_zmm.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mulni_zmm:
	vinserti64x4 zmm0, zmm0, ymm0, 1
	vinserti64x4 zmm1, zmm1, ymm1, 1
	vinserti64x4 zmm2, zmm2, ymm2, 1
	vinserti64x4 zmm3, zmm3, ymm3, 1
	vinserti64x4 zmm4, zmm4, ymm4, 1
	vinserti64x4 zmm5, zmm5, ymm5, 1
	vinserti64x4 zmm6, zmm6, ymm6, 1
	vinserti64x4 zmm7, zmm7, ymm7, 1
	vinserti64x4 zmm8, zmm8, ymm12, 1
	vinserti64x4 zmm9, zmm9, ymm13, 1
	vinserti64x4 zmm10, zmm10, ymm14, 1
	vinserti64x4 zmm11, zmm11, ymm15, 1
	vpxorq zmm31, zmm31, zmm31
	vpmadd52huq zmm31, zmm0, zmm8
	vpxorq zmm30, zmm30, zmm30
	vpmadd52huq zmm30, zmm1, zmm8
	vpmadd52huq zmm30, zmm0, zmm9
	vpxorq zmm29, zmm29, zmm29
	vpmadd52huq zmm29, zmm2, zmm8
	vpmadd52huq zmm29, zmm1, zmm9
	vpmadd52huq zmm29, zmm0, zmm10
	vpxorq zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm3, zmm8
	vpmadd52huq zmm28, zmm2, zmm9
	vpmadd52huq zmm28, zmm1, zmm10
	vpmadd52huq zmm28, zmm0, zmm11
	vpxorq zmm27, zmm27, zmm27
	vpmadd52huq zmm27, zmm4, zmm8
	vpmadd52huq zmm27, zmm3, zmm9
	vpmadd52huq zmm27, zmm2, zmm10
	vpmadd52huq zmm27, zmm1, zmm11
	vpxorq zmm26, zmm26, zmm26
	vpmadd52huq zmm26, zmm5, zmm8
	vpmadd52huq zmm26, zmm4, zmm9
	vpmadd52huq zmm26, zmm3, zmm10
	vpmadd52huq zmm26, zmm2, zmm11
	vpxorq zmm25, zmm25, zmm25
	vpmadd52huq zmm25, zmm6, zmm8
	vpmadd52huq zmm25, zmm5, zmm9
	vpmadd52huq zmm25, zmm4, zmm10
	vpmadd52huq zmm25, zmm3, zmm11
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm7, zmm8
	vpmadd52huq zmm24, zmm6, zmm9
	vpmadd52huq zmm24, zmm5, zmm10
	vpmadd52huq zmm24, zmm4, zmm11
	vpxorq zmm23, zmm23, zmm23
	vpmadd52huq zmm23, zmm7, zmm9
	vpmadd52huq zmm23, zmm6, zmm10
	vpmadd52huq zmm23, zmm5, zmm11
	vpxorq zmm22, zmm22, zmm22
	vpmadd52huq zmm22, zmm7, zmm10
	vpmadd52huq zmm22, zmm6, zmm11
	vpxorq zmm21, zmm21, zmm21
	vpmadd52huq zmm21, zmm7, zmm11
	vbroadcasti64x4 zmm16, YMMWORD PTR [r10+960]
	vpmadd52luq zmm16, zmm0, zmm8
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+1888]
	vpmadd52luq zmm20, zmm1, zmm8
	vpmadd52luq zmm20, zmm0, zmm9
	vpsllq zmm31, zmm31, 4
	vpaddq zmm17, zmm20, zmm31
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+1920]
	vpmadd52luq zmm31, zmm2, zmm8
	vpmadd52luq zmm31, zmm1, zmm9
	vpmadd52luq zmm31, zmm0, zmm10
	vpsllq zmm30, zmm30, 4
	vpaddq zmm18, zmm31, zmm30
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+1952]
	vpmadd52luq zmm31, zmm3, zmm8
	vpmadd52luq zmm31, zmm2, zmm9
	vpmadd52luq zmm31, zmm1, zmm10
	vpmadd52luq zmm31, zmm0, zmm11
	vpsllq zmm30, zmm29, 4
	vpaddq zmm19, zmm31, zmm30
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+1984]
	vpmadd52luq zmm31, zmm4, zmm8
	vpmadd52luq zmm31, zmm3, zmm9
	vpmadd52luq zmm31, zmm2, zmm10
	vpmadd52luq zmm31, zmm1, zmm11
	vpsllq zmm30, zmm28, 4
	vpaddq zmm20, zmm31, zmm30
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+2016]
	vpmadd52luq zmm31, zmm5, zmm8
	vpmadd52luq zmm31, zmm4, zmm9
	vpmadd52luq zmm31, zmm3, zmm10
	vpmadd52luq zmm31, zmm2, zmm11
	vpsllq zmm30, zmm27, 4
	vpaddq zmm31, zmm31, zmm30
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+2048]
	vpmadd52luq zmm30, zmm6, zmm8
	vpmadd52luq zmm30, zmm5, zmm9
	vpmadd52luq zmm30, zmm4, zmm10
	vpmadd52luq zmm30, zmm3, zmm11
	vpsllq zmm29, zmm26, 4
	vpaddq zmm30, zmm30, zmm29
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+2080]
	vpmadd52luq zmm29, zmm7, zmm8
	vpmadd52luq zmm29, zmm6, zmm9
	vpmadd52luq zmm29, zmm5, zmm10
	vpmadd52luq zmm29, zmm4, zmm11
	vpsllq zmm28, zmm25, 4
	vpaddq zmm29, zmm29, zmm28
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+2112]
	vpmadd52luq zmm28, zmm7, zmm9
	vpmadd52luq zmm28, zmm6, zmm10
	vpmadd52luq zmm28, zmm5, zmm11
	vpsllq zmm27, zmm24, 4
	vpaddq zmm24, zmm28, zmm27
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+2144]
	vpmadd52luq zmm28, zmm7, zmm10
	vpmadd52luq zmm28, zmm6, zmm11
	vpsllq zmm27, zmm23, 4
	vpaddq zmm25, zmm28, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpmadd52luq zmm28, zmm7, zmm11
	vpsllq zmm27, zmm22, 4
	vpaddq zmm28, zmm28, zmm27
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+2176]
	vpsubq zmm26, zmm28, zmm27
	vpsllq zmm28, zmm21, 4
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+2208]
	vpsubq zmm27, zmm28, zmm27
	vmovdqa64 zmm21, zmm31
	vmovdqa64 zmm22, zmm30
	vmovdqa64 zmm23, zmm29
	vextracti64x4 ymm0, zmm16, 1
	vextracti64x4 ymm1, zmm17, 1
	vextracti64x4 ymm2, zmm18, 1
	vextracti64x4 ymm3, zmm19, 1
	vextracti64x4 ymm4, zmm20, 1
	vextracti64x4 ymm5, zmm21, 1
	vextracti64x4 ymm6, zmm22, 1
	vextracti64x4 ymm7, zmm23, 1
	vextracti64x4 ymm8, zmm24, 1
	vextracti64x4 ymm9, zmm25, 1
	vextracti64x4 ymm10, zmm26, 1
	vextracti64x4 ymm11, zmm27, 1
	vpaddq ymm31, ymm20, ymm0
	vpaddq ymm30, ymm21, ymm1
	vpaddq ymm29, ymm22, ymm2
	vpaddq ymm28, ymm23, ymm3
	vpaddq ymm24, ymm24, ymm4
	vpaddq ymm25, ymm25, ymm5
	vpaddq ymm26, ymm26, ymm6
	vpaddq ymm27, ymm27, ymm7
	vmovdqu64 ymm23, YMMWORD PTR [r10+2240]
	vpsubq ymm23, ymm8, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+2272]
	vpsubq ymm22, ymm9, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10+2304]
	vpsubq ymm21, ymm10, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+2336]
	vpsubq ymm20, ymm11, ymm20
	vpmadd52luq ymm24, ymm21, YMMWORD PTR [r10+1024]
	vpaddq ymm24, ymm24, ymm21
	vpmadd52luq ymm25, ymm20, YMMWORD PTR [r10+1024]
	vpaddq ymm25, ymm25, ymm20
	vpsraq ymm15, ymm21, 20
	vpsllq ymm15, ymm15, 4
	vpaddq ymm25, ymm25, ymm15
	vpsraq ymm15, ymm20, 20
	vpsllq ymm15, ymm15, 4
	vpaddq ymm26, ymm26, ymm15
	vpaddq ymm28, ymm28, ymm20
	vpaddq ymm28, ymm28, ymm22
	vpsraq ymm15, ymm28, 32
	vpsubq ymm20, ymm22, ymm20
	vpaddq ymm20, ymm15, ymm20
	vpsrlq ymm15, ymm20, 16
	vpaddq ymm24, ymm24, ymm15
	vpaddq ymm16, ymm16, ymm24
	vpsraq ymm15, ymm16, 32
	vpsubq ymm15, ymm15, ymm24
	vpaddq ymm17, ymm17, ymm25
	vpsraq ymm14, ymm17, 32
	vpsubq ymm14, ymm14, ymm25
	vpaddq ymm18, ymm18, ymm26
	vpaddq ymm18, ymm18, ymm24
	vpsraq ymm13, ymm18, 32
	vpsubq ymm24, ymm24, ymm26
	vpaddq ymm24, ymm13, ymm24
	vpaddq ymm19, ymm19, ymm27
	vpaddq ymm19, ymm19, ymm25
	vpsraq ymm13, ymm19, 32
	vpsubq ymm25, ymm25, ymm27
	vpaddq ymm25, ymm13, ymm25
	vpaddq ymm31, ymm31, ymm23
	vpaddq ymm31, ymm31, ymm26
	vpsraq ymm13, ymm31, 32
	vpsubq ymm26, ymm26, ymm23
	vpaddq ymm26, ymm13, ymm26
	vpaddq ymm30, ymm30, ymm22
	vpaddq ymm30, ymm30, ymm27
	vpsraq ymm13, ymm30, 32
	vpsubq ymm27, ymm27, ymm22
	vpaddq ymm27, ymm13, ymm27
	vpaddq ymm29, ymm29, ymm21
	vpaddq ymm29, ymm29, ymm23
	vpsraq ymm22, ymm29, 32
	vpsubq ymm23, ymm23, ymm21
	vpaddq ymm23, ymm22, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+1056]
	vpandq ymm22, ymm16, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10+1088]
	vpshufb ymm21, ymm15, ymm21
	vpaddq ymm0, ymm22, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [r10+1056]
	vpandq ymm22, ymm17, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10+1088]
	vpshufb ymm21, ymm14, ymm21
	vpaddq ymm22, ymm22, ymm21
	vpsrlq ymm21, ymm15, 16
	vpaddq ymm1, ymm22, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [r10+1056]
	vpandq ymm22, ymm18, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10+1088]
	vpshufb ymm21, ymm24, ymm21
	vpaddq ymm22, ymm22, ymm21
	vpsrlq ymm21, ymm14, 16
	vpaddq ymm2, ymm22, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [r10+1056]
	vpandq ymm22, ymm19, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10+1088]
	vpshufb ymm21, ymm25, ymm21
	vpaddq ymm22, ymm22, ymm21
	vpsrlq ymm24, ymm24, 16
	vpaddq ymm3, ymm22, ymm24
	vmovdqu64 ymm24, YMMWORD PTR [r10+1056]
	vpandq ymm24, ymm31, ymm24
	vmovdqu64 ymm31, YMMWORD PTR [r10+1088]
	vpshufb ymm31, ymm26, ymm31
	vpaddq ymm31, ymm24, ymm31
	vpsrlq ymm25, ymm25, 16
	vpaddq ymm4, ymm31, ymm25
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm30, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm27, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm26, 16
	vpaddq ymm5, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm29, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm23, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm27, 16
	vpaddq ymm6, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm28, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm20, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm23, 16
	vpaddq ymm7, ymm31, ymm30
	ret
	.p2align 6
