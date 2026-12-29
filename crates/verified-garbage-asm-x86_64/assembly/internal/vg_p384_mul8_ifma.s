// The functions of `src/internal/vg_p384_mul8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul8_ifma:
	vpbroadcastq zmm31, QWORD PTR [r10]
	vpmadd52huq zmm31, zmm0, zmm8
	vpbroadcastq zmm30, QWORD PTR [r10+8]
	vpmadd52huq zmm30, zmm1, zmm8
	vpmadd52huq zmm30, zmm0, zmm9
	vpbroadcastq zmm29, QWORD PTR [r10+16]
	vpmadd52huq zmm29, zmm2, zmm8
	vpmadd52huq zmm29, zmm1, zmm9
	vpmadd52huq zmm29, zmm0, zmm10
	vpbroadcastq zmm28, QWORD PTR [r10+24]
	vpmadd52huq zmm28, zmm3, zmm8
	vpmadd52huq zmm28, zmm2, zmm9
	vpmadd52huq zmm28, zmm1, zmm10
	vpmadd52huq zmm28, zmm0, zmm11
	vpbroadcastq zmm27, QWORD PTR [r10+32]
	vpmadd52huq zmm27, zmm4, zmm8
	vpmadd52huq zmm27, zmm3, zmm9
	vpmadd52huq zmm27, zmm2, zmm10
	vpmadd52huq zmm27, zmm1, zmm11
	vpmadd52huq zmm27, zmm0, zmm12
	vpbroadcastq zmm26, QWORD PTR [r10+40]
	vpmadd52huq zmm26, zmm5, zmm8
	vpmadd52huq zmm26, zmm4, zmm9
	vpmadd52huq zmm26, zmm3, zmm10
	vpmadd52huq zmm26, zmm2, zmm11
	vpmadd52huq zmm26, zmm1, zmm12
	vpmadd52huq zmm26, zmm0, zmm13
	vpbroadcastq zmm25, QWORD PTR [r10+48]
	vpmadd52huq zmm25, zmm6, zmm8
	vpmadd52huq zmm25, zmm5, zmm9
	vpmadd52huq zmm25, zmm4, zmm10
	vpmadd52huq zmm25, zmm3, zmm11
	vpmadd52huq zmm25, zmm2, zmm12
	vpmadd52huq zmm25, zmm1, zmm13
	vpmadd52huq zmm25, zmm0, zmm14
	vpbroadcastq zmm24, QWORD PTR [r10+56]
	vpmadd52huq zmm24, zmm7, zmm8
	vpmadd52huq zmm24, zmm6, zmm9
	vpmadd52huq zmm24, zmm5, zmm10
	vpmadd52huq zmm24, zmm4, zmm11
	vpmadd52huq zmm24, zmm3, zmm12
	vpmadd52huq zmm24, zmm2, zmm13
	vpmadd52huq zmm24, zmm1, zmm14
	vpmadd52huq zmm24, zmm0, zmm15
	vpbroadcastq zmm23, QWORD PTR [r10+64]
	vpmadd52huq zmm23, zmm7, zmm9
	vpmadd52huq zmm23, zmm6, zmm10
	vpmadd52huq zmm23, zmm5, zmm11
	vpmadd52huq zmm23, zmm4, zmm12
	vpmadd52huq zmm23, zmm3, zmm13
	vpmadd52huq zmm23, zmm2, zmm14
	vpmadd52huq zmm23, zmm1, zmm15
	vpxorq zmm22, zmm22, zmm22
	vpmadd52huq zmm22, zmm7, zmm10
	vpmadd52huq zmm22, zmm6, zmm11
	vpmadd52huq zmm22, zmm5, zmm12
	vpmadd52huq zmm22, zmm4, zmm13
	vpmadd52huq zmm22, zmm3, zmm14
	vpmadd52huq zmm22, zmm2, zmm15
	vpbroadcastq zmm21, QWORD PTR [r10+72]
	vpsubq zmm22, zmm22, zmm21
	vpxorq zmm21, zmm21, zmm21
	vpmadd52huq zmm21, zmm7, zmm11
	vpmadd52huq zmm21, zmm6, zmm12
	vpmadd52huq zmm21, zmm5, zmm13
	vpmadd52huq zmm21, zmm4, zmm14
	vpmadd52huq zmm21, zmm3, zmm15
	vpbroadcastq zmm20, QWORD PTR [r10+80]
	vpsubq zmm21, zmm21, zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm7, zmm12
	vpmadd52huq zmm20, zmm6, zmm13
	vpmadd52huq zmm20, zmm5, zmm14
	vpmadd52huq zmm20, zmm4, zmm15
	vpbroadcastq zmm19, QWORD PTR [r10+88]
	vpsubq zmm20, zmm20, zmm19
	vpxorq zmm19, zmm19, zmm19
	vpmadd52huq zmm19, zmm7, zmm13
	vpmadd52huq zmm19, zmm6, zmm14
	vpmadd52huq zmm19, zmm5, zmm15
	vpbroadcastq zmm18, QWORD PTR [r10+96]
	vpsubq zmm19, zmm19, zmm18
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm7, zmm14
	vpmadd52huq zmm18, zmm6, zmm15
	vpbroadcastq zmm17, QWORD PTR [r10+104]
	vpsubq zmm18, zmm18, zmm17
	vpxorq zmm17, zmm17, zmm17
	vpmadd52huq zmm17, zmm7, zmm15
	vpbroadcastq zmm16, QWORD PTR [r10+112]
	vpsubq zmm17, zmm17, zmm16
	vpbroadcastq zmm16, QWORD PTR [r10+240]
	vpmadd52luq zmm16, zmm0, zmm8
	vmovdqu64 ZMMWORD PTR [rdi+6720], zmm16
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm1, zmm8
	vpmadd52luq zmm16, zmm0, zmm9
	vpsllq zmm31, zmm31, 4
	vpaddq zmm31, zmm16, zmm31
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm2, zmm8
	vpmadd52luq zmm16, zmm1, zmm9
	vpmadd52luq zmm16, zmm0, zmm10
	vpsllq zmm30, zmm30, 4
	vpaddq zmm30, zmm16, zmm30
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm3, zmm8
	vpmadd52luq zmm16, zmm2, zmm9
	vpmadd52luq zmm16, zmm1, zmm10
	vpmadd52luq zmm16, zmm0, zmm11
	vpsllq zmm29, zmm29, 4
	vpaddq zmm29, zmm16, zmm29
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm4, zmm8
	vpmadd52luq zmm16, zmm3, zmm9
	vpmadd52luq zmm16, zmm2, zmm10
	vpmadd52luq zmm16, zmm1, zmm11
	vpmadd52luq zmm16, zmm0, zmm12
	vpsllq zmm28, zmm28, 4
	vpaddq zmm28, zmm16, zmm28
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm5, zmm8
	vpmadd52luq zmm16, zmm4, zmm9
	vpmadd52luq zmm16, zmm3, zmm10
	vpmadd52luq zmm16, zmm2, zmm11
	vpmadd52luq zmm16, zmm1, zmm12
	vpmadd52luq zmm16, zmm0, zmm13
	vpsllq zmm27, zmm27, 4
	vpaddq zmm27, zmm16, zmm27
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm6, zmm8
	vpmadd52luq zmm16, zmm5, zmm9
	vpmadd52luq zmm16, zmm4, zmm10
	vpmadd52luq zmm16, zmm3, zmm11
	vpmadd52luq zmm16, zmm2, zmm12
	vpmadd52luq zmm16, zmm1, zmm13
	vpmadd52luq zmm16, zmm0, zmm14
	vpsllq zmm26, zmm26, 4
	vpaddq zmm26, zmm16, zmm26
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm8
	vpmadd52luq zmm16, zmm6, zmm9
	vpmadd52luq zmm16, zmm5, zmm10
	vpmadd52luq zmm16, zmm4, zmm11
	vpmadd52luq zmm16, zmm3, zmm12
	vpmadd52luq zmm16, zmm2, zmm13
	vpmadd52luq zmm16, zmm1, zmm14
	vpmadd52luq zmm16, zmm0, zmm15
	vpsllq zmm25, zmm25, 4
	vpaddq zmm25, zmm16, zmm25
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm9
	vpmadd52luq zmm16, zmm6, zmm10
	vpmadd52luq zmm16, zmm5, zmm11
	vpmadd52luq zmm16, zmm4, zmm12
	vpmadd52luq zmm16, zmm3, zmm13
	vpmadd52luq zmm16, zmm2, zmm14
	vpmadd52luq zmm16, zmm1, zmm15
	vpsllq zmm24, zmm24, 4
	vpaddq zmm24, zmm16, zmm24
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm10
	vpmadd52luq zmm16, zmm6, zmm11
	vpmadd52luq zmm16, zmm5, zmm12
	vpmadd52luq zmm16, zmm4, zmm13
	vpmadd52luq zmm16, zmm3, zmm14
	vpmadd52luq zmm16, zmm2, zmm15
	vpsllq zmm23, zmm23, 4
	vpaddq zmm23, zmm16, zmm23
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm11
	vpmadd52luq zmm16, zmm6, zmm12
	vpmadd52luq zmm16, zmm5, zmm13
	vpmadd52luq zmm16, zmm4, zmm14
	vpmadd52luq zmm16, zmm3, zmm15
	vpsllq zmm22, zmm22, 4
	vpaddq zmm22, zmm16, zmm22
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm12
	vpmadd52luq zmm16, zmm6, zmm13
	vpmadd52luq zmm16, zmm5, zmm14
	vpmadd52luq zmm16, zmm4, zmm15
	vpsllq zmm21, zmm21, 4
	vpaddq zmm21, zmm16, zmm21
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm13
	vpmadd52luq zmm16, zmm6, zmm14
	vpmadd52luq zmm16, zmm5, zmm15
	vpsllq zmm20, zmm20, 4
	vpaddq zmm20, zmm16, zmm20
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm14
	vpmadd52luq zmm16, zmm6, zmm15
	vpsllq zmm19, zmm19, 4
	vpaddq zmm19, zmm16, zmm19
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm15
	vpsllq zmm18, zmm18, 4
	vpaddq zmm18, zmm16, zmm18
	vpsllq zmm17, zmm17, 4
	vpbroadcastq zmm16, QWORD PTR [r10+256]
	vpmadd52luq zmm24, zmm18, zmm16
	vpaddq zmm24, zmm24, zmm18
	vpbroadcastq zmm16, QWORD PTR [r10+256]
	vpmadd52luq zmm23, zmm17, zmm16
	vpaddq zmm23, zmm23, zmm17
	vpsraq zmm16, zmm18, 20
	vpsllq zmm16, zmm16, 4
	vpaddq zmm23, zmm23, zmm16
	vpsraq zmm16, zmm17, 20
	vpsllq zmm16, zmm16, 4
	vpaddq zmm22, zmm22, zmm16
	vpaddq zmm25, zmm25, zmm17
	vpaddq zmm25, zmm25, zmm19
	vpsraq zmm16, zmm25, 32
	vpsubq zmm17, zmm19, zmm17
	vpaddq zmm17, zmm16, zmm17
	vpsrlq zmm16, zmm17, 16
	vpaddq zmm24, zmm24, zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6720]
	vpaddq zmm16, zmm16, zmm24
	vpsraq zmm15, zmm16, 32
	vpsubq zmm15, zmm15, zmm24
	vpaddq zmm31, zmm31, zmm23
	vpsraq zmm14, zmm31, 32
	vpsubq zmm14, zmm14, zmm23
	vpaddq zmm30, zmm30, zmm22
	vpaddq zmm30, zmm30, zmm24
	vpsraq zmm13, zmm30, 32
	vpsubq zmm24, zmm24, zmm22
	vpaddq zmm24, zmm13, zmm24
	vpaddq zmm29, zmm29, zmm21
	vpaddq zmm29, zmm29, zmm23
	vpsraq zmm13, zmm29, 32
	vpsubq zmm23, zmm23, zmm21
	vpaddq zmm23, zmm13, zmm23
	vpaddq zmm28, zmm28, zmm20
	vpaddq zmm28, zmm28, zmm22
	vpsraq zmm13, zmm28, 32
	vpsubq zmm22, zmm22, zmm20
	vpaddq zmm22, zmm13, zmm22
	vpaddq zmm27, zmm27, zmm19
	vpaddq zmm27, zmm27, zmm21
	vpsraq zmm13, zmm27, 32
	vpsubq zmm21, zmm21, zmm19
	vpaddq zmm21, zmm13, zmm21
	vpaddq zmm26, zmm26, zmm18
	vpaddq zmm26, zmm26, zmm20
	vpsraq zmm19, zmm26, 32
	vpsubq zmm20, zmm20, zmm18
	vpaddq zmm20, zmm19, zmm20
	vpbroadcastq zmm19, QWORD PTR [r10+264]
	vpandq zmm19, zmm16, zmm19
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+272]
	vpshufb zmm18, zmm15, zmm18
	vpaddq zmm0, zmm19, zmm18
	vpbroadcastq zmm19, QWORD PTR [r10+264]
	vpandq zmm19, zmm31, zmm19
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+272]
	vpshufb zmm31, zmm14, zmm31
	vpaddq zmm31, zmm19, zmm31
	vpsrlq zmm19, zmm15, 16
	vpaddq zmm1, zmm31, zmm19
	vpbroadcastq zmm31, QWORD PTR [r10+264]
	vpandq zmm31, zmm30, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+272]
	vpshufb zmm30, zmm24, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm14, 16
	vpaddq zmm2, zmm31, zmm30
	vpbroadcastq zmm31, QWORD PTR [r10+264]
	vpandq zmm31, zmm29, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+272]
	vpshufb zmm30, zmm23, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm24, 16
	vpaddq zmm3, zmm31, zmm30
	vpbroadcastq zmm31, QWORD PTR [r10+264]
	vpandq zmm31, zmm28, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+272]
	vpshufb zmm30, zmm22, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm23, 16
	vpaddq zmm4, zmm31, zmm30
	vpbroadcastq zmm31, QWORD PTR [r10+264]
	vpandq zmm31, zmm27, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+272]
	vpshufb zmm30, zmm21, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm22, 16
	vpaddq zmm5, zmm31, zmm30
	vpbroadcastq zmm31, QWORD PTR [r10+264]
	vpandq zmm31, zmm26, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+272]
	vpshufb zmm30, zmm20, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm21, 16
	vpaddq zmm6, zmm31, zmm30
	vpbroadcastq zmm31, QWORD PTR [r10+264]
	vpandq zmm31, zmm25, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+272]
	vpshufb zmm30, zmm17, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm20, 16
	vpaddq zmm7, zmm31, zmm30
	ret
	.p2align 6
