// The functions of `src/internal/vg_p384_sqr8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sqr8_ifma:
	vpaddq zmm31, zmm0, zmm0
	vpaddq zmm30, zmm1, zmm1
	vpaddq zmm29, zmm2, zmm2
	vpaddq zmm28, zmm3, zmm3
	vpaddq zmm27, zmm4, zmm4
	vpaddq zmm26, zmm5, zmm5
	vpaddq zmm25, zmm6, zmm6
	vpbroadcastq zmm24, QWORD PTR [r10+120]
	vpmadd52huq zmm24, zmm0, zmm0
	vpbroadcastq zmm23, QWORD PTR [r10+128]
	vpmadd52huq zmm23, zmm31, zmm1
	vpbroadcastq zmm22, QWORD PTR [r10+136]
	vpmadd52huq zmm22, zmm1, zmm1
	vpmadd52huq zmm22, zmm31, zmm2
	vpbroadcastq zmm21, QWORD PTR [r10+144]
	vpmadd52huq zmm21, zmm30, zmm2
	vpmadd52huq zmm21, zmm31, zmm3
	vpbroadcastq zmm20, QWORD PTR [r10+152]
	vpmadd52huq zmm20, zmm2, zmm2
	vpmadd52huq zmm20, zmm30, zmm3
	vpmadd52huq zmm20, zmm31, zmm4
	vpbroadcastq zmm19, QWORD PTR [r10+160]
	vpmadd52huq zmm19, zmm29, zmm3
	vpmadd52huq zmm19, zmm30, zmm4
	vpmadd52huq zmm19, zmm31, zmm5
	vpbroadcastq zmm18, QWORD PTR [r10+168]
	vpmadd52huq zmm18, zmm3, zmm3
	vpmadd52huq zmm18, zmm29, zmm4
	vpmadd52huq zmm18, zmm30, zmm5
	vpmadd52huq zmm18, zmm31, zmm6
	vpbroadcastq zmm17, QWORD PTR [r10+176]
	vpmadd52huq zmm17, zmm28, zmm4
	vpmadd52huq zmm17, zmm29, zmm5
	vpmadd52huq zmm17, zmm30, zmm6
	vpmadd52huq zmm17, zmm31, zmm7
	vpbroadcastq zmm16, QWORD PTR [r10+184]
	vpmadd52huq zmm16, zmm4, zmm4
	vpmadd52huq zmm16, zmm28, zmm5
	vpmadd52huq zmm16, zmm29, zmm6
	vpmadd52huq zmm16, zmm30, zmm7
	vpxorq zmm15, zmm15, zmm15
	vpmadd52huq zmm15, zmm27, zmm5
	vpmadd52huq zmm15, zmm28, zmm6
	vpmadd52huq zmm15, zmm29, zmm7
	vpbroadcastq zmm14, QWORD PTR [r10+192]
	vpsubq zmm15, zmm15, zmm14
	vpxorq zmm14, zmm14, zmm14
	vpmadd52huq zmm14, zmm5, zmm5
	vpmadd52huq zmm14, zmm27, zmm6
	vpmadd52huq zmm14, zmm28, zmm7
	vpbroadcastq zmm13, QWORD PTR [r10+200]
	vpsubq zmm14, zmm14, zmm13
	vpxorq zmm13, zmm13, zmm13
	vpmadd52huq zmm13, zmm26, zmm6
	vpmadd52huq zmm13, zmm27, zmm7
	vpbroadcastq zmm12, QWORD PTR [r10+208]
	vpsubq zmm13, zmm13, zmm12
	vpxorq zmm12, zmm12, zmm12
	vpmadd52huq zmm12, zmm6, zmm6
	vpmadd52huq zmm12, zmm26, zmm7
	vpbroadcastq zmm11, QWORD PTR [r10+216]
	vpsubq zmm12, zmm12, zmm11
	vpxorq zmm11, zmm11, zmm11
	vpmadd52huq zmm11, zmm25, zmm7
	vpbroadcastq zmm10, QWORD PTR [r10+224]
	vpsubq zmm11, zmm11, zmm10
	vpxorq zmm10, zmm10, zmm10
	vpmadd52huq zmm10, zmm7, zmm7
	vpbroadcastq zmm9, QWORD PTR [r10+232]
	vpsubq zmm10, zmm10, zmm9
	vpbroadcastq zmm9, QWORD PTR [r10+248]
	vpmadd52luq zmm9, zmm0, zmm0
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm31, zmm1
	vpsllq zmm24, zmm24, 4
	vpaddq zmm24, zmm8, zmm24
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm1, zmm1
	vpmadd52luq zmm8, zmm31, zmm2
	vpsllq zmm23, zmm23, 4
	vpaddq zmm23, zmm8, zmm23
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm30, zmm2
	vpmadd52luq zmm8, zmm31, zmm3
	vpsllq zmm22, zmm22, 4
	vpaddq zmm22, zmm8, zmm22
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm2, zmm2
	vpmadd52luq zmm8, zmm30, zmm3
	vpmadd52luq zmm8, zmm31, zmm4
	vpsllq zmm21, zmm21, 4
	vpaddq zmm21, zmm8, zmm21
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm29, zmm3
	vpmadd52luq zmm8, zmm30, zmm4
	vpmadd52luq zmm8, zmm31, zmm5
	vpsllq zmm20, zmm20, 4
	vpaddq zmm20, zmm8, zmm20
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm3, zmm3
	vpmadd52luq zmm8, zmm29, zmm4
	vpmadd52luq zmm8, zmm30, zmm5
	vpmadd52luq zmm8, zmm31, zmm6
	vpsllq zmm19, zmm19, 4
	vpaddq zmm19, zmm8, zmm19
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm28, zmm4
	vpmadd52luq zmm8, zmm29, zmm5
	vpmadd52luq zmm8, zmm30, zmm6
	vpmadd52luq zmm8, zmm31, zmm7
	vpsllq zmm31, zmm18, 4
	vpaddq zmm31, zmm8, zmm31
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm4, zmm4
	vpmadd52luq zmm18, zmm28, zmm5
	vpmadd52luq zmm18, zmm29, zmm6
	vpmadd52luq zmm18, zmm30, zmm7
	vpsllq zmm30, zmm17, 4
	vpaddq zmm30, zmm18, zmm30
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm27, zmm5
	vpmadd52luq zmm18, zmm28, zmm6
	vpmadd52luq zmm18, zmm29, zmm7
	vpsllq zmm29, zmm16, 4
	vpaddq zmm29, zmm18, zmm29
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm5, zmm5
	vpmadd52luq zmm18, zmm27, zmm6
	vpmadd52luq zmm18, zmm28, zmm7
	vpsllq zmm28, zmm15, 4
	vpaddq zmm28, zmm18, zmm28
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm26, zmm6
	vpmadd52luq zmm18, zmm27, zmm7
	vpsllq zmm27, zmm14, 4
	vpaddq zmm27, zmm18, zmm27
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm6, zmm6
	vpmadd52luq zmm18, zmm26, zmm7
	vpsllq zmm26, zmm13, 4
	vpaddq zmm26, zmm18, zmm26
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm25, zmm7
	vpsllq zmm25, zmm12, 4
	vpaddq zmm25, zmm18, zmm25
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm7, zmm7
	vpsllq zmm17, zmm11, 4
	vpaddq zmm18, zmm18, zmm17
	vpsllq zmm17, zmm10, 4
	vpbroadcastq zmm16, QWORD PTR [r10+256]
	vpmadd52luq zmm30, zmm18, zmm16
	vpaddq zmm30, zmm30, zmm18
	vpbroadcastq zmm16, QWORD PTR [r10+256]
	vpmadd52luq zmm29, zmm17, zmm16
	vpaddq zmm29, zmm29, zmm17
	vpsraq zmm16, zmm18, 20
	vpsllq zmm16, zmm16, 4
	vpaddq zmm29, zmm29, zmm16
	vpsraq zmm16, zmm17, 20
	vpsllq zmm16, zmm16, 4
	vpaddq zmm28, zmm28, zmm16
	vpaddq zmm31, zmm31, zmm17
	vpaddq zmm31, zmm31, zmm25
	vpsraq zmm16, zmm31, 32
	vpsubq zmm17, zmm25, zmm17
	vpaddq zmm17, zmm16, zmm17
	vpsrlq zmm16, zmm17, 16
	vpaddq zmm30, zmm30, zmm16
	vpaddq zmm16, zmm9, zmm30
	vpsraq zmm15, zmm16, 32
	vpsubq zmm15, zmm15, zmm30
	vpaddq zmm24, zmm24, zmm29
	vpsraq zmm14, zmm24, 32
	vpsubq zmm14, zmm14, zmm29
	vpaddq zmm23, zmm23, zmm28
	vpaddq zmm23, zmm23, zmm30
	vpsraq zmm13, zmm23, 32
	vpsubq zmm30, zmm30, zmm28
	vpaddq zmm30, zmm13, zmm30
	vpaddq zmm22, zmm22, zmm27
	vpaddq zmm22, zmm22, zmm29
	vpsraq zmm13, zmm22, 32
	vpsubq zmm29, zmm29, zmm27
	vpaddq zmm29, zmm13, zmm29
	vpaddq zmm21, zmm21, zmm26
	vpaddq zmm21, zmm21, zmm28
	vpsraq zmm13, zmm21, 32
	vpsubq zmm28, zmm28, zmm26
	vpaddq zmm28, zmm13, zmm28
	vpaddq zmm20, zmm20, zmm25
	vpaddq zmm20, zmm20, zmm27
	vpsraq zmm13, zmm20, 32
	vpsubq zmm27, zmm27, zmm25
	vpaddq zmm27, zmm13, zmm27
	vpaddq zmm25, zmm19, zmm18
	vpaddq zmm25, zmm25, zmm26
	vpsraq zmm19, zmm25, 32
	vpsubq zmm26, zmm26, zmm18
	vpaddq zmm26, zmm19, zmm26
	vpbroadcastq zmm19, QWORD PTR [r10+264]
	vpandq zmm19, zmm16, zmm19
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+272]
	vpshufb zmm18, zmm15, zmm18
	vpaddq zmm0, zmm19, zmm18
	vpbroadcastq zmm19, QWORD PTR [r10+264]
	vpandq zmm19, zmm24, zmm19
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+272]
	vpshufb zmm24, zmm14, zmm24
	vpaddq zmm24, zmm19, zmm24
	vpsrlq zmm19, zmm15, 16
	vpaddq zmm1, zmm24, zmm19
	vpbroadcastq zmm24, QWORD PTR [r10+264]
	vpandq zmm24, zmm23, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+272]
	vpshufb zmm23, zmm30, zmm23
	vpaddq zmm24, zmm24, zmm23
	vpsrlq zmm23, zmm14, 16
	vpaddq zmm2, zmm24, zmm23
	vpbroadcastq zmm24, QWORD PTR [r10+264]
	vpandq zmm24, zmm22, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+272]
	vpshufb zmm23, zmm29, zmm23
	vpaddq zmm24, zmm24, zmm23
	vpsrlq zmm30, zmm30, 16
	vpaddq zmm3, zmm24, zmm30
	vpbroadcastq zmm30, QWORD PTR [r10+264]
	vpandq zmm30, zmm21, zmm30
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+272]
	vpshufb zmm24, zmm28, zmm24
	vpaddq zmm30, zmm30, zmm24
	vpsrlq zmm29, zmm29, 16
	vpaddq zmm4, zmm30, zmm29
	vpbroadcastq zmm30, QWORD PTR [r10+264]
	vpandq zmm30, zmm20, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+272]
	vpshufb zmm29, zmm27, zmm29
	vpaddq zmm30, zmm30, zmm29
	vpsrlq zmm29, zmm28, 16
	vpaddq zmm5, zmm30, zmm29
	vpbroadcastq zmm30, QWORD PTR [r10+264]
	vpandq zmm30, zmm25, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+272]
	vpshufb zmm29, zmm26, zmm29
	vpaddq zmm30, zmm30, zmm29
	vpsrlq zmm29, zmm27, 16
	vpaddq zmm6, zmm30, zmm29
	vpbroadcastq zmm30, QWORD PTR [r10+264]
	vpandq zmm30, zmm31, zmm30
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+272]
	vpshufb zmm31, zmm17, zmm31
	vpaddq zmm31, zmm30, zmm31
	vpsrlq zmm30, zmm26, 16
	vpaddq zmm7, zmm31, zmm30
	ret
	.p2align 6
