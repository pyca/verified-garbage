// The functions of `src/internal/vg_p521_mulk_ifma_zmm.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mulk_ifma_zmm:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+r10*2]
	vpaddq zmm31, zmm11, zmm31
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+r10*2+64]
	vpaddq zmm30, zmm19, zmm30
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+r10*2+128]
	vpaddq zmm29, zmm16, zmm29
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+r10*2+192]
	vpaddq zmm28, zmm13, zmm28
	vmovdqu64 zmm27, ZMMWORD PTR [rdi+r10*2+256]
	vpaddq zmm27, zmm21, zmm27
	vmovdqu64 zmm26, ZMMWORD PTR [rdi+r10*2+320]
	vpaddq zmm26, zmm18, zmm26
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+r10*2+256]
	vpaddq zmm25, zmm15, zmm25
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+r10*2+384]
	vpaddq zmm24, zmm12, zmm24
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+r10*2+448]
	vpaddq zmm23, zmm20, zmm23
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+r10*2+512]
	vpaddq zmm22, zmm17, zmm22
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+r10*2+576]
	vpaddq zmm21, zmm14, zmm21
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+640]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+r10*2+640]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+r10*2+640]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+r10*2+704]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+r10*2+704]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+r10*2+704]
	vpaddq zmm14, zmm3, zmm3
	vpaddq zmm13, zmm1, zmm1
	vpaddq zmm12, zmm14, zmm13
	vpsubq zmm11, zmm27, zmm21
	vpmadd52luq zmm20, zmm12, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+9472], zmm13
	vpxorq zmm13, zmm13, zmm13
	vpmadd52huq zmm13, zmm12, zmm11
	vpmadd52luq zmm19, zmm12, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+9536], zmm21
	vpxorq zmm21, zmm21, zmm21
	vpmadd52huq zmm21, zmm12, zmm26
	vpaddq zmm12, zmm9, zmm5
	vmovdqu64 ZMMWORD PTR [rdi+9600], zmm3
	vpsubq zmm3, zmm31, zmm28
	vpmadd52luq zmm15, zmm12, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+9664], zmm2
	vpxorq zmm2, zmm2, zmm2
	vpmadd52huq zmm2, zmm12, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+9728], zmm12
	vpaddq zmm12, zmm6, zmm6
	vmovdqu64 ZMMWORD PTR [rdi+9792], zmm6
	vpaddq zmm6, zmm8, zmm12
	vmovdqu64 ZMMWORD PTR [rdi+9856], zmm25
	vpsubq zmm25, zmm28, zmm22
	vpmadd52luq zmm19, zmm6, zmm25
	vpmadd52huq zmm21, zmm6, zmm25
	vpmadd52luq zmm18, zmm6, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+9920], zmm28
	vpxorq zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm6, zmm11
	vpaddq zmm1, zmm1, zmm8
	vpmadd52luq zmm16, zmm1, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+9984], zmm6
	vpxorq zmm6, zmm6, zmm6
	vpmadd52huq zmm6, zmm1, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+10048], zmm22
	vpsubq zmm22, zmm30, zmm27
	vpmadd52luq zmm15, zmm1, zmm22
	vpmadd52huq zmm2, zmm1, zmm22
	vpaddq zmm9, zmm9, zmm9
	vmovdqu64 ZMMWORD PTR [rdi+10112], zmm27
	vpaddq zmm27, zmm0, zmm9
	vpmadd52luq zmm20, zmm27, zmm25
	vpmadd52huq zmm13, zmm27, zmm25
	vpmadd52luq zmm19, zmm27, zmm11
	vpmadd52huq zmm21, zmm27, zmm11
	vpmadd52luq zmm18, zmm27, zmm26
	vpmadd52huq zmm28, zmm27, zmm26
	vpaddq zmm27, zmm4, zmm0
	vpmadd52luq zmm17, zmm27, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+10176], zmm1
	vpxorq zmm1, zmm1, zmm1
	vpmadd52huq zmm1, zmm27, zmm3
	vpmadd52luq zmm16, zmm27, zmm22
	vpmadd52huq zmm6, zmm27, zmm22
	vpsubq zmm3, zmm29, zmm26
	vpmadd52luq zmm15, zmm27, zmm3
	vpmadd52huq zmm2, zmm27, zmm3
	vpaddq zmm4, zmm4, zmm4
	vmovdqu64 ZMMWORD PTR [rdi+10240], zmm27
	vpaddq zmm27, zmm12, zmm4
	vpmadd52luq zmm20, zmm27, zmm26
	vpmadd52huq zmm13, zmm27, zmm26
	vpaddq zmm27, zmm7, zmm14
	vpmadd52luq zmm17, zmm27, zmm22
	vpmadd52huq zmm1, zmm27, zmm22
	vpmadd52luq zmm16, zmm27, zmm3
	vpmadd52huq zmm6, zmm27, zmm3
	vpaddq zmm22, zmm5, zmm14
	vpmadd52luq zmm18, zmm22, zmm25
	vpmadd52huq zmm28, zmm22, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+10304], zmm9
	vpaddq zmm9, zmm10, zmm12
	vpmadd52luq zmm17, zmm9, zmm3
	vpmadd52huq zmm1, zmm9, zmm3
	vpsubq zmm3, zmm29, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+10368], zmm29
	vpsubq zmm29, zmm3, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+10432], zmm26
	vmovdqa64 zmm26, zmm20
	vpmadd52luq zmm26, zmm12, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+10496], zmm9
	vmovdqa64 zmm9, zmm13
	vpmadd52huq zmm9, zmm12, zmm29
	vpsubq zmm12, zmm30, zmm24
	vpsubq zmm11, zmm12, zmm11
	vpmadd52luq zmm26, zmm14, zmm11
	vpmadd52huq zmm9, zmm14, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+10560], zmm30
	vmovdqa64 zmm30, zmm19
	vpmadd52luq zmm30, zmm14, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+10624], zmm27
	vmovdqa64 zmm27, zmm21
	vpmadd52huq zmm27, zmm14, zmm29
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+9856]
	vmovdqu64 ZMMWORD PTR [rdi+10688], zmm4
	vpsubq zmm4, zmm31, zmm14
	vpsubq zmm25, zmm4, zmm25
	vpmadd52luq zmm26, zmm0, zmm25
	vpmadd52huq zmm9, zmm0, zmm25
	vpmadd52luq zmm30, zmm0, zmm11
	vpmadd52huq zmm27, zmm0, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+10752], zmm31
	vmovdqa64 zmm31, zmm18
	vpmadd52luq zmm31, zmm0, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+10816], zmm22
	vmovdqa64 zmm22, zmm28
	vpmadd52huq zmm22, zmm0, zmm29
	vpmadd52luq zmm30, zmm8, zmm25
	vpmadd52huq zmm27, zmm8, zmm25
	vpmadd52luq zmm31, zmm8, zmm11
	vpmadd52huq zmm22, zmm8, zmm11
	vpmadd52luq zmm31, zmm5, zmm25
	vpmadd52huq zmm22, zmm5, zmm25
	vpsubq zmm29, zmm17, zmm26
	vpsubq zmm25, zmm1, zmm9
	vpsubq zmm17, zmm16, zmm30
	vpsubq zmm16, zmm6, zmm27
	vpsubq zmm15, zmm15, zmm31
	vpsubq zmm11, zmm2, zmm22
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+9792]
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+9664]
	vpaddq zmm6, zmm6, zmm2
	vpaddq zmm1, zmm6, zmm6
	vpmadd52luq zmm26, zmm1, zmm23
	vpmadd52huq zmm9, zmm1, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+9792], zmm25
	vpaddq zmm25, zmm2, zmm0
	vpmadd52luq zmm20, zmm25, zmm4
	vpmadd52huq zmm13, zmm25, zmm4
	vpmadd52luq zmm19, zmm25, zmm12
	vpmadd52huq zmm21, zmm25, zmm12
	vpmadd52luq zmm18, zmm25, zmm3
	vpmadd52huq zmm28, zmm25, zmm3
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+9600]
	vpaddq zmm25, zmm25, zmm10
	vmovdqu64 ZMMWORD PTR [rdi+9600], zmm29
	vpaddq zmm29, zmm25, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+10880], zmm6
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+9536]
	vmovdqu64 ZMMWORD PTR [rdi+10944], zmm16
	vpsubq zmm16, zmm24, zmm6
	vpmadd52luq zmm26, zmm29, zmm16
	vpmadd52huq zmm9, zmm29, zmm16
	vpmadd52luq zmm30, zmm29, zmm23
	vpmadd52huq zmm27, zmm29, zmm23
	vpaddq zmm10, zmm10, zmm8
	vpmadd52luq zmm19, zmm10, zmm4
	vpmadd52huq zmm21, zmm10, zmm4
	vpmadd52luq zmm18, zmm10, zmm12
	vpmadd52huq zmm28, zmm10, zmm12
	vpaddq zmm10, zmm7, zmm7
	vpaddq zmm10, zmm0, zmm10
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+10048]
	vmovdqu64 ZMMWORD PTR [rdi+11008], zmm17
	vpsubq zmm17, zmm14, zmm0
	vpmadd52luq zmm26, zmm10, zmm17
	vpmadd52huq zmm9, zmm10, zmm17
	vpmadd52luq zmm30, zmm10, zmm16
	vpmadd52huq zmm27, zmm10, zmm16
	vpmadd52luq zmm31, zmm10, zmm23
	vpmadd52huq zmm22, zmm10, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+11072], zmm25
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+10816]
	vpmadd52luq zmm20, zmm25, zmm12
	vpmadd52huq zmm13, zmm25, zmm12
	vpmadd52luq zmm19, zmm25, zmm3
	vpmadd52huq zmm21, zmm25, zmm3
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+10688]
	vpaddq zmm25, zmm8, zmm25
	vpmadd52luq zmm30, zmm25, zmm17
	vpmadd52huq zmm27, zmm25, zmm17
	vpmadd52luq zmm31, zmm25, zmm16
	vpmadd52huq zmm22, zmm25, zmm16
	vpaddq zmm16, zmm7, zmm5
	vpmadd52luq zmm18, zmm16, zmm4
	vpmadd52huq zmm28, zmm16, zmm4
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+9472]
	vpaddq zmm16, zmm5, zmm16
	vpmadd52luq zmm31, zmm16, zmm17
	vpmadd52huq zmm22, zmm16, zmm17
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+9984]
	vpmadd52luq zmm20, zmm17, zmm3
	vpmadd52huq zmm13, zmm17, zmm3
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+r10*2+768]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+r10*2+768]
	vpsubq zmm18, zmm18, zmm31
	vpsubq zmm28, zmm28, zmm22
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+r10*2+832]
	vpaddq zmm8, zmm18, zmm8
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+10624]
	vpaddq zmm7, zmm18, zmm16
	vpmadd52luq zmm8, zmm7, zmm14
	vpmadd52huq zmm28, zmm7, zmm14
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+10496]
	vpaddq zmm4, zmm5, zmm25
	vpmadd52luq zmm8, zmm4, zmm24
	vpmadd52huq zmm28, zmm4, zmm24
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+10304]
	vpaddq zmm3, zmm2, zmm3
	vpaddq zmm2, zmm3, zmm10
	vpmadd52luq zmm8, zmm2, zmm23
	vpmadd52huq zmm28, zmm2, zmm23
	vpaddq zmm25, zmm25, zmm1
	vmovdqa64 zmm1, zmm30
	vpmadd52luq zmm1, zmm25, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+10304], zmm8
	vmovdqa64 zmm8, zmm27
	vpmadd52huq zmm8, zmm25, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+9664], zmm28
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+9728]
	vmovdqu64 ZMMWORD PTR [rdi+9984], zmm22
	vpaddq zmm22, zmm28, zmm28
	vpaddq zmm22, zmm10, zmm22
	vpmadd52luq zmm1, zmm22, zmm6
	vpmadd52huq zmm8, zmm22, zmm6
	vpaddq zmm28, zmm28, zmm18
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+9920]
	vpmadd52luq zmm15, zmm28, zmm18
	vpmadd52huq zmm11, zmm28, zmm18
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+10176]
	vpaddq zmm5, zmm10, zmm5
	vmovdqu64 ZMMWORD PTR [rdi+10496], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+10112]
	vpmadd52luq zmm15, zmm5, zmm8
	vpmadd52huq zmm11, zmm5, zmm8
	vmovdqu64 ZMMWORD PTR [rdi+10624], zmm1
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+10240]
	vpaddq zmm3, zmm1, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+9728], zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+10432]
	vpmadd52luq zmm15, zmm3, zmm31
	vpmadd52huq zmm11, zmm3, zmm31
	vpsubq zmm30, zmm19, zmm30
	vpsubq zmm27, zmm21, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+9472], zmm15
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+r10*2+832]
	vpaddq zmm15, zmm30, zmm15
	vpmadd52luq zmm15, zmm4, zmm14
	vpmadd52huq zmm27, zmm4, zmm14
	vpmadd52luq zmm15, zmm2, zmm24
	vpmadd52huq zmm27, zmm2, zmm24
	vpaddq zmm30, zmm16, zmm29
	vpmadd52luq zmm15, zmm30, zmm23
	vpmadd52huq zmm27, zmm30, zmm23
	vmovdqa64 zmm29, zmm26
	vpmadd52luq zmm29, zmm22, zmm0
	vmovdqa64 zmm16, zmm9
	vpmadd52huq zmm16, zmm22, zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+11072]
	vpaddq zmm22, zmm22, zmm10
	vpaddq zmm10, zmm22, zmm22
	vpmadd52luq zmm29, zmm10, zmm6
	vpmadd52huq zmm16, zmm10, zmm6
	vpsubq zmm19, zmm12, zmm19
	vpxorq zmm12, zmm12, zmm12
	vpsubq zmm21, zmm12, zmm21
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+11008]
	vpsubq zmm19, zmm19, zmm12
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+10944]
	vpsubq zmm21, zmm21, zmm10
	vpmadd52luq zmm12, zmm5, zmm18
	vpmadd52huq zmm10, zmm5, zmm18
	vpmadd52luq zmm12, zmm3, zmm8
	vpmadd52huq zmm10, zmm3, zmm8
	vpmadd52luq zmm12, zmm7, zmm31
	vpmadd52huq zmm10, zmm7, zmm31
	vpsubq zmm26, zmm20, zmm26
	vpsubq zmm9, zmm13, zmm9
	vmovdqu64 ZMMWORD PTR [rdi+10944], zmm12
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+r10*2+640]
	vpaddq zmm12, zmm26, zmm12
	vpmadd52luq zmm12, zmm2, zmm14
	vpmadd52huq zmm9, zmm2, zmm14
	vpmadd52luq zmm12, zmm30, zmm24
	vpmadd52huq zmm9, zmm30, zmm24
	vpmadd52luq zmm12, zmm25, zmm23
	vpmadd52huq zmm9, zmm25, zmm23
	vmovdqu64 zmm26, ZMMWORD PTR [rdi+10752]
	vpmadd52luq zmm19, zmm22, zmm26
	vpmadd52huq zmm21, zmm22, zmm26
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+10880]
	vpaddq zmm24, zmm24, zmm1
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+10560]
	vpmadd52luq zmm19, zmm24, zmm23
	vpmadd52huq zmm21, zmm24, zmm23
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+10368]
	vpmadd52luq zmm19, zmm28, zmm22
	vpmadd52huq zmm21, zmm28, zmm22
	vpsubq zmm20, zmm17, zmm20
	vpxorq zmm17, zmm17, zmm17
	vpsubq zmm17, zmm17, zmm13
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+9600]
	vpsubq zmm20, zmm20, zmm14
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+9792]
	vpsubq zmm17, zmm17, zmm13
	vpmadd52luq zmm14, zmm3, zmm18
	vpmadd52huq zmm13, zmm3, zmm18
	vpmadd52luq zmm14, zmm7, zmm8
	vpmadd52huq zmm13, zmm7, zmm8
	vpmadd52luq zmm14, zmm4, zmm31
	vpmadd52huq zmm13, zmm4, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+9728]
	vpmadd52luq zmm31, zmm30, zmm0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+9984]
	vpmadd52huq zmm18, zmm30, zmm0
	vpmadd52luq zmm31, zmm25, zmm6
	vpmadd52huq zmm18, zmm25, zmm6
	vpmadd52luq zmm20, zmm24, zmm26
	vpmadd52huq zmm17, zmm24, zmm26
	vpmadd52luq zmm20, zmm28, zmm23
	vpmadd52huq zmm17, zmm28, zmm23
	vpmadd52luq zmm20, zmm5, zmm22
	vpmadd52huq zmm17, zmm5, zmm22
	vpsllq zmm30, zmm27, 5
	vpaddq zmm30, zmm29, zmm30
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+9664]
	vpsllq zmm29, zmm29, 5
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+10624]
	vpaddq zmm29, zmm28, zmm29
	vpsllq zmm28, zmm13, 5
	vpaddq zmm31, zmm31, zmm28
	vpsllq zmm28, zmm10, 5
	vpaddq zmm28, zmm12, zmm28
	vpsllq zmm27, zmm11, 5
	vpaddq zmm27, zmm15, zmm27
	vpsllq zmm26, zmm17, 5
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+10304]
	vpaddq zmm26, zmm25, zmm26
	vpsllq zmm25, zmm21, 5
	vpaddq zmm25, zmm14, zmm25
	vpsllq zmm24, zmm16, 4
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+10944]
	vpaddq zmm24, zmm23, zmm24
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+10496]
	vpsllq zmm23, zmm23, 4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9472]
	vpaddq zmm23, zmm22, zmm23
	vpsllq zmm22, zmm18, 4
	vpaddq zmm22, zmm20, zmm22
	vpsllq zmm21, zmm9, 4
	vpaddq zmm21, zmm19, zmm21
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+896]
	vpandq zmm20, zmm30, zmm20
	vpsrlq zmm19, zmm27, 47
	vpaddq zmm0, zmm20, zmm19
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+896]
	vpandq zmm20, zmm29, zmm20
	vpsrlq zmm19, zmm26, 47
	vpaddq zmm8, zmm20, zmm19
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+896]
	vpandq zmm20, zmm31, zmm20
	vpsrlq zmm19, zmm25, 47
	vpaddq zmm5, zmm20, zmm19
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+896]
	vpandq zmm20, zmm28, zmm20
	vpsrlq zmm19, zmm24, 47
	vpaddq zmm2, zmm20, zmm19
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+320]
	vpandq zmm20, zmm27, zmm20
	vpsrlq zmm27, zmm23, 47
	vpaddq zmm10, zmm20, zmm27
	vmovdqu64 zmm27, ZMMWORD PTR [rdi+r10*2+320]
	vpandq zmm27, zmm26, zmm27
	vpsrlq zmm26, zmm22, 47
	vpaddq zmm7, zmm27, zmm26
	vmovdqu64 zmm27, ZMMWORD PTR [rdi+r10*2+320]
	vpandq zmm27, zmm25, zmm27
	vpsrlq zmm26, zmm21, 47
	vpaddq zmm4, zmm27, zmm26
	vmovdqu64 zmm27, ZMMWORD PTR [rdi+r10*2+320]
	vpandq zmm27, zmm24, zmm27
	vpsrlq zmm30, zmm30, 48
	vpaddq zmm1, zmm27, zmm30
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+r10*2+320]
	vpandq zmm30, zmm23, zmm30
	vpsrlq zmm29, zmm29, 48
	vpaddq zmm9, zmm30, zmm29
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+r10*2+320]
	vpandq zmm30, zmm22, zmm30
	vpsrlq zmm31, zmm31, 48
	vpaddq zmm6, zmm30, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+r10*2+320]
	vpandq zmm31, zmm21, zmm31
	vpsrlq zmm30, zmm28, 48
	vpaddq zmm3, zmm31, zmm30
	ret
	.p2align 6
