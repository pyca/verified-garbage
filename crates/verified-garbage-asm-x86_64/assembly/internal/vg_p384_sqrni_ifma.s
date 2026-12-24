// The functions of `src/internal/vg_p384_sqrni_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sqrni_ifma:
	vpaddq ymm31, ymm0, ymm0
	vpaddq ymm30, ymm1, ymm1
	vpaddq ymm29, ymm2, ymm2
	vpaddq ymm28, ymm3, ymm3
	vpaddq ymm27, ymm4, ymm4
	vpaddq ymm26, ymm5, ymm5
	vpaddq ymm25, ymm6, ymm6
	vmovdqu64 ymm24, YMMWORD PTR [r10+480]
	vpmadd52huq ymm24, ymm0, ymm0
	vmovdqu64 ymm23, YMMWORD PTR [r10+512]
	vpmadd52huq ymm23, ymm31, ymm1
	vmovdqu64 ymm22, YMMWORD PTR [r10+544]
	vpmadd52huq ymm22, ymm1, ymm1
	vpmadd52huq ymm22, ymm31, ymm2
	vmovdqu64 ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm21, ymm30, ymm2
	vpmadd52huq ymm21, ymm31, ymm3
	vmovdqu64 ymm20, YMMWORD PTR [r10+608]
	vpmadd52huq ymm20, ymm2, ymm2
	vpmadd52huq ymm20, ymm30, ymm3
	vpmadd52huq ymm20, ymm31, ymm4
	vmovdqu64 ymm19, YMMWORD PTR [r10+640]
	vpmadd52huq ymm19, ymm29, ymm3
	vpmadd52huq ymm19, ymm30, ymm4
	vpmadd52huq ymm19, ymm31, ymm5
	vmovdqu64 ymm18, YMMWORD PTR [r10+672]
	vpmadd52huq ymm18, ymm3, ymm3
	vpmadd52huq ymm18, ymm29, ymm4
	vpmadd52huq ymm18, ymm30, ymm5
	vpmadd52huq ymm18, ymm31, ymm6
	vmovdqu64 ymm17, YMMWORD PTR [r10+704]
	vpmadd52huq ymm17, ymm28, ymm4
	vpmadd52huq ymm17, ymm29, ymm5
	vpmadd52huq ymm17, ymm30, ymm6
	vpmadd52huq ymm17, ymm31, ymm7
	vmovdqu64 ymm16, YMMWORD PTR [r10+736]
	vpmadd52huq ymm16, ymm4, ymm4
	vpmadd52huq ymm16, ymm28, ymm5
	vpmadd52huq ymm16, ymm29, ymm6
	vpmadd52huq ymm16, ymm30, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm27, ymm5
	vpmadd52huq ymm15, ymm28, ymm6
	vpmadd52huq ymm15, ymm29, ymm7
	vmovdqu64 ymm14, YMMWORD PTR [r10+768]
	vpsubq ymm15, ymm15, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm5, ymm5
	vpmadd52huq ymm14, ymm27, ymm6
	vpmadd52huq ymm14, ymm28, ymm7
	vmovdqu64 ymm13, YMMWORD PTR [r10+800]
	vpsubq ymm14, ymm14, ymm13
	vpxorq ymm13, ymm13, ymm13
	vpmadd52huq ymm13, ymm26, ymm6
	vpmadd52huq ymm13, ymm27, ymm7
	vmovdqu64 ymm12, YMMWORD PTR [r10+832]
	vpsubq ymm13, ymm13, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm12, ymm6, ymm6
	vpmadd52huq ymm12, ymm26, ymm7
	vmovdqu64 ymm11, YMMWORD PTR [r10+864]
	vpsubq ymm12, ymm12, ymm11
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm25, ymm7
	vmovdqu64 ymm10, YMMWORD PTR [r10+896]
	vpsubq ymm11, ymm11, ymm10
	vpxorq ymm10, ymm10, ymm10
	vpmadd52huq ymm10, ymm7, ymm7
	vmovdqu64 ymm9, YMMWORD PTR [r10+928]
	vpsubq ymm10, ymm10, ymm9
	vmovdqu64 ymm9, YMMWORD PTR [r10+992]
	vpmadd52luq ymm9, ymm0, ymm0
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm31, ymm1
	vpsllq ymm24, ymm24, 4
	vpaddq ymm24, ymm8, ymm24
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm1, ymm1
	vpmadd52luq ymm8, ymm31, ymm2
	vpsllq ymm23, ymm23, 4
	vpaddq ymm23, ymm8, ymm23
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm30, ymm2
	vpmadd52luq ymm8, ymm31, ymm3
	vpsllq ymm22, ymm22, 4
	vpaddq ymm22, ymm8, ymm22
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm2, ymm2
	vpmadd52luq ymm8, ymm30, ymm3
	vpmadd52luq ymm8, ymm31, ymm4
	vpsllq ymm21, ymm21, 4
	vpaddq ymm21, ymm8, ymm21
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm29, ymm3
	vpmadd52luq ymm8, ymm30, ymm4
	vpmadd52luq ymm8, ymm31, ymm5
	vpsllq ymm20, ymm20, 4
	vpaddq ymm20, ymm8, ymm20
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm3, ymm3
	vpmadd52luq ymm8, ymm29, ymm4
	vpmadd52luq ymm8, ymm30, ymm5
	vpmadd52luq ymm8, ymm31, ymm6
	vpsllq ymm19, ymm19, 4
	vpaddq ymm19, ymm8, ymm19
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm28, ymm4
	vpmadd52luq ymm8, ymm29, ymm5
	vpmadd52luq ymm8, ymm30, ymm6
	vpmadd52luq ymm8, ymm31, ymm7
	vpsllq ymm31, ymm18, 4
	vpaddq ymm31, ymm8, ymm31
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm4, ymm4
	vpmadd52luq ymm18, ymm28, ymm5
	vpmadd52luq ymm18, ymm29, ymm6
	vpmadd52luq ymm18, ymm30, ymm7
	vpsllq ymm30, ymm17, 4
	vpaddq ymm30, ymm18, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm27, ymm5
	vpmadd52luq ymm18, ymm28, ymm6
	vpmadd52luq ymm18, ymm29, ymm7
	vpsllq ymm29, ymm16, 4
	vpaddq ymm29, ymm18, ymm29
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm5, ymm5
	vpmadd52luq ymm18, ymm27, ymm6
	vpmadd52luq ymm18, ymm28, ymm7
	vpsllq ymm28, ymm15, 4
	vpaddq ymm28, ymm18, ymm28
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm26, ymm6
	vpmadd52luq ymm18, ymm27, ymm7
	vpsllq ymm27, ymm14, 4
	vpaddq ymm27, ymm18, ymm27
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm6, ymm6
	vpmadd52luq ymm18, ymm26, ymm7
	vpsllq ymm26, ymm13, 4
	vpaddq ymm26, ymm18, ymm26
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm25, ymm7
	vpsllq ymm25, ymm12, 4
	vpaddq ymm25, ymm18, ymm25
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm7, ymm7
	vpsllq ymm17, ymm11, 4
	vpaddq ymm18, ymm18, ymm17
	vpsllq ymm17, ymm10, 4
	vpmadd52luq ymm30, ymm18, YMMWORD PTR [r10+1024]
	vpaddq ymm30, ymm30, ymm18
	vpmadd52luq ymm29, ymm17, YMMWORD PTR [r10+1024]
	vpaddq ymm29, ymm29, ymm17
	vpsraq ymm16, ymm18, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm29, ymm29, ymm16
	vpsraq ymm16, ymm17, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm28, ymm28, ymm16
	vpaddq ymm31, ymm31, ymm17
	vpaddq ymm31, ymm31, ymm25
	vpsraq ymm16, ymm31, 32
	vpsubq ymm17, ymm25, ymm17
	vpaddq ymm17, ymm16, ymm17
	vpsrlq ymm16, ymm17, 16
	vpaddq ymm30, ymm30, ymm16
	vpaddq ymm16, ymm9, ymm30
	vpsraq ymm15, ymm16, 32
	vpsubq ymm15, ymm15, ymm30
	vpaddq ymm24, ymm24, ymm29
	vpsraq ymm14, ymm24, 32
	vpsubq ymm14, ymm14, ymm29
	vpaddq ymm23, ymm23, ymm28
	vpaddq ymm23, ymm23, ymm30
	vpsraq ymm13, ymm23, 32
	vpsubq ymm30, ymm30, ymm28
	vpaddq ymm30, ymm13, ymm30
	vpaddq ymm22, ymm22, ymm27
	vpaddq ymm22, ymm22, ymm29
	vpsraq ymm13, ymm22, 32
	vpsubq ymm29, ymm29, ymm27
	vpaddq ymm29, ymm13, ymm29
	vpaddq ymm21, ymm21, ymm26
	vpaddq ymm21, ymm21, ymm28
	vpsraq ymm13, ymm21, 32
	vpsubq ymm28, ymm28, ymm26
	vpaddq ymm28, ymm13, ymm28
	vpaddq ymm20, ymm20, ymm25
	vpaddq ymm20, ymm20, ymm27
	vpsraq ymm13, ymm20, 32
	vpsubq ymm27, ymm27, ymm25
	vpaddq ymm27, ymm13, ymm27
	vpaddq ymm25, ymm19, ymm18
	vpaddq ymm25, ymm25, ymm26
	vpsraq ymm19, ymm25, 32
	vpsubq ymm26, ymm26, ymm18
	vpaddq ymm26, ymm19, ymm26
	vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
	vpandq ymm19, ymm16, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+1088]
	vpshufb ymm18, ymm15, ymm18
	vpaddq ymm0, ymm19, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
	vpandq ymm19, ymm24, ymm19
	vmovdqu64 ymm24, YMMWORD PTR [r10+1088]
	vpshufb ymm24, ymm14, ymm24
	vpaddq ymm24, ymm19, ymm24
	vpsrlq ymm19, ymm15, 16
	vpaddq ymm1, ymm24, ymm19
	vmovdqu64 ymm24, YMMWORD PTR [r10+1056]
	vpandq ymm24, ymm23, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+1088]
	vpshufb ymm23, ymm30, ymm23
	vpaddq ymm24, ymm24, ymm23
	vpsrlq ymm23, ymm14, 16
	vpaddq ymm2, ymm24, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [r10+1056]
	vpandq ymm24, ymm22, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+1088]
	vpshufb ymm23, ymm29, ymm23
	vpaddq ymm24, ymm24, ymm23
	vpsrlq ymm30, ymm30, 16
	vpaddq ymm3, ymm24, ymm30
	vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
	vpandq ymm30, ymm21, ymm30
	vmovdqu64 ymm24, YMMWORD PTR [r10+1088]
	vpshufb ymm24, ymm28, ymm24
	vpaddq ymm30, ymm30, ymm24
	vpsrlq ymm29, ymm29, 16
	vpaddq ymm4, ymm30, ymm29
	vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
	vpandq ymm30, ymm20, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+1088]
	vpshufb ymm29, ymm27, ymm29
	vpaddq ymm30, ymm30, ymm29
	vpsrlq ymm29, ymm28, 16
	vpaddq ymm5, ymm30, ymm29
	vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
	vpandq ymm30, ymm25, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+1088]
	vpshufb ymm29, ymm26, ymm29
	vpaddq ymm30, ymm30, ymm29
	vpsrlq ymm29, ymm27, 16
	vpaddq ymm6, ymm30, ymm29
	vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
	vpandq ymm30, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1088]
	vpshufb ymm31, ymm17, ymm31
	vpaddq ymm31, ymm30, ymm31
	vpsrlq ymm30, ymm26, 16
	vpaddq ymm7, ymm31, ymm30
	ret
	.p2align 6
