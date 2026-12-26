// The functions of `src/internal/vg_p256_ifma_add.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_ifma_add:
	.cfi_startproc
	test r11, r11
	je 20f
	vmovdqu64 ymm31, YMMWORD PTR [r9]
	vpermq ymm30, ymm10, 87
	vpermq ymm19, ymm11, 87
	vpermq ymm18, ymm12, 87
	vpermq ymm17, ymm13, 87
	vpermq ymm16, ymm14, 87
	vpermq ymm15, ymm5, 85
	vpermq ymm6, ymm6, 85
	vpermq ymm7, ymm7, 85
	vpermq ymm8, ymm8, 85
	vpermq ymm9, ymm9, 85
	vmovdqu64 ymm5, YMMWORD PTR [r10+672]
	vpternlogq ymm30, ymm15, ymm5, 216
	vmovdqu64 ymm15, YMMWORD PTR [r10+672]
	vpternlogq ymm19, ymm6, ymm15, 216
	vmovdqu64 ymm15, YMMWORD PTR [r10+672]
	vpternlogq ymm18, ymm7, ymm15, 216
	vmovdqu64 ymm15, YMMWORD PTR [r10+672]
	vpternlogq ymm17, ymm8, ymm15, 216
	vmovdqu64 ymm15, YMMWORD PTR [r10+672]
	vpternlogq ymm16, ymm9, ymm15, 216
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm30, ymm20
	vpxorq ymm9, ymm9, ymm9
	vpmadd52huq ymm9, ymm30, ymm20
	vpmadd52luq ymm9, ymm19, ymm20
	vpmadd52luq ymm9, ymm30, ymm21
	vpxorq ymm8, ymm8, ymm8
	vpmadd52huq ymm8, ymm19, ymm20
	vpmadd52luq ymm8, ymm19, ymm21
	vpmadd52luq ymm8, ymm30, ymm22
	vpxorq ymm7, ymm7, ymm7
	vpmadd52huq ymm7, ymm30, ymm21
	vpmadd52luq ymm7, ymm18, ymm20
	vpaddq ymm8, ymm8, ymm7
	vpxorq ymm7, ymm7, ymm7
	vpmadd52huq ymm7, ymm19, ymm21
	vpmadd52luq ymm7, ymm18, ymm21
	vpmadd52luq ymm7, ymm30, ymm23
	vpxorq ymm6, ymm6, ymm6
	vpmadd52huq ymm6, ymm18, ymm20
	vpmadd52luq ymm6, ymm19, ymm22
	vpxorq ymm5, ymm5, ymm5
	vpmadd52huq ymm5, ymm30, ymm22
	vpmadd52luq ymm5, ymm17, ymm20
	vpaddq ymm7, ymm7, ymm6
	vpaddq ymm7, ymm7, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpmadd52huq ymm6, ymm18, ymm21
	vpmadd52huq ymm6, ymm17, ymm20
	vpmadd52luq ymm6, ymm19, ymm23
	vpxorq ymm5, ymm5, ymm5
	vpmadd52huq ymm5, ymm19, ymm22
	vpmadd52huq ymm5, ymm30, ymm23
	vpmadd52luq ymm5, ymm16, ymm20
	vmovdqu64 YMMWORD PTR [rdi+5056], ymm29
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm18, ymm22
	vpmadd52luq ymm29, ymm17, ymm21
	vpmadd52luq ymm29, ymm30, ymm24
	vpaddq ymm6, ymm6, ymm5
	vpaddq ymm29, ymm6, ymm29
	vpxorq ymm6, ymm6, ymm6
	vpmadd52huq ymm6, ymm18, ymm22
	vpmadd52luq ymm6, ymm17, ymm22
	vpmadd52huq ymm6, ymm30, ymm24
	vpxorq ymm30, ymm30, ymm30
	vpmadd52huq ymm30, ymm17, ymm21
	vpmadd52luq ymm30, ymm18, ymm23
	vpmadd52luq ymm30, ymm16, ymm21
	vpxorq ymm5, ymm5, ymm5
	vpmadd52huq ymm5, ymm19, ymm23
	vpmadd52huq ymm5, ymm16, ymm20
	vpmadd52luq ymm5, ymm19, ymm24
	vpaddq ymm30, ymm6, ymm30
	vpaddq ymm30, ymm30, ymm5
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm17, ymm22
	vpmadd52huq ymm20, ymm16, ymm21
	vpmadd52luq ymm20, ymm18, ymm24
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm18, ymm23
	vpmadd52huq ymm21, ymm19, ymm24
	vpxorq ymm19, ymm19, ymm19
	vpmadd52luq ymm19, ymm17, ymm23
	vpmadd52luq ymm19, ymm16, ymm22
	vpaddq ymm21, ymm20, ymm21
	vpaddq ymm21, ymm21, ymm19
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm17, ymm23
	vpmadd52huq ymm20, ymm18, ymm24
	vpmadd52luq ymm20, ymm17, ymm24
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm16, ymm22
	vpmadd52luq ymm19, ymm16, ymm23
	vpaddq ymm22, ymm20, ymm19
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm16, ymm23
	vpmadd52huq ymm20, ymm17, ymm24
	vpmadd52luq ymm20, ymm16, ymm24
	vpxorq ymm23, ymm23, ymm23
	vpmadd52huq ymm23, ymm16, ymm24
	vmovdqu64 ymm24, YMMWORD PTR [r10+256]
	vpandq ymm24, ymm15, ymm24
	vpsrlq ymm19, ymm15, 52
	vpsllq ymm18, ymm15, 56
	vpsrlq ymm18, ymm18, 12
	vpaddq ymm19, ymm9, ymm19
	vpaddq ymm19, ymm19, ymm18
	vpsrlq ymm24, ymm24, 8
	vpaddq ymm24, ymm8, ymm24
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+288]
	vpmadd52huq ymm29, ymm15, YMMWORD PTR [r10+288]
	vpmadd52luq ymm29, ymm15, YMMWORD PTR [r10+320]
	vpmadd52huq ymm30, ymm15, YMMWORD PTR [r10+320]
	vmovdqu64 ymm18, YMMWORD PTR [r10+256]
	vpandq ymm18, ymm19, ymm18
	vpsrlq ymm17, ymm19, 52
	vpsllq ymm16, ymm19, 56
	vpsrlq ymm16, ymm16, 12
	vpaddq ymm24, ymm24, ymm17
	vpaddq ymm24, ymm24, ymm16
	vpsrlq ymm18, ymm18, 8
	vpaddq ymm18, ymm7, ymm18
	vpmadd52luq ymm29, ymm19, YMMWORD PTR [r10+288]
	vpmadd52huq ymm30, ymm19, YMMWORD PTR [r10+288]
	vpmadd52luq ymm30, ymm19, YMMWORD PTR [r10+320]
	vpmadd52huq ymm21, ymm19, YMMWORD PTR [r10+320]
	vmovdqu64 ymm19, YMMWORD PTR [r10+256]
	vpandq ymm19, ymm24, ymm19
	vpsrlq ymm17, ymm24, 52
	vpsllq ymm16, ymm24, 56
	vpsrlq ymm16, ymm16, 12
	vpaddq ymm18, ymm18, ymm17
	vpaddq ymm18, ymm18, ymm16
	vpsrlq ymm19, ymm19, 8
	vpaddq ymm29, ymm29, ymm19
	vpmadd52luq ymm30, ymm24, YMMWORD PTR [r10+288]
	vpmadd52huq ymm21, ymm24, YMMWORD PTR [r10+288]
	vpmadd52luq ymm21, ymm24, YMMWORD PTR [r10+320]
	vpmadd52huq ymm22, ymm24, YMMWORD PTR [r10+320]
	vmovdqu64 ymm24, YMMWORD PTR [r10+256]
	vpandq ymm24, ymm18, ymm24
	vpsrlq ymm19, ymm18, 52
	vpsllq ymm17, ymm18, 56
	vpsrlq ymm17, ymm17, 12
	vpaddq ymm29, ymm29, ymm19
	vpaddq ymm29, ymm29, ymm17
	vpsrlq ymm24, ymm24, 8
	vpaddq ymm30, ymm30, ymm24
	vpmadd52luq ymm21, ymm18, YMMWORD PTR [r10+288]
	vpmadd52huq ymm22, ymm18, YMMWORD PTR [r10+288]
	vpmadd52luq ymm22, ymm18, YMMWORD PTR [r10+320]
	vpmadd52huq ymm20, ymm18, YMMWORD PTR [r10+320]
	vmovdqu64 ymm24, YMMWORD PTR [r10+256]
	vpandq ymm24, ymm29, ymm24
	vpsrlq ymm19, ymm29, 52
	vpsllq ymm18, ymm29, 56
	vpsrlq ymm18, ymm18, 12
	vpaddq ymm30, ymm30, ymm19
	vpaddq ymm30, ymm30, ymm18
	vpsrlq ymm24, ymm24, 8
	vpaddq ymm24, ymm21, ymm24
	vpmadd52luq ymm22, ymm29, YMMWORD PTR [r10+288]
	vpmadd52huq ymm20, ymm29, YMMWORD PTR [r10+288]
	vpmadd52luq ymm20, ymm29, YMMWORD PTR [r10+320]
	vpmadd52huq ymm23, ymm29, YMMWORD PTR [r10+320]
	vpermq ymm29, ymm30, 0
	vpermq ymm21, ymm24, 0
	vpermq ymm19, ymm22, 0
	vpermq ymm18, ymm20, 0
	vpermq ymm17, ymm23, 0
	vpermq ymm30, ymm30, 156
	vpermq ymm24, ymm24, 156
	vpermq ymm22, ymm22, 156
	vpermq ymm20, ymm20, 156
	vpermq ymm23, ymm23, 156
	vmovdqu64 ymm16, YMMWORD PTR [r10+352]
	vpandq ymm16, ymm29, ymm16
	vpsubq ymm30, ymm30, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [r10+352]
	vpandq ymm16, ymm21, ymm16
	vpsubq ymm24, ymm24, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [r10+352]
	vpandq ymm16, ymm19, ymm16
	vpsubq ymm22, ymm22, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [r10+352]
	vpandq ymm16, ymm18, ymm16
	vpsubq ymm20, ymm20, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [r10+352]
	vpandq ymm16, ymm17, ymm16
	vpsubq ymm23, ymm23, ymm16
	vpxorq ymm16, ymm16, ymm16
	vpsubq ymm15, ymm16, ymm30
	vpsubq ymm9, ymm16, ymm24
	vpsubq ymm8, ymm16, ymm22
	vpsubq ymm7, ymm16, ymm20
	vpsubq ymm16, ymm16, ymm23
	vpternlogq ymm30, ymm15, ymm31, 216
	vpternlogq ymm24, ymm9, ymm31, 216
	vpternlogq ymm22, ymm8, ymm31, 216
	vpternlogq ymm20, ymm7, ymm31, 216
	vpternlogq ymm23, ymm16, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+704]
	vpternlogq ymm30, ymm0, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+704]
	vpternlogq ymm24, ymm1, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+704]
	vpternlogq ymm22, ymm2, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+704]
	vpternlogq ymm20, ymm3, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+704]
	vpternlogq ymm23, ymm4, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+736]
	vpaddq ymm31, ymm30, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+768]
	vpaddq ymm30, ymm24, ymm30
	vmovdqu64 ymm24, YMMWORD PTR [r10+128]
	vpaddq ymm24, ymm22, ymm24
	vmovdqu64 ymm22, YMMWORD PTR [r10+800]
	vpaddq ymm22, ymm20, ymm22
	vmovdqu64 ymm20, YMMWORD PTR [r10+832]
	vpaddq ymm20, ymm23, ymm20
	vpsraq ymm23, ymm20, 48
	vmovdqu64 ymm16, YMMWORD PTR [r10+224]
	vpandq ymm16, ymm20, ymm16
	vpaddq ymm31, ymm31, ymm23
	vpsllq ymm20, ymm23, 44
	vpsubq ymm30, ymm30, ymm20
	vpsllq ymm20, ymm23, 36
	vpsubq ymm22, ymm22, ymm20
	vpsllq ymm23, ymm23, 16
	vpaddq ymm23, ymm16, ymm23
	vpsraq ymm20, ymm31, 52
	vmovdqu64 ymm16, YMMWORD PTR [r10+256]
	vpandq ymm16, ymm31, ymm16
	vpaddq ymm31, ymm30, ymm20
	vpsraq ymm30, ymm31, 52
	vmovdqu64 ymm20, YMMWORD PTR [r10+256]
	vpandq ymm20, ymm31, ymm20
	vpaddq ymm31, ymm24, ymm30
	vpsraq ymm30, ymm31, 52
	vmovdqu64 ymm24, YMMWORD PTR [r10+256]
	vpandq ymm24, ymm31, ymm24
	vpaddq ymm31, ymm22, ymm30
	vpsraq ymm30, ymm31, 52
	vmovdqu64 ymm22, YMMWORD PTR [r10+256]
	vpandq ymm22, ymm31, ymm22
	vpaddq ymm31, ymm23, ymm30
	vpermq ymm30, ymm16, 170
	vpermq ymm23, ymm20, 170
	vpermq ymm15, ymm24, 170
	vpermq ymm9, ymm22, 170
	vpermq ymm8, ymm31, 170
	vmovdqu64 ymm7, YMMWORD PTR [r10]
	vpternlogq ymm25, ymm10, ymm7, 216
	vmovdqu64 ymm10, YMMWORD PTR [r10]
	vpternlogq ymm26, ymm11, ymm10, 216
	vmovdqu64 ymm11, YMMWORD PTR [r10]
	vpternlogq ymm27, ymm12, ymm11, 216
	vmovdqu64 ymm12, YMMWORD PTR [r10]
	vpternlogq ymm28, ymm13, ymm12, 216
	vmovdqu64 ymm13, YMMWORD PTR [rdi+5056]
	vmovdqu64 ymm12, YMMWORD PTR [r10]
	vpternlogq ymm13, ymm14, ymm12, 216
	vmovdqu64 ymm14, YMMWORD PTR [r10+672]
	vpternlogq ymm25, ymm30, ymm14, 216
	vmovdqu64 ymm14, YMMWORD PTR [r10+672]
	vpternlogq ymm26, ymm23, ymm14, 216
	vmovdqu64 ymm14, YMMWORD PTR [r10+672]
	vpternlogq ymm27, ymm15, ymm14, 216
	vmovdqu64 ymm14, YMMWORD PTR [r10+672]
	vpternlogq ymm28, ymm9, ymm14, 216
	vmovdqu64 ymm14, YMMWORD PTR [r10+672]
	vpternlogq ymm13, ymm8, ymm14, 216
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm16, ymm25
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm12, ymm16, ymm25
	vpmadd52luq ymm12, ymm20, ymm25
	vpmadd52luq ymm12, ymm16, ymm26
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm20, ymm25
	vpmadd52luq ymm11, ymm20, ymm26
	vpmadd52luq ymm11, ymm16, ymm27
	vpxorq ymm10, ymm10, ymm10
	vpmadd52huq ymm10, ymm16, ymm26
	vpmadd52luq ymm10, ymm24, ymm25
	vpaddq ymm11, ymm11, ymm10
	vpxorq ymm10, ymm10, ymm10
	vpmadd52huq ymm10, ymm20, ymm26
	vpmadd52luq ymm10, ymm24, ymm26
	vpmadd52luq ymm10, ymm16, ymm28
	vpxorq ymm7, ymm7, ymm7
	vpmadd52huq ymm7, ymm24, ymm25
	vpmadd52luq ymm7, ymm20, ymm27
	vpxorq ymm6, ymm6, ymm6
	vpmadd52huq ymm6, ymm16, ymm27
	vpmadd52luq ymm6, ymm22, ymm25
	vpaddq ymm10, ymm10, ymm7
	vpaddq ymm10, ymm10, ymm6
	vpxorq ymm7, ymm7, ymm7
	vpmadd52huq ymm7, ymm24, ymm26
	vpmadd52huq ymm7, ymm22, ymm25
	vpmadd52luq ymm7, ymm20, ymm28
	vpxorq ymm6, ymm6, ymm6
	vpmadd52huq ymm6, ymm20, ymm27
	vpmadd52huq ymm6, ymm16, ymm28
	vpmadd52luq ymm6, ymm31, ymm25
	vpxorq ymm5, ymm5, ymm5
	vpmadd52luq ymm5, ymm24, ymm27
	vpmadd52luq ymm5, ymm22, ymm26
	vpmadd52luq ymm5, ymm16, ymm13
	vpaddq ymm7, ymm7, ymm6
	vpaddq ymm7, ymm7, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpmadd52huq ymm6, ymm24, ymm27
	vpmadd52luq ymm6, ymm22, ymm27
	vpmadd52huq ymm6, ymm16, ymm13
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm22, ymm26
	vpmadd52luq ymm16, ymm24, ymm28
	vpmadd52luq ymm16, ymm31, ymm26
	vpxorq ymm5, ymm5, ymm5
	vpmadd52huq ymm5, ymm20, ymm28
	vpmadd52huq ymm5, ymm31, ymm25
	vpmadd52luq ymm5, ymm20, ymm13
	vpaddq ymm25, ymm6, ymm16
	vpaddq ymm25, ymm25, ymm5
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm22, ymm27
	vpmadd52huq ymm16, ymm31, ymm26
	vpmadd52luq ymm16, ymm24, ymm13
	vpxorq ymm26, ymm26, ymm26
	vpmadd52huq ymm26, ymm24, ymm28
	vpmadd52huq ymm26, ymm20, ymm13
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm22, ymm28
	vpmadd52luq ymm20, ymm31, ymm27
	vpaddq ymm26, ymm16, ymm26
	vpaddq ymm26, ymm26, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm22, ymm28
	vpmadd52huq ymm20, ymm24, ymm13
	vpmadd52luq ymm20, ymm22, ymm13
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm31, ymm27
	vpmadd52luq ymm24, ymm31, ymm28
	vpaddq ymm27, ymm20, ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm31, ymm28
	vpmadd52huq ymm24, ymm22, ymm13
	vpmadd52luq ymm24, ymm31, ymm13
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm31, ymm13
	vmovdqu64 ymm31, YMMWORD PTR [r10+256]
	vpandq ymm31, ymm14, ymm31
	vpsrlq ymm22, ymm14, 52
	vpsllq ymm20, ymm14, 56
	vpsrlq ymm20, ymm20, 12
	vpaddq ymm22, ymm12, ymm22
	vpaddq ymm22, ymm22, ymm20
	vpsrlq ymm31, ymm31, 8
	vpaddq ymm31, ymm11, ymm31
	vpmadd52luq ymm10, ymm14, YMMWORD PTR [r10+288]
	vpmadd52huq ymm7, ymm14, YMMWORD PTR [r10+288]
	vpmadd52luq ymm7, ymm14, YMMWORD PTR [r10+320]
	vpmadd52huq ymm25, ymm14, YMMWORD PTR [r10+320]
	vmovdqu64 ymm20, YMMWORD PTR [r10+256]
	vpandq ymm20, ymm22, ymm20
	vpsrlq ymm16, ymm22, 52
	vpsllq ymm14, ymm22, 56
	vpsrlq ymm14, ymm14, 12
	vpaddq ymm31, ymm31, ymm16
	vpaddq ymm31, ymm31, ymm14
	vpsrlq ymm20, ymm20, 8
	vpaddq ymm20, ymm10, ymm20
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm25, ymm22, YMMWORD PTR [r10+288]
	vpmadd52luq ymm25, ymm22, YMMWORD PTR [r10+320]
	vpmadd52huq ymm26, ymm22, YMMWORD PTR [r10+320]
	vmovdqu64 ymm22, YMMWORD PTR [r10+256]
	vpandq ymm22, ymm31, ymm22
	vpsrlq ymm16, ymm31, 52
	vpsllq ymm14, ymm31, 56
	vpsrlq ymm14, ymm14, 12
	vpaddq ymm20, ymm20, ymm16
	vpaddq ymm20, ymm20, ymm14
	vpsrlq ymm22, ymm22, 8
	vpaddq ymm22, ymm7, ymm22
	vpmadd52luq ymm25, ymm31, YMMWORD PTR [r10+288]
	vpmadd52huq ymm26, ymm31, YMMWORD PTR [r10+288]
	vpmadd52luq ymm26, ymm31, YMMWORD PTR [r10+320]
	vpmadd52huq ymm27, ymm31, YMMWORD PTR [r10+320]
	vmovdqu64 ymm31, YMMWORD PTR [r10+256]
	vpandq ymm31, ymm20, ymm31
	vpsrlq ymm16, ymm20, 52
	vpsllq ymm14, ymm20, 56
	vpsrlq ymm14, ymm14, 12
	vpaddq ymm22, ymm22, ymm16
	vpaddq ymm22, ymm22, ymm14
	vpsrlq ymm31, ymm31, 8
	vpaddq ymm31, ymm25, ymm31
	vpmadd52luq ymm26, ymm20, YMMWORD PTR [r10+288]
	vpmadd52huq ymm27, ymm20, YMMWORD PTR [r10+288]
	vpmadd52luq ymm27, ymm20, YMMWORD PTR [r10+320]
	vpmadd52huq ymm24, ymm20, YMMWORD PTR [r10+320]
	vmovdqu64 ymm25, YMMWORD PTR [r10+256]
	vpandq ymm25, ymm22, ymm25
	vpsrlq ymm20, ymm22, 52
	vpsllq ymm16, ymm22, 56
	vpsrlq ymm16, ymm16, 12
	vpaddq ymm31, ymm31, ymm20
	vpaddq ymm31, ymm31, ymm16
	vpsrlq ymm25, ymm25, 8
	vpaddq ymm26, ymm26, ymm25
	vpmadd52luq ymm27, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm24, ymm22, YMMWORD PTR [r10+288]
	vpmadd52luq ymm24, ymm22, YMMWORD PTR [r10+320]
	vpmadd52huq ymm28, ymm22, YMMWORD PTR [r10+320]
	vpermq ymm25, ymm31, 141
	vpermq ymm22, ymm26, 141
	vpermq ymm20, ymm27, 141
	vpermq ymm16, ymm24, 141
	vpermq ymm14, ymm28, 141
	vmovdqu64 ymm13, YMMWORD PTR [r10]
	vpandq ymm13, ymm25, ymm13
	vpaddq ymm25, ymm25, ymm13
	vmovdqu64 ymm13, YMMWORD PTR [r10]
	vpandq ymm13, ymm22, ymm13
	vpaddq ymm22, ymm22, ymm13
	vmovdqu64 ymm13, YMMWORD PTR [r10]
	vpandq ymm13, ymm20, ymm13
	vpaddq ymm20, ymm20, ymm13
	vmovdqu64 ymm13, YMMWORD PTR [r10]
	vpandq ymm13, ymm16, ymm13
	vpaddq ymm16, ymm16, ymm13
	vmovdqu64 ymm13, YMMWORD PTR [r10]
	vpandq ymm13, ymm14, ymm13
	vpaddq ymm14, ymm14, ymm13
	vmovdqu64 ymm13, YMMWORD PTR [r10+704]
	vpandq ymm13, ymm31, ymm13
	vpsubq ymm25, ymm25, ymm13
	vmovdqu64 ymm13, YMMWORD PTR [r10+704]
	vpandq ymm13, ymm26, ymm13
	vpsubq ymm22, ymm22, ymm13
	vmovdqu64 ymm13, YMMWORD PTR [r10+704]
	vpandq ymm13, ymm27, ymm13
	vpsubq ymm20, ymm20, ymm13
	vmovdqu64 ymm13, YMMWORD PTR [r10+704]
	vpandq ymm13, ymm24, ymm13
	vpsubq ymm16, ymm16, ymm13
	vmovdqu64 ymm13, YMMWORD PTR [r10+704]
	vpandq ymm13, ymm28, ymm13
	vpsubq ymm14, ymm14, ymm13
	vmovdqu64 ymm13, YMMWORD PTR [r10+352]
	vpternlogq ymm25, ymm29, ymm13, 216
	vmovdqu64 ymm29, YMMWORD PTR [r10+352]
	vpternlogq ymm22, ymm21, ymm29, 216
	vmovdqu64 ymm29, YMMWORD PTR [r10+352]
	vpternlogq ymm20, ymm19, ymm29, 216
	vmovdqu64 ymm29, YMMWORD PTR [r10+352]
	vpternlogq ymm16, ymm18, ymm29, 216
	vmovdqu64 ymm29, YMMWORD PTR [r10+352]
	vpternlogq ymm14, ymm17, ymm29, 216
	vmovdqu64 ymm29, YMMWORD PTR [r10+864]
	vpaddq ymm29, ymm25, ymm29
	vmovdqu64 ymm25, YMMWORD PTR [r10+896]
	vpaddq ymm25, ymm22, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpaddq ymm22, ymm20, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10+928]
	vpaddq ymm21, ymm16, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+960]
	vpaddq ymm20, ymm14, ymm20
	vpsraq ymm19, ymm20, 48
	vmovdqu64 ymm18, YMMWORD PTR [r10+224]
	vpandq ymm18, ymm20, ymm18
	vpaddq ymm29, ymm29, ymm19
	vpsllq ymm20, ymm19, 44
	vpsubq ymm25, ymm25, ymm20
	vpsllq ymm20, ymm19, 36
	vpsubq ymm21, ymm21, ymm20
	vpsllq ymm20, ymm19, 16
	vpaddq ymm20, ymm18, ymm20
	vpsraq ymm19, ymm29, 52
	vmovdqu64 ymm5, YMMWORD PTR [r10+256]
	vpandq ymm5, ymm29, ymm5
	vpaddq ymm29, ymm25, ymm19
	vpsraq ymm25, ymm29, 52
	vmovdqu64 ymm6, YMMWORD PTR [r10+256]
	vpandq ymm6, ymm29, ymm6
	vpaddq ymm29, ymm22, ymm25
	vpsraq ymm25, ymm29, 52
	vmovdqu64 ymm7, YMMWORD PTR [r10+256]
	vpandq ymm7, ymm29, ymm7
	vpaddq ymm29, ymm21, ymm25
	vpsraq ymm25, ymm29, 52
	vmovdqu64 ymm22, YMMWORD PTR [r10+256]
	vpandq ymm22, ymm29, ymm22
	vpaddq ymm29, ymm20, ymm25
	vpsraq ymm25, ymm28, 48
	vmovdqu64 ymm21, YMMWORD PTR [r10+224]
	vpandq ymm21, ymm28, ymm21
	vpaddq ymm31, ymm31, ymm25
	vpsllq ymm28, ymm25, 44
	vpsubq ymm28, ymm26, ymm28
	vpsllq ymm26, ymm25, 36
	vpsubq ymm26, ymm24, ymm26
	vpsllq ymm25, ymm25, 16
	vpaddq ymm25, ymm21, ymm25
	vpsraq ymm24, ymm31, 52
	vmovdqu64 ymm21, YMMWORD PTR [r10+256]
	vpandq ymm21, ymm31, ymm21
	vpaddq ymm31, ymm28, ymm24
	vpsraq ymm28, ymm31, 52
	vmovdqu64 ymm24, YMMWORD PTR [r10+256]
	vpandq ymm24, ymm31, ymm24
	vpaddq ymm31, ymm27, ymm28
	vpsraq ymm28, ymm31, 52
	vmovdqu64 ymm27, YMMWORD PTR [r10+256]
	vpandq ymm27, ymm31, ymm27
	vpaddq ymm31, ymm26, ymm28
	vpsraq ymm28, ymm31, 52
	vmovdqu64 ymm26, YMMWORD PTR [r10+256]
	vpandq ymm26, ymm31, ymm26
	vpaddq ymm31, ymm25, ymm28
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vmovdqa64 ymm25, ymm5
	vpternlogq ymm25, ymm30, ymm28, 216
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vmovdqa64 ymm28, ymm6
	vpternlogq ymm28, ymm23, ymm30, 216
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vmovdqa64 ymm23, ymm7
	vpternlogq ymm23, ymm15, ymm30, 216
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vmovdqa64 ymm20, ymm22
	vpternlogq ymm20, ymm9, ymm30, 216
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vmovdqa64 ymm19, ymm29
	vpternlogq ymm19, ymm8, ymm30, 216
	vpermq ymm30, ymm5, 255
	vpermq ymm18, ymm6, 255
	vpermq ymm17, ymm7, 255
	vpermq ymm16, ymm22, 255
	vpermq ymm15, ymm29, 255
	vmovdqu64 ymm14, YMMWORD PTR [r10+352]
	vmovdqa64 ymm13, ymm5
	vpternlogq ymm13, ymm30, ymm14, 216
	vmovdqu64 ymm30, YMMWORD PTR [r10+352]
	vmovdqa64 ymm14, ymm6
	vpternlogq ymm14, ymm18, ymm30, 216
	vmovdqu64 ymm30, YMMWORD PTR [r10+352]
	vmovdqa64 ymm18, ymm7
	vpternlogq ymm18, ymm17, ymm30, 216
	vmovdqu64 ymm30, YMMWORD PTR [r10+352]
	vmovdqa64 ymm17, ymm22
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 ymm30, YMMWORD PTR [r10+352]
	vmovdqa64 ymm16, ymm29
	vpternlogq ymm16, ymm15, ymm30, 216
	vpxorq ymm30, ymm30, ymm30
	vpmadd52luq ymm30, ymm25, ymm13
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm25, ymm13
	vpmadd52luq ymm15, ymm28, ymm13
	vpmadd52luq ymm15, ymm25, ymm14
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm12, ymm28, ymm13
	vpmadd52luq ymm12, ymm28, ymm14
	vpmadd52luq ymm12, ymm25, ymm18
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm25, ymm14
	vpmadd52luq ymm11, ymm23, ymm13
	vpaddq ymm12, ymm12, ymm11
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm28, ymm14
	vpmadd52luq ymm11, ymm23, ymm14
	vpmadd52luq ymm11, ymm25, ymm17
	vpxorq ymm10, ymm10, ymm10
	vpmadd52huq ymm10, ymm23, ymm13
	vpmadd52luq ymm10, ymm28, ymm18
	vpxorq ymm9, ymm9, ymm9
	vpmadd52huq ymm9, ymm25, ymm18
	vpmadd52luq ymm9, ymm20, ymm13
	vpaddq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm9
	vpxorq ymm10, ymm10, ymm10
	vpmadd52huq ymm10, ymm23, ymm14
	vpmadd52huq ymm10, ymm20, ymm13
	vpmadd52luq ymm10, ymm28, ymm17
	vpxorq ymm9, ymm9, ymm9
	vpmadd52huq ymm9, ymm28, ymm18
	vpmadd52huq ymm9, ymm25, ymm17
	vpmadd52luq ymm9, ymm19, ymm13
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm23, ymm18
	vpmadd52luq ymm8, ymm20, ymm14
	vpmadd52luq ymm8, ymm25, ymm16
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm8
	vpxorq ymm9, ymm9, ymm9
	vpmadd52huq ymm9, ymm23, ymm18
	vpmadd52luq ymm9, ymm20, ymm18
	vpmadd52huq ymm9, ymm25, ymm16
	vpxorq ymm25, ymm25, ymm25
	vpmadd52huq ymm25, ymm20, ymm14
	vpmadd52luq ymm25, ymm23, ymm17
	vpmadd52luq ymm25, ymm19, ymm14
	vpxorq ymm8, ymm8, ymm8
	vpmadd52huq ymm8, ymm28, ymm17
	vpmadd52huq ymm8, ymm19, ymm13
	vpmadd52luq ymm8, ymm28, ymm16
	vpaddq ymm25, ymm9, ymm25
	vpaddq ymm25, ymm25, ymm8
	vpxorq ymm13, ymm13, ymm13
	vpmadd52huq ymm13, ymm20, ymm18
	vpmadd52huq ymm13, ymm19, ymm14
	vpmadd52luq ymm13, ymm23, ymm16
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm23, ymm17
	vpmadd52huq ymm14, ymm28, ymm16
	vpxorq ymm28, ymm28, ymm28
	vpmadd52luq ymm28, ymm20, ymm17
	vpmadd52luq ymm28, ymm19, ymm18
	vpaddq ymm14, ymm13, ymm14
	vpaddq ymm28, ymm14, ymm28
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm20, ymm17
	vpmadd52huq ymm14, ymm23, ymm16
	vpmadd52luq ymm14, ymm20, ymm16
	vpxorq ymm23, ymm23, ymm23
	vpmadd52huq ymm23, ymm19, ymm18
	vpmadd52luq ymm23, ymm19, ymm17
	vpaddq ymm23, ymm14, ymm23
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm19, ymm17
	vpmadd52huq ymm18, ymm20, ymm16
	vpmadd52luq ymm18, ymm19, ymm16
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm19, ymm16
	vmovdqu64 ymm19, YMMWORD PTR [r10+256]
	vpandq ymm19, ymm30, ymm19
	vpsrlq ymm17, ymm30, 52
	vpsllq ymm16, ymm30, 56
	vpsrlq ymm16, ymm16, 12
	vpaddq ymm17, ymm15, ymm17
	vpaddq ymm17, ymm17, ymm16
	vpsrlq ymm19, ymm19, 8
	vpaddq ymm19, ymm12, ymm19
	vpmadd52luq ymm11, ymm30, YMMWORD PTR [r10+288]
	vpmadd52huq ymm10, ymm30, YMMWORD PTR [r10+288]
	vpmadd52luq ymm10, ymm30, YMMWORD PTR [r10+320]
	vpmadd52huq ymm25, ymm30, YMMWORD PTR [r10+320]
	vmovdqu64 ymm30, YMMWORD PTR [r10+256]
	vpandq ymm30, ymm17, ymm30
	vpsrlq ymm16, ymm17, 52
	vpsllq ymm15, ymm17, 56
	vpsrlq ymm15, ymm15, 12
	vpaddq ymm19, ymm19, ymm16
	vpaddq ymm19, ymm19, ymm15
	vpsrlq ymm30, ymm30, 8
	vpaddq ymm30, ymm11, ymm30
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r10+288]
	vpmadd52huq ymm25, ymm17, YMMWORD PTR [r10+288]
	vpmadd52luq ymm25, ymm17, YMMWORD PTR [r10+320]
	vpmadd52huq ymm28, ymm17, YMMWORD PTR [r10+320]
	vmovdqu64 ymm17, YMMWORD PTR [r10+256]
	vpandq ymm17, ymm19, ymm17
	vpsrlq ymm16, ymm19, 52
	vpsllq ymm15, ymm19, 56
	vpsrlq ymm15, ymm15, 12
	vpaddq ymm30, ymm30, ymm16
	vpaddq ymm30, ymm30, ymm15
	vpsrlq ymm17, ymm17, 8
	vpaddq ymm17, ymm10, ymm17
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r10+288]
	vpmadd52huq ymm28, ymm19, YMMWORD PTR [r10+288]
	vpmadd52luq ymm28, ymm19, YMMWORD PTR [r10+320]
	vpmadd52huq ymm23, ymm19, YMMWORD PTR [r10+320]
	vmovdqu64 ymm19, YMMWORD PTR [r10+256]
	vpandq ymm19, ymm30, ymm19
	vpsrlq ymm16, ymm30, 52
	vpsllq ymm15, ymm30, 56
	vpsrlq ymm15, ymm15, 12
	vpaddq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm15
	vpsrlq ymm19, ymm19, 8
	vpaddq ymm25, ymm25, ymm19
	vpmadd52luq ymm28, ymm30, YMMWORD PTR [r10+288]
	vpmadd52huq ymm23, ymm30, YMMWORD PTR [r10+288]
	vpmadd52luq ymm23, ymm30, YMMWORD PTR [r10+320]
	vpmadd52huq ymm18, ymm30, YMMWORD PTR [r10+320]
	vmovdqu64 ymm30, YMMWORD PTR [r10+256]
	vpandq ymm30, ymm17, ymm30
	vpsrlq ymm19, ymm17, 52
	vpsllq ymm16, ymm17, 56
	vpsrlq ymm16, ymm16, 12
	vpaddq ymm25, ymm25, ymm19
	vpaddq ymm25, ymm25, ymm16
	vpsrlq ymm30, ymm30, 8
	vpaddq ymm30, ymm28, ymm30
	vpmadd52luq ymm23, ymm17, YMMWORD PTR [r10+288]
	vpmadd52huq ymm18, ymm17, YMMWORD PTR [r10+288]
	vpmadd52luq ymm18, ymm17, YMMWORD PTR [r10+320]
	vpmadd52huq ymm20, ymm17, YMMWORD PTR [r10+320]
	vpermq ymm28, ymm25, 170
	vpermq ymm19, ymm30, 170
	vpermq ymm17, ymm23, 170
	vpermq ymm16, ymm18, 170
	vpermq ymm15, ymm20, 170
	vpermq ymm14, ymm25, 255
	vpermq ymm13, ymm30, 255
	vpermq ymm12, ymm23, 255
	vpermq ymm11, ymm18, 255
	vpermq ymm10, ymm20, 255
	vpermq ymm9, ymm25, 0
	vpermq ymm8, ymm30, 0
	vpermq ymm4, ymm23, 0
	vpermq ymm3, ymm18, 0
	vpermq ymm2, ymm20, 0
	vpsllq ymm1, ymm28, 3
	vpsllq ymm0, ymm19, 3
	vmovdqu64 YMMWORD PTR [rdi+5088], ymm31
	vpsllq ymm31, ymm17, 3
	vmovdqu64 YMMWORD PTR [rdi+5120], ymm26
	vpsllq ymm26, ymm16, 3
	vmovdqu64 YMMWORD PTR [rdi+5152], ymm27
	vpsllq ymm27, ymm15, 3
	vmovdqu64 YMMWORD PTR [rdi+5184], ymm24
	vpsllq ymm24, ymm14, 2
	vmovdqu64 YMMWORD PTR [rdi+5216], ymm21
	vpsllq ymm21, ymm13, 2
	vmovdqu64 YMMWORD PTR [rdi+5248], ymm29
	vpsllq ymm29, ymm12, 2
	vmovdqu64 YMMWORD PTR [rdi+5280], ymm22
	vpsllq ymm22, ymm11, 2
	vmovdqu64 YMMWORD PTR [rdi+5312], ymm7
	vpsllq ymm7, ymm10, 2
	vpaddq ymm24, ymm1, ymm24
	vpaddq ymm21, ymm0, ymm21
	vpaddq ymm31, ymm31, ymm29
	vpaddq ymm29, ymm26, ymm22
	vpaddq ymm27, ymm27, ymm7
	vpsubq ymm26, ymm9, ymm24
	vpsubq ymm22, ymm8, ymm21
	vpsubq ymm7, ymm4, ymm31
	vpsubq ymm1, ymm3, ymm29
	vpsubq ymm0, ymm2, ymm27
	vpsllq ymm28, ymm28, 2
	vpsllq ymm19, ymm19, 2
	vpsllq ymm17, ymm17, 2
	vpsllq ymm16, ymm16, 2
	vpsllq ymm15, ymm15, 2
	vpaddq ymm28, ymm24, ymm28
	vpaddq ymm24, ymm21, ymm19
	vpaddq ymm31, ymm31, ymm17
	vpaddq ymm29, ymm29, ymm16
	vpaddq ymm27, ymm27, ymm15
	vpsubq ymm28, ymm28, ymm9
	vpsubq ymm24, ymm24, ymm8
	vpsubq ymm31, ymm31, ymm4
	vpsubq ymm29, ymm29, ymm3
	vpsubq ymm27, ymm27, ymm2
	vmovdqu64 ymm21, YMMWORD PTR [r10+704]
	vpternlogq ymm26, ymm28, ymm21, 216
	vmovdqu64 ymm28, YMMWORD PTR [r10+704]
	vpternlogq ymm22, ymm24, ymm28, 216
	vmovdqu64 ymm28, YMMWORD PTR [r10+704]
	vpternlogq ymm7, ymm31, ymm28, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+704]
	vpternlogq ymm1, ymm29, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+704]
	vpternlogq ymm0, ymm27, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpternlogq ymm26, ymm25, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpternlogq ymm22, ymm30, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpternlogq ymm7, ymm23, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpternlogq ymm1, ymm18, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpternlogq ymm0, ymm20, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+352]
	vpternlogq ymm26, ymm14, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+352]
	vpternlogq ymm22, ymm13, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+352]
	vpternlogq ymm7, ymm12, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+352]
	vpternlogq ymm1, ymm11, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+352]
	vpternlogq ymm0, ymm10, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+992]
	vpaddq ymm31, ymm26, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1024]
	vpaddq ymm30, ymm22, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+128]
	vpaddq ymm29, ymm7, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+1056]
	vpaddq ymm28, ymm1, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+1088]
	vpaddq ymm27, ymm0, ymm27
	vpsraq ymm26, ymm27, 48
	vmovdqu64 ymm25, YMMWORD PTR [r10+224]
	vpandq ymm25, ymm27, ymm25
	vpaddq ymm31, ymm31, ymm26
	vpsllq ymm27, ymm26, 44
	vpsubq ymm30, ymm30, ymm27
	vpsllq ymm27, ymm26, 36
	vpsubq ymm28, ymm28, ymm27
	vpsllq ymm27, ymm26, 16
	vpaddq ymm27, ymm25, ymm27
	vpsraq ymm26, ymm31, 52
	vmovdqu64 ymm10, YMMWORD PTR [r10+256]
	vpandq ymm10, ymm31, ymm10
	vpaddq ymm31, ymm30, ymm26
	vpsraq ymm30, ymm31, 52
	vmovdqu64 ymm11, YMMWORD PTR [r10+256]
	vpandq ymm11, ymm31, ymm11
	vpaddq ymm31, ymm29, ymm30
	vpsraq ymm30, ymm31, 52
	vmovdqu64 ymm12, YMMWORD PTR [r10+256]
	vpandq ymm12, ymm31, ymm12
	vpaddq ymm31, ymm28, ymm30
	vpsraq ymm30, ymm31, 52
	vmovdqu64 ymm13, YMMWORD PTR [r10+256]
	vpandq ymm13, ymm31, ymm13
	vpaddq ymm14, ymm27, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+704]
	vmovdqa64 ymm30, ymm10
	vpternlogq ymm30, ymm5, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [r10+704]
	vmovdqa64 ymm29, ymm11
	vpternlogq ymm29, ymm6, ymm31, 216
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5312]
	vmovdqu64 ymm28, YMMWORD PTR [r10+704]
	vmovdqa64 ymm27, ymm12
	vpternlogq ymm27, ymm31, ymm28, 216
	vmovdqu64 ymm28, YMMWORD PTR [rdi+5280]
	vmovdqu64 ymm26, YMMWORD PTR [r10+704]
	vmovdqa64 ymm25, ymm13
	vpternlogq ymm25, ymm28, ymm26, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+5248]
	vmovdqu64 ymm24, YMMWORD PTR [r10+704]
	vmovdqa64 ymm23, ymm14
	vpternlogq ymm23, ymm26, ymm24, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+5216]
	vpermq ymm24, ymm24, 0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+5184]
	vpermq ymm22, ymm22, 0
	vmovdqu64 ymm21, YMMWORD PTR [rdi+5152]
	vpermq ymm21, ymm21, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+5120]
	vpermq ymm20, ymm20, 0
	vmovdqu64 ymm19, YMMWORD PTR [rdi+5088]
	vpermq ymm19, ymm19, 0
	vmovdqu64 ymm18, YMMWORD PTR [r10+352]
	vpternlogq ymm30, ymm24, ymm18, 216
	vmovdqu64 ymm24, YMMWORD PTR [r10+352]
	vpternlogq ymm29, ymm22, ymm24, 216
	vmovdqu64 ymm24, YMMWORD PTR [r10+352]
	vpternlogq ymm27, ymm21, ymm24, 216
	vmovdqu64 ymm24, YMMWORD PTR [r10+352]
	vpternlogq ymm25, ymm20, ymm24, 216
	vmovdqu64 ymm24, YMMWORD PTR [r10+352]
	vpternlogq ymm23, ymm19, ymm24, 216
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm30, ymm10
	vpxorq ymm22, ymm22, ymm22
	vpmadd52huq ymm22, ymm30, ymm10
	vpmadd52luq ymm22, ymm29, ymm10
	vpmadd52luq ymm22, ymm30, ymm11
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm29, ymm10
	vpmadd52luq ymm21, ymm29, ymm11
	vpmadd52luq ymm21, ymm30, ymm12
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm30, ymm11
	vpmadd52luq ymm20, ymm27, ymm10
	vpaddq ymm21, ymm21, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm29, ymm11
	vpmadd52luq ymm20, ymm27, ymm11
	vpmadd52luq ymm20, ymm30, ymm13
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm27, ymm10
	vpmadd52luq ymm19, ymm29, ymm12
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm30, ymm12
	vpmadd52luq ymm18, ymm25, ymm10
	vpaddq ymm20, ymm20, ymm19
	vpaddq ymm20, ymm20, ymm18
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm27, ymm11
	vpmadd52huq ymm19, ymm25, ymm10
	vpmadd52luq ymm19, ymm29, ymm13
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm29, ymm12
	vpmadd52huq ymm18, ymm30, ymm13
	vpmadd52luq ymm18, ymm23, ymm10
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm27, ymm12
	vpmadd52luq ymm17, ymm25, ymm11
	vpmadd52luq ymm17, ymm30, ymm14
	vpaddq ymm19, ymm19, ymm18
	vpaddq ymm19, ymm19, ymm17
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm27, ymm12
	vpmadd52luq ymm18, ymm25, ymm12
	vpmadd52huq ymm18, ymm30, ymm14
	vpxorq ymm30, ymm30, ymm30
	vpmadd52huq ymm30, ymm25, ymm11
	vpmadd52luq ymm30, ymm27, ymm13
	vpmadd52luq ymm30, ymm23, ymm11
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm29, ymm13
	vpmadd52huq ymm17, ymm23, ymm10
	vpmadd52luq ymm17, ymm29, ymm14
	vpaddq ymm30, ymm18, ymm30
	vpaddq ymm30, ymm30, ymm17
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm25, ymm12
	vpmadd52huq ymm18, ymm23, ymm11
	vpmadd52luq ymm18, ymm27, ymm14
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm27, ymm13
	vpmadd52huq ymm17, ymm29, ymm14
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm25, ymm13
	vpmadd52luq ymm29, ymm23, ymm12
	vpaddq ymm18, ymm18, ymm17
	vpaddq ymm29, ymm18, ymm29
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm25, ymm13
	vpmadd52huq ymm18, ymm27, ymm14
	vpmadd52luq ymm18, ymm25, ymm14
	vpxorq ymm27, ymm27, ymm27
	vpmadd52huq ymm27, ymm23, ymm12
	vpmadd52luq ymm27, ymm23, ymm13
	vpaddq ymm17, ymm18, ymm27
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm23, ymm13
	vpmadd52huq ymm18, ymm25, ymm14
	vpmadd52luq ymm18, ymm23, ymm14
	vpxorq ymm27, ymm27, ymm27
	vpmadd52huq ymm27, ymm23, ymm14
	vmovdqu64 ymm25, YMMWORD PTR [r10+256]
	vpandq ymm25, ymm24, ymm25
	vpsrlq ymm23, ymm24, 52
	vpsllq ymm16, ymm24, 56
	vpsrlq ymm16, ymm16, 12
	vpaddq ymm23, ymm22, ymm23
	vpaddq ymm23, ymm23, ymm16
	vpsrlq ymm25, ymm25, 8
	vpaddq ymm25, ymm21, ymm25
	vpmadd52luq ymm20, ymm24, YMMWORD PTR [r10+288]
	vpmadd52huq ymm19, ymm24, YMMWORD PTR [r10+288]
	vpmadd52luq ymm19, ymm24, YMMWORD PTR [r10+320]
	vpmadd52huq ymm30, ymm24, YMMWORD PTR [r10+320]
	vmovdqu64 ymm24, YMMWORD PTR [r10+256]
	vpandq ymm24, ymm23, ymm24
	vpsrlq ymm22, ymm23, 52
	vpsllq ymm21, ymm23, 56
	vpsrlq ymm21, ymm21, 12
	vpaddq ymm25, ymm25, ymm22
	vpaddq ymm25, ymm25, ymm21
	vpsrlq ymm24, ymm24, 8
	vpaddq ymm24, ymm20, ymm24
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+288]
	vpmadd52huq ymm30, ymm23, YMMWORD PTR [r10+288]
	vpmadd52luq ymm30, ymm23, YMMWORD PTR [r10+320]
	vpmadd52huq ymm29, ymm23, YMMWORD PTR [r10+320]
	vmovdqu64 ymm23, YMMWORD PTR [r10+256]
	vpandq ymm23, ymm25, ymm23
	vpsrlq ymm22, ymm25, 52
	vpsllq ymm21, ymm25, 56
	vpsrlq ymm21, ymm21, 12
	vpaddq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm21
	vpsrlq ymm23, ymm23, 8
	vpaddq ymm23, ymm19, ymm23
	vpmadd52luq ymm30, ymm25, YMMWORD PTR [r10+288]
	vpmadd52huq ymm29, ymm25, YMMWORD PTR [r10+288]
	vpmadd52luq ymm29, ymm25, YMMWORD PTR [r10+320]
	vpmadd52huq ymm17, ymm25, YMMWORD PTR [r10+320]
	vmovdqu64 ymm25, YMMWORD PTR [r10+256]
	vpandq ymm25, ymm24, ymm25
	vpsrlq ymm22, ymm24, 52
	vpsllq ymm21, ymm24, 56
	vpsrlq ymm21, ymm21, 12
	vpaddq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm21
	vpsrlq ymm25, ymm25, 8
	vpaddq ymm30, ymm30, ymm25
	vpmadd52luq ymm29, ymm24, YMMWORD PTR [r10+288]
	vpmadd52huq ymm17, ymm24, YMMWORD PTR [r10+288]
	vpmadd52luq ymm17, ymm24, YMMWORD PTR [r10+320]
	vpmadd52huq ymm18, ymm24, YMMWORD PTR [r10+320]
	vmovdqu64 ymm25, YMMWORD PTR [r10+256]
	vpandq ymm25, ymm23, ymm25
	vpsrlq ymm24, ymm23, 52
	vpsllq ymm22, ymm23, 56
	vpsrlq ymm22, ymm22, 12
	vpaddq ymm30, ymm30, ymm24
	vpaddq ymm15, ymm30, ymm22
	vpsrlq ymm30, ymm25, 8
	vpaddq ymm16, ymm29, ymm30
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+288]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+288]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+320]
	vpmadd52huq ymm27, ymm23, YMMWORD PTR [r10+320]
	vpermq ymm30, ymm15, 170
	vpermq ymm29, ymm16, 170
	vpermq ymm25, ymm17, 170
	vpermq ymm24, ymm18, 170
	vpermq ymm23, ymm27, 170
	vpsllq ymm30, ymm30, 2
	vpsllq ymm29, ymm29, 2
	vpsllq ymm25, ymm25, 2
	vpsllq ymm24, ymm24, 2
	vpsllq ymm23, ymm23, 2
	vpsubq ymm30, ymm15, ymm30
	vpsubq ymm29, ymm16, ymm29
	vpsubq ymm25, ymm17, ymm25
	vpsubq ymm24, ymm18, ymm24
	vpsubq ymm23, ymm27, ymm23
	vpaddq ymm0, ymm30, ymm30
	vpaddq ymm1, ymm29, ymm29
	vpaddq ymm2, ymm25, ymm25
	vpaddq ymm3, ymm24, ymm24
	vpaddq ymm4, ymm23, ymm23
	vmovdqa64 ymm7, ymm31
	vmovdqa64 ymm8, ymm28
	vmovdqa64 ymm9, ymm26
	vmovdqa64 ymm19, ymm27
	jmp 21f
20:
	vmovdqu64 ymm31, YMMWORD PTR [r9]
	vpsraq ymm30, ymm24, 48
	vmovdqu64 ymm29, YMMWORD PTR [r10+224]
	vpandq ymm29, ymm24, ymm29
	vpaddq ymm28, ymm20, ymm30
	vpsllq ymm27, ymm30, 44
	vpsubq ymm27, ymm21, ymm27
	vpsllq ymm26, ymm30, 36
	vpsubq ymm26, ymm23, ymm26
	vpsllq ymm30, ymm30, 16
	vpaddq ymm30, ymm29, ymm30
	vpsraq ymm29, ymm28, 52
	vmovdqu64 ymm25, YMMWORD PTR [r10+256]
	vpandq ymm25, ymm28, ymm25
	vpaddq ymm29, ymm27, ymm29
	vpsraq ymm28, ymm29, 52
	vmovdqu64 ymm27, YMMWORD PTR [r10+256]
	vpandq ymm27, ymm29, ymm27
	vpaddq ymm29, ymm22, ymm28
	vpsraq ymm28, ymm29, 52
	vmovdqu64 ymm24, YMMWORD PTR [r10+256]
	vpandq ymm24, ymm29, ymm24
	vpaddq ymm29, ymm26, ymm28
	vpsraq ymm28, ymm29, 52
	vmovdqu64 ymm26, YMMWORD PTR [r10+256]
	vpandq ymm26, ymm29, ymm26
	vpaddq ymm30, ymm30, ymm28
	vpermq ymm10, ymm25, 80
	vpermq ymm11, ymm27, 80
	vpermq ymm12, ymm24, 80
	vpermq ymm13, ymm26, 80
	vpermq ymm14, ymm30, 80
	vpermq ymm5, ymm25, 170
	vpermq ymm6, ymm27, 170
	vpermq ymm7, ymm24, 170
	vpermq ymm8, ymm26, 170
	vpermq ymm9, ymm30, 170
	vpermq ymm0, ymm25, 255
	vpermq ymm1, ymm27, 255
	vpermq ymm2, ymm24, 255
	vpermq ymm3, ymm26, 255
	vpermq ymm4, ymm30, 255
	vpxorq ymm30, ymm30, ymm30
	vpsubq ymm29, ymm30, ymm0
	vpsubq ymm28, ymm30, ymm1
	vpsubq ymm27, ymm30, ymm2
	vpsubq ymm26, ymm30, ymm3
	vpsubq ymm30, ymm30, ymm4
	vpternlogq ymm0, ymm29, ymm31, 216
	vpternlogq ymm1, ymm28, ymm31, 216
	vpternlogq ymm2, ymm27, ymm31, 216
	vpternlogq ymm3, ymm26, ymm31, 216
	vpternlogq ymm4, ymm30, ymm31, 216
	vpxorq ymm31, ymm31, ymm31
	vpmadd52luq ymm31, ymm10, ymm10
	vpxorq ymm30, ymm30, ymm30
	vpmadd52luq ymm30, ymm10, ymm11
	vpaddq ymm30, ymm30, ymm30
	vpmadd52huq ymm30, ymm10, ymm10
	vpxorq ymm29, ymm29, ymm29
	vpmadd52huq ymm29, ymm10, ymm11
	vpmadd52luq ymm29, ymm10, ymm12
	vpaddq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm11, ymm11
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm10, ymm12
	vpmadd52luq ymm28, ymm11, ymm12
	vpmadd52luq ymm28, ymm10, ymm13
	vpaddq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm11, ymm11
	vpxorq ymm27, ymm27, ymm27
	vpmadd52huq ymm27, ymm11, ymm12
	vpmadd52luq ymm27, ymm11, ymm13
	vpxorq ymm26, ymm26, ymm26
	vpmadd52huq ymm26, ymm10, ymm13
	vpmadd52luq ymm26, ymm10, ymm14
	vpaddq ymm27, ymm27, ymm26
	vpaddq ymm27, ymm27, ymm27
	vpmadd52luq ymm27, ymm12, ymm12
	vpxorq ymm26, ymm26, ymm26
	vpmadd52huq ymm26, ymm11, ymm13
	vpmadd52huq ymm26, ymm10, ymm14
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm12, ymm13
	vpmadd52luq ymm25, ymm11, ymm14
	vpaddq ymm26, ymm26, ymm25
	vpaddq ymm26, ymm26, ymm26
	vpmadd52huq ymm26, ymm12, ymm12
	vpxorq ymm25, ymm25, ymm25
	vpmadd52huq ymm25, ymm12, ymm13
	vpmadd52huq ymm25, ymm11, ymm14
	vpmadd52luq ymm25, ymm12, ymm14
	vpaddq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm13, ymm13
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm12, ymm14
	vpmadd52luq ymm24, ymm13, ymm14
	vpaddq ymm17, ymm24, ymm24
	vpmadd52huq ymm17, ymm13, ymm13
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm13, ymm14
	vpaddq ymm18, ymm24, ymm24
	vpmadd52luq ymm18, ymm14, ymm14
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm14, ymm14
	vmovdqu64 ymm24, YMMWORD PTR [r10+256]
	vpandq ymm24, ymm31, ymm24
	vpsrlq ymm23, ymm31, 52
	vpsllq ymm22, ymm31, 56
	vpsrlq ymm22, ymm22, 12
	vpaddq ymm30, ymm30, ymm23
	vpaddq ymm30, ymm30, ymm22
	vpsrlq ymm24, ymm24, 8
	vpaddq ymm29, ymm29, ymm24
	vpmadd52luq ymm28, ymm31, YMMWORD PTR [r10+288]
	vpmadd52huq ymm27, ymm31, YMMWORD PTR [r10+288]
	vpmadd52luq ymm27, ymm31, YMMWORD PTR [r10+320]
	vpmadd52huq ymm26, ymm31, YMMWORD PTR [r10+320]
	vmovdqu64 ymm31, YMMWORD PTR [r10+256]
	vpandq ymm31, ymm30, ymm31
	vpsrlq ymm24, ymm30, 52
	vpsllq ymm23, ymm30, 56
	vpsrlq ymm23, ymm23, 12
	vpaddq ymm29, ymm29, ymm24
	vpaddq ymm29, ymm29, ymm23
	vpsrlq ymm31, ymm31, 8
	vpaddq ymm31, ymm28, ymm31
	vpmadd52luq ymm27, ymm30, YMMWORD PTR [r10+288]
	vpmadd52huq ymm26, ymm30, YMMWORD PTR [r10+288]
	vpmadd52luq ymm26, ymm30, YMMWORD PTR [r10+320]
	vpmadd52huq ymm25, ymm30, YMMWORD PTR [r10+320]
	vmovdqu64 ymm30, YMMWORD PTR [r10+256]
	vpandq ymm30, ymm29, ymm30
	vpsrlq ymm28, ymm29, 52
	vpsllq ymm24, ymm29, 56
	vpsrlq ymm24, ymm24, 12
	vpaddq ymm31, ymm31, ymm28
	vpaddq ymm31, ymm31, ymm24
	vpsrlq ymm30, ymm30, 8
	vpaddq ymm30, ymm27, ymm30
	vpmadd52luq ymm26, ymm29, YMMWORD PTR [r10+288]
	vpmadd52huq ymm25, ymm29, YMMWORD PTR [r10+288]
	vpmadd52luq ymm25, ymm29, YMMWORD PTR [r10+320]
	vpmadd52huq ymm17, ymm29, YMMWORD PTR [r10+320]
	vmovdqu64 ymm29, YMMWORD PTR [r10+256]
	vpandq ymm29, ymm31, ymm29
	vpsrlq ymm28, ymm31, 52
	vpsllq ymm27, ymm31, 56
	vpsrlq ymm27, ymm27, 12
	vpaddq ymm30, ymm30, ymm28
	vpaddq ymm30, ymm30, ymm27
	vpsrlq ymm29, ymm29, 8
	vpaddq ymm29, ymm26, ymm29
	vpmadd52luq ymm25, ymm31, YMMWORD PTR [r10+288]
	vpmadd52huq ymm17, ymm31, YMMWORD PTR [r10+288]
	vpmadd52luq ymm17, ymm31, YMMWORD PTR [r10+320]
	vpmadd52huq ymm18, ymm31, YMMWORD PTR [r10+320]
	vmovdqu64 ymm31, YMMWORD PTR [r10+256]
	vpandq ymm31, ymm30, ymm31
	vpsrlq ymm28, ymm30, 52
	vpsllq ymm27, ymm30, 56
	vpsrlq ymm27, ymm27, 12
	vpaddq ymm29, ymm29, ymm28
	vpaddq ymm15, ymm29, ymm27
	vpsrlq ymm31, ymm31, 8
	vpaddq ymm16, ymm25, ymm31
	vpmadd52luq ymm17, ymm30, YMMWORD PTR [r10+288]
	vpmadd52huq ymm18, ymm30, YMMWORD PTR [r10+288]
	vpmadd52luq ymm18, ymm30, YMMWORD PTR [r10+320]
	vpmadd52huq ymm19, ymm30, YMMWORD PTR [r10+320]
	mov r11d, 1
21:
	ret
	.cfi_endproc
	.p2align 6
