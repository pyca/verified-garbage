// The functions of `src/internal/vg_p521_add_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_add_ifma:
	test r15, r15
	je 20f
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3680]
	vpsubq ymm0, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3328]
	vpternlogq ymm0, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3712]
	vpsubq ymm1, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3360]
	vpternlogq ymm1, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3744]
	vpsubq ymm2, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3392]
	vpternlogq ymm2, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3776]
	vpsubq ymm3, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3424]
	vpternlogq ymm3, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3808]
	vpsubq ymm4, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3456]
	vpternlogq ymm4, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3840]
	vpsubq ymm5, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3488]
	vpternlogq ymm5, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3872]
	vpsubq ymm6, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3520]
	vpternlogq ymm6, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3904]
	vpsubq ymm7, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
	vpternlogq ymm7, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3936]
	vpsubq ymm8, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3584]
	vpternlogq ymm8, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3968]
	vpsubq ymm9, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
	vpternlogq ymm9, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4000]
	vpsubq ymm10, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3648]
	vpternlogq ymm10, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm0, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4384]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm0, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm11, ymm23
	vpternlogq ymm11, ymm24, ymm29, 216
	vmovdqa64 ymm0, ymm23
	vpternlogq ymm0, ymm25, ymm29, 216
	vpternlogq ymm0, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm1, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4416]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm1, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm12, ymm23
	vpternlogq ymm12, ymm24, ymm29, 216
	vmovdqa64 ymm1, ymm23
	vpternlogq ymm1, ymm25, ymm29, 216
	vpternlogq ymm1, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm2, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4448]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm2, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm13, ymm23
	vpternlogq ymm13, ymm24, ymm29, 216
	vmovdqa64 ymm2, ymm23
	vpternlogq ymm2, ymm25, ymm29, 216
	vpternlogq ymm2, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm3, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4480]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm3, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm14, ymm23
	vpternlogq ymm14, ymm24, ymm29, 216
	vmovdqa64 ymm3, ymm23
	vpternlogq ymm3, ymm25, ymm29, 216
	vpternlogq ymm3, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm4, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4512]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm4, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm15, ymm23
	vpternlogq ymm15, ymm24, ymm29, 216
	vmovdqa64 ymm4, ymm23
	vpternlogq ymm4, ymm25, ymm29, 216
	vpternlogq ymm4, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm5, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4544]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm5, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm16, ymm23
	vpternlogq ymm16, ymm24, ymm29, 216
	vmovdqa64 ymm5, ymm23
	vpternlogq ymm5, ymm25, ymm29, 216
	vpternlogq ymm5, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm6, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4576]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm6, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm17, ymm23
	vpternlogq ymm17, ymm24, ymm29, 216
	vmovdqa64 ymm6, ymm23
	vpternlogq ymm6, ymm25, ymm29, 216
	vpternlogq ymm6, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm7, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4608]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm7, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm18, ymm23
	vpternlogq ymm18, ymm24, ymm29, 216
	vmovdqa64 ymm7, ymm23
	vpternlogq ymm7, ymm25, ymm29, 216
	vpternlogq ymm7, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm8, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4640]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm8, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm19, ymm23
	vpternlogq ymm19, ymm24, ymm29, 216
	vmovdqa64 ymm8, ymm23
	vpternlogq ymm8, ymm25, ymm29, 216
	vpternlogq ymm8, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm9, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm9, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm20, ymm23
	vpternlogq ymm20, ymm24, ymm29, 216
	vmovdqa64 ymm9, ymm23
	vpternlogq ymm9, ymm25, ymm29, 216
	vpternlogq ymm9, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm10, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4704]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm10, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm21, ymm23
	vpternlogq ymm21, ymm24, ymm29, 216
	vmovdqa64 ymm10, ymm23
	vpternlogq ymm10, ymm25, ymm29, 216
	vpternlogq ymm10, ymm26, ymm30, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpaddq ymm22, ymm0, ymm0
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm0, 170
	vpermq ymm11, ymm0, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3680]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4384]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm24
	vpternlogq ymm0, ymm22, ymm29, 216
	vpternlogq ymm0, ymm26, ymm30, 216
	vpternlogq ymm0, ymm24, ymm31, 216
	vpternlogq ymm11, ymm22, ymm29, 216
	vpternlogq ymm11, ymm24, ymm31, 216
	vpaddq ymm22, ymm1, ymm1
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm1, 170
	vpermq ymm12, ymm1, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3712]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm1, YMMWORD PTR [rdi+4416]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm24
	vpternlogq ymm1, ymm22, ymm29, 216
	vpternlogq ymm1, ymm26, ymm30, 216
	vpternlogq ymm1, ymm24, ymm31, 216
	vpternlogq ymm12, ymm22, ymm29, 216
	vpternlogq ymm12, ymm24, ymm31, 216
	vpaddq ymm22, ymm2, ymm2
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm2, 170
	vpermq ymm13, ymm2, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3744]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4448]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm24
	vpternlogq ymm2, ymm22, ymm29, 216
	vpternlogq ymm2, ymm26, ymm30, 216
	vpternlogq ymm2, ymm24, ymm31, 216
	vpternlogq ymm13, ymm22, ymm29, 216
	vpternlogq ymm13, ymm24, ymm31, 216
	vpaddq ymm22, ymm3, ymm3
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm3, 170
	vpermq ymm14, ymm3, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3776]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm3, YMMWORD PTR [rdi+4480]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm24
	vpternlogq ymm3, ymm22, ymm29, 216
	vpternlogq ymm3, ymm26, ymm30, 216
	vpternlogq ymm3, ymm24, ymm31, 216
	vpternlogq ymm14, ymm22, ymm29, 216
	vpternlogq ymm14, ymm24, ymm31, 216
	vpaddq ymm22, ymm4, ymm4
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm4, 170
	vpermq ymm15, ymm4, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3808]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm4, YMMWORD PTR [rdi+4512]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm24
	vpternlogq ymm4, ymm22, ymm29, 216
	vpternlogq ymm4, ymm26, ymm30, 216
	vpternlogq ymm4, ymm24, ymm31, 216
	vpternlogq ymm15, ymm22, ymm29, 216
	vpternlogq ymm15, ymm24, ymm31, 216
	vpaddq ymm22, ymm5, ymm5
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm5, 170
	vpermq ymm16, ymm5, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3840]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm5, YMMWORD PTR [rdi+4544]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm24
	vpternlogq ymm5, ymm22, ymm29, 216
	vpternlogq ymm5, ymm26, ymm30, 216
	vpternlogq ymm5, ymm24, ymm31, 216
	vpternlogq ymm16, ymm22, ymm29, 216
	vpternlogq ymm16, ymm24, ymm31, 216
	vpaddq ymm22, ymm6, ymm6
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm6, 170
	vpermq ymm17, ymm6, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3872]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4576]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm24
	vpternlogq ymm6, ymm22, ymm29, 216
	vpternlogq ymm6, ymm26, ymm30, 216
	vpternlogq ymm6, ymm24, ymm31, 216
	vpternlogq ymm17, ymm22, ymm29, 216
	vpternlogq ymm17, ymm24, ymm31, 216
	vpaddq ymm22, ymm7, ymm7
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm7, 170
	vpermq ymm18, ymm7, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3904]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm7, YMMWORD PTR [rdi+4608]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm24
	vpternlogq ymm7, ymm22, ymm29, 216
	vpternlogq ymm7, ymm26, ymm30, 216
	vpternlogq ymm7, ymm24, ymm31, 216
	vpternlogq ymm18, ymm22, ymm29, 216
	vpternlogq ymm18, ymm24, ymm31, 216
	vpaddq ymm22, ymm8, ymm8
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm8, 170
	vpermq ymm19, ymm8, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3936]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4640]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm24
	vpternlogq ymm8, ymm22, ymm29, 216
	vpternlogq ymm8, ymm26, ymm30, 216
	vpternlogq ymm8, ymm24, ymm31, 216
	vpternlogq ymm19, ymm22, ymm29, 216
	vpternlogq ymm19, ymm24, ymm31, 216
	vpaddq ymm22, ymm9, ymm9
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm9, 170
	vpermq ymm20, ymm9, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3968]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm9, YMMWORD PTR [rdi+4672]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm24
	vpternlogq ymm9, ymm22, ymm29, 216
	vpternlogq ymm9, ymm26, ymm30, 216
	vpternlogq ymm9, ymm24, ymm31, 216
	vpternlogq ymm20, ymm22, ymm29, 216
	vpternlogq ymm20, ymm24, ymm31, 216
	vpaddq ymm22, ymm10, ymm10
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm10, 170
	vpermq ymm21, ymm10, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4000]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4704]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm24
	vpternlogq ymm10, ymm22, ymm29, 216
	vpternlogq ymm10, ymm26, ymm30, 216
	vpternlogq ymm10, ymm24, ymm31, 216
	vpternlogq ymm21, ymm22, ymm29, 216
	vpternlogq ymm21, ymm24, ymm31, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm22, ymm0, 85
	vpsubq ymm23, ymm0, ymm22
	vpermq ymm24, ymm0, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm0, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm0, ymm23, ymm26
	vpaddq ymm11, ymm23, ymm26
	vpternlogq ymm11, ymm22, ymm28, 216
	vpternlogq ymm11, ymm25, ymm29, 216
	vpternlogq ymm11, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4032]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4384]
	vpternlogq ymm0, ymm26, ymm29, 216
	vpternlogq ymm0, ymm24, ymm28, 216
	vpternlogq ymm0, ymm23, ymm31, 216
	vpermq ymm22, ymm1, 85
	vpsubq ymm23, ymm1, ymm22
	vpermq ymm24, ymm1, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm1, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm1, ymm23, ymm26
	vpaddq ymm12, ymm23, ymm26
	vpternlogq ymm12, ymm22, ymm28, 216
	vpternlogq ymm12, ymm25, ymm29, 216
	vpternlogq ymm12, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4064]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4416]
	vpternlogq ymm1, ymm26, ymm29, 216
	vpternlogq ymm1, ymm24, ymm28, 216
	vpternlogq ymm1, ymm23, ymm31, 216
	vpermq ymm22, ymm2, 85
	vpsubq ymm23, ymm2, ymm22
	vpermq ymm24, ymm2, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm2, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm2, ymm23, ymm26
	vpaddq ymm13, ymm23, ymm26
	vpternlogq ymm13, ymm22, ymm28, 216
	vpternlogq ymm13, ymm25, ymm29, 216
	vpternlogq ymm13, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4096]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4448]
	vpternlogq ymm2, ymm26, ymm29, 216
	vpternlogq ymm2, ymm24, ymm28, 216
	vpternlogq ymm2, ymm23, ymm31, 216
	vpermq ymm22, ymm3, 85
	vpsubq ymm23, ymm3, ymm22
	vpermq ymm24, ymm3, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm3, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm3, ymm23, ymm26
	vpaddq ymm14, ymm23, ymm26
	vpternlogq ymm14, ymm22, ymm28, 216
	vpternlogq ymm14, ymm25, ymm29, 216
	vpternlogq ymm14, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4128]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4480]
	vpternlogq ymm3, ymm26, ymm29, 216
	vpternlogq ymm3, ymm24, ymm28, 216
	vpternlogq ymm3, ymm23, ymm31, 216
	vpermq ymm22, ymm4, 85
	vpsubq ymm23, ymm4, ymm22
	vpermq ymm24, ymm4, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm4, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm4, ymm23, ymm26
	vpaddq ymm15, ymm23, ymm26
	vpternlogq ymm15, ymm22, ymm28, 216
	vpternlogq ymm15, ymm25, ymm29, 216
	vpternlogq ymm15, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4160]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4512]
	vpternlogq ymm4, ymm26, ymm29, 216
	vpternlogq ymm4, ymm24, ymm28, 216
	vpternlogq ymm4, ymm23, ymm31, 216
	vpermq ymm22, ymm5, 85
	vpsubq ymm23, ymm5, ymm22
	vpermq ymm24, ymm5, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm5, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm5, ymm23, ymm26
	vpaddq ymm16, ymm23, ymm26
	vpternlogq ymm16, ymm22, ymm28, 216
	vpternlogq ymm16, ymm25, ymm29, 216
	vpternlogq ymm16, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4192]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4544]
	vpternlogq ymm5, ymm26, ymm29, 216
	vpternlogq ymm5, ymm24, ymm28, 216
	vpternlogq ymm5, ymm23, ymm31, 216
	vpermq ymm22, ymm6, 85
	vpsubq ymm23, ymm6, ymm22
	vpermq ymm24, ymm6, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm6, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm6, ymm23, ymm26
	vpaddq ymm17, ymm23, ymm26
	vpternlogq ymm17, ymm22, ymm28, 216
	vpternlogq ymm17, ymm25, ymm29, 216
	vpternlogq ymm17, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4224]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4576]
	vpternlogq ymm6, ymm26, ymm29, 216
	vpternlogq ymm6, ymm24, ymm28, 216
	vpternlogq ymm6, ymm23, ymm31, 216
	vpermq ymm22, ymm7, 85
	vpsubq ymm23, ymm7, ymm22
	vpermq ymm24, ymm7, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm7, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm7, ymm23, ymm26
	vpaddq ymm18, ymm23, ymm26
	vpternlogq ymm18, ymm22, ymm28, 216
	vpternlogq ymm18, ymm25, ymm29, 216
	vpternlogq ymm18, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4256]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4608]
	vpternlogq ymm7, ymm26, ymm29, 216
	vpternlogq ymm7, ymm24, ymm28, 216
	vpternlogq ymm7, ymm23, ymm31, 216
	vpermq ymm22, ymm8, 85
	vpsubq ymm23, ymm8, ymm22
	vpermq ymm24, ymm8, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm8, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm8, ymm23, ymm26
	vpaddq ymm19, ymm23, ymm26
	vpternlogq ymm19, ymm22, ymm28, 216
	vpternlogq ymm19, ymm25, ymm29, 216
	vpternlogq ymm19, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4288]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4640]
	vpternlogq ymm8, ymm26, ymm29, 216
	vpternlogq ymm8, ymm24, ymm28, 216
	vpternlogq ymm8, ymm23, ymm31, 216
	vpermq ymm22, ymm9, 85
	vpsubq ymm23, ymm9, ymm22
	vpermq ymm24, ymm9, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm9, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm9, ymm23, ymm26
	vpaddq ymm20, ymm23, ymm26
	vpternlogq ymm20, ymm22, ymm28, 216
	vpternlogq ymm20, ymm25, ymm29, 216
	vpternlogq ymm20, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4320]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4672]
	vpternlogq ymm9, ymm26, ymm29, 216
	vpternlogq ymm9, ymm24, ymm28, 216
	vpternlogq ymm9, ymm23, ymm31, 216
	vpermq ymm22, ymm10, 85
	vpsubq ymm23, ymm10, ymm22
	vpermq ymm24, ymm10, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm10, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm10, ymm23, ymm26
	vpaddq ymm21, ymm23, ymm26
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm25, ymm29, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4352]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4704]
	vpternlogq ymm10, ymm26, ymm29, 216
	vpternlogq ymm10, ymm24, ymm28, 216
	vpternlogq ymm10, ymm23, ymm31, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm22, ymm0, 255
	vpermq ymm23, ymm0, 85
	vpsubq ymm23, ymm0, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4384]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm0, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm0, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm23
	vpermq ymm22, ymm1, 255
	vpermq ymm23, ymm1, 85
	vpsubq ymm23, ymm1, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4416]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm1, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm1, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm23
	vpermq ymm22, ymm2, 255
	vpermq ymm23, ymm2, 85
	vpsubq ymm23, ymm2, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4448]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm2, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm2, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm23
	vpermq ymm22, ymm3, 255
	vpermq ymm23, ymm3, 85
	vpsubq ymm23, ymm3, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4480]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm3, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm3, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm23
	vpermq ymm22, ymm4, 255
	vpermq ymm23, ymm4, 85
	vpsubq ymm23, ymm4, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4512]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm4, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm4, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm23
	vpermq ymm22, ymm5, 255
	vpermq ymm23, ymm5, 85
	vpsubq ymm23, ymm5, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4544]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm5, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm5, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm23
	vpermq ymm22, ymm6, 255
	vpermq ymm23, ymm6, 85
	vpsubq ymm23, ymm6, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4576]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm6, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm6, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm23
	vpermq ymm22, ymm7, 255
	vpermq ymm23, ymm7, 85
	vpsubq ymm23, ymm7, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4608]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm7, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm7, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm23
	vpermq ymm22, ymm8, 255
	vpermq ymm23, ymm8, 85
	vpsubq ymm23, ymm8, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4640]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm8, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm8, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm23
	vpermq ymm22, ymm9, 255
	vpermq ymm23, ymm9, 85
	vpsubq ymm23, ymm9, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4672]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm9, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm9, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm23
	vpermq ymm22, ymm10, 255
	vpermq ymm23, ymm10, 85
	vpsubq ymm23, ymm10, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4704]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm10, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm10, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm23
	jmp 21f
20:
	xor eax, eax
	mov QWORD PTR [rdi+3384], rax
	mov QWORD PTR [rdi+3416], rax
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3480], rax
	mov QWORD PTR [rdi+3512], rax
	mov QWORD PTR [rdi+3544], rax
	mov QWORD PTR [rdi+3576], rax
	mov QWORD PTR [rdi+3608], rax
	mov QWORD PTR [rdi+3640], rax
	mov QWORD PTR [rdi+3672], rax
	mov eax, 1
	mov QWORD PTR [rdi+3352], rax
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3328]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm23
	vpermq ymm26, ymm0, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3360]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm23
	vpermq ymm26, ymm1, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3392]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm23
	vpermq ymm26, ymm2, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3424]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm23
	vpermq ymm26, ymm3, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3456]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm23
	vpermq ymm26, ymm4, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3488]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm23
	vpermq ymm26, ymm5, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3520]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm23
	vpermq ymm26, ymm6, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3552]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm23
	vpermq ymm26, ymm7, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3584]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm23
	vpermq ymm26, ymm8, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3616]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm23
	vpermq ymm26, ymm9, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3648]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm23
	vpermq ymm26, ymm10, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm24
	mov r15d, 1
21:
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4032]
	vpermq ymm0, ymm0, 212
	vmovdqu64 ymm1, YMMWORD PTR [rdi+4064]
	vpermq ymm1, ymm1, 212
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4096]
	vpermq ymm2, ymm2, 212
	vmovdqu64 ymm3, YMMWORD PTR [rdi+4128]
	vpermq ymm3, ymm3, 212
	vmovdqu64 ymm4, YMMWORD PTR [rdi+4160]
	vpermq ymm4, ymm4, 212
	vmovdqu64 ymm5, YMMWORD PTR [rdi+4192]
	vpermq ymm5, ymm5, 212
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4224]
	vpermq ymm6, ymm6, 212
	vmovdqu64 ymm7, YMMWORD PTR [rdi+4256]
	vpermq ymm7, ymm7, 212
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4288]
	vpermq ymm8, ymm8, 212
	vmovdqu64 ymm9, YMMWORD PTR [rdi+4320]
	vpermq ymm9, ymm9, 212
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4352]
	vpermq ymm10, ymm10, 212
	ret
	.p2align 6
