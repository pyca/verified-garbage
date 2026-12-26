// The functions of `src/internal/vg_p521_table_add_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_table_add_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+128]
	vpermq ymm22, ymm0, 85
	vpermq ymm23, ymm0, 170
	vpermq ymm24, ymm0, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm11, ymm22, ymm24
	vpternlogq ymm0, ymm11, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3680]
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm0, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4032]
	vpternlogq ymm0, ymm26, ymm29, 216
	vpternlogq ymm0, ymm11, ymm30, 216
	vpternlogq ymm11, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm25
	vpermq ymm22, ymm1, 85
	vpermq ymm23, ymm1, 170
	vpermq ymm24, ymm1, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm12, ymm22, ymm24
	vpternlogq ymm1, ymm12, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3712]
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm1, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4064]
	vpternlogq ymm1, ymm26, ymm29, 216
	vpternlogq ymm1, ymm12, ymm30, 216
	vpternlogq ymm12, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm25
	vpermq ymm22, ymm2, 85
	vpermq ymm23, ymm2, 170
	vpermq ymm24, ymm2, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm13, ymm22, ymm24
	vpternlogq ymm2, ymm13, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3744]
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm2, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4096]
	vpternlogq ymm2, ymm26, ymm29, 216
	vpternlogq ymm2, ymm13, ymm30, 216
	vpternlogq ymm13, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm25
	vpermq ymm22, ymm3, 85
	vpermq ymm23, ymm3, 170
	vpermq ymm24, ymm3, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm14, ymm22, ymm24
	vpternlogq ymm3, ymm14, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3776]
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm3, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4128]
	vpternlogq ymm3, ymm26, ymm29, 216
	vpternlogq ymm3, ymm14, ymm30, 216
	vpternlogq ymm14, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm25
	vpermq ymm22, ymm4, 85
	vpermq ymm23, ymm4, 170
	vpermq ymm24, ymm4, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm15, ymm22, ymm24
	vpternlogq ymm4, ymm15, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3808]
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm4, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4160]
	vpternlogq ymm4, ymm26, ymm29, 216
	vpternlogq ymm4, ymm15, ymm30, 216
	vpternlogq ymm15, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm25
	vpermq ymm22, ymm5, 85
	vpermq ymm23, ymm5, 170
	vpermq ymm24, ymm5, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm16, ymm22, ymm24
	vpternlogq ymm5, ymm16, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3840]
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm5, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4192]
	vpternlogq ymm5, ymm26, ymm29, 216
	vpternlogq ymm5, ymm16, ymm30, 216
	vpternlogq ymm16, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm25
	vpermq ymm22, ymm6, 85
	vpermq ymm23, ymm6, 170
	vpermq ymm24, ymm6, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm17, ymm22, ymm24
	vpternlogq ymm6, ymm17, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3872]
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm6, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4224]
	vpternlogq ymm6, ymm26, ymm29, 216
	vpternlogq ymm6, ymm17, ymm30, 216
	vpternlogq ymm17, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm25
	vpermq ymm22, ymm7, 85
	vpermq ymm23, ymm7, 170
	vpermq ymm24, ymm7, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm18, ymm22, ymm24
	vpternlogq ymm7, ymm18, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3904]
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm7, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4256]
	vpternlogq ymm7, ymm26, ymm29, 216
	vpternlogq ymm7, ymm18, ymm30, 216
	vpternlogq ymm18, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm25
	vpermq ymm22, ymm8, 85
	vpermq ymm23, ymm8, 170
	vpermq ymm24, ymm8, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm19, ymm22, ymm24
	vpternlogq ymm8, ymm19, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3936]
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm8, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4288]
	vpternlogq ymm8, ymm26, ymm29, 216
	vpternlogq ymm8, ymm19, ymm30, 216
	vpternlogq ymm19, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm25
	vpermq ymm22, ymm9, 85
	vpermq ymm23, ymm9, 170
	vpermq ymm24, ymm9, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm20, ymm22, ymm24
	vpternlogq ymm9, ymm20, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3968]
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm9, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4320]
	vpternlogq ymm9, ymm26, ymm29, 216
	vpternlogq ymm9, ymm20, ymm30, 216
	vpternlogq ymm20, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm25
	vpermq ymm22, ymm10, 85
	vpermq ymm23, ymm10, 170
	vpermq ymm24, ymm10, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm21, ymm22, ymm24
	vpternlogq ymm10, ymm21, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4000]
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vpermq ymm10, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4352]
	vpternlogq ymm10, ymm26, ymm29, 216
	vpternlogq ymm10, ymm21, ymm30, 216
	vpternlogq ymm21, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm25
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+152]
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vpermq ymm22, ymm0, 0
	vpermq ymm23, ymm0, 85
	vpermq ymm11, ymm0, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4384]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm25
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vpternlogq ymm0, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm25, ymm0, 170
	vpternlogq ymm11, ymm24, ymm29, 216
	vpternlogq ymm11, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm22
	vpermq ymm22, ymm1, 0
	vpermq ymm23, ymm1, 85
	vpermq ymm12, ymm1, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4416]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm25
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vpternlogq ymm1, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm25, ymm1, 170
	vpternlogq ymm12, ymm24, ymm29, 216
	vpternlogq ymm12, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm22
	vpermq ymm22, ymm2, 0
	vpermq ymm23, ymm2, 85
	vpermq ymm13, ymm2, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4448]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm25
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vpternlogq ymm2, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm25, ymm2, 170
	vpternlogq ymm13, ymm24, ymm29, 216
	vpternlogq ymm13, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm22
	vpermq ymm22, ymm3, 0
	vpermq ymm23, ymm3, 85
	vpermq ymm14, ymm3, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4480]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm25
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vpternlogq ymm3, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm25, ymm3, 170
	vpternlogq ymm14, ymm24, ymm29, 216
	vpternlogq ymm14, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm22
	vpermq ymm22, ymm4, 0
	vpermq ymm23, ymm4, 85
	vpermq ymm15, ymm4, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4512]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm25
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vpternlogq ymm4, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm25, ymm4, 170
	vpternlogq ymm15, ymm24, ymm29, 216
	vpternlogq ymm15, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm22
	vpermq ymm22, ymm5, 0
	vpermq ymm23, ymm5, 85
	vpermq ymm16, ymm5, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4544]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm25
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vpternlogq ymm5, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm25, ymm5, 170
	vpternlogq ymm16, ymm24, ymm29, 216
	vpternlogq ymm16, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm22
	vpermq ymm22, ymm6, 0
	vpermq ymm23, ymm6, 85
	vpermq ymm17, ymm6, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4576]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm25
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vpternlogq ymm6, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm25, ymm6, 170
	vpternlogq ymm17, ymm24, ymm29, 216
	vpternlogq ymm17, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm22
	vpermq ymm22, ymm7, 0
	vpermq ymm23, ymm7, 85
	vpermq ymm18, ymm7, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4608]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm25
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vpternlogq ymm7, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm25, ymm7, 170
	vpternlogq ymm18, ymm24, ymm29, 216
	vpternlogq ymm18, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm22
	vpermq ymm22, ymm8, 0
	vpermq ymm23, ymm8, 85
	vpermq ymm19, ymm8, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4640]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm25
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vpternlogq ymm8, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm25, ymm8, 170
	vpternlogq ymm19, ymm24, ymm29, 216
	vpternlogq ymm19, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm22
	vpermq ymm22, ymm9, 0
	vpermq ymm23, ymm9, 85
	vpermq ymm20, ymm9, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4672]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm25
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vpternlogq ymm9, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm25, ymm9, 170
	vpternlogq ymm20, ymm24, ymm29, 216
	vpternlogq ymm20, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm22
	vpermq ymm22, ymm10, 0
	vpermq ymm23, ymm10, 85
	vpermq ymm21, ymm10, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4704]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm25
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vpternlogq ymm10, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vpermq ymm25, ymm10, 170
	vpternlogq ymm21, ymm24, ymm29, 216
	vpternlogq ymm21, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm22
	ret
	.cfi_endproc
	.p2align 6
