// The functions of `src/internal/vg_p521_table_double_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_table_double_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+128]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3328]
	vpermq ymm23, ymm0, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm0, 85
	vmovdqa64 ymm11, ymm25
	vpternlogq ymm11, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm0, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3360]
	vpermq ymm23, ymm1, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm1, 85
	vmovdqa64 ymm12, ymm25
	vpternlogq ymm12, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm1, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3392]
	vpermq ymm23, ymm2, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm2, 85
	vmovdqa64 ymm13, ymm25
	vpternlogq ymm13, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm2, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3424]
	vpermq ymm23, ymm3, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm3, 85
	vmovdqa64 ymm14, ymm25
	vpternlogq ymm14, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm3, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3456]
	vpermq ymm23, ymm4, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm4, 85
	vmovdqa64 ymm15, ymm25
	vpternlogq ymm15, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm4, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3488]
	vpermq ymm23, ymm5, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm5, 85
	vmovdqa64 ymm16, ymm25
	vpternlogq ymm16, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm5, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3520]
	vpermq ymm23, ymm6, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm6, 85
	vmovdqa64 ymm17, ymm25
	vpternlogq ymm17, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm6, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3552]
	vpermq ymm23, ymm7, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm7, 85
	vmovdqa64 ymm18, ymm25
	vpternlogq ymm18, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm7, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3584]
	vpermq ymm23, ymm8, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm8, 85
	vmovdqa64 ymm19, ymm25
	vpternlogq ymm19, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm8, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3616]
	vpermq ymm23, ymm9, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm9, 85
	vmovdqa64 ymm20, ymm25
	vpternlogq ymm20, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm9, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3648]
	vpermq ymm23, ymm10, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm10, 85
	vmovdqa64 ymm21, ymm25
	vpternlogq ymm21, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm10, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm23
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpermq ymm22, ymm0, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm0, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm0, 85
	vmovdqa64 ymm11, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4384]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm0, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm11, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm26
	vpermq ymm22, ymm1, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm1, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm1, 85
	vmovdqa64 ymm12, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4416]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm1, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm12, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm26
	vpermq ymm22, ymm2, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm2, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm2, 85
	vmovdqa64 ymm13, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4448]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm2, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm13, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm26
	vpermq ymm22, ymm3, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm3, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm3, 85
	vmovdqa64 ymm14, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4480]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm3, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm14, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm26
	vpermq ymm22, ymm4, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm4, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm4, 85
	vmovdqa64 ymm15, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4512]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm4, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm15, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm26
	vpermq ymm22, ymm5, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm5, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm5, 85
	vmovdqa64 ymm16, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4544]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm5, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm26
	vpermq ymm22, ymm6, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm6, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm6, 85
	vmovdqa64 ymm17, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4576]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm6, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm26
	vpermq ymm22, ymm7, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm7, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm7, 85
	vmovdqa64 ymm18, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4608]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm7, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm26
	vpermq ymm22, ymm8, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm8, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm8, 85
	vmovdqa64 ymm19, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4640]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm8, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm26
	vpermq ymm22, ymm9, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm9, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm9, 85
	vmovdqa64 ymm20, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4672]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm9, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm26
	vpermq ymm22, ymm10, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm10, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm10, 85
	vmovdqa64 ymm21, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4704]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm10, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm21, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm26
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+152]
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+168]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm23, ymm0, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm11, ymm11, ymm11
	vpsubq ymm25, ymm11, ymm25
	vpsubq ymm11, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3328]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm0, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm11, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm22
	vmovdqa64 ymm0, ymm22
	vpternlogq ymm11, ymm23, ymm31, 216
	vpternlogq ymm11, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm23, ymm1, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm12, ymm12, ymm12
	vpsubq ymm25, ymm12, ymm25
	vpsubq ymm12, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3360]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm1, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm12, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm22
	vmovdqa64 ymm1, ymm22
	vpternlogq ymm12, ymm23, ymm31, 216
	vpternlogq ymm12, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm23, ymm2, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm13, ymm13, ymm13
	vpsubq ymm25, ymm13, ymm25
	vpsubq ymm13, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3392]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm2, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm13, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm22
	vmovdqa64 ymm2, ymm22
	vpternlogq ymm13, ymm23, ymm31, 216
	vpternlogq ymm13, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm23, ymm3, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm14, ymm14, ymm14
	vpsubq ymm25, ymm14, ymm25
	vpsubq ymm14, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3424]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm3, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm14, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm22
	vmovdqa64 ymm3, ymm22
	vpternlogq ymm14, ymm23, ymm31, 216
	vpternlogq ymm14, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm23, ymm4, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm15, ymm15, ymm15
	vpsubq ymm25, ymm15, ymm25
	vpsubq ymm15, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3456]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm4, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm15, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm22
	vmovdqa64 ymm4, ymm22
	vpternlogq ymm15, ymm23, ymm31, 216
	vpternlogq ymm15, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm23, ymm5, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm16, ymm16, ymm16
	vpsubq ymm25, ymm16, ymm25
	vpsubq ymm16, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3488]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm5, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm22
	vmovdqa64 ymm5, ymm22
	vpternlogq ymm16, ymm23, ymm31, 216
	vpternlogq ymm16, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm23, ymm6, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm25, ymm17, ymm25
	vpsubq ymm17, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3520]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm6, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm17, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm22
	vmovdqa64 ymm6, ymm22
	vpternlogq ymm17, ymm23, ymm31, 216
	vpternlogq ymm17, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm23, ymm7, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm25, ymm18, ymm25
	vpsubq ymm18, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3552]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm7, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm18, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm22
	vmovdqa64 ymm7, ymm22
	vpternlogq ymm18, ymm23, ymm31, 216
	vpternlogq ymm18, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm23, ymm8, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm25, ymm19, ymm25
	vpsubq ymm19, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3584]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm8, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm19, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm22
	vmovdqa64 ymm8, ymm22
	vpternlogq ymm19, ymm23, ymm31, 216
	vpternlogq ymm19, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm23, ymm9, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm20, ymm20, ymm20
	vpsubq ymm25, ymm20, ymm25
	vpsubq ymm20, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3616]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm9, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm20, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm22
	vmovdqa64 ymm9, ymm22
	vpternlogq ymm20, ymm23, ymm31, 216
	vpternlogq ymm20, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm23, ymm10, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm25, ymm21, ymm25
	vpsubq ymm21, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3648]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm10, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm21, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm22
	vmovdqa64 ymm10, ymm22
	vpternlogq ymm21, ymm23, ymm31, 216
	vpternlogq ymm21, ymm24, ymm28, 216
	ret
	.cfi_endproc
	.p2align 6
