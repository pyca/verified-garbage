// The functions of `src/internal/vg_p521_hcomb_dw1_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_dw1_ifma:
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+128]
	vmovdqu64 ymm31, YMMWORD PTR [r10+152]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm0, 0
	vpermq ymm11, ymm0, 85
	vpermq ymm0, ymm22, 255
	vpsubq ymm24, ymm0, ymm23
	vpaddq ymm23, ymm0, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm0, ymm24, ymm29, 216
	vpternlogq ymm0, ymm25, ymm30, 216
	vpternlogq ymm0, ymm11, ymm31, 216
	vpternlogq ymm11, ymm23, ymm29, 216
	vpternlogq ymm11, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm1, 0
	vpermq ymm12, ymm1, 85
	vpermq ymm1, ymm22, 255
	vpsubq ymm24, ymm1, ymm23
	vpaddq ymm23, ymm1, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm1, ymm24, ymm29, 216
	vpternlogq ymm1, ymm25, ymm30, 216
	vpternlogq ymm1, ymm12, ymm31, 216
	vpternlogq ymm12, ymm23, ymm29, 216
	vpternlogq ymm12, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm2, 0
	vpermq ymm13, ymm2, 85
	vpermq ymm2, ymm22, 255
	vpsubq ymm24, ymm2, ymm23
	vpaddq ymm23, ymm2, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm2, ymm24, ymm29, 216
	vpternlogq ymm2, ymm25, ymm30, 216
	vpternlogq ymm2, ymm13, ymm31, 216
	vpternlogq ymm13, ymm23, ymm29, 216
	vpternlogq ymm13, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm3, 0
	vpermq ymm14, ymm3, 85
	vpermq ymm3, ymm22, 255
	vpsubq ymm24, ymm3, ymm23
	vpaddq ymm23, ymm3, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm3, ymm24, ymm29, 216
	vpternlogq ymm3, ymm25, ymm30, 216
	vpternlogq ymm3, ymm14, ymm31, 216
	vpternlogq ymm14, ymm23, ymm29, 216
	vpternlogq ymm14, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm4, 0
	vpermq ymm15, ymm4, 85
	vpermq ymm4, ymm22, 255
	vpsubq ymm24, ymm4, ymm23
	vpaddq ymm23, ymm4, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm4, ymm24, ymm29, 216
	vpternlogq ymm4, ymm25, ymm30, 216
	vpternlogq ymm4, ymm15, ymm31, 216
	vpternlogq ymm15, ymm23, ymm29, 216
	vpternlogq ymm15, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm5, 0
	vpermq ymm16, ymm5, 85
	vpermq ymm5, ymm22, 255
	vpsubq ymm24, ymm5, ymm23
	vpaddq ymm23, ymm5, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm5, ymm24, ymm29, 216
	vpternlogq ymm5, ymm25, ymm30, 216
	vpternlogq ymm5, ymm16, ymm31, 216
	vpternlogq ymm16, ymm23, ymm29, 216
	vpternlogq ymm16, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm6, 0
	vpermq ymm17, ymm6, 85
	vpermq ymm6, ymm22, 255
	vpsubq ymm24, ymm6, ymm23
	vpaddq ymm23, ymm6, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm6, ymm24, ymm29, 216
	vpternlogq ymm6, ymm25, ymm30, 216
	vpternlogq ymm6, ymm17, ymm31, 216
	vpternlogq ymm17, ymm23, ymm29, 216
	vpternlogq ymm17, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm7, 0
	vpermq ymm18, ymm7, 85
	vpermq ymm7, ymm22, 255
	vpsubq ymm24, ymm7, ymm23
	vpaddq ymm23, ymm7, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm7, ymm24, ymm29, 216
	vpternlogq ymm7, ymm25, ymm30, 216
	vpternlogq ymm7, ymm18, ymm31, 216
	vpternlogq ymm18, ymm23, ymm29, 216
	vpternlogq ymm18, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm8, 0
	vpermq ymm19, ymm8, 85
	vpermq ymm8, ymm22, 255
	vpsubq ymm24, ymm8, ymm23
	vpaddq ymm23, ymm8, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm8, ymm24, ymm29, 216
	vpternlogq ymm8, ymm25, ymm30, 216
	vpternlogq ymm8, ymm19, ymm31, 216
	vpternlogq ymm19, ymm23, ymm29, 216
	vpternlogq ymm19, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm9, 0
	vpermq ymm20, ymm9, 85
	vpermq ymm9, ymm22, 255
	vpsubq ymm24, ymm9, ymm23
	vpaddq ymm23, ymm9, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm9, ymm24, ymm29, 216
	vpternlogq ymm9, ymm25, ymm30, 216
	vpternlogq ymm9, ymm20, ymm31, 216
	vpternlogq ymm20, ymm23, ymm29, 216
	vpternlogq ymm20, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm10, 0
	vpermq ymm21, ymm10, 85
	vpermq ymm10, ymm22, 255
	vpsubq ymm24, ymm10, ymm23
	vpaddq ymm23, ymm10, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm10, ymm24, ymm29, 216
	vpternlogq ymm10, ymm25, ymm30, 216
	vpternlogq ymm10, ymm21, ymm31, 216
	vpternlogq ymm21, ymm23, ymm29, 216
	vpternlogq ymm21, ymm26, ymm31, 216
	ret
	.p2align 6
