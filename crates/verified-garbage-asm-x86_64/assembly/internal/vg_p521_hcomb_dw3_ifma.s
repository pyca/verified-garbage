// The functions of `src/internal/vg_p521_hcomb_dw3_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_dw3_ifma:
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+152]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm0, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm0, ymm24, ymm30, 216
	vpternlogq ymm0, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 0
	vmovdqa64 ymm11, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm1, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm1, ymm24, ymm30, 216
	vpternlogq ymm1, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 0
	vmovdqa64 ymm12, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm2, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm2, ymm24, ymm30, 216
	vpternlogq ymm2, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 0
	vmovdqa64 ymm13, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm3, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm3, ymm24, ymm30, 216
	vpternlogq ymm3, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 0
	vmovdqa64 ymm14, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm4, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm4, ymm24, ymm30, 216
	vpternlogq ymm4, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 0
	vmovdqa64 ymm15, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm5, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm5, ymm24, ymm30, 216
	vpternlogq ymm5, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 0
	vmovdqa64 ymm16, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm6, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm6, ymm24, ymm30, 216
	vpternlogq ymm6, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 0
	vmovdqa64 ymm17, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm7, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm7, ymm24, ymm30, 216
	vpternlogq ymm7, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 0
	vmovdqa64 ymm18, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm8, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm8, ymm24, ymm30, 216
	vpternlogq ymm8, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 0
	vmovdqa64 ymm19, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm9, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm9, ymm24, ymm30, 216
	vpternlogq ymm9, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vpermq ymm9, ymm9, 0
	vmovdqa64 ymm20, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm10, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm10, ymm24, ymm30, 216
	vpternlogq ymm10, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 0
	vmovdqa64 ymm21, ymm25
	ret
	.p2align 6
