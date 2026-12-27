// The functions of `src/internal/vg_p521_hcomb_dw2_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_dw2_ifma:
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+168]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpaddq ymm23, ymm0, ymm0
	vpaddq ymm23, ymm23, ymm0
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm23
	vpermq ymm0, ymm0, 170
	vpternlogq ymm0, ymm23, ymm29, 216
	vmovdqa64 ymm11, ymm23
	vpternlogq ymm11, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpaddq ymm23, ymm1, ymm1
	vpaddq ymm23, ymm23, ymm1
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm23
	vpermq ymm1, ymm1, 170
	vpternlogq ymm1, ymm23, ymm29, 216
	vmovdqa64 ymm12, ymm23
	vpternlogq ymm12, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpaddq ymm23, ymm2, ymm2
	vpaddq ymm23, ymm23, ymm2
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm23
	vpermq ymm2, ymm2, 170
	vpternlogq ymm2, ymm23, ymm29, 216
	vmovdqa64 ymm13, ymm23
	vpternlogq ymm13, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpaddq ymm23, ymm3, ymm3
	vpaddq ymm23, ymm23, ymm3
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm23
	vpermq ymm3, ymm3, 170
	vpternlogq ymm3, ymm23, ymm29, 216
	vmovdqa64 ymm14, ymm23
	vpternlogq ymm14, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpaddq ymm23, ymm4, ymm4
	vpaddq ymm23, ymm23, ymm4
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm23
	vpermq ymm4, ymm4, 170
	vpternlogq ymm4, ymm23, ymm29, 216
	vmovdqa64 ymm15, ymm23
	vpternlogq ymm15, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpaddq ymm23, ymm5, ymm5
	vpaddq ymm23, ymm23, ymm5
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm23
	vpermq ymm5, ymm5, 170
	vpternlogq ymm5, ymm23, ymm29, 216
	vmovdqa64 ymm16, ymm23
	vpternlogq ymm16, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpaddq ymm23, ymm6, ymm6
	vpaddq ymm23, ymm23, ymm6
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm23
	vpermq ymm6, ymm6, 170
	vpternlogq ymm6, ymm23, ymm29, 216
	vmovdqa64 ymm17, ymm23
	vpternlogq ymm17, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpaddq ymm23, ymm7, ymm7
	vpaddq ymm23, ymm23, ymm7
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm23
	vpermq ymm7, ymm7, 170
	vpternlogq ymm7, ymm23, ymm29, 216
	vmovdqa64 ymm18, ymm23
	vpternlogq ymm18, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpaddq ymm23, ymm8, ymm8
	vpaddq ymm23, ymm23, ymm8
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm23
	vpermq ymm8, ymm8, 170
	vpternlogq ymm8, ymm23, ymm29, 216
	vmovdqa64 ymm19, ymm23
	vpternlogq ymm19, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpaddq ymm23, ymm9, ymm9
	vpaddq ymm23, ymm23, ymm9
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm23
	vpermq ymm9, ymm9, 170
	vpternlogq ymm9, ymm23, ymm29, 216
	vmovdqa64 ymm20, ymm23
	vpternlogq ymm20, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpaddq ymm23, ymm10, ymm10
	vpaddq ymm23, ymm23, ymm10
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm23
	vpermq ymm10, ymm10, 170
	vpternlogq ymm10, ymm23, ymm29, 216
	vmovdqa64 ymm21, ymm23
	vpternlogq ymm21, ymm22, ymm30, 216
	ret
	.p2align 6
