// The functions of `src/internal/vg_p521_hcomb_sum4_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_sum4_ifma:
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vpermq ymm22, ymm0, 0
	vpsubq ymm22, ymm22, ymm0
	vpermq ymm11, ymm0, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpermq ymm0, ymm23, 255
	vpternlogq ymm11, ymm0, ymm30, 216
	vpternlogq ymm0, ymm23, ymm29, 216
	vpternlogq ymm0, ymm22, ymm30, 216
	vpermq ymm22, ymm1, 0
	vpsubq ymm22, ymm22, ymm1
	vpermq ymm12, ymm1, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpermq ymm1, ymm23, 255
	vpternlogq ymm12, ymm1, ymm30, 216
	vpternlogq ymm1, ymm23, ymm29, 216
	vpternlogq ymm1, ymm22, ymm30, 216
	vpermq ymm22, ymm2, 0
	vpsubq ymm22, ymm22, ymm2
	vpermq ymm13, ymm2, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpermq ymm2, ymm23, 255
	vpternlogq ymm13, ymm2, ymm30, 216
	vpternlogq ymm2, ymm23, ymm29, 216
	vpternlogq ymm2, ymm22, ymm30, 216
	vpermq ymm22, ymm3, 0
	vpsubq ymm22, ymm22, ymm3
	vpermq ymm14, ymm3, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpermq ymm3, ymm23, 255
	vpternlogq ymm14, ymm3, ymm30, 216
	vpternlogq ymm3, ymm23, ymm29, 216
	vpternlogq ymm3, ymm22, ymm30, 216
	vpermq ymm22, ymm4, 0
	vpsubq ymm22, ymm22, ymm4
	vpermq ymm15, ymm4, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpermq ymm4, ymm23, 255
	vpternlogq ymm15, ymm4, ymm30, 216
	vpternlogq ymm4, ymm23, ymm29, 216
	vpternlogq ymm4, ymm22, ymm30, 216
	vpermq ymm22, ymm5, 0
	vpsubq ymm22, ymm22, ymm5
	vpermq ymm16, ymm5, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpermq ymm5, ymm23, 255
	vpternlogq ymm16, ymm5, ymm30, 216
	vpternlogq ymm5, ymm23, ymm29, 216
	vpternlogq ymm5, ymm22, ymm30, 216
	vpermq ymm22, ymm6, 0
	vpsubq ymm22, ymm22, ymm6
	vpermq ymm17, ymm6, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpermq ymm6, ymm23, 255
	vpternlogq ymm17, ymm6, ymm30, 216
	vpternlogq ymm6, ymm23, ymm29, 216
	vpternlogq ymm6, ymm22, ymm30, 216
	vpermq ymm22, ymm7, 0
	vpsubq ymm22, ymm22, ymm7
	vpermq ymm18, ymm7, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpermq ymm7, ymm23, 255
	vpternlogq ymm18, ymm7, ymm30, 216
	vpternlogq ymm7, ymm23, ymm29, 216
	vpternlogq ymm7, ymm22, ymm30, 216
	vpermq ymm22, ymm8, 0
	vpsubq ymm22, ymm22, ymm8
	vpermq ymm19, ymm8, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpermq ymm8, ymm23, 255
	vpternlogq ymm19, ymm8, ymm30, 216
	vpternlogq ymm8, ymm23, ymm29, 216
	vpternlogq ymm8, ymm22, ymm30, 216
	vpermq ymm22, ymm9, 0
	vpsubq ymm22, ymm22, ymm9
	vpermq ymm20, ymm9, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpermq ymm9, ymm23, 255
	vpternlogq ymm20, ymm9, ymm30, 216
	vpternlogq ymm9, ymm23, ymm29, 216
	vpternlogq ymm9, ymm22, ymm30, 216
	vpermq ymm22, ymm10, 0
	vpsubq ymm22, ymm22, ymm10
	vpermq ymm21, ymm10, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpermq ymm10, ymm23, 255
	vpternlogq ymm21, ymm10, ymm30, 216
	vpternlogq ymm10, ymm23, ymm29, 216
	vpternlogq ymm10, ymm22, ymm30, 216
	ret
	.p2align 6
