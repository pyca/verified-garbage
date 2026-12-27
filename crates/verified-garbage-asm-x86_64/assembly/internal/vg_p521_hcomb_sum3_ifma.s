// The functions of `src/internal/vg_p521_hcomb_sum3_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_sum3_ifma:
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpermq ymm22, ymm0, 85
	vpermq ymm23, ymm0, 170
	vpermq ymm11, ymm0, 0
	vpsubq ymm22, ymm22, ymm11
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm11, ymm23, ymm29, 216
	vpternlogq ymm0, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vpternlogq ymm0, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3680]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm0, ymm23, ymm31, 216
	vpermq ymm22, ymm1, 85
	vpermq ymm23, ymm1, 170
	vpermq ymm12, ymm1, 0
	vpsubq ymm22, ymm22, ymm12
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm12, ymm23, ymm29, 216
	vpternlogq ymm1, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vpternlogq ymm1, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3712]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm1, ymm23, ymm31, 216
	vpermq ymm22, ymm2, 85
	vpermq ymm23, ymm2, 170
	vpermq ymm13, ymm2, 0
	vpsubq ymm22, ymm22, ymm13
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm13, ymm23, ymm29, 216
	vpternlogq ymm2, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vpternlogq ymm2, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3744]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm2, ymm23, ymm31, 216
	vpermq ymm22, ymm3, 85
	vpermq ymm23, ymm3, 170
	vpermq ymm14, ymm3, 0
	vpsubq ymm22, ymm22, ymm14
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm14, ymm23, ymm29, 216
	vpternlogq ymm3, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vpternlogq ymm3, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3776]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm3, ymm23, ymm31, 216
	vpermq ymm22, ymm4, 85
	vpermq ymm23, ymm4, 170
	vpermq ymm15, ymm4, 0
	vpsubq ymm22, ymm22, ymm15
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm15, ymm23, ymm29, 216
	vpternlogq ymm4, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vpternlogq ymm4, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3808]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm4, ymm23, ymm31, 216
	vpermq ymm22, ymm5, 85
	vpermq ymm23, ymm5, 170
	vpermq ymm16, ymm5, 0
	vpsubq ymm22, ymm22, ymm16
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm16, ymm23, ymm29, 216
	vpternlogq ymm5, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vpternlogq ymm5, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3840]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm5, ymm23, ymm31, 216
	vpermq ymm22, ymm6, 85
	vpermq ymm23, ymm6, 170
	vpermq ymm17, ymm6, 0
	vpsubq ymm22, ymm22, ymm17
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm17, ymm23, ymm29, 216
	vpternlogq ymm6, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vpternlogq ymm6, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3872]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm6, ymm23, ymm31, 216
	vpermq ymm22, ymm7, 85
	vpermq ymm23, ymm7, 170
	vpermq ymm18, ymm7, 0
	vpsubq ymm22, ymm22, ymm18
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm18, ymm23, ymm29, 216
	vpternlogq ymm7, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vpternlogq ymm7, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3904]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm7, ymm23, ymm31, 216
	vpermq ymm22, ymm8, 85
	vpermq ymm23, ymm8, 170
	vpermq ymm19, ymm8, 0
	vpsubq ymm22, ymm22, ymm19
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm19, ymm23, ymm29, 216
	vpternlogq ymm8, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vpternlogq ymm8, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3936]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm8, ymm23, ymm31, 216
	vpermq ymm22, ymm9, 85
	vpermq ymm23, ymm9, 170
	vpermq ymm20, ymm9, 0
	vpsubq ymm22, ymm22, ymm20
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm20, ymm23, ymm29, 216
	vpternlogq ymm9, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vpermq ymm9, ymm9, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vpternlogq ymm9, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3968]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm9, ymm23, ymm31, 216
	vpermq ymm22, ymm10, 85
	vpermq ymm23, ymm10, 170
	vpermq ymm21, ymm10, 0
	vpsubq ymm22, ymm22, ymm21
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm21, ymm23, ymm29, 216
	vpternlogq ymm10, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vpternlogq ymm10, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4000]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm10, ymm23, ymm31, 216
	ret
	.p2align 6
