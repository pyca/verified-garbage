// The functions of `src/internal/vg_p521_hcomb_sum2_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_sum2_ifma:
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm22, ymm0, 0
	vpternlogq ymm22, ymm11, ymm30, 216
	vmovdqa64 ymm11, ymm22
	vpermq ymm0, ymm0, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3328]
	vpternlogq ymm0, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4384]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm0, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm22, ymm1, 0
	vpternlogq ymm22, ymm12, ymm30, 216
	vmovdqa64 ymm12, ymm22
	vpermq ymm1, ymm1, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3360]
	vpternlogq ymm1, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4416]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm1, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm22, ymm2, 0
	vpternlogq ymm22, ymm13, ymm30, 216
	vmovdqa64 ymm13, ymm22
	vpermq ymm2, ymm2, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3392]
	vpternlogq ymm2, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4448]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm2, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm22, ymm3, 0
	vpternlogq ymm22, ymm14, ymm30, 216
	vmovdqa64 ymm14, ymm22
	vpermq ymm3, ymm3, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3424]
	vpternlogq ymm3, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4480]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm3, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm22, ymm4, 0
	vpternlogq ymm22, ymm15, ymm30, 216
	vmovdqa64 ymm15, ymm22
	vpermq ymm4, ymm4, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3456]
	vpternlogq ymm4, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4512]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm4, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm22, ymm5, 0
	vpternlogq ymm22, ymm16, ymm30, 216
	vmovdqa64 ymm16, ymm22
	vpermq ymm5, ymm5, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3488]
	vpternlogq ymm5, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4544]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm5, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm22, ymm6, 0
	vpternlogq ymm22, ymm17, ymm30, 216
	vmovdqa64 ymm17, ymm22
	vpermq ymm6, ymm6, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3520]
	vpternlogq ymm6, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4576]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm6, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm22, ymm7, 0
	vpternlogq ymm22, ymm18, ymm30, 216
	vmovdqa64 ymm18, ymm22
	vpermq ymm7, ymm7, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3552]
	vpternlogq ymm7, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4608]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm7, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm22, ymm8, 0
	vpternlogq ymm22, ymm19, ymm30, 216
	vmovdqa64 ymm19, ymm22
	vpermq ymm8, ymm8, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3584]
	vpternlogq ymm8, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4640]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm8, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm22, ymm9, 0
	vpternlogq ymm22, ymm20, ymm30, 216
	vmovdqa64 ymm20, ymm22
	vpermq ymm9, ymm9, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3616]
	vpternlogq ymm9, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4672]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm9, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vpermq ymm22, ymm10, 0
	vpternlogq ymm22, ymm21, ymm30, 216
	vmovdqa64 ymm21, ymm22
	vpermq ymm10, ymm10, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3648]
	vpternlogq ymm10, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4704]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm10, ymm23, ymm31, 216
	ret
	.p2align 6
