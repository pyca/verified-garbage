// The functions of `src/internal/vg_p521_add_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_add_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	vpbroadcastq ymm0, QWORD PTR [rdi+3696]
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3328]
	vpbroadcastq ymm1, QWORD PTR [rdi+3728]
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3360]
	vpbroadcastq ymm2, QWORD PTR [rdi+3760]
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3392]
	vpbroadcastq ymm3, QWORD PTR [rdi+3792]
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3424]
	vpbroadcastq ymm4, QWORD PTR [rdi+3824]
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3456]
	vpbroadcastq ymm5, QWORD PTR [rdi+3856]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3488]
	vpbroadcastq ymm6, QWORD PTR [rdi+3888]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3520]
	vpbroadcastq ymm7, QWORD PTR [rdi+3920]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
	vpbroadcastq ymm8, QWORD PTR [rdi+3952]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3584]
	vpbroadcastq ymm9, QWORD PTR [rdi+3984]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
	vpbroadcastq ymm10, QWORD PTR [rdi+4016]
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3648]
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm29, YMMWORD PTR [r10+168]
	vpermq ymm22, ymm0, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+3704]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+3680]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm11, ymm22
	vpternlogq ymm22, ymm0, ymm30, 216
	vpternlogq ymm11, ymm24, ymm29, 216
	vmovdqa64 ymm0, ymm22
	vpermq ymm22, ymm1, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+3736]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+3712]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm12, ymm22
	vpternlogq ymm22, ymm1, ymm30, 216
	vpternlogq ymm12, ymm24, ymm29, 216
	vmovdqa64 ymm1, ymm22
	vpermq ymm22, ymm2, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+3768]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+3744]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm13, ymm22
	vpternlogq ymm22, ymm2, ymm30, 216
	vpternlogq ymm13, ymm24, ymm29, 216
	vmovdqa64 ymm2, ymm22
	vpermq ymm22, ymm3, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+3800]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+3776]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm14, ymm22
	vpternlogq ymm22, ymm3, ymm30, 216
	vpternlogq ymm14, ymm24, ymm29, 216
	vmovdqa64 ymm3, ymm22
	vpermq ymm22, ymm4, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+3832]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+3808]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm15, ymm22
	vpternlogq ymm22, ymm4, ymm30, 216
	vpternlogq ymm15, ymm24, ymm29, 216
	vmovdqa64 ymm4, ymm22
	vpermq ymm22, ymm5, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+3864]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+3840]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm16, ymm22
	vpternlogq ymm22, ymm5, ymm30, 216
	vpternlogq ymm16, ymm24, ymm29, 216
	vmovdqa64 ymm5, ymm22
	vpermq ymm22, ymm6, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+3896]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+3872]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm17, ymm22
	vpternlogq ymm22, ymm6, ymm30, 216
	vpternlogq ymm17, ymm24, ymm29, 216
	vmovdqa64 ymm6, ymm22
	vpermq ymm22, ymm7, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+3928]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+3904]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm18, ymm22
	vpternlogq ymm22, ymm7, ymm30, 216
	vpternlogq ymm18, ymm24, ymm29, 216
	vmovdqa64 ymm7, ymm22
	vpermq ymm22, ymm8, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+3960]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+3936]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm19, ymm22
	vpternlogq ymm22, ymm8, ymm30, 216
	vpternlogq ymm19, ymm24, ymm29, 216
	vmovdqa64 ymm8, ymm22
	vpermq ymm22, ymm9, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+3992]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+3968]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm20, ymm22
	vpternlogq ymm22, ymm9, ymm30, 216
	vpternlogq ymm20, ymm24, ymm29, 216
	vmovdqa64 ymm9, ymm22
	vpermq ymm22, ymm10, 0
	vpbroadcastq ymm23, QWORD PTR [rdi+4024]
	vpaddq ymm22, ymm22, ymm23
	vpbroadcastq ymm24, QWORD PTR [rdi+4000]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm22
	vpaddq ymm22, ymm22, ymm22
	vmovdqa64 ymm21, ymm22
	vpternlogq ymm22, ymm10, ymm30, 216
	vpternlogq ymm21, ymm24, ymm29, 216
	vmovdqa64 ymm10, ymm22
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vmovdqu64 ymm28, YMMWORD PTR [r10+152]
	vpaddq ymm22, ymm0, ymm0
	vpbroadcastq ymm23, QWORD PTR [rdi+4040]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm0, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4384]
	vmovdqa64 ymm11, ymm0
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3680]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpternlogq ymm0, ymm24, ymm31, 216
	vpternlogq ymm0, ymm25, ymm28, 216
	vpaddq ymm22, ymm1, ymm1
	vpbroadcastq ymm23, QWORD PTR [rdi+4072]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm1, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4416]
	vmovdqa64 ymm12, ymm1
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3712]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpternlogq ymm1, ymm24, ymm31, 216
	vpternlogq ymm1, ymm25, ymm28, 216
	vpaddq ymm22, ymm2, ymm2
	vpbroadcastq ymm23, QWORD PTR [rdi+4104]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm2, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4448]
	vmovdqa64 ymm13, ymm2
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3744]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpternlogq ymm2, ymm24, ymm31, 216
	vpternlogq ymm2, ymm25, ymm28, 216
	vpaddq ymm22, ymm3, ymm3
	vpbroadcastq ymm23, QWORD PTR [rdi+4136]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm3, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4480]
	vmovdqa64 ymm14, ymm3
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3776]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpternlogq ymm3, ymm24, ymm31, 216
	vpternlogq ymm3, ymm25, ymm28, 216
	vpaddq ymm22, ymm4, ymm4
	vpbroadcastq ymm23, QWORD PTR [rdi+4168]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm4, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4512]
	vmovdqa64 ymm15, ymm4
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3808]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpternlogq ymm4, ymm24, ymm31, 216
	vpternlogq ymm4, ymm25, ymm28, 216
	vpaddq ymm22, ymm5, ymm5
	vpbroadcastq ymm23, QWORD PTR [rdi+4200]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm5, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4544]
	vmovdqa64 ymm16, ymm5
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3840]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpternlogq ymm5, ymm24, ymm31, 216
	vpternlogq ymm5, ymm25, ymm28, 216
	vpaddq ymm22, ymm6, ymm6
	vpbroadcastq ymm23, QWORD PTR [rdi+4232]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm6, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4576]
	vmovdqa64 ymm17, ymm6
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3872]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpternlogq ymm6, ymm24, ymm31, 216
	vpternlogq ymm6, ymm25, ymm28, 216
	vpaddq ymm22, ymm7, ymm7
	vpbroadcastq ymm23, QWORD PTR [rdi+4264]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm7, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4608]
	vmovdqa64 ymm18, ymm7
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3904]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpternlogq ymm7, ymm24, ymm31, 216
	vpternlogq ymm7, ymm25, ymm28, 216
	vpaddq ymm22, ymm8, ymm8
	vpbroadcastq ymm23, QWORD PTR [rdi+4296]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm8, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4640]
	vmovdqa64 ymm19, ymm8
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3936]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpternlogq ymm8, ymm24, ymm31, 216
	vpternlogq ymm8, ymm25, ymm28, 216
	vpaddq ymm22, ymm9, ymm9
	vpbroadcastq ymm23, QWORD PTR [rdi+4328]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm9, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4672]
	vmovdqa64 ymm20, ymm9
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3968]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpternlogq ymm9, ymm24, ymm31, 216
	vpternlogq ymm9, ymm25, ymm28, 216
	vpaddq ymm22, ymm10, ymm10
	vpbroadcastq ymm23, QWORD PTR [rdi+4360]
	vpsubq ymm22, ymm22, ymm23
	vpternlogq ymm10, ymm22, ymm30, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4704]
	vmovdqa64 ymm21, ymm10
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4000]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vpternlogq ymm10, ymm24, ymm31, 216
	vpternlogq ymm10, ymm25, ymm28, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vmovdqu64 ymm28, YMMWORD PTR [r10+152]
	vmovdqu64 ymm27, YMMWORD PTR [r10+128]
	vpermq ymm22, ymm0, 0
	vpermq ymm23, ymm0, 85
	vpermq ymm24, ymm0, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4384]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm11, ymm0
	vpternlogq ymm11, ymm26, ymm30, 216
	vpternlogq ymm11, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4040]
	vpternlogq ymm22, ymm0, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm22
	vmovdqa64 ymm0, ymm22
	vpermq ymm22, ymm1, 0
	vpermq ymm23, ymm1, 85
	vpermq ymm24, ymm1, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4416]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm12, ymm1
	vpternlogq ymm12, ymm26, ymm30, 216
	vpternlogq ymm12, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4072]
	vpternlogq ymm22, ymm1, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm22
	vmovdqa64 ymm1, ymm22
	vpermq ymm22, ymm2, 0
	vpermq ymm23, ymm2, 85
	vpermq ymm24, ymm2, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4448]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm13, ymm2
	vpternlogq ymm13, ymm26, ymm30, 216
	vpternlogq ymm13, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4104]
	vpternlogq ymm22, ymm2, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm22
	vmovdqa64 ymm2, ymm22
	vpermq ymm22, ymm3, 0
	vpermq ymm23, ymm3, 85
	vpermq ymm24, ymm3, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4480]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm14, ymm3
	vpternlogq ymm14, ymm26, ymm30, 216
	vpternlogq ymm14, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4136]
	vpternlogq ymm22, ymm3, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm22
	vmovdqa64 ymm3, ymm22
	vpermq ymm22, ymm4, 0
	vpermq ymm23, ymm4, 85
	vpermq ymm24, ymm4, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4512]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm15, ymm4
	vpternlogq ymm15, ymm26, ymm30, 216
	vpternlogq ymm15, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4168]
	vpternlogq ymm22, ymm4, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm22
	vmovdqa64 ymm4, ymm22
	vpermq ymm22, ymm5, 0
	vpermq ymm23, ymm5, 85
	vpermq ymm24, ymm5, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4544]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm16, ymm5
	vpternlogq ymm16, ymm26, ymm30, 216
	vpternlogq ymm16, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4200]
	vpternlogq ymm22, ymm5, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm22
	vmovdqa64 ymm5, ymm22
	vpermq ymm22, ymm6, 0
	vpermq ymm23, ymm6, 85
	vpermq ymm24, ymm6, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4576]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm17, ymm6
	vpternlogq ymm17, ymm26, ymm30, 216
	vpternlogq ymm17, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4232]
	vpternlogq ymm22, ymm6, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm22
	vmovdqa64 ymm6, ymm22
	vpermq ymm22, ymm7, 0
	vpermq ymm23, ymm7, 85
	vpermq ymm24, ymm7, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4608]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm18, ymm7
	vpternlogq ymm18, ymm26, ymm30, 216
	vpternlogq ymm18, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4264]
	vpternlogq ymm22, ymm7, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm22
	vmovdqa64 ymm7, ymm22
	vpermq ymm22, ymm8, 0
	vpermq ymm23, ymm8, 85
	vpermq ymm24, ymm8, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4640]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm19, ymm8
	vpternlogq ymm19, ymm26, ymm30, 216
	vpternlogq ymm19, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4296]
	vpternlogq ymm22, ymm8, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm22
	vmovdqa64 ymm8, ymm22
	vpermq ymm22, ymm9, 0
	vpermq ymm23, ymm9, 85
	vpermq ymm24, ymm9, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4672]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm20, ymm9
	vpternlogq ymm20, ymm26, ymm30, 216
	vpternlogq ymm20, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4328]
	vpternlogq ymm22, ymm9, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm22
	vmovdqa64 ymm9, ymm22
	vpermq ymm22, ymm10, 0
	vpermq ymm23, ymm10, 85
	vpermq ymm24, ymm10, 255
	vpsubq ymm22, ymm22, ymm23
	vpaddq ymm23, ymm24, ymm24
	vpxorq ymm25, ymm25, ymm25
	vpternlogq ymm25, ymm24, ymm30, 216
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4704]
	vpsubq ymm22, ymm22, ymm25
	vmovdqa64 ymm21, ymm10
	vpternlogq ymm21, ymm26, ymm30, 216
	vpternlogq ymm21, ymm22, ymm28, 216
	vpbroadcastq ymm24, QWORD PTR [rdi+4360]
	vpternlogq ymm22, ymm10, ymm27, 216
	vpternlogq ymm22, ymm24, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm22
	vmovdqa64 ymm10, ymm22
	call {vg_p521_mul4_ifma}
	vmovdqu ymm14, YMMWORD PTR [r10+32]
	vpsrlq ymm13, ymm14, 61
	vpblendd ymm14, ymm14, ymm13, 240
	vpxor ymm13, ymm13, ymm13
	vpblendd ymm14, ymm13, ymm14, 240
	vpshufd ymm11, ymm0, 78
	vmovq xmm13, QWORD PTR [rdi+4400]
	vmovdqu YMMWORD PTR [rdi+4384], ymm0
	vpsubq ymm0, ymm0, ymm11
	vpsllvq ymm11, ymm0, ymm14
	vmovdqu XMMWORD PTR [rdi+3680], xmm13
	vpaddq ymm0, ymm0, ymm11
	vmovdqu YMMWORD PTR [rdi+4032], ymm0
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm13
	vpshufd ymm11, ymm1, 78
	vmovq xmm13, QWORD PTR [rdi+4432]
	vmovdqu YMMWORD PTR [rdi+4416], ymm1
	vpsubq ymm1, ymm1, ymm11
	vpsllvq ymm11, ymm1, ymm14
	vmovdqu XMMWORD PTR [rdi+3712], xmm13
	vpaddq ymm1, ymm1, ymm11
	vmovdqu YMMWORD PTR [rdi+4064], ymm1
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm13
	vpshufd ymm11, ymm2, 78
	vmovq xmm13, QWORD PTR [rdi+4464]
	vmovdqu YMMWORD PTR [rdi+4448], ymm2
	vpsubq ymm2, ymm2, ymm11
	vpsllvq ymm11, ymm2, ymm14
	vmovdqu XMMWORD PTR [rdi+3744], xmm13
	vpaddq ymm2, ymm2, ymm11
	vmovdqu YMMWORD PTR [rdi+4096], ymm2
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm13
	vpshufd ymm11, ymm3, 78
	vmovq xmm13, QWORD PTR [rdi+4496]
	vmovdqu YMMWORD PTR [rdi+4480], ymm3
	vpsubq ymm3, ymm3, ymm11
	vpsllvq ymm11, ymm3, ymm14
	vmovdqu XMMWORD PTR [rdi+3776], xmm13
	vpaddq ymm3, ymm3, ymm11
	vmovdqu YMMWORD PTR [rdi+4128], ymm3
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm13
	vpshufd ymm11, ymm4, 78
	vmovq xmm13, QWORD PTR [rdi+4528]
	vmovdqu YMMWORD PTR [rdi+4512], ymm4
	vpsubq ymm4, ymm4, ymm11
	vpsllvq ymm11, ymm4, ymm14
	vmovdqu XMMWORD PTR [rdi+3808], xmm13
	vpaddq ymm4, ymm4, ymm11
	vmovdqu YMMWORD PTR [rdi+4160], ymm4
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm13
	vpshufd ymm11, ymm5, 78
	vmovq xmm13, QWORD PTR [rdi+4560]
	vmovdqu YMMWORD PTR [rdi+4544], ymm5
	vpsubq ymm5, ymm5, ymm11
	vpsllvq ymm11, ymm5, ymm14
	vmovdqu XMMWORD PTR [rdi+3840], xmm13
	vpaddq ymm5, ymm5, ymm11
	vmovdqu YMMWORD PTR [rdi+4192], ymm5
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm13
	vpshufd ymm11, ymm6, 78
	vmovq xmm13, QWORD PTR [rdi+4592]
	vmovdqu YMMWORD PTR [rdi+4576], ymm6
	vpsubq ymm6, ymm6, ymm11
	vpsllvq ymm11, ymm6, ymm14
	vmovdqu XMMWORD PTR [rdi+3872], xmm13
	vpaddq ymm6, ymm6, ymm11
	vmovdqu YMMWORD PTR [rdi+4224], ymm6
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm13
	vpshufd ymm11, ymm7, 78
	vmovq xmm13, QWORD PTR [rdi+4624]
	vmovdqu YMMWORD PTR [rdi+4608], ymm7
	vpsubq ymm7, ymm7, ymm11
	vpsllvq ymm11, ymm7, ymm14
	vmovdqu XMMWORD PTR [rdi+3904], xmm13
	vpaddq ymm7, ymm7, ymm11
	vmovdqu YMMWORD PTR [rdi+4256], ymm7
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm13
	vpshufd ymm11, ymm8, 78
	vmovq xmm13, QWORD PTR [rdi+4656]
	vmovdqu YMMWORD PTR [rdi+4640], ymm8
	vpsubq ymm8, ymm8, ymm11
	vpsllvq ymm11, ymm8, ymm14
	vmovdqu XMMWORD PTR [rdi+3936], xmm13
	vpaddq ymm8, ymm8, ymm11
	vmovdqu YMMWORD PTR [rdi+4288], ymm8
	vpermq ymm8, ymm8, 117
	vpaddq ymm8, ymm8, ymm13
	vpshufd ymm11, ymm9, 78
	vmovq xmm13, QWORD PTR [rdi+4688]
	vmovdqu YMMWORD PTR [rdi+4672], ymm9
	vpsubq ymm9, ymm9, ymm11
	vpsllvq ymm11, ymm9, ymm14
	vmovdqu XMMWORD PTR [rdi+3968], xmm13
	vpaddq ymm9, ymm9, ymm11
	vmovdqu YMMWORD PTR [rdi+4320], ymm9
	vpermq ymm9, ymm9, 117
	vpaddq ymm9, ymm9, ymm13
	vpshufd ymm11, ymm10, 78
	vmovq xmm13, QWORD PTR [rdi+4720]
	vmovdqu YMMWORD PTR [rdi+4704], ymm10
	vpsubq ymm10, ymm10, ymm11
	vpsllvq ymm11, ymm10, ymm14
	vmovdqu XMMWORD PTR [rdi+4000], xmm13
	vpaddq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4352], ymm10
	vpermq ymm10, ymm10, 117
	vpaddq ymm10, ymm10, ymm13
	ret
	.cfi_endproc
	.p2align 6
