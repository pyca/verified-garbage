// The functions of `src/internal/vg_p521_double_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_double_ifma:
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+152]
	vpermq ymm11, ymm0, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3680]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm0, ymm0, ymm11
	vpsubq ymm0, ymm0, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm11, ymm1, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3712]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm1, ymm1, ymm11
	vpsubq ymm1, ymm1, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm11, ymm2, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3744]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm2, ymm2, ymm11
	vpsubq ymm2, ymm2, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm11, ymm3, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3776]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm3, ymm3, ymm11
	vpsubq ymm3, ymm3, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm11, ymm4, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3808]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm4, ymm4, ymm11
	vpsubq ymm4, ymm4, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm11, ymm5, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3840]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm5, ymm5, ymm11
	vpsubq ymm5, ymm5, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm11, ymm6, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3872]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm6, ymm6, ymm11
	vpsubq ymm6, ymm6, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm11, ymm7, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3904]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm7, ymm7, ymm11
	vpsubq ymm7, ymm7, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm11, ymm8, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3936]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpsubq ymm8, ymm8, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm11, ymm9, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3968]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm9, ymm9, ymm11
	vpsubq ymm9, ymm9, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm11, ymm10, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+4000]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4032]
	vpermq ymm13, ymm0, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4384]
	vpsubq ymm11, ymm0, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3680]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm0, ymm30, 216
	vmovdqa64 ymm0, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4064]
	vpermq ymm13, ymm1, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4416]
	vpsubq ymm11, ymm1, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm1, ymm30, 216
	vmovdqa64 ymm1, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4096]
	vpermq ymm13, ymm2, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4448]
	vpsubq ymm11, ymm2, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3744]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm2, ymm30, 216
	vmovdqa64 ymm2, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4128]
	vpermq ymm13, ymm3, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4480]
	vpsubq ymm11, ymm3, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3776]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm3, ymm30, 216
	vmovdqa64 ymm3, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4160]
	vpermq ymm13, ymm4, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4512]
	vpsubq ymm11, ymm4, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3808]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm4, ymm30, 216
	vmovdqa64 ymm4, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4192]
	vpermq ymm13, ymm5, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4544]
	vpsubq ymm11, ymm5, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3840]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm5, ymm30, 216
	vmovdqa64 ymm5, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4224]
	vpermq ymm13, ymm6, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4576]
	vpsubq ymm11, ymm6, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3872]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm6, ymm30, 216
	vmovdqa64 ymm6, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4256]
	vpermq ymm13, ymm7, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4608]
	vpsubq ymm11, ymm7, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3904]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm7, ymm30, 216
	vmovdqa64 ymm7, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4288]
	vpermq ymm13, ymm8, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4640]
	vpsubq ymm11, ymm8, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3936]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm8, ymm30, 216
	vmovdqa64 ymm8, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4320]
	vpermq ymm13, ymm9, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4672]
	vpsubq ymm11, ymm9, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3968]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm9, ymm30, 216
	vmovdqa64 ymm9, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4352]
	vpermq ymm13, ymm10, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4704]
	vpsubq ymm11, ymm10, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+4000]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm10, ymm30, 216
	vmovdqa64 ymm10, ymm11
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm11
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+168]
	vpermq ymm11, ymm0, 2
	vpermq ymm12, ymm0, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4384]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm0, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqa64 ymm0, ymm14
	vpermq ymm11, ymm1, 2
	vpermq ymm12, ymm1, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4416]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm1, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqa64 ymm1, ymm14
	vpermq ymm11, ymm2, 2
	vpermq ymm12, ymm2, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4448]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm2, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqa64 ymm2, ymm14
	vpermq ymm11, ymm3, 2
	vpermq ymm12, ymm3, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4480]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm3, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqa64 ymm3, ymm14
	vpermq ymm11, ymm4, 2
	vpermq ymm12, ymm4, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4512]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm4, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqa64 ymm4, ymm14
	vpermq ymm11, ymm5, 2
	vpermq ymm12, ymm5, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4544]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm5, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqa64 ymm5, ymm14
	vpermq ymm11, ymm6, 2
	vpermq ymm12, ymm6, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4576]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm6, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqa64 ymm6, ymm14
	vpermq ymm11, ymm7, 2
	vpermq ymm12, ymm7, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4608]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm7, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqa64 ymm7, ymm14
	vpermq ymm11, ymm8, 2
	vpermq ymm12, ymm8, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4640]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm8, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqa64 ymm8, ymm14
	vpermq ymm11, ymm9, 2
	vpermq ymm12, ymm9, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4672]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm9, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqa64 ymm9, ymm14
	vpermq ymm11, ymm10, 2
	vpermq ymm12, ymm10, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4704]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm10, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	vmovdqa64 ymm10, ymm14
	ret
	.p2align 6
