// The functions of `src/internal/vg_p521_double_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_double_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p521_sqr4_ifma}
	vpsrldq xmm11, xmm0, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+3696]
	vpsubq ymm0, ymm0, ymm11
	vpsubq ymm0, ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+3680], ymm0
	vmovdqu XMMWORD PTR [rdi+4032], xmm0
	vpsrldq xmm11, xmm1, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+3728]
	vpsubq ymm1, ymm1, ymm11
	vpsubq ymm1, ymm1, ymm12
	vmovdqu YMMWORD PTR [rdi+3712], ymm1
	vmovdqu XMMWORD PTR [rdi+4064], xmm1
	vpsrldq xmm11, xmm2, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+3760]
	vpsubq ymm2, ymm2, ymm11
	vpsubq ymm2, ymm2, ymm12
	vmovdqu YMMWORD PTR [rdi+3744], ymm2
	vmovdqu XMMWORD PTR [rdi+4096], xmm2
	vpsrldq xmm11, xmm3, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+3792]
	vpsubq ymm3, ymm3, ymm11
	vpsubq ymm3, ymm3, ymm12
	vmovdqu YMMWORD PTR [rdi+3776], ymm3
	vmovdqu XMMWORD PTR [rdi+4128], xmm3
	vpsrldq xmm11, xmm4, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+3824]
	vpsubq ymm4, ymm4, ymm11
	vpsubq ymm4, ymm4, ymm12
	vmovdqu YMMWORD PTR [rdi+3808], ymm4
	vmovdqu XMMWORD PTR [rdi+4160], xmm4
	vpsrldq xmm11, xmm5, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+3856]
	vpsubq ymm5, ymm5, ymm11
	vpsubq ymm5, ymm5, ymm12
	vmovdqu YMMWORD PTR [rdi+3840], ymm5
	vmovdqu XMMWORD PTR [rdi+4192], xmm5
	vpsrldq xmm11, xmm6, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+3888]
	vpsubq ymm6, ymm6, ymm11
	vpsubq ymm6, ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+3872], ymm6
	vmovdqu XMMWORD PTR [rdi+4224], xmm6
	vpsrldq xmm11, xmm7, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+3920]
	vpsubq ymm7, ymm7, ymm11
	vpsubq ymm7, ymm7, ymm12
	vmovdqu YMMWORD PTR [rdi+3904], ymm7
	vmovdqu XMMWORD PTR [rdi+4256], xmm7
	vpsrldq xmm11, xmm8, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+3952]
	vpsubq ymm8, ymm8, ymm11
	vpsubq ymm8, ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+3936], ymm8
	vmovdqu XMMWORD PTR [rdi+4288], xmm8
	vpsrldq xmm11, xmm9, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+3984]
	vpsubq ymm9, ymm9, ymm11
	vpsubq ymm9, ymm9, ymm12
	vmovdqu YMMWORD PTR [rdi+3968], ymm9
	vmovdqu XMMWORD PTR [rdi+4320], xmm9
	vpsrldq xmm11, xmm10, 8
	vmovdqu xmm12, XMMWORD PTR [rdi+4016]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vmovdqu YMMWORD PTR [rdi+4000], ymm10
	vmovdqu XMMWORD PTR [rdi+4352], xmm10
	call {vg_p521_sqr4_ifma}
	vpermq ymm11, ymm0, 69
	vpermq ymm12, ymm0, 255
	vpsllq ymm0, ymm0, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4408]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4384], ymm0
	vpbroadcastq ymm14, QWORD PTR [rdi+3696]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4048]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm0, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm11, ymm1, 69
	vpermq ymm12, ymm1, 255
	vpsllq ymm1, ymm1, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4440]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4416], ymm1
	vpbroadcastq ymm14, QWORD PTR [rdi+3728]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4080]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm1, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm11, ymm2, 69
	vpermq ymm12, ymm2, 255
	vpsllq ymm2, ymm2, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4472]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4448], ymm2
	vpbroadcastq ymm14, QWORD PTR [rdi+3760]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4112]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm2, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm11, ymm3, 69
	vpermq ymm12, ymm3, 255
	vpsllq ymm3, ymm3, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4504]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4480], ymm3
	vpbroadcastq ymm14, QWORD PTR [rdi+3792]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4144]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm3, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm11, ymm4, 69
	vpermq ymm12, ymm4, 255
	vpsllq ymm4, ymm4, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4536]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4512], ymm4
	vpbroadcastq ymm14, QWORD PTR [rdi+3824]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4176]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm4, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm11, ymm5, 69
	vpermq ymm12, ymm5, 255
	vpsllq ymm5, ymm5, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4568]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4544], ymm5
	vpbroadcastq ymm14, QWORD PTR [rdi+3856]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4208]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm5, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm11, ymm6, 69
	vpermq ymm12, ymm6, 255
	vpsllq ymm6, ymm6, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4600]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4576], ymm6
	vpbroadcastq ymm14, QWORD PTR [rdi+3888]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4240]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm6, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm11, ymm7, 69
	vpermq ymm12, ymm7, 255
	vpsllq ymm7, ymm7, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4632]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4608], ymm7
	vpbroadcastq ymm14, QWORD PTR [rdi+3920]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4272]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm7, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm11, ymm8, 69
	vpermq ymm12, ymm8, 255
	vpsllq ymm8, ymm8, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4664]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4640], ymm8
	vpbroadcastq ymm14, QWORD PTR [rdi+3952]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4304]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm8, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm11, ymm9, 69
	vpermq ymm12, ymm9, 255
	vpsllq ymm9, ymm9, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4696]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4672], ymm9
	vpbroadcastq ymm14, QWORD PTR [rdi+3984]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4336]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm9, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm11, ymm10, 69
	vpermq ymm12, ymm10, 255
	vpsllq ymm10, ymm10, 3
	vpbroadcastq ymm13, QWORD PTR [rdi+4728]
	vpsubq ymm12, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+4704], ymm10
	vpbroadcastq ymm14, QWORD PTR [rdi+4016]
	vpsubq ymm12, ymm12, ymm13
	vpsubq ymm14, ymm12, ymm14
	vpaddq xmm12, xmm12, xmm12
	vpsllq ymm14, ymm14, 2
	vmovdqu xmm13, XMMWORD PTR [rdi+4368]
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm14, ymm14, ymm12
	vpblendd ymm10, ymm14, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+4000], ymm10
	call {vg_p521_sqr4_ifma}
	vmovdqu ymm14, YMMWORD PTR [r10+32]
	vpsrlq ymm13, ymm14, 61
	vpblendd ymm14, ymm14, ymm13, 240
	vpshufd ymm11, ymm0, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4400]
	vmovdqu YMMWORD PTR [rdi+4384], ymm0
	vpsubq ymm0, ymm0, ymm11
	vpsllvq ymm11, ymm0, ymm14
	vmovq xmm13, QWORD PTR [rdi+4032]
	vpsubq ymm0, ymm0, ymm12
	vmovdqu XMMWORD PTR [rdi+3680], xmm13
	vpaddq ymm0, ymm0, ymm11
	vmovdqu YMMWORD PTR [rdi+4032], ymm0
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm13
	vpshufd ymm11, ymm1, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4432]
	vmovdqu YMMWORD PTR [rdi+4416], ymm1
	vpsubq ymm1, ymm1, ymm11
	vpsllvq ymm11, ymm1, ymm14
	vmovq xmm13, QWORD PTR [rdi+4064]
	vpsubq ymm1, ymm1, ymm12
	vmovdqu XMMWORD PTR [rdi+3712], xmm13
	vpaddq ymm1, ymm1, ymm11
	vmovdqu YMMWORD PTR [rdi+4064], ymm1
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm13
	vpshufd ymm11, ymm2, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4464]
	vmovdqu YMMWORD PTR [rdi+4448], ymm2
	vpsubq ymm2, ymm2, ymm11
	vpsllvq ymm11, ymm2, ymm14
	vmovq xmm13, QWORD PTR [rdi+4096]
	vpsubq ymm2, ymm2, ymm12
	vmovdqu XMMWORD PTR [rdi+3744], xmm13
	vpaddq ymm2, ymm2, ymm11
	vmovdqu YMMWORD PTR [rdi+4096], ymm2
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm13
	vpshufd ymm11, ymm3, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4496]
	vmovdqu YMMWORD PTR [rdi+4480], ymm3
	vpsubq ymm3, ymm3, ymm11
	vpsllvq ymm11, ymm3, ymm14
	vmovq xmm13, QWORD PTR [rdi+4128]
	vpsubq ymm3, ymm3, ymm12
	vmovdqu XMMWORD PTR [rdi+3776], xmm13
	vpaddq ymm3, ymm3, ymm11
	vmovdqu YMMWORD PTR [rdi+4128], ymm3
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm13
	vpshufd ymm11, ymm4, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4528]
	vmovdqu YMMWORD PTR [rdi+4512], ymm4
	vpsubq ymm4, ymm4, ymm11
	vpsllvq ymm11, ymm4, ymm14
	vmovq xmm13, QWORD PTR [rdi+4160]
	vpsubq ymm4, ymm4, ymm12
	vmovdqu XMMWORD PTR [rdi+3808], xmm13
	vpaddq ymm4, ymm4, ymm11
	vmovdqu YMMWORD PTR [rdi+4160], ymm4
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm13
	vpshufd ymm11, ymm5, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4560]
	vmovdqu YMMWORD PTR [rdi+4544], ymm5
	vpsubq ymm5, ymm5, ymm11
	vpsllvq ymm11, ymm5, ymm14
	vmovq xmm13, QWORD PTR [rdi+4192]
	vpsubq ymm5, ymm5, ymm12
	vmovdqu XMMWORD PTR [rdi+3840], xmm13
	vpaddq ymm5, ymm5, ymm11
	vmovdqu YMMWORD PTR [rdi+4192], ymm5
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm13
	vpshufd ymm11, ymm6, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4592]
	vmovdqu YMMWORD PTR [rdi+4576], ymm6
	vpsubq ymm6, ymm6, ymm11
	vpsllvq ymm11, ymm6, ymm14
	vmovq xmm13, QWORD PTR [rdi+4224]
	vpsubq ymm6, ymm6, ymm12
	vmovdqu XMMWORD PTR [rdi+3872], xmm13
	vpaddq ymm6, ymm6, ymm11
	vmovdqu YMMWORD PTR [rdi+4224], ymm6
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm13
	vpshufd ymm11, ymm7, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4624]
	vmovdqu YMMWORD PTR [rdi+4608], ymm7
	vpsubq ymm7, ymm7, ymm11
	vpsllvq ymm11, ymm7, ymm14
	vmovq xmm13, QWORD PTR [rdi+4256]
	vpsubq ymm7, ymm7, ymm12
	vmovdqu XMMWORD PTR [rdi+3904], xmm13
	vpaddq ymm7, ymm7, ymm11
	vmovdqu YMMWORD PTR [rdi+4256], ymm7
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm13
	vpshufd ymm11, ymm8, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4656]
	vmovdqu YMMWORD PTR [rdi+4640], ymm8
	vpsubq ymm8, ymm8, ymm11
	vpsllvq ymm11, ymm8, ymm14
	vmovq xmm13, QWORD PTR [rdi+4288]
	vpsubq ymm8, ymm8, ymm12
	vmovdqu XMMWORD PTR [rdi+3936], xmm13
	vpaddq ymm8, ymm8, ymm11
	vmovdqu YMMWORD PTR [rdi+4288], ymm8
	vpermq ymm8, ymm8, 117
	vpaddq ymm8, ymm8, ymm13
	vpshufd ymm11, ymm9, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4688]
	vmovdqu YMMWORD PTR [rdi+4672], ymm9
	vpsubq ymm9, ymm9, ymm11
	vpsllvq ymm11, ymm9, ymm14
	vmovq xmm13, QWORD PTR [rdi+4320]
	vpsubq ymm9, ymm9, ymm12
	vmovdqu XMMWORD PTR [rdi+3968], xmm13
	vpaddq ymm9, ymm9, ymm11
	vmovdqu YMMWORD PTR [rdi+4320], ymm9
	vpermq ymm9, ymm9, 117
	vpaddq ymm9, ymm9, ymm13
	vpshufd ymm11, ymm10, 78
	vmovdqu xmm12, XMMWORD PTR [rdi+4720]
	vmovdqu YMMWORD PTR [rdi+4704], ymm10
	vpsubq ymm10, ymm10, ymm11
	vpsllvq ymm11, ymm10, ymm14
	vmovq xmm13, QWORD PTR [rdi+4352]
	vpsubq ymm10, ymm10, ymm12
	vmovdqu XMMWORD PTR [rdi+4000], xmm13
	vpaddq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4352], ymm10
	vpermq ymm10, ymm10, 117
	vpaddq ymm10, ymm10, ymm13
	ret
	.cfi_endproc
	.p2align 6
