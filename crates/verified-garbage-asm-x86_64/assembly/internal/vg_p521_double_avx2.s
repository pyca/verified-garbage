// The functions of `src/internal/vg_p521_double_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_double_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p521_sqr4_avx2}
	vpsrldq xmm9, xmm0, 8
	vmovdqu xmm10, XMMWORD PTR [rdi+3632]
	vpsubq ymm0, ymm0, ymm9
	vpsubq ymm0, ymm0, ymm10
	vmovdqu YMMWORD PTR [rdi+3616], ymm0
	vmovdqu XMMWORD PTR [rdi+3904], xmm0
	vpsrldq xmm9, xmm1, 8
	vmovdqu xmm10, XMMWORD PTR [rdi+3664]
	vpsubq ymm1, ymm1, ymm9
	vpsubq ymm1, ymm1, ymm10
	vmovdqu YMMWORD PTR [rdi+3648], ymm1
	vmovdqu XMMWORD PTR [rdi+3936], xmm1
	vpsrldq xmm9, xmm2, 8
	vmovdqu xmm10, XMMWORD PTR [rdi+3696]
	vpsubq ymm2, ymm2, ymm9
	vpsubq ymm2, ymm2, ymm10
	vmovdqu YMMWORD PTR [rdi+3680], ymm2
	vmovdqu XMMWORD PTR [rdi+3968], xmm2
	vpsrldq xmm9, xmm3, 8
	vmovdqu xmm10, XMMWORD PTR [rdi+3728]
	vpsubq ymm3, ymm3, ymm9
	vpsubq ymm3, ymm3, ymm10
	vmovdqu YMMWORD PTR [rdi+3712], ymm3
	vmovdqu XMMWORD PTR [rdi+4000], xmm3
	vpsrldq xmm9, xmm4, 8
	vmovdqu xmm10, XMMWORD PTR [rdi+3760]
	vpsubq ymm4, ymm4, ymm9
	vpsubq ymm4, ymm4, ymm10
	vmovdqu YMMWORD PTR [rdi+3744], ymm4
	vmovdqu XMMWORD PTR [rdi+4032], xmm4
	vpsrldq xmm9, xmm5, 8
	vmovdqu xmm10, XMMWORD PTR [rdi+3792]
	vpsubq ymm5, ymm5, ymm9
	vpsubq ymm5, ymm5, ymm10
	vmovdqu YMMWORD PTR [rdi+3776], ymm5
	vmovdqu XMMWORD PTR [rdi+4064], xmm5
	vpsrldq xmm9, xmm6, 8
	vmovdqu xmm10, XMMWORD PTR [rdi+3824]
	vpsubq ymm6, ymm6, ymm9
	vpsubq ymm6, ymm6, ymm10
	vmovdqu YMMWORD PTR [rdi+3808], ymm6
	vmovdqu XMMWORD PTR [rdi+4096], xmm6
	vpsrldq xmm9, xmm7, 8
	vmovdqu xmm10, XMMWORD PTR [rdi+3856]
	vpsubq ymm7, ymm7, ymm9
	vpsubq ymm7, ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+3840], ymm7
	vmovdqu XMMWORD PTR [rdi+4128], xmm7
	vpsrldq xmm9, xmm8, 8
	vmovdqu xmm10, XMMWORD PTR [rdi+3888]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm8, ymm8, ymm10
	vmovdqu YMMWORD PTR [rdi+3872], ymm8
	vmovdqu XMMWORD PTR [rdi+4160], xmm8
	call {vg_p521_sqr4_avx2}
	vpermq ymm9, ymm0, 69
	vpermq ymm10, ymm0, 255
	vpsllq ymm0, ymm0, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+4216]
	vpsubq ymm10, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vpbroadcastq ymm12, QWORD PTR [rdi+3632]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm12, ymm10, ymm12
	vpaddq xmm10, xmm10, xmm10
	vpsllq ymm12, ymm12, 2
	vmovdqu xmm11, XMMWORD PTR [rdi+3920]
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm12, ymm12, ymm10
	vpblendd ymm0, ymm12, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3616], ymm0
	vpermq ymm9, ymm1, 69
	vpermq ymm10, ymm1, 255
	vpsllq ymm1, ymm1, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+4248]
	vpsubq ymm10, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vpbroadcastq ymm12, QWORD PTR [rdi+3664]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm12, ymm10, ymm12
	vpaddq xmm10, xmm10, xmm10
	vpsllq ymm12, ymm12, 2
	vmovdqu xmm11, XMMWORD PTR [rdi+3952]
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm12, ymm12, ymm10
	vpblendd ymm1, ymm12, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3648], ymm1
	vpermq ymm9, ymm2, 69
	vpermq ymm10, ymm2, 255
	vpsllq ymm2, ymm2, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+4280]
	vpsubq ymm10, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vpbroadcastq ymm12, QWORD PTR [rdi+3696]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm12, ymm10, ymm12
	vpaddq xmm10, xmm10, xmm10
	vpsllq ymm12, ymm12, 2
	vmovdqu xmm11, XMMWORD PTR [rdi+3984]
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm12, ymm12, ymm10
	vpblendd ymm2, ymm12, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3680], ymm2
	vpermq ymm9, ymm3, 69
	vpermq ymm10, ymm3, 255
	vpsllq ymm3, ymm3, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+4312]
	vpsubq ymm10, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vpbroadcastq ymm12, QWORD PTR [rdi+3728]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm12, ymm10, ymm12
	vpaddq xmm10, xmm10, xmm10
	vpsllq ymm12, ymm12, 2
	vmovdqu xmm11, XMMWORD PTR [rdi+4016]
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm12, ymm12, ymm10
	vpblendd ymm3, ymm12, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3712], ymm3
	vpermq ymm9, ymm4, 69
	vpermq ymm10, ymm4, 255
	vpsllq ymm4, ymm4, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+4344]
	vpsubq ymm10, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vpbroadcastq ymm12, QWORD PTR [rdi+3760]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm12, ymm10, ymm12
	vpaddq xmm10, xmm10, xmm10
	vpsllq ymm12, ymm12, 2
	vmovdqu xmm11, XMMWORD PTR [rdi+4048]
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm12, ymm12, ymm10
	vpblendd ymm4, ymm12, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3744], ymm4
	vpermq ymm9, ymm5, 69
	vpermq ymm10, ymm5, 255
	vpsllq ymm5, ymm5, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+4376]
	vpsubq ymm10, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vpbroadcastq ymm12, QWORD PTR [rdi+3792]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm12, ymm10, ymm12
	vpaddq xmm10, xmm10, xmm10
	vpsllq ymm12, ymm12, 2
	vmovdqu xmm11, XMMWORD PTR [rdi+4080]
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm12, ymm12, ymm10
	vpblendd ymm5, ymm12, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3776], ymm5
	vpermq ymm9, ymm6, 69
	vpermq ymm10, ymm6, 255
	vpsllq ymm6, ymm6, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+4408]
	vpsubq ymm10, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vpbroadcastq ymm12, QWORD PTR [rdi+3824]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm12, ymm10, ymm12
	vpaddq xmm10, xmm10, xmm10
	vpsllq ymm12, ymm12, 2
	vmovdqu xmm11, XMMWORD PTR [rdi+4112]
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm12, ymm12, ymm10
	vpblendd ymm6, ymm12, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3808], ymm6
	vpermq ymm9, ymm7, 69
	vpermq ymm10, ymm7, 255
	vpsllq ymm7, ymm7, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+4440]
	vpsubq ymm10, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vpbroadcastq ymm12, QWORD PTR [rdi+3856]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm12, ymm10, ymm12
	vpaddq xmm10, xmm10, xmm10
	vpsllq ymm12, ymm12, 2
	vmovdqu xmm11, XMMWORD PTR [rdi+4144]
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm12, ymm12, ymm10
	vpblendd ymm7, ymm12, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3840], ymm7
	vpermq ymm9, ymm8, 69
	vpermq ymm10, ymm8, 255
	vpsllq ymm8, ymm8, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+4472]
	vpsubq ymm10, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vpbroadcastq ymm12, QWORD PTR [rdi+3888]
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm12, ymm10, ymm12
	vpaddq xmm10, xmm10, xmm10
	vpsllq ymm12, ymm12, 2
	vmovdqu xmm11, XMMWORD PTR [rdi+4176]
	vpaddq ymm10, ymm10, ymm11
	vpaddq ymm12, ymm12, ymm10
	vpblendd ymm8, ymm12, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3872], ymm8
	call {vg_p521_sqr4_avx2}
	vmovdqu ymm12, YMMWORD PTR [r10+96]
	vpsrlq ymm11, ymm12, 61
	vpblendd ymm12, ymm12, ymm11, 240
	vpshufd ymm9, ymm0, 78
	vmovdqu xmm10, XMMWORD PTR [rdi+4208]
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vpsubq ymm0, ymm0, ymm9
	vpsllvq ymm9, ymm0, ymm12
	vmovq xmm11, QWORD PTR [rdi+3904]
	vpsubq ymm0, ymm0, ymm10
	vmovdqu XMMWORD PTR [rdi+3616], xmm11
	vpaddq ymm0, ymm0, ymm9
	vmovdqu YMMWORD PTR [rdi+3904], ymm0
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm11
	vpshufd ymm9, ymm1, 78
	vmovdqu xmm10, XMMWORD PTR [rdi+4240]
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vpsubq ymm1, ymm1, ymm9
	vpsllvq ymm9, ymm1, ymm12
	vmovq xmm11, QWORD PTR [rdi+3936]
	vpsubq ymm1, ymm1, ymm10
	vmovdqu XMMWORD PTR [rdi+3648], xmm11
	vpaddq ymm1, ymm1, ymm9
	vmovdqu YMMWORD PTR [rdi+3936], ymm1
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm11
	vpshufd ymm9, ymm2, 78
	vmovdqu xmm10, XMMWORD PTR [rdi+4272]
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vpsubq ymm2, ymm2, ymm9
	vpsllvq ymm9, ymm2, ymm12
	vmovq xmm11, QWORD PTR [rdi+3968]
	vpsubq ymm2, ymm2, ymm10
	vmovdqu XMMWORD PTR [rdi+3680], xmm11
	vpaddq ymm2, ymm2, ymm9
	vmovdqu YMMWORD PTR [rdi+3968], ymm2
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm11
	vpshufd ymm9, ymm3, 78
	vmovdqu xmm10, XMMWORD PTR [rdi+4304]
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vpsubq ymm3, ymm3, ymm9
	vpsllvq ymm9, ymm3, ymm12
	vmovq xmm11, QWORD PTR [rdi+4000]
	vpsubq ymm3, ymm3, ymm10
	vmovdqu XMMWORD PTR [rdi+3712], xmm11
	vpaddq ymm3, ymm3, ymm9
	vmovdqu YMMWORD PTR [rdi+4000], ymm3
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm11
	vpshufd ymm9, ymm4, 78
	vmovdqu xmm10, XMMWORD PTR [rdi+4336]
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vpsubq ymm4, ymm4, ymm9
	vpsllvq ymm9, ymm4, ymm12
	vmovq xmm11, QWORD PTR [rdi+4032]
	vpsubq ymm4, ymm4, ymm10
	vmovdqu XMMWORD PTR [rdi+3744], xmm11
	vpaddq ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+4032], ymm4
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm11
	vpshufd ymm9, ymm5, 78
	vmovdqu xmm10, XMMWORD PTR [rdi+4368]
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vpsubq ymm5, ymm5, ymm9
	vpsllvq ymm9, ymm5, ymm12
	vmovq xmm11, QWORD PTR [rdi+4064]
	vpsubq ymm5, ymm5, ymm10
	vmovdqu XMMWORD PTR [rdi+3776], xmm11
	vpaddq ymm5, ymm5, ymm9
	vmovdqu YMMWORD PTR [rdi+4064], ymm5
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm11
	vpshufd ymm9, ymm6, 78
	vmovdqu xmm10, XMMWORD PTR [rdi+4400]
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vpsubq ymm6, ymm6, ymm9
	vpsllvq ymm9, ymm6, ymm12
	vmovq xmm11, QWORD PTR [rdi+4096]
	vpsubq ymm6, ymm6, ymm10
	vmovdqu XMMWORD PTR [rdi+3808], xmm11
	vpaddq ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+4096], ymm6
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm11
	vpshufd ymm9, ymm7, 78
	vmovdqu xmm10, XMMWORD PTR [rdi+4432]
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vpsubq ymm7, ymm7, ymm9
	vpsllvq ymm9, ymm7, ymm12
	vmovq xmm11, QWORD PTR [rdi+4128]
	vpsubq ymm7, ymm7, ymm10
	vmovdqu XMMWORD PTR [rdi+3840], xmm11
	vpaddq ymm7, ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+4128], ymm7
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm11
	vpshufd ymm9, ymm8, 78
	vmovdqu xmm10, XMMWORD PTR [rdi+4464]
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vpsubq ymm8, ymm8, ymm9
	vpsllvq ymm9, ymm8, ymm12
	vmovq xmm11, QWORD PTR [rdi+4160]
	vpsubq ymm8, ymm8, ymm10
	vmovdqu XMMWORD PTR [rdi+3872], xmm11
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+4160], ymm8
	vpermq ymm8, ymm8, 117
	vpaddq ymm8, ymm8, ymm11
	ret
	.cfi_endproc
	.p2align 6
