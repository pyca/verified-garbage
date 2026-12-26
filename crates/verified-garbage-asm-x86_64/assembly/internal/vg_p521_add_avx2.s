// The functions of `src/internal/vg_p521_add_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_add_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	vpbroadcastq ymm0, QWORD PTR [rdi+3632]
	vmovdqu ymm9, YMMWORD PTR [rdi+3328]
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpbroadcastq ymm1, QWORD PTR [rdi+3664]
	vmovdqu ymm9, YMMWORD PTR [rdi+3360]
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpbroadcastq ymm2, QWORD PTR [rdi+3696]
	vmovdqu ymm9, YMMWORD PTR [rdi+3392]
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpbroadcastq ymm3, QWORD PTR [rdi+3728]
	vmovdqu ymm9, YMMWORD PTR [rdi+3424]
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpbroadcastq ymm4, QWORD PTR [rdi+3760]
	vmovdqu ymm9, YMMWORD PTR [rdi+3456]
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpbroadcastq ymm5, QWORD PTR [rdi+3792]
	vmovdqu ymm9, YMMWORD PTR [rdi+3488]
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpbroadcastq ymm6, QWORD PTR [rdi+3824]
	vmovdqu ymm9, YMMWORD PTR [rdi+3520]
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpbroadcastq ymm7, QWORD PTR [rdi+3856]
	vmovdqu ymm9, YMMWORD PTR [rdi+3552]
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpbroadcastq ymm8, QWORD PTR [rdi+3888]
	vmovdqu ymm9, YMMWORD PTR [rdi+3584]
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 0
	vpbroadcastq ymm11, QWORD PTR [rdi+3640]
	vpaddq ymm10, ymm10, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3616]
	vmovdqu YMMWORD PTR [rdi+4192], ymm10
	vpaddq ymm10, ymm10, ymm10
	vmovdqa ymm9, ymm10
	vpblendd ymm10, ymm10, ymm0, 12
	vpblendd ymm9, ymm9, ymm12, 60
	vmovdqa ymm0, ymm10
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 0
	vpbroadcastq ymm11, QWORD PTR [rdi+3672]
	vpaddq ymm10, ymm10, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3648]
	vmovdqu YMMWORD PTR [rdi+4224], ymm10
	vpaddq ymm10, ymm10, ymm10
	vmovdqa ymm9, ymm10
	vpblendd ymm10, ymm10, ymm1, 12
	vpblendd ymm9, ymm9, ymm12, 60
	vmovdqa ymm1, ymm10
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 0
	vpbroadcastq ymm11, QWORD PTR [rdi+3704]
	vpaddq ymm10, ymm10, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3680]
	vmovdqu YMMWORD PTR [rdi+4256], ymm10
	vpaddq ymm10, ymm10, ymm10
	vmovdqa ymm9, ymm10
	vpblendd ymm10, ymm10, ymm2, 12
	vpblendd ymm9, ymm9, ymm12, 60
	vmovdqa ymm2, ymm10
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 0
	vpbroadcastq ymm11, QWORD PTR [rdi+3736]
	vpaddq ymm10, ymm10, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3712]
	vmovdqu YMMWORD PTR [rdi+4288], ymm10
	vpaddq ymm10, ymm10, ymm10
	vmovdqa ymm9, ymm10
	vpblendd ymm10, ymm10, ymm3, 12
	vpblendd ymm9, ymm9, ymm12, 60
	vmovdqa ymm3, ymm10
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 0
	vpbroadcastq ymm11, QWORD PTR [rdi+3768]
	vpaddq ymm10, ymm10, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3744]
	vmovdqu YMMWORD PTR [rdi+4320], ymm10
	vpaddq ymm10, ymm10, ymm10
	vmovdqa ymm9, ymm10
	vpblendd ymm10, ymm10, ymm4, 12
	vpblendd ymm9, ymm9, ymm12, 60
	vmovdqa ymm4, ymm10
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 0
	vpbroadcastq ymm11, QWORD PTR [rdi+3800]
	vpaddq ymm10, ymm10, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3776]
	vmovdqu YMMWORD PTR [rdi+4352], ymm10
	vpaddq ymm10, ymm10, ymm10
	vmovdqa ymm9, ymm10
	vpblendd ymm10, ymm10, ymm5, 12
	vpblendd ymm9, ymm9, ymm12, 60
	vmovdqa ymm5, ymm10
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 0
	vpbroadcastq ymm11, QWORD PTR [rdi+3832]
	vpaddq ymm10, ymm10, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3808]
	vmovdqu YMMWORD PTR [rdi+4384], ymm10
	vpaddq ymm10, ymm10, ymm10
	vmovdqa ymm9, ymm10
	vpblendd ymm10, ymm10, ymm6, 12
	vpblendd ymm9, ymm9, ymm12, 60
	vmovdqa ymm6, ymm10
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 0
	vpbroadcastq ymm11, QWORD PTR [rdi+3864]
	vpaddq ymm10, ymm10, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3840]
	vmovdqu YMMWORD PTR [rdi+4416], ymm10
	vpaddq ymm10, ymm10, ymm10
	vmovdqa ymm9, ymm10
	vpblendd ymm10, ymm10, ymm7, 12
	vpblendd ymm9, ymm9, ymm12, 60
	vmovdqa ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 0
	vpbroadcastq ymm11, QWORD PTR [rdi+3896]
	vpaddq ymm10, ymm10, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3872]
	vmovdqu YMMWORD PTR [rdi+4448], ymm10
	vpaddq ymm10, ymm10, ymm10
	vmovdqa ymm9, ymm10
	vpblendd ymm10, ymm10, ymm8, 12
	vpblendd ymm9, ymm9, ymm12, 60
	vmovdqa ymm8, ymm10
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpaddq ymm10, ymm0, ymm0
	vpbroadcastq ymm11, QWORD PTR [rdi+3912]
	vpsubq ymm10, ymm10, ymm11
	vpblendd ymm0, ymm0, ymm10, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4192]
	vmovdqa ymm9, ymm0
	vmovdqu ymm13, YMMWORD PTR [rdi+3616]
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vpblendd ymm0, ymm0, ymm12, 3
	vpblendd ymm0, ymm0, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpaddq ymm10, ymm1, ymm1
	vpbroadcastq ymm11, QWORD PTR [rdi+3944]
	vpsubq ymm10, ymm10, ymm11
	vpblendd ymm1, ymm1, ymm10, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4224]
	vmovdqa ymm9, ymm1
	vmovdqu ymm13, YMMWORD PTR [rdi+3648]
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vpblendd ymm1, ymm1, ymm12, 3
	vpblendd ymm1, ymm1, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpaddq ymm10, ymm2, ymm2
	vpbroadcastq ymm11, QWORD PTR [rdi+3976]
	vpsubq ymm10, ymm10, ymm11
	vpblendd ymm2, ymm2, ymm10, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4256]
	vmovdqa ymm9, ymm2
	vmovdqu ymm13, YMMWORD PTR [rdi+3680]
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vpblendd ymm2, ymm2, ymm12, 3
	vpblendd ymm2, ymm2, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpaddq ymm10, ymm3, ymm3
	vpbroadcastq ymm11, QWORD PTR [rdi+4008]
	vpsubq ymm10, ymm10, ymm11
	vpblendd ymm3, ymm3, ymm10, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4288]
	vmovdqa ymm9, ymm3
	vmovdqu ymm13, YMMWORD PTR [rdi+3712]
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vpblendd ymm3, ymm3, ymm12, 3
	vpblendd ymm3, ymm3, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpaddq ymm10, ymm4, ymm4
	vpbroadcastq ymm11, QWORD PTR [rdi+4040]
	vpsubq ymm10, ymm10, ymm11
	vpblendd ymm4, ymm4, ymm10, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4320]
	vmovdqa ymm9, ymm4
	vmovdqu ymm13, YMMWORD PTR [rdi+3744]
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vpblendd ymm4, ymm4, ymm12, 3
	vpblendd ymm4, ymm4, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpaddq ymm10, ymm5, ymm5
	vpbroadcastq ymm11, QWORD PTR [rdi+4072]
	vpsubq ymm10, ymm10, ymm11
	vpblendd ymm5, ymm5, ymm10, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4352]
	vmovdqa ymm9, ymm5
	vmovdqu ymm13, YMMWORD PTR [rdi+3776]
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vpblendd ymm5, ymm5, ymm12, 3
	vpblendd ymm5, ymm5, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpaddq ymm10, ymm6, ymm6
	vpbroadcastq ymm11, QWORD PTR [rdi+4104]
	vpsubq ymm10, ymm10, ymm11
	vpblendd ymm6, ymm6, ymm10, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4384]
	vmovdqa ymm9, ymm6
	vmovdqu ymm13, YMMWORD PTR [rdi+3808]
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vpblendd ymm6, ymm6, ymm12, 3
	vpblendd ymm6, ymm6, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpaddq ymm10, ymm7, ymm7
	vpbroadcastq ymm11, QWORD PTR [rdi+4136]
	vpsubq ymm10, ymm10, ymm11
	vpblendd ymm7, ymm7, ymm10, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4416]
	vmovdqa ymm9, ymm7
	vmovdqu ymm13, YMMWORD PTR [rdi+3840]
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vpblendd ymm7, ymm7, ymm12, 3
	vpblendd ymm7, ymm7, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpaddq ymm10, ymm8, ymm8
	vpbroadcastq ymm11, QWORD PTR [rdi+4168]
	vpsubq ymm10, ymm10, ymm11
	vpblendd ymm8, ymm8, ymm10, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4448]
	vmovdqa ymm9, ymm8
	vmovdqu ymm13, YMMWORD PTR [rdi+3872]
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vpblendd ymm8, ymm8, ymm12, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 0
	vpermq ymm11, ymm0, 85
	vpermq ymm12, ymm0, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpblendd ymm13, ymm13, ymm12, 12
	vpsubq ymm10, ymm10, ymm11
	vmovdqu ymm14, YMMWORD PTR [rdi+4192]
	vpsubq ymm10, ymm10, ymm13
	vmovdqa ymm9, ymm0
	vpblendd ymm9, ymm9, ymm14, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vpbroadcastq ymm12, QWORD PTR [rdi+3912]
	vpblendd ymm10, ymm10, ymm0, 48
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3616], ymm10
	vmovdqa ymm0, ymm10
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 0
	vpermq ymm11, ymm1, 85
	vpermq ymm12, ymm1, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpblendd ymm13, ymm13, ymm12, 12
	vpsubq ymm10, ymm10, ymm11
	vmovdqu ymm14, YMMWORD PTR [rdi+4224]
	vpsubq ymm10, ymm10, ymm13
	vmovdqa ymm9, ymm1
	vpblendd ymm9, ymm9, ymm14, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vpbroadcastq ymm12, QWORD PTR [rdi+3944]
	vpblendd ymm10, ymm10, ymm1, 48
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3648], ymm10
	vmovdqa ymm1, ymm10
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 0
	vpermq ymm11, ymm2, 85
	vpermq ymm12, ymm2, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpblendd ymm13, ymm13, ymm12, 12
	vpsubq ymm10, ymm10, ymm11
	vmovdqu ymm14, YMMWORD PTR [rdi+4256]
	vpsubq ymm10, ymm10, ymm13
	vmovdqa ymm9, ymm2
	vpblendd ymm9, ymm9, ymm14, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vpbroadcastq ymm12, QWORD PTR [rdi+3976]
	vpblendd ymm10, ymm10, ymm2, 48
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3680], ymm10
	vmovdqa ymm2, ymm10
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 0
	vpermq ymm11, ymm3, 85
	vpermq ymm12, ymm3, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpblendd ymm13, ymm13, ymm12, 12
	vpsubq ymm10, ymm10, ymm11
	vmovdqu ymm14, YMMWORD PTR [rdi+4288]
	vpsubq ymm10, ymm10, ymm13
	vmovdqa ymm9, ymm3
	vpblendd ymm9, ymm9, ymm14, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vpbroadcastq ymm12, QWORD PTR [rdi+4008]
	vpblendd ymm10, ymm10, ymm3, 48
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3712], ymm10
	vmovdqa ymm3, ymm10
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 0
	vpermq ymm11, ymm4, 85
	vpermq ymm12, ymm4, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpblendd ymm13, ymm13, ymm12, 12
	vpsubq ymm10, ymm10, ymm11
	vmovdqu ymm14, YMMWORD PTR [rdi+4320]
	vpsubq ymm10, ymm10, ymm13
	vmovdqa ymm9, ymm4
	vpblendd ymm9, ymm9, ymm14, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vpbroadcastq ymm12, QWORD PTR [rdi+4040]
	vpblendd ymm10, ymm10, ymm4, 48
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3744], ymm10
	vmovdqa ymm4, ymm10
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 0
	vpermq ymm11, ymm5, 85
	vpermq ymm12, ymm5, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpblendd ymm13, ymm13, ymm12, 12
	vpsubq ymm10, ymm10, ymm11
	vmovdqu ymm14, YMMWORD PTR [rdi+4352]
	vpsubq ymm10, ymm10, ymm13
	vmovdqa ymm9, ymm5
	vpblendd ymm9, ymm9, ymm14, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vpbroadcastq ymm12, QWORD PTR [rdi+4072]
	vpblendd ymm10, ymm10, ymm5, 48
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3776], ymm10
	vmovdqa ymm5, ymm10
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 0
	vpermq ymm11, ymm6, 85
	vpermq ymm12, ymm6, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpblendd ymm13, ymm13, ymm12, 12
	vpsubq ymm10, ymm10, ymm11
	vmovdqu ymm14, YMMWORD PTR [rdi+4384]
	vpsubq ymm10, ymm10, ymm13
	vmovdqa ymm9, ymm6
	vpblendd ymm9, ymm9, ymm14, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vpbroadcastq ymm12, QWORD PTR [rdi+4104]
	vpblendd ymm10, ymm10, ymm6, 48
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3808], ymm10
	vmovdqa ymm6, ymm10
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 0
	vpermq ymm11, ymm7, 85
	vpermq ymm12, ymm7, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpblendd ymm13, ymm13, ymm12, 12
	vpsubq ymm10, ymm10, ymm11
	vmovdqu ymm14, YMMWORD PTR [rdi+4416]
	vpsubq ymm10, ymm10, ymm13
	vmovdqa ymm9, ymm7
	vpblendd ymm9, ymm9, ymm14, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vpbroadcastq ymm12, QWORD PTR [rdi+4136]
	vpblendd ymm10, ymm10, ymm7, 48
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3840], ymm10
	vmovdqa ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 0
	vpermq ymm11, ymm8, 85
	vpermq ymm12, ymm8, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpblendd ymm13, ymm13, ymm12, 12
	vpsubq ymm10, ymm10, ymm11
	vmovdqu ymm14, YMMWORD PTR [rdi+4448]
	vpsubq ymm10, ymm10, ymm13
	vmovdqa ymm9, ymm8
	vpblendd ymm9, ymm9, ymm14, 12
	vpblendd ymm9, ymm9, ymm10, 192
	vpbroadcastq ymm12, QWORD PTR [rdi+4168]
	vpblendd ymm10, ymm10, ymm8, 48
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3872], ymm10
	vmovdqa ymm8, ymm10
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vmovdqu ymm12, YMMWORD PTR [r10+96]
	vpsrlq ymm11, ymm12, 61
	vpblendd ymm12, ymm12, ymm11, 240
	vpxor ymm11, ymm11, ymm11
	vpblendd ymm12, ymm11, ymm12, 240
	vpshufd ymm9, ymm0, 78
	vmovq xmm11, QWORD PTR [rdi+4208]
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vpsubq ymm0, ymm0, ymm9
	vpsllvq ymm9, ymm0, ymm12
	vmovdqu XMMWORD PTR [rdi+3616], xmm11
	vpaddq ymm0, ymm0, ymm9
	vmovdqu YMMWORD PTR [rdi+3904], ymm0
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm11
	vpshufd ymm9, ymm1, 78
	vmovq xmm11, QWORD PTR [rdi+4240]
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vpsubq ymm1, ymm1, ymm9
	vpsllvq ymm9, ymm1, ymm12
	vmovdqu XMMWORD PTR [rdi+3648], xmm11
	vpaddq ymm1, ymm1, ymm9
	vmovdqu YMMWORD PTR [rdi+3936], ymm1
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm11
	vpshufd ymm9, ymm2, 78
	vmovq xmm11, QWORD PTR [rdi+4272]
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vpsubq ymm2, ymm2, ymm9
	vpsllvq ymm9, ymm2, ymm12
	vmovdqu XMMWORD PTR [rdi+3680], xmm11
	vpaddq ymm2, ymm2, ymm9
	vmovdqu YMMWORD PTR [rdi+3968], ymm2
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm11
	vpshufd ymm9, ymm3, 78
	vmovq xmm11, QWORD PTR [rdi+4304]
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vpsubq ymm3, ymm3, ymm9
	vpsllvq ymm9, ymm3, ymm12
	vmovdqu XMMWORD PTR [rdi+3712], xmm11
	vpaddq ymm3, ymm3, ymm9
	vmovdqu YMMWORD PTR [rdi+4000], ymm3
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm11
	vpshufd ymm9, ymm4, 78
	vmovq xmm11, QWORD PTR [rdi+4336]
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vpsubq ymm4, ymm4, ymm9
	vpsllvq ymm9, ymm4, ymm12
	vmovdqu XMMWORD PTR [rdi+3744], xmm11
	vpaddq ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+4032], ymm4
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm11
	vpshufd ymm9, ymm5, 78
	vmovq xmm11, QWORD PTR [rdi+4368]
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vpsubq ymm5, ymm5, ymm9
	vpsllvq ymm9, ymm5, ymm12
	vmovdqu XMMWORD PTR [rdi+3776], xmm11
	vpaddq ymm5, ymm5, ymm9
	vmovdqu YMMWORD PTR [rdi+4064], ymm5
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm11
	vpshufd ymm9, ymm6, 78
	vmovq xmm11, QWORD PTR [rdi+4400]
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vpsubq ymm6, ymm6, ymm9
	vpsllvq ymm9, ymm6, ymm12
	vmovdqu XMMWORD PTR [rdi+3808], xmm11
	vpaddq ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+4096], ymm6
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm11
	vpshufd ymm9, ymm7, 78
	vmovq xmm11, QWORD PTR [rdi+4432]
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vpsubq ymm7, ymm7, ymm9
	vpsllvq ymm9, ymm7, ymm12
	vmovdqu XMMWORD PTR [rdi+3840], xmm11
	vpaddq ymm7, ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+4128], ymm7
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm11
	vpshufd ymm9, ymm8, 78
	vmovq xmm11, QWORD PTR [rdi+4464]
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vpsubq ymm8, ymm8, ymm9
	vpsllvq ymm9, ymm8, ymm12
	vmovdqu XMMWORD PTR [rdi+3872], xmm11
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+4160], ymm8
	vpermq ymm8, ymm8, 117
	vpaddq ymm8, ymm8, ymm11
	ret
	.cfi_endproc
	.p2align 6
