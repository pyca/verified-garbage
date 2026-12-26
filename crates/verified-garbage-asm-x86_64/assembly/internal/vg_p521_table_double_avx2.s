// The functions of `src/internal/vg_p521_table_double_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_table_double_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p521_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3328]
	vpermq ymm11, ymm0, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm0, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+4192], ymm11
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3360]
	vpermq ymm11, ymm1, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm1, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+4224], ymm11
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3392]
	vpermq ymm11, ymm2, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm2, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+4256], ymm11
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3424]
	vpermq ymm11, ymm3, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm3, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi+4288], ymm11
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3456]
	vpermq ymm11, ymm4, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm4, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm4, ymm13
	vmovdqu YMMWORD PTR [rdi+4320], ymm11
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3488]
	vpermq ymm11, ymm5, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm5, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm5, ymm13
	vmovdqu YMMWORD PTR [rdi+4352], ymm11
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3520]
	vpermq ymm11, ymm6, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm6, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm6, ymm13
	vmovdqu YMMWORD PTR [rdi+4384], ymm11
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3552]
	vpermq ymm11, ymm7, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm7, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm7, ymm13
	vmovdqu YMMWORD PTR [rdi+4416], ymm11
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3584]
	vpermq ymm11, ymm8, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm8, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm8, ymm13
	vmovdqu YMMWORD PTR [rdi+4448], ymm11
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm0, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm0, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4192]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm0, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3616], ymm14
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm1, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm1, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4224]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm1, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3648], ymm14
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm2, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm2, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4256]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm2, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3680], ymm14
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm3, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm3, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4288]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm3, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3712], ymm14
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm4, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm4, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4320]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm4, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3744], ymm14
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm5, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm5, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4352]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm5, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3776], ymm14
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm6, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm6, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4384]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm6, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3808], ymm14
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm7, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm7, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4416]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm7, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3840], ymm14
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm8, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm8, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4448]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm8, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3872], ymm14
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vpermq ymm11, ymm0, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+3904], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3328]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm0, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3616], ymm10
	vmovdqa ymm0, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm11, ymm1, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+3936], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3360]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm1, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3648], ymm10
	vmovdqa ymm1, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vpermq ymm11, ymm2, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+3968], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3392]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm2, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3680], ymm10
	vmovdqa ymm2, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vpermq ymm11, ymm3, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4000], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3424]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm3, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3712], ymm10
	vmovdqa ymm3, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vpermq ymm11, ymm4, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4032], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3456]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm4, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3744], ymm10
	vmovdqa ymm4, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vpermq ymm11, ymm5, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4064], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3488]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm5, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3776], ymm10
	vmovdqa ymm5, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vpermq ymm11, ymm6, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4096], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3520]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm6, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3808], ymm10
	vmovdqa ymm6, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vpermq ymm11, ymm7, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4128], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3552]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm7, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3840], ymm10
	vmovdqa ymm7, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vpermq ymm11, ymm8, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4160], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3584]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm8, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3872], ymm10
	vmovdqa ymm8, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	ret
	.cfi_endproc
	.p2align 6
