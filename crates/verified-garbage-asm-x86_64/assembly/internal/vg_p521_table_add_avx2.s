// The functions of `src/internal/vg_p521_table_add_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_table_add_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 85
	vpermq ymm11, ymm0, 170
	vpermq ymm12, ymm0, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm0, ymm0, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3616]
	vmovdqu YMMWORD PTR [rdi+3616], ymm0
	vpermq ymm0, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+3904]
	vpblendd ymm0, ymm0, ymm14, 3
	vpblendd ymm0, ymm0, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4192], ymm13
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 85
	vpermq ymm11, ymm1, 170
	vpermq ymm12, ymm1, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm1, ymm1, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3648]
	vmovdqu YMMWORD PTR [rdi+3648], ymm1
	vpermq ymm1, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+3936]
	vpblendd ymm1, ymm1, ymm14, 3
	vpblendd ymm1, ymm1, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4224], ymm13
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 85
	vpermq ymm11, ymm2, 170
	vpermq ymm12, ymm2, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm2, ymm2, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3680]
	vmovdqu YMMWORD PTR [rdi+3680], ymm2
	vpermq ymm2, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+3968]
	vpblendd ymm2, ymm2, ymm14, 3
	vpblendd ymm2, ymm2, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4256], ymm13
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 85
	vpermq ymm11, ymm3, 170
	vpermq ymm12, ymm3, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm3, ymm3, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3712]
	vmovdqu YMMWORD PTR [rdi+3712], ymm3
	vpermq ymm3, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4000]
	vpblendd ymm3, ymm3, ymm14, 3
	vpblendd ymm3, ymm3, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4288], ymm13
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 85
	vpermq ymm11, ymm4, 170
	vpermq ymm12, ymm4, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm4, ymm4, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3744]
	vmovdqu YMMWORD PTR [rdi+3744], ymm4
	vpermq ymm4, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4032]
	vpblendd ymm4, ymm4, ymm14, 3
	vpblendd ymm4, ymm4, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4320], ymm13
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 85
	vpermq ymm11, ymm5, 170
	vpermq ymm12, ymm5, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm5, ymm5, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3776]
	vmovdqu YMMWORD PTR [rdi+3776], ymm5
	vpermq ymm5, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4064]
	vpblendd ymm5, ymm5, ymm14, 3
	vpblendd ymm5, ymm5, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4352], ymm13
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 85
	vpermq ymm11, ymm6, 170
	vpermq ymm12, ymm6, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm6, ymm6, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3808]
	vmovdqu YMMWORD PTR [rdi+3808], ymm6
	vpermq ymm6, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4096]
	vpblendd ymm6, ymm6, ymm14, 3
	vpblendd ymm6, ymm6, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4384], ymm13
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 85
	vpermq ymm11, ymm7, 170
	vpermq ymm12, ymm7, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm7, ymm7, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3840]
	vmovdqu YMMWORD PTR [rdi+3840], ymm7
	vpermq ymm7, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4128]
	vpblendd ymm7, ymm7, ymm14, 3
	vpblendd ymm7, ymm7, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4416], ymm13
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 85
	vpermq ymm11, ymm8, 170
	vpermq ymm12, ymm8, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm8, ymm8, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3872]
	vmovdqu YMMWORD PTR [rdi+3872], ymm8
	vpermq ymm8, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4160]
	vpblendd ymm8, ymm8, ymm14, 3
	vpblendd ymm8, ymm8, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4448], ymm13
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 0
	vpermq ymm11, ymm0, 85
	vpermq ymm9, ymm0, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4192]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4192], ymm13
	vmovdqu ymm0, YMMWORD PTR [rdi+3616]
	vpblendd ymm0, ymm0, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3616], ymm0
	vpermq ymm13, ymm0, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3904], ymm10
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 0
	vpermq ymm11, ymm1, 85
	vpermq ymm9, ymm1, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4224]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4224], ymm13
	vmovdqu ymm1, YMMWORD PTR [rdi+3648]
	vpblendd ymm1, ymm1, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3648], ymm1
	vpermq ymm13, ymm1, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3936], ymm10
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 0
	vpermq ymm11, ymm2, 85
	vpermq ymm9, ymm2, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4256]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4256], ymm13
	vmovdqu ymm2, YMMWORD PTR [rdi+3680]
	vpblendd ymm2, ymm2, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3680], ymm2
	vpermq ymm13, ymm2, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3968], ymm10
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 0
	vpermq ymm11, ymm3, 85
	vpermq ymm9, ymm3, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4288]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4288], ymm13
	vmovdqu ymm3, YMMWORD PTR [rdi+3712]
	vpblendd ymm3, ymm3, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3712], ymm3
	vpermq ymm13, ymm3, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4000], ymm10
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 0
	vpermq ymm11, ymm4, 85
	vpermq ymm9, ymm4, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4320]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4320], ymm13
	vmovdqu ymm4, YMMWORD PTR [rdi+3744]
	vpblendd ymm4, ymm4, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3744], ymm4
	vpermq ymm13, ymm4, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4032], ymm10
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 0
	vpermq ymm11, ymm5, 85
	vpermq ymm9, ymm5, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4352]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4352], ymm13
	vmovdqu ymm5, YMMWORD PTR [rdi+3776]
	vpblendd ymm5, ymm5, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3776], ymm5
	vpermq ymm13, ymm5, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4064], ymm10
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 0
	vpermq ymm11, ymm6, 85
	vpermq ymm9, ymm6, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4384]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4384], ymm13
	vmovdqu ymm6, YMMWORD PTR [rdi+3808]
	vpblendd ymm6, ymm6, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3808], ymm6
	vpermq ymm13, ymm6, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4096], ymm10
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 0
	vpermq ymm11, ymm7, 85
	vpermq ymm9, ymm7, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4416]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4416], ymm13
	vmovdqu ymm7, YMMWORD PTR [rdi+3840]
	vpblendd ymm7, ymm7, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3840], ymm7
	vpermq ymm13, ymm7, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4128], ymm10
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 0
	vpermq ymm11, ymm8, 85
	vpermq ymm9, ymm8, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4448]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4448], ymm13
	vmovdqu ymm8, YMMWORD PTR [rdi+3872]
	vpblendd ymm8, ymm8, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3872], ymm8
	vpermq ymm13, ymm8, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4160], ymm10
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	ret
	.cfi_endproc
	.p2align 6
