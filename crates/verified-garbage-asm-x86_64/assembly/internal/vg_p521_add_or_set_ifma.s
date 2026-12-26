// The functions of `src/internal/vg_p521_add_or_set_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_add_or_set_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	test r15, r15
	je 20f
	call {vg_p521_add_ifma}
	jmp 21f
20:
	xor eax, eax
	mov QWORD PTR [rdi+3384], rax
	mov QWORD PTR [rdi+3416], rax
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3480], rax
	mov QWORD PTR [rdi+3512], rax
	mov QWORD PTR [rdi+3544], rax
	mov QWORD PTR [rdi+3576], rax
	mov QWORD PTR [rdi+3608], rax
	mov QWORD PTR [rdi+3640], rax
	mov QWORD PTR [rdi+3672], rax
	mov eax, 1
	mov QWORD PTR [rdi+3352], rax
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm28, YMMWORD PTR [r10+152]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3328]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm0, ymm0, 0
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpsubq ymm0, ymm0, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm25
	vpaddq ymm23, ymm0, ymm0
	vpaddq ymm23, ymm23, ymm0
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3360]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm1, ymm1, 0
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpsubq ymm1, ymm1, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm25
	vpaddq ymm23, ymm1, ymm1
	vpaddq ymm23, ymm23, ymm1
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3392]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm2, ymm2, 0
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpsubq ymm2, ymm2, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm25
	vpaddq ymm23, ymm2, ymm2
	vpaddq ymm23, ymm23, ymm2
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3424]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm3, ymm3, 0
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpsubq ymm3, ymm3, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm25
	vpaddq ymm23, ymm3, ymm3
	vpaddq ymm23, ymm23, ymm3
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3456]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm4, ymm4, 0
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpsubq ymm4, ymm4, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm25
	vpaddq ymm23, ymm4, ymm4
	vpaddq ymm23, ymm23, ymm4
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3488]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm5, ymm5, 0
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpsubq ymm5, ymm5, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm25
	vpaddq ymm23, ymm5, ymm5
	vpaddq ymm23, ymm23, ymm5
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3520]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm6, ymm6, 0
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpsubq ymm6, ymm6, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm25
	vpaddq ymm23, ymm6, ymm6
	vpaddq ymm23, ymm23, ymm6
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3552]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm7, ymm7, 0
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpsubq ymm7, ymm7, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm25
	vpaddq ymm23, ymm7, ymm7
	vpaddq ymm23, ymm23, ymm7
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3584]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm8, ymm8, 0
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpsubq ymm8, ymm8, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm25
	vpaddq ymm23, ymm8, ymm8
	vpaddq ymm23, ymm23, ymm8
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3616]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm9, ymm9, 0
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpsubq ymm9, ymm9, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm25
	vpaddq ymm23, ymm9, ymm9
	vpaddq ymm23, ymm23, ymm9
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3648]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpermq ymm10, ymm10, 0
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vpsubq ymm10, ymm10, ymm25
	vpternlogq ymm25, ymm23, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm25
	vpaddq ymm23, ymm10, ymm10
	vpaddq ymm23, ymm23, ymm10
	vpsubq ymm24, ymm24, ymm23
	vpternlogq ymm24, ymm23, ymm28, 216
	vpermq ymm22, ymm22, 85
	vpaddq ymm22, ymm22, ymm22
	vpternlogq ymm24, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm24
	mov r15d, 1
	vmovdqu ymm0, YMMWORD PTR [rdi+4032]
	vmovq xmm11, QWORD PTR [rdi+3680]
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm11
	vmovdqu ymm1, YMMWORD PTR [rdi+4064]
	vmovq xmm11, QWORD PTR [rdi+3712]
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm11
	vmovdqu ymm2, YMMWORD PTR [rdi+4096]
	vmovq xmm11, QWORD PTR [rdi+3744]
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm11
	vmovdqu ymm3, YMMWORD PTR [rdi+4128]
	vmovq xmm11, QWORD PTR [rdi+3776]
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm11
	vmovdqu ymm4, YMMWORD PTR [rdi+4160]
	vmovq xmm11, QWORD PTR [rdi+3808]
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm11
	vmovdqu ymm5, YMMWORD PTR [rdi+4192]
	vmovq xmm11, QWORD PTR [rdi+3840]
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm11
	vmovdqu ymm6, YMMWORD PTR [rdi+4224]
	vmovq xmm11, QWORD PTR [rdi+3872]
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm11
	vmovdqu ymm7, YMMWORD PTR [rdi+4256]
	vmovq xmm11, QWORD PTR [rdi+3904]
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+4288]
	vmovq xmm11, QWORD PTR [rdi+3936]
	vpermq ymm8, ymm8, 117
	vpaddq ymm8, ymm8, ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+4320]
	vmovq xmm11, QWORD PTR [rdi+3968]
	vpermq ymm9, ymm9, 117
	vpaddq ymm9, ymm9, ymm11
	vmovdqu ymm10, YMMWORD PTR [rdi+4352]
	vmovq xmm11, QWORD PTR [rdi+4000]
	vpermq ymm10, ymm10, 117
	vpaddq ymm10, ymm10, ymm11
21:
	ret
	.cfi_endproc
	.p2align 6
