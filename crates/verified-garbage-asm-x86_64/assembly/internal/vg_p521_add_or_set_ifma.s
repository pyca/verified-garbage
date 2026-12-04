// The functions of `src/internal/vg_p521_add_or_set_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_add_or_set_ifma:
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
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3328]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm23
	vpermq ymm26, ymm0, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3360]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm23
	vpermq ymm26, ymm1, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3392]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm23
	vpermq ymm26, ymm2, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3424]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm23
	vpermq ymm26, ymm3, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3456]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm23
	vpermq ymm26, ymm4, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3488]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm23
	vpermq ymm26, ymm5, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3520]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm23
	vpermq ymm26, ymm6, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3552]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm23
	vpermq ymm26, ymm7, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3584]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm23
	vpermq ymm26, ymm8, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3616]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm23
	vpermq ymm26, ymm9, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3648]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm23
	vpermq ymm26, ymm10, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm24
	mov r15d, 1
21:
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4032]
	vpermq ymm0, ymm0, 212
	vmovdqu64 ymm1, YMMWORD PTR [rdi+4064]
	vpermq ymm1, ymm1, 212
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4096]
	vpermq ymm2, ymm2, 212
	vmovdqu64 ymm3, YMMWORD PTR [rdi+4128]
	vpermq ymm3, ymm3, 212
	vmovdqu64 ymm4, YMMWORD PTR [rdi+4160]
	vpermq ymm4, ymm4, 212
	vmovdqu64 ymm5, YMMWORD PTR [rdi+4192]
	vpermq ymm5, ymm5, 212
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4224]
	vpermq ymm6, ymm6, 212
	vmovdqu64 ymm7, YMMWORD PTR [rdi+4256]
	vpermq ymm7, ymm7, 212
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4288]
	vpermq ymm8, ymm8, 212
	vmovdqu64 ymm9, YMMWORD PTR [rdi+4320]
	vpermq ymm9, ymm9, 212
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4352]
	vpermq ymm10, ymm10, 212
	ret
	.p2align 6
