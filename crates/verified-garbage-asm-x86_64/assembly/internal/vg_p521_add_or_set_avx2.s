// The functions of `src/internal/vg_p521_add_or_set_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_add_or_set_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	test r15, r15
	je 20f
	call {vg_p521_add_avx2}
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
	mov eax, 1
	mov QWORD PTR [rdi+3352], rax
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	call {vg_p521_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3328]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm0, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vpsubq ymm0, ymm0, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3616], ymm13
	vpaddq ymm11, ymm0, ymm0
	vpaddq ymm11, ymm11, ymm0
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3904], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3360]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm1, ymm1, 0
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vpsubq ymm1, ymm1, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3648], ymm13
	vpaddq ymm11, ymm1, ymm1
	vpaddq ymm11, ymm11, ymm1
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3936], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3392]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm2, ymm2, 0
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vpsubq ymm2, ymm2, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3680], ymm13
	vpaddq ymm11, ymm2, ymm2
	vpaddq ymm11, ymm11, ymm2
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3968], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3424]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm3, ymm3, 0
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vpsubq ymm3, ymm3, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3712], ymm13
	vpaddq ymm11, ymm3, ymm3
	vpaddq ymm11, ymm11, ymm3
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4000], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3456]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm4, ymm4, 0
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vpsubq ymm4, ymm4, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3744], ymm13
	vpaddq ymm11, ymm4, ymm4
	vpaddq ymm11, ymm11, ymm4
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4032], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3488]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm5, ymm5, 0
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vpsubq ymm5, ymm5, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3776], ymm13
	vpaddq ymm11, ymm5, ymm5
	vpaddq ymm11, ymm11, ymm5
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4064], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3520]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm6, ymm6, 0
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vpsubq ymm6, ymm6, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3808], ymm13
	vpaddq ymm11, ymm6, ymm6
	vpaddq ymm11, ymm11, ymm6
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4096], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3552]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm7, ymm7, 0
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vpsubq ymm7, ymm7, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3840], ymm13
	vpaddq ymm11, ymm7, ymm7
	vpaddq ymm11, ymm11, ymm7
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4128], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3584]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm8, ymm8, 0
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vpsubq ymm8, ymm8, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3872], ymm13
	vpaddq ymm11, ymm8, ymm8
	vpaddq ymm11, ymm11, ymm8
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4160], ymm12
	mov r15d, 1
	vmovdqu ymm0, YMMWORD PTR [rdi+3904]
	vmovq xmm9, QWORD PTR [rdi+3616]
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3936]
	vmovq xmm9, QWORD PTR [rdi+3648]
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3968]
	vmovq xmm9, QWORD PTR [rdi+3680]
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+4000]
	vmovq xmm9, QWORD PTR [rdi+3712]
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+4032]
	vmovq xmm9, QWORD PTR [rdi+3744]
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+4064]
	vmovq xmm9, QWORD PTR [rdi+3776]
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+4096]
	vmovq xmm9, QWORD PTR [rdi+3808]
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+4128]
	vmovq xmm9, QWORD PTR [rdi+3840]
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+4160]
	vmovq xmm9, QWORD PTR [rdi+3872]
	vpermq ymm8, ymm8, 117
	vpaddq ymm8, ymm8, ymm9
21:
	ret
	.cfi_endproc
	.p2align 6
