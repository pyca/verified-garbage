// The functions of `src/internal/vg_p384_add_or_set_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_add_or_set_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	test r15, r15
	je 20f
	call {vg_p384_add_avx2}
	jmp 21f
20:
	xor eax, eax
	mov QWORD PTR [rdi+2296], rax
	mov QWORD PTR [rdi+2328], rax
	mov QWORD PTR [rdi+2360], rax
	mov QWORD PTR [rdi+2392], rax
	mov QWORD PTR [rdi+2424], rax
	mov QWORD PTR [rdi+2456], rax
	mov QWORD PTR [rdi+2488], rax
	mov eax, 1
	mov QWORD PTR [rdi+2264], rax
	vmovdqu ymm0, YMMWORD PTR [rdi+2240]
	vmovdqu ymm1, YMMWORD PTR [rdi+2272]
	vmovdqu ymm2, YMMWORD PTR [rdi+2304]
	vmovdqu ymm3, YMMWORD PTR [rdi+2336]
	vmovdqu ymm4, YMMWORD PTR [rdi+2368]
	vmovdqu ymm5, YMMWORD PTR [rdi+2400]
	vmovdqu ymm6, YMMWORD PTR [rdi+2432]
	vmovdqu ymm7, YMMWORD PTR [rdi+2464]
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2240]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm0, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vpsubq ymm0, ymm0, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2496], ymm12
	vpaddq ymm10, ymm0, ymm0
	vpaddq ymm10, ymm10, ymm0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2752], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2272]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm1, ymm1, 0
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vpsubq ymm1, ymm1, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2528], ymm12
	vpaddq ymm10, ymm1, ymm1
	vpaddq ymm10, ymm10, ymm1
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2784], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2304]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm2, ymm2, 0
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vpsubq ymm2, ymm2, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2560], ymm12
	vpaddq ymm10, ymm2, ymm2
	vpaddq ymm10, ymm10, ymm2
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2816], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2336]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm3, ymm3, 0
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vpsubq ymm3, ymm3, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2592], ymm12
	vpaddq ymm10, ymm3, ymm3
	vpaddq ymm10, ymm10, ymm3
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2848], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2368]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm4, ymm4, 0
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vpsubq ymm4, ymm4, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2624], ymm12
	vpaddq ymm10, ymm4, ymm4
	vpaddq ymm10, ymm10, ymm4
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2880], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2400]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm5, ymm5, 0
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vpsubq ymm5, ymm5, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2656], ymm12
	vpaddq ymm10, ymm5, ymm5
	vpaddq ymm10, ymm10, ymm5
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2912], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2432]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm6, ymm6, 0
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vpsubq ymm6, ymm6, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2688], ymm12
	vpaddq ymm10, ymm6, ymm6
	vpaddq ymm10, ymm10, ymm6
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2944], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2464]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm7, ymm7, 0
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vpsubq ymm7, ymm7, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2720], ymm12
	vpaddq ymm10, ymm7, ymm7
	vpaddq ymm10, ymm10, ymm7
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2976], ymm11
	mov r15d, 1
	vmovdqu ymm0, YMMWORD PTR [rdi+2752]
	vmovq xmm8, QWORD PTR [rdi+2496]
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm8
	vmovdqu ymm1, YMMWORD PTR [rdi+2784]
	vmovq xmm8, QWORD PTR [rdi+2528]
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+2816]
	vmovq xmm8, QWORD PTR [rdi+2560]
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm8
	vmovdqu ymm3, YMMWORD PTR [rdi+2848]
	vmovq xmm8, QWORD PTR [rdi+2592]
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm8
	vmovdqu ymm4, YMMWORD PTR [rdi+2880]
	vmovq xmm8, QWORD PTR [rdi+2624]
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm8
	vmovdqu ymm5, YMMWORD PTR [rdi+2912]
	vmovq xmm8, QWORD PTR [rdi+2656]
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm8
	vmovdqu ymm6, YMMWORD PTR [rdi+2944]
	vmovq xmm8, QWORD PTR [rdi+2688]
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm8
	vmovdqu ymm7, YMMWORD PTR [rdi+2976]
	vmovq xmm8, QWORD PTR [rdi+2720]
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm8
21:
	ret
	.cfi_endproc
	.p2align 6
