// The functions of `src/internal/vg_p384_add_or_set_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_add_or_set_avx2:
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
	vpblendd ymm10, ymm10, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2496], ymm10
	vpermq ymm13, ymm0, 0
	vpsubq ymm11, ymm13, ymm12
	vpaddq ymm10, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpermq ymm10, ymm9, 85
	vpaddq ymm10, ymm10, ymm10
	vpaddq ymm9, ymm10, ymm12
	vpblendd ymm11, ymm11, ymm10, 12
	vpblendd ymm11, ymm11, ymm13, 48
	vpblendd ymm11, ymm11, ymm9, 192
	vmovdqu YMMWORD PTR [rdi+2752], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2272]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpblendd ymm10, ymm10, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2528], ymm10
	vpermq ymm13, ymm1, 0
	vpsubq ymm11, ymm13, ymm12
	vpaddq ymm10, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpermq ymm10, ymm9, 85
	vpaddq ymm10, ymm10, ymm10
	vpaddq ymm9, ymm10, ymm12
	vpblendd ymm11, ymm11, ymm10, 12
	vpblendd ymm11, ymm11, ymm13, 48
	vpblendd ymm11, ymm11, ymm9, 192
	vmovdqu YMMWORD PTR [rdi+2784], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2304]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpblendd ymm10, ymm10, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2560], ymm10
	vpermq ymm13, ymm2, 0
	vpsubq ymm11, ymm13, ymm12
	vpaddq ymm10, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpermq ymm10, ymm9, 85
	vpaddq ymm10, ymm10, ymm10
	vpaddq ymm9, ymm10, ymm12
	vpblendd ymm11, ymm11, ymm10, 12
	vpblendd ymm11, ymm11, ymm13, 48
	vpblendd ymm11, ymm11, ymm9, 192
	vmovdqu YMMWORD PTR [rdi+2816], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2336]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpblendd ymm10, ymm10, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2592], ymm10
	vpermq ymm13, ymm3, 0
	vpsubq ymm11, ymm13, ymm12
	vpaddq ymm10, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpermq ymm10, ymm9, 85
	vpaddq ymm10, ymm10, ymm10
	vpaddq ymm9, ymm10, ymm12
	vpblendd ymm11, ymm11, ymm10, 12
	vpblendd ymm11, ymm11, ymm13, 48
	vpblendd ymm11, ymm11, ymm9, 192
	vmovdqu YMMWORD PTR [rdi+2848], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2368]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpblendd ymm10, ymm10, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2624], ymm10
	vpermq ymm13, ymm4, 0
	vpsubq ymm11, ymm13, ymm12
	vpaddq ymm10, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpermq ymm10, ymm9, 85
	vpaddq ymm10, ymm10, ymm10
	vpaddq ymm9, ymm10, ymm12
	vpblendd ymm11, ymm11, ymm10, 12
	vpblendd ymm11, ymm11, ymm13, 48
	vpblendd ymm11, ymm11, ymm9, 192
	vmovdqu YMMWORD PTR [rdi+2880], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2400]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpblendd ymm10, ymm10, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2656], ymm10
	vpermq ymm13, ymm5, 0
	vpsubq ymm11, ymm13, ymm12
	vpaddq ymm10, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpermq ymm10, ymm9, 85
	vpaddq ymm10, ymm10, ymm10
	vpaddq ymm9, ymm10, ymm12
	vpblendd ymm11, ymm11, ymm10, 12
	vpblendd ymm11, ymm11, ymm13, 48
	vpblendd ymm11, ymm11, ymm9, 192
	vmovdqu YMMWORD PTR [rdi+2912], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2432]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpblendd ymm10, ymm10, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2688], ymm10
	vpermq ymm13, ymm6, 0
	vpsubq ymm11, ymm13, ymm12
	vpaddq ymm10, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpermq ymm10, ymm9, 85
	vpaddq ymm10, ymm10, ymm10
	vpaddq ymm9, ymm10, ymm12
	vpblendd ymm11, ymm11, ymm10, 12
	vpblendd ymm11, ymm11, ymm13, 48
	vpblendd ymm11, ymm11, ymm9, 192
	vmovdqu YMMWORD PTR [rdi+2944], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2464]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpblendd ymm10, ymm10, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2720], ymm10
	vpermq ymm13, ymm7, 0
	vpsubq ymm11, ymm13, ymm12
	vpaddq ymm10, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpermq ymm10, ymm9, 85
	vpaddq ymm10, ymm10, ymm10
	vpaddq ymm9, ymm10, ymm12
	vpblendd ymm11, ymm11, ymm10, 12
	vpblendd ymm11, ymm11, ymm13, 48
	vpblendd ymm11, ymm11, ymm9, 192
	vmovdqu YMMWORD PTR [rdi+2976], ymm11
	mov r15d, 1
21:
	vmovdqu ymm0, YMMWORD PTR [rdi+2752]
	vpermq ymm0, ymm0, 212
	vmovdqu ymm1, YMMWORD PTR [rdi+2784]
	vpermq ymm1, ymm1, 212
	vmovdqu ymm2, YMMWORD PTR [rdi+2816]
	vpermq ymm2, ymm2, 212
	vmovdqu ymm3, YMMWORD PTR [rdi+2848]
	vpermq ymm3, ymm3, 212
	vmovdqu ymm4, YMMWORD PTR [rdi+2880]
	vpermq ymm4, ymm4, 212
	vmovdqu ymm5, YMMWORD PTR [rdi+2912]
	vpermq ymm5, ymm5, 212
	vmovdqu ymm6, YMMWORD PTR [rdi+2944]
	vpermq ymm6, ymm6, 212
	vmovdqu ymm7, YMMWORD PTR [rdi+2976]
	vpermq ymm7, ymm7, 212
	ret
	.p2align 6
