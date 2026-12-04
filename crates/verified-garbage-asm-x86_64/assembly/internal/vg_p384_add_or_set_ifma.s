// The functions of `src/internal/vg_p384_add_or_set_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_add_or_set_ifma:
	test r15, r15
	je 20f
	call {vg_p384_add_ifma}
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
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
	call {vg_p384_sqr4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm17
	vpermq ymm20, ymm0, 0
	vpsubq ymm18, ymm20, ymm19
	vpaddq ymm17, ymm18, ymm18
	vpaddq ymm18, ymm18, ymm17
	vpaddq ymm18, ymm18, ymm18
	vpermq ymm17, ymm16, 85
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm16, ymm17, ymm19
	vpternlogq ymm18, ymm17, ymm28, 216
	vpternlogq ymm18, ymm20, ymm30, 216
	vpternlogq ymm18, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
	vpermq ymm20, ymm1, 0
	vpsubq ymm18, ymm20, ymm19
	vpaddq ymm17, ymm18, ymm18
	vpaddq ymm18, ymm18, ymm17
	vpaddq ymm18, ymm18, ymm18
	vpermq ymm17, ymm16, 85
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm16, ymm17, ymm19
	vpternlogq ymm18, ymm17, ymm28, 216
	vpternlogq ymm18, ymm20, ymm30, 216
	vpternlogq ymm18, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm17
	vpermq ymm20, ymm2, 0
	vpsubq ymm18, ymm20, ymm19
	vpaddq ymm17, ymm18, ymm18
	vpaddq ymm18, ymm18, ymm17
	vpaddq ymm18, ymm18, ymm18
	vpermq ymm17, ymm16, 85
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm16, ymm17, ymm19
	vpternlogq ymm18, ymm17, ymm28, 216
	vpternlogq ymm18, ymm20, ymm30, 216
	vpternlogq ymm18, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm17
	vpermq ymm20, ymm3, 0
	vpsubq ymm18, ymm20, ymm19
	vpaddq ymm17, ymm18, ymm18
	vpaddq ymm18, ymm18, ymm17
	vpaddq ymm18, ymm18, ymm18
	vpermq ymm17, ymm16, 85
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm16, ymm17, ymm19
	vpternlogq ymm18, ymm17, ymm28, 216
	vpternlogq ymm18, ymm20, ymm30, 216
	vpternlogq ymm18, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm17
	vpermq ymm20, ymm4, 0
	vpsubq ymm18, ymm20, ymm19
	vpaddq ymm17, ymm18, ymm18
	vpaddq ymm18, ymm18, ymm17
	vpaddq ymm18, ymm18, ymm18
	vpermq ymm17, ymm16, 85
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm16, ymm17, ymm19
	vpternlogq ymm18, ymm17, ymm28, 216
	vpternlogq ymm18, ymm20, ymm30, 216
	vpternlogq ymm18, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm17
	vpermq ymm20, ymm5, 0
	vpsubq ymm18, ymm20, ymm19
	vpaddq ymm17, ymm18, ymm18
	vpaddq ymm18, ymm18, ymm17
	vpaddq ymm18, ymm18, ymm18
	vpermq ymm17, ymm16, 85
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm16, ymm17, ymm19
	vpternlogq ymm18, ymm17, ymm28, 216
	vpternlogq ymm18, ymm20, ymm30, 216
	vpternlogq ymm18, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm17
	vpermq ymm20, ymm6, 0
	vpsubq ymm18, ymm20, ymm19
	vpaddq ymm17, ymm18, ymm18
	vpaddq ymm18, ymm18, ymm17
	vpaddq ymm18, ymm18, ymm18
	vpermq ymm17, ymm16, 85
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm16, ymm17, ymm19
	vpternlogq ymm18, ymm17, ymm28, 216
	vpternlogq ymm18, ymm20, ymm30, 216
	vpternlogq ymm18, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm18
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm17
	vpermq ymm20, ymm7, 0
	vpsubq ymm18, ymm20, ymm19
	vpaddq ymm17, ymm18, ymm18
	vpaddq ymm18, ymm18, ymm17
	vpaddq ymm18, ymm18, ymm18
	vpermq ymm17, ymm16, 85
	vpaddq ymm17, ymm17, ymm17
	vpaddq ymm16, ymm17, ymm19
	vpternlogq ymm18, ymm17, ymm28, 216
	vpternlogq ymm18, ymm20, ymm30, 216
	vpternlogq ymm18, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm18
	mov r15d, 1
21:
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2752]
	vpermq ymm0, ymm0, 212
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2784]
	vpermq ymm1, ymm1, 212
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2816]
	vpermq ymm2, ymm2, 212
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2848]
	vpermq ymm3, ymm3, 212
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2880]
	vpermq ymm4, ymm4, 212
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2912]
	vpermq ymm5, ymm5, 212
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2944]
	vpermq ymm6, ymm6, 212
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2976]
	vpermq ymm7, ymm7, 212
	ret
	.p2align 6
