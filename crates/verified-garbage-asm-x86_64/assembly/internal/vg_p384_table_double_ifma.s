// The functions of `src/internal/vg_p384_table_double_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_double_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p384_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+128]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vpermq ymm17, ymm0, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm0, 85
	vmovdqa64 ymm8, ymm19
	vpternlogq ymm8, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm0, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vpermq ymm17, ymm1, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm1, 85
	vmovdqa64 ymm9, ymm19
	vpternlogq ymm9, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm1, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vpermq ymm17, ymm2, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm2, 85
	vmovdqa64 ymm10, ymm19
	vpternlogq ymm10, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm2, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vpermq ymm17, ymm3, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm3, 85
	vmovdqa64 ymm11, ymm19
	vpternlogq ymm11, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm3, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vpermq ymm17, ymm4, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm4, 85
	vmovdqa64 ymm12, ymm19
	vpternlogq ymm12, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm4, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vpermq ymm17, ymm5, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm5, 85
	vmovdqa64 ymm13, ymm19
	vpternlogq ymm13, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm5, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vpermq ymm17, ymm6, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm6, 85
	vmovdqa64 ymm14, ymm19
	vpternlogq ymm14, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm6, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vpermq ymm17, ymm7, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm7, 85
	vmovdqa64 ymm15, ymm19
	vpternlogq ymm15, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm7, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm17
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpermq ymm16, ymm0, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm0, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm0, 85
	vmovdqa64 ymm8, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3008]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm0, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm8, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm20
	vpermq ymm16, ymm1, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm1, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm1, 85
	vmovdqa64 ymm9, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3040]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm1, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm9, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm20
	vpermq ymm16, ymm2, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm2, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm2, 85
	vmovdqa64 ymm10, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3072]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm2, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm10, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm20
	vpermq ymm16, ymm3, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm3, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm3, 85
	vmovdqa64 ymm11, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3104]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm3, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm11, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm20
	vpermq ymm16, ymm4, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm4, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm4, 85
	vmovdqa64 ymm12, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3136]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm4, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm12, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
	vpermq ymm16, ymm5, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm5, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm5, 85
	vmovdqa64 ymm13, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3168]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm5, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm13, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm20
	vpermq ymm16, ymm6, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm6, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm6, 85
	vmovdqa64 ymm14, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3200]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm6, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm14, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm20
	vpermq ymm16, ymm7, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm7, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm7, 85
	vmovdqa64 ymm15, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3232]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm7, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm15, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm20
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+152]
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+168]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm17, ymm0, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm8, ymm8, ymm8
	vpsubq ymm19, ymm8, ymm19
	vpsubq ymm8, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2240]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm0, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm8, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
	vmovdqa64 ymm0, ymm16
	vpternlogq ymm8, ymm17, ymm31, 216
	vpternlogq ymm8, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm17, ymm1, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm9, ymm9, ymm9
	vpsubq ymm19, ymm9, ymm19
	vpsubq ymm9, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2272]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm1, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm9, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm16
	vmovdqa64 ymm1, ymm16
	vpternlogq ymm9, ymm17, ymm31, 216
	vpternlogq ymm9, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm17, ymm2, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm10, ymm10, ymm10
	vpsubq ymm19, ymm10, ymm19
	vpsubq ymm10, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2304]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm2, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm10, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm16
	vmovdqa64 ymm2, ymm16
	vpternlogq ymm10, ymm17, ymm31, 216
	vpternlogq ymm10, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm17, ymm3, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm11, ymm11, ymm11
	vpsubq ymm19, ymm11, ymm19
	vpsubq ymm11, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2336]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm3, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm11, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm16
	vmovdqa64 ymm3, ymm16
	vpternlogq ymm11, ymm17, ymm31, 216
	vpternlogq ymm11, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm17, ymm4, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm12, ymm12, ymm12
	vpsubq ymm19, ymm12, ymm19
	vpsubq ymm12, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2368]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm4, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm12, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm16
	vmovdqa64 ymm4, ymm16
	vpternlogq ymm12, ymm17, ymm31, 216
	vpternlogq ymm12, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm17, ymm5, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm13, ymm13, ymm13
	vpsubq ymm19, ymm13, ymm19
	vpsubq ymm13, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2400]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm5, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm13, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm16
	vmovdqa64 ymm5, ymm16
	vpternlogq ymm13, ymm17, ymm31, 216
	vpternlogq ymm13, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm17, ymm6, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm14, ymm14, ymm14
	vpsubq ymm19, ymm14, ymm19
	vpsubq ymm14, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2432]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm6, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm14, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm16
	vmovdqa64 ymm6, ymm16
	vpternlogq ymm14, ymm17, ymm31, 216
	vpternlogq ymm14, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm17, ymm7, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm15, ymm15, ymm15
	vpsubq ymm19, ymm15, ymm19
	vpsubq ymm15, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2464]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm7, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm15, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm16
	vmovdqa64 ymm7, ymm16
	vpternlogq ymm15, ymm17, ymm31, 216
	vpternlogq ymm15, ymm18, ymm28, 216
	ret
	.cfi_endproc
	.p2align 6
