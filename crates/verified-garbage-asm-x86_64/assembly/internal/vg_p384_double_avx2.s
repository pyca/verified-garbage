// The functions of `src/internal/vg_p384_double_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_double_avx2:
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm8, ymm0, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm8, ymm1, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm1, ymm1, ymm8
	vpsubq ymm1, ymm1, ymm9
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm8, ymm2, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm2, ymm2, ymm8
	vpsubq ymm2, ymm2, ymm9
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm8, ymm3, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm3, ymm3, ymm8
	vpsubq ymm3, ymm3, ymm9
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm8, ymm4, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm4, ymm4, ymm8
	vpsubq ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm8, ymm5, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm5, ymm5, ymm8
	vpsubq ymm5, ymm5, ymm9
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm8, ymm6, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm6, ymm6, ymm8
	vpsubq ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm8, ymm7, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm7, ymm7, ymm8
	vpsubq ymm7, ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm14, YMMWORD PTR [rdi+2752]
	vpermq ymm10, ymm0, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3008]
	vpsubq ymm8, ymm0, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2496]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3008], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm0, 192
	vmovdqa ymm0, ymm8
	vmovdqu YMMWORD PTR [rdi+2496], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2784]
	vpermq ymm10, ymm1, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3040]
	vpsubq ymm8, ymm1, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2528]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3040], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm1, 192
	vmovdqa ymm1, ymm8
	vmovdqu YMMWORD PTR [rdi+2528], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm2, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3072]
	vpsubq ymm8, ymm2, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2560]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3072], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm2, 192
	vmovdqa ymm2, ymm8
	vmovdqu YMMWORD PTR [rdi+2560], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2848]
	vpermq ymm10, ymm3, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3104]
	vpsubq ymm8, ymm3, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2592]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3104], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm3, 192
	vmovdqa ymm3, ymm8
	vmovdqu YMMWORD PTR [rdi+2592], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2880]
	vpermq ymm10, ymm4, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3136]
	vpsubq ymm8, ymm4, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2624]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3136], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm4, 192
	vmovdqa ymm4, ymm8
	vmovdqu YMMWORD PTR [rdi+2624], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2912]
	vpermq ymm10, ymm5, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3168]
	vpsubq ymm8, ymm5, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2656]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3168], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm5, 192
	vmovdqa ymm5, ymm8
	vmovdqu YMMWORD PTR [rdi+2656], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2944]
	vpermq ymm10, ymm6, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3200]
	vpsubq ymm8, ymm6, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2688]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3200], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm6, 192
	vmovdqa ymm6, ymm8
	vmovdqu YMMWORD PTR [rdi+2688], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2976]
	vpermq ymm10, ymm7, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3232]
	vpsubq ymm8, ymm7, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2720]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3232], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm7, 192
	vmovdqa ymm7, ymm8
	vmovdqu YMMWORD PTR [rdi+2720], ymm8
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm8, ymm0, 2
	vpermq ymm9, ymm0, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3008]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm0, ymm0, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2752], ymm0
	vmovdqa ymm0, ymm11
	vpermq ymm8, ymm1, 2
	vpermq ymm9, ymm1, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3040]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm1, ymm1, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2784], ymm1
	vmovdqa ymm1, ymm11
	vpermq ymm8, ymm2, 2
	vpermq ymm9, ymm2, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3072]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm2, ymm2, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2816], ymm2
	vmovdqa ymm2, ymm11
	vpermq ymm8, ymm3, 2
	vpermq ymm9, ymm3, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3104]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm3, ymm3, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2848], ymm3
	vmovdqa ymm3, ymm11
	vpermq ymm8, ymm4, 2
	vpermq ymm9, ymm4, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3136]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm4, ymm4, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2880], ymm4
	vmovdqa ymm4, ymm11
	vpermq ymm8, ymm5, 2
	vpermq ymm9, ymm5, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3168]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm5, ymm5, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2912], ymm5
	vmovdqa ymm5, ymm11
	vpermq ymm8, ymm6, 2
	vpermq ymm9, ymm6, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3200]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm6, ymm6, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2944], ymm6
	vmovdqa ymm6, ymm11
	vpermq ymm8, ymm7, 2
	vpermq ymm9, ymm7, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3232]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm7, ymm7, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2976], ymm7
	vmovdqa ymm7, ymm11
	ret
	.p2align 6
