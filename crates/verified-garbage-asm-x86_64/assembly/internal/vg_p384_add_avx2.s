// The functions of `src/internal/vg_p384_add_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_add_avx2:
	test r15, r15
	je 20f
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2752]
	vpermq ymm10, ymm9, 221
	vmovdqu ymm11, YMMWORD PTR [rdi+2496]
	vpsubq ymm0, ymm10, ymm9
	vpermq ymm11, ymm11, 255
	vmovdqu ymm8, YMMWORD PTR [rdi+2240]
	vpblendd ymm0, ymm0, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2784]
	vpermq ymm10, ymm9, 221
	vmovdqu ymm11, YMMWORD PTR [rdi+2528]
	vpsubq ymm1, ymm10, ymm9
	vpermq ymm11, ymm11, 255
	vmovdqu ymm8, YMMWORD PTR [rdi+2272]
	vpblendd ymm1, ymm1, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm9, 221
	vmovdqu ymm11, YMMWORD PTR [rdi+2560]
	vpsubq ymm2, ymm10, ymm9
	vpermq ymm11, ymm11, 255
	vmovdqu ymm8, YMMWORD PTR [rdi+2304]
	vpblendd ymm2, ymm2, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2848]
	vpermq ymm10, ymm9, 221
	vmovdqu ymm11, YMMWORD PTR [rdi+2592]
	vpsubq ymm3, ymm10, ymm9
	vpermq ymm11, ymm11, 255
	vmovdqu ymm8, YMMWORD PTR [rdi+2336]
	vpblendd ymm3, ymm3, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2880]
	vpermq ymm10, ymm9, 221
	vmovdqu ymm11, YMMWORD PTR [rdi+2624]
	vpsubq ymm4, ymm10, ymm9
	vpermq ymm11, ymm11, 255
	vmovdqu ymm8, YMMWORD PTR [rdi+2368]
	vpblendd ymm4, ymm4, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2912]
	vpermq ymm10, ymm9, 221
	vmovdqu ymm11, YMMWORD PTR [rdi+2656]
	vpsubq ymm5, ymm10, ymm9
	vpermq ymm11, ymm11, 255
	vmovdqu ymm8, YMMWORD PTR [rdi+2400]
	vpblendd ymm5, ymm5, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2944]
	vpermq ymm10, ymm9, 221
	vmovdqu ymm11, YMMWORD PTR [rdi+2688]
	vpsubq ymm6, ymm10, ymm9
	vpermq ymm11, ymm11, 255
	vmovdqu ymm8, YMMWORD PTR [rdi+2432]
	vpblendd ymm6, ymm6, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2976]
	vpermq ymm10, ymm9, 221
	vmovdqu ymm11, YMMWORD PTR [rdi+2720]
	vpsubq ymm7, ymm10, ymm9
	vpermq ymm11, ymm11, 255
	vmovdqu ymm8, YMMWORD PTR [rdi+2464]
	vpblendd ymm7, ymm7, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vpermq ymm9, ymm9, 170
	vpermq ymm10, ymm0, 0
	vpaddq ymm9, ymm9, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3008]
	vmovdqu YMMWORD PTR [rdi+3008], ymm9
	vpaddq ymm10, ymm9, ymm9
	vpermq ymm12, ymm0, 85
	vpermq ymm13, ymm11, 85
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqa ymm0, ymm10
	vpblendd ymm0, ymm0, ymm12, 3
	vpblendd ymm0, ymm0, ymm13, 48
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vpermq ymm9, ymm9, 170
	vpermq ymm10, ymm1, 0
	vpaddq ymm9, ymm9, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3040]
	vmovdqu YMMWORD PTR [rdi+3040], ymm9
	vpaddq ymm10, ymm9, ymm9
	vpermq ymm12, ymm1, 85
	vpermq ymm13, ymm11, 85
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqa ymm1, ymm10
	vpblendd ymm1, ymm1, ymm12, 3
	vpblendd ymm1, ymm1, ymm13, 48
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vpermq ymm9, ymm9, 170
	vpermq ymm10, ymm2, 0
	vpaddq ymm9, ymm9, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3072]
	vmovdqu YMMWORD PTR [rdi+3072], ymm9
	vpaddq ymm10, ymm9, ymm9
	vpermq ymm12, ymm2, 85
	vpermq ymm13, ymm11, 85
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqa ymm2, ymm10
	vpblendd ymm2, ymm2, ymm12, 3
	vpblendd ymm2, ymm2, ymm13, 48
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vpermq ymm9, ymm9, 170
	vpermq ymm10, ymm3, 0
	vpaddq ymm9, ymm9, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3104]
	vmovdqu YMMWORD PTR [rdi+3104], ymm9
	vpaddq ymm10, ymm9, ymm9
	vpermq ymm12, ymm3, 85
	vpermq ymm13, ymm11, 85
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqa ymm3, ymm10
	vpblendd ymm3, ymm3, ymm12, 3
	vpblendd ymm3, ymm3, ymm13, 48
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vpermq ymm9, ymm9, 170
	vpermq ymm10, ymm4, 0
	vpaddq ymm9, ymm9, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3136]
	vmovdqu YMMWORD PTR [rdi+3136], ymm9
	vpaddq ymm10, ymm9, ymm9
	vpermq ymm12, ymm4, 85
	vpermq ymm13, ymm11, 85
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqa ymm4, ymm10
	vpblendd ymm4, ymm4, ymm12, 3
	vpblendd ymm4, ymm4, ymm13, 48
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vpermq ymm9, ymm9, 170
	vpermq ymm10, ymm5, 0
	vpaddq ymm9, ymm9, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3168]
	vmovdqu YMMWORD PTR [rdi+3168], ymm9
	vpaddq ymm10, ymm9, ymm9
	vpermq ymm12, ymm5, 85
	vpermq ymm13, ymm11, 85
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqa ymm5, ymm10
	vpblendd ymm5, ymm5, ymm12, 3
	vpblendd ymm5, ymm5, ymm13, 48
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vpermq ymm9, ymm9, 170
	vpermq ymm10, ymm6, 0
	vpaddq ymm9, ymm9, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3200]
	vmovdqu YMMWORD PTR [rdi+3200], ymm9
	vpaddq ymm10, ymm9, ymm9
	vpermq ymm12, ymm6, 85
	vpermq ymm13, ymm11, 85
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqa ymm6, ymm10
	vpblendd ymm6, ymm6, ymm12, 3
	vpblendd ymm6, ymm6, ymm13, 48
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vpermq ymm9, ymm9, 170
	vpermq ymm10, ymm7, 0
	vpaddq ymm9, ymm9, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3232]
	vmovdqu YMMWORD PTR [rdi+3232], ymm9
	vpaddq ymm10, ymm9, ymm9
	vpermq ymm12, ymm7, 85
	vpermq ymm13, ymm11, 85
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqa ymm7, ymm10
	vpblendd ymm7, ymm7, ymm12, 3
	vpblendd ymm7, ymm7, ymm13, 48
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpaddq ymm9, ymm0, ymm0
	vmovdqu ymm10, YMMWORD PTR [rdi+2752]
	vpermq ymm10, ymm10, 85
	vpsubq ymm9, ymm9, ymm10
	vpermq ymm11, ymm0, 170
	vpermq ymm8, ymm0, 85
	vpblendd ymm11, ymm11, ymm9, 3
	vmovdqu ymm13, YMMWORD PTR [rdi+2496]
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi+3008]
	vpsubq ymm13, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+3008], ymm11
	vpblendd ymm0, ymm0, ymm9, 3
	vpblendd ymm0, ymm0, ymm13, 48
	vpblendd ymm0, ymm0, ymm11, 192
	vpblendd ymm8, ymm8, ymm9, 3
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpaddq ymm9, ymm1, ymm1
	vmovdqu ymm10, YMMWORD PTR [rdi+2784]
	vpermq ymm10, ymm10, 85
	vpsubq ymm9, ymm9, ymm10
	vpermq ymm11, ymm1, 170
	vpermq ymm8, ymm1, 85
	vpblendd ymm11, ymm11, ymm9, 3
	vmovdqu ymm13, YMMWORD PTR [rdi+2528]
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm1, YMMWORD PTR [rdi+3040]
	vpsubq ymm13, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+3040], ymm11
	vpblendd ymm1, ymm1, ymm9, 3
	vpblendd ymm1, ymm1, ymm13, 48
	vpblendd ymm1, ymm1, ymm11, 192
	vpblendd ymm8, ymm8, ymm9, 3
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpaddq ymm9, ymm2, ymm2
	vmovdqu ymm10, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm10, 85
	vpsubq ymm9, ymm9, ymm10
	vpermq ymm11, ymm2, 170
	vpermq ymm8, ymm2, 85
	vpblendd ymm11, ymm11, ymm9, 3
	vmovdqu ymm13, YMMWORD PTR [rdi+2560]
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm2, YMMWORD PTR [rdi+3072]
	vpsubq ymm13, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+3072], ymm11
	vpblendd ymm2, ymm2, ymm9, 3
	vpblendd ymm2, ymm2, ymm13, 48
	vpblendd ymm2, ymm2, ymm11, 192
	vpblendd ymm8, ymm8, ymm9, 3
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpaddq ymm9, ymm3, ymm3
	vmovdqu ymm10, YMMWORD PTR [rdi+2848]
	vpermq ymm10, ymm10, 85
	vpsubq ymm9, ymm9, ymm10
	vpermq ymm11, ymm3, 170
	vpermq ymm8, ymm3, 85
	vpblendd ymm11, ymm11, ymm9, 3
	vmovdqu ymm13, YMMWORD PTR [rdi+2592]
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm3, YMMWORD PTR [rdi+3104]
	vpsubq ymm13, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+3104], ymm11
	vpblendd ymm3, ymm3, ymm9, 3
	vpblendd ymm3, ymm3, ymm13, 48
	vpblendd ymm3, ymm3, ymm11, 192
	vpblendd ymm8, ymm8, ymm9, 3
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpaddq ymm9, ymm4, ymm4
	vmovdqu ymm10, YMMWORD PTR [rdi+2880]
	vpermq ymm10, ymm10, 85
	vpsubq ymm9, ymm9, ymm10
	vpermq ymm11, ymm4, 170
	vpermq ymm8, ymm4, 85
	vpblendd ymm11, ymm11, ymm9, 3
	vmovdqu ymm13, YMMWORD PTR [rdi+2624]
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm4, YMMWORD PTR [rdi+3136]
	vpsubq ymm13, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+3136], ymm11
	vpblendd ymm4, ymm4, ymm9, 3
	vpblendd ymm4, ymm4, ymm13, 48
	vpblendd ymm4, ymm4, ymm11, 192
	vpblendd ymm8, ymm8, ymm9, 3
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpaddq ymm9, ymm5, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+2912]
	vpermq ymm10, ymm10, 85
	vpsubq ymm9, ymm9, ymm10
	vpermq ymm11, ymm5, 170
	vpermq ymm8, ymm5, 85
	vpblendd ymm11, ymm11, ymm9, 3
	vmovdqu ymm13, YMMWORD PTR [rdi+2656]
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm5, YMMWORD PTR [rdi+3168]
	vpsubq ymm13, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+3168], ymm11
	vpblendd ymm5, ymm5, ymm9, 3
	vpblendd ymm5, ymm5, ymm13, 48
	vpblendd ymm5, ymm5, ymm11, 192
	vpblendd ymm8, ymm8, ymm9, 3
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpaddq ymm9, ymm6, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+2944]
	vpermq ymm10, ymm10, 85
	vpsubq ymm9, ymm9, ymm10
	vpermq ymm11, ymm6, 170
	vpermq ymm8, ymm6, 85
	vpblendd ymm11, ymm11, ymm9, 3
	vmovdqu ymm13, YMMWORD PTR [rdi+2688]
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm6, YMMWORD PTR [rdi+3200]
	vpsubq ymm13, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+3200], ymm11
	vpblendd ymm6, ymm6, ymm9, 3
	vpblendd ymm6, ymm6, ymm13, 48
	vpblendd ymm6, ymm6, ymm11, 192
	vpblendd ymm8, ymm8, ymm9, 3
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpaddq ymm9, ymm7, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+2976]
	vpermq ymm10, ymm10, 85
	vpsubq ymm9, ymm9, ymm10
	vpermq ymm11, ymm7, 170
	vpermq ymm8, ymm7, 85
	vpblendd ymm11, ymm11, ymm9, 3
	vmovdqu ymm13, YMMWORD PTR [rdi+2720]
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm7, YMMWORD PTR [rdi+3232]
	vpsubq ymm13, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+3232], ymm11
	vpblendd ymm7, ymm7, ymm9, 3
	vpblendd ymm7, ymm7, ymm13, 48
	vpblendd ymm7, ymm7, ymm11, 192
	vpblendd ymm8, ymm8, ymm9, 3
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 85
	vpsubq ymm10, ymm0, ymm9
	vpermq ymm11, ymm0, 170
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 0
	vpermq ymm13, ymm0, 255
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm12, ymm12, ymm10
	vpblendd ymm12, ymm12, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2496], ymm12
	vpsubq ymm12, ymm11, ymm10
	vpsubq ymm0, ymm10, ymm13
	vpaddq ymm8, ymm10, ymm13
	vpblendd ymm8, ymm8, ymm9, 12
	vpblendd ymm8, ymm8, ymm12, 3
	vpblendd ymm8, ymm8, ymm10, 192
	vmovdqu ymm11, YMMWORD PTR [rdi+2752]
	vmovdqu ymm13, YMMWORD PTR [rdi+3008]
	vpblendd ymm0, ymm0, ymm13, 3
	vpblendd ymm0, ymm0, ymm11, 12
	vpblendd ymm0, ymm0, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 85
	vpsubq ymm10, ymm1, ymm9
	vpermq ymm11, ymm1, 170
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 0
	vpermq ymm13, ymm1, 255
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm12, ymm12, ymm10
	vpblendd ymm12, ymm12, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2528], ymm12
	vpsubq ymm12, ymm11, ymm10
	vpsubq ymm1, ymm10, ymm13
	vpaddq ymm8, ymm10, ymm13
	vpblendd ymm8, ymm8, ymm9, 12
	vpblendd ymm8, ymm8, ymm12, 3
	vpblendd ymm8, ymm8, ymm10, 192
	vmovdqu ymm11, YMMWORD PTR [rdi+2784]
	vmovdqu ymm13, YMMWORD PTR [rdi+3040]
	vpblendd ymm1, ymm1, ymm13, 3
	vpblendd ymm1, ymm1, ymm11, 12
	vpblendd ymm1, ymm1, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 85
	vpsubq ymm10, ymm2, ymm9
	vpermq ymm11, ymm2, 170
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 0
	vpermq ymm13, ymm2, 255
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm12, ymm12, ymm10
	vpblendd ymm12, ymm12, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2560], ymm12
	vpsubq ymm12, ymm11, ymm10
	vpsubq ymm2, ymm10, ymm13
	vpaddq ymm8, ymm10, ymm13
	vpblendd ymm8, ymm8, ymm9, 12
	vpblendd ymm8, ymm8, ymm12, 3
	vpblendd ymm8, ymm8, ymm10, 192
	vmovdqu ymm11, YMMWORD PTR [rdi+2816]
	vmovdqu ymm13, YMMWORD PTR [rdi+3072]
	vpblendd ymm2, ymm2, ymm13, 3
	vpblendd ymm2, ymm2, ymm11, 12
	vpblendd ymm2, ymm2, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 85
	vpsubq ymm10, ymm3, ymm9
	vpermq ymm11, ymm3, 170
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 0
	vpermq ymm13, ymm3, 255
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm12, ymm12, ymm10
	vpblendd ymm12, ymm12, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2592], ymm12
	vpsubq ymm12, ymm11, ymm10
	vpsubq ymm3, ymm10, ymm13
	vpaddq ymm8, ymm10, ymm13
	vpblendd ymm8, ymm8, ymm9, 12
	vpblendd ymm8, ymm8, ymm12, 3
	vpblendd ymm8, ymm8, ymm10, 192
	vmovdqu ymm11, YMMWORD PTR [rdi+2848]
	vmovdqu ymm13, YMMWORD PTR [rdi+3104]
	vpblendd ymm3, ymm3, ymm13, 3
	vpblendd ymm3, ymm3, ymm11, 12
	vpblendd ymm3, ymm3, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 85
	vpsubq ymm10, ymm4, ymm9
	vpermq ymm11, ymm4, 170
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 0
	vpermq ymm13, ymm4, 255
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm12, ymm12, ymm10
	vpblendd ymm12, ymm12, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2624], ymm12
	vpsubq ymm12, ymm11, ymm10
	vpsubq ymm4, ymm10, ymm13
	vpaddq ymm8, ymm10, ymm13
	vpblendd ymm8, ymm8, ymm9, 12
	vpblendd ymm8, ymm8, ymm12, 3
	vpblendd ymm8, ymm8, ymm10, 192
	vmovdqu ymm11, YMMWORD PTR [rdi+2880]
	vmovdqu ymm13, YMMWORD PTR [rdi+3136]
	vpblendd ymm4, ymm4, ymm13, 3
	vpblendd ymm4, ymm4, ymm11, 12
	vpblendd ymm4, ymm4, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 85
	vpsubq ymm10, ymm5, ymm9
	vpermq ymm11, ymm5, 170
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 0
	vpermq ymm13, ymm5, 255
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm12, ymm12, ymm10
	vpblendd ymm12, ymm12, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2656], ymm12
	vpsubq ymm12, ymm11, ymm10
	vpsubq ymm5, ymm10, ymm13
	vpaddq ymm8, ymm10, ymm13
	vpblendd ymm8, ymm8, ymm9, 12
	vpblendd ymm8, ymm8, ymm12, 3
	vpblendd ymm8, ymm8, ymm10, 192
	vmovdqu ymm11, YMMWORD PTR [rdi+2912]
	vmovdqu ymm13, YMMWORD PTR [rdi+3168]
	vpblendd ymm5, ymm5, ymm13, 3
	vpblendd ymm5, ymm5, ymm11, 12
	vpblendd ymm5, ymm5, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 85
	vpsubq ymm10, ymm6, ymm9
	vpermq ymm11, ymm6, 170
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 0
	vpermq ymm13, ymm6, 255
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm12, ymm12, ymm10
	vpblendd ymm12, ymm12, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2688], ymm12
	vpsubq ymm12, ymm11, ymm10
	vpsubq ymm6, ymm10, ymm13
	vpaddq ymm8, ymm10, ymm13
	vpblendd ymm8, ymm8, ymm9, 12
	vpblendd ymm8, ymm8, ymm12, 3
	vpblendd ymm8, ymm8, ymm10, 192
	vmovdqu ymm11, YMMWORD PTR [rdi+2944]
	vmovdqu ymm13, YMMWORD PTR [rdi+3200]
	vpblendd ymm6, ymm6, ymm13, 3
	vpblendd ymm6, ymm6, ymm11, 12
	vpblendd ymm6, ymm6, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 85
	vpsubq ymm10, ymm7, ymm9
	vpermq ymm11, ymm7, 170
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 0
	vpermq ymm13, ymm7, 255
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm12, ymm12, ymm10
	vpblendd ymm12, ymm12, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2720], ymm12
	vpsubq ymm12, ymm11, ymm10
	vpsubq ymm7, ymm10, ymm13
	vpaddq ymm8, ymm10, ymm13
	vpblendd ymm8, ymm8, ymm9, 12
	vpblendd ymm8, ymm8, ymm12, 3
	vpblendd ymm8, ymm8, ymm10, 192
	vmovdqu ymm11, YMMWORD PTR [rdi+2976]
	vmovdqu ymm13, YMMWORD PTR [rdi+3232]
	vpblendd ymm7, ymm7, ymm13, 3
	vpblendd ymm7, ymm7, ymm11, 12
	vpblendd ymm7, ymm7, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 255
	vpermq ymm10, ymm0, 85
	vpsubq ymm10, ymm0, ymm10
	vpermq ymm10, ymm10, 0
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3008]
	vpblendd ymm11, ymm15, ymm11, 192
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm0, 170
	vpaddq ymm13, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqa ymm0, ymm10
	vpblendd ymm10, ymm10, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2752], ymm10
	vpermq ymm9, ymm1, 255
	vpermq ymm10, ymm1, 85
	vpsubq ymm10, ymm1, ymm10
	vpermq ymm10, ymm10, 0
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3040]
	vpblendd ymm11, ymm15, ymm11, 192
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm1, 170
	vpaddq ymm13, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqa ymm1, ymm10
	vpblendd ymm10, ymm10, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2784], ymm10
	vpermq ymm9, ymm2, 255
	vpermq ymm10, ymm2, 85
	vpsubq ymm10, ymm2, ymm10
	vpermq ymm10, ymm10, 0
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3072]
	vpblendd ymm11, ymm15, ymm11, 192
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm2, 170
	vpaddq ymm13, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqa ymm2, ymm10
	vpblendd ymm10, ymm10, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2816], ymm10
	vpermq ymm9, ymm3, 255
	vpermq ymm10, ymm3, 85
	vpsubq ymm10, ymm3, ymm10
	vpermq ymm10, ymm10, 0
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3104]
	vpblendd ymm11, ymm15, ymm11, 192
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm3, 170
	vpaddq ymm13, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqa ymm3, ymm10
	vpblendd ymm10, ymm10, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2848], ymm10
	vpermq ymm9, ymm4, 255
	vpermq ymm10, ymm4, 85
	vpsubq ymm10, ymm4, ymm10
	vpermq ymm10, ymm10, 0
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3136]
	vpblendd ymm11, ymm15, ymm11, 192
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm4, 170
	vpaddq ymm13, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqa ymm4, ymm10
	vpblendd ymm10, ymm10, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2880], ymm10
	vpermq ymm9, ymm5, 255
	vpermq ymm10, ymm5, 85
	vpsubq ymm10, ymm5, ymm10
	vpermq ymm10, ymm10, 0
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3168]
	vpblendd ymm11, ymm15, ymm11, 192
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm5, 170
	vpaddq ymm13, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqa ymm5, ymm10
	vpblendd ymm10, ymm10, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2912], ymm10
	vpermq ymm9, ymm6, 255
	vpermq ymm10, ymm6, 85
	vpsubq ymm10, ymm6, ymm10
	vpermq ymm10, ymm10, 0
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3200]
	vpblendd ymm11, ymm15, ymm11, 192
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm6, 170
	vpaddq ymm13, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqa ymm6, ymm10
	vpblendd ymm10, ymm10, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2944], ymm10
	vpermq ymm9, ymm7, 255
	vpermq ymm10, ymm7, 85
	vpsubq ymm10, ymm7, ymm10
	vpermq ymm10, ymm10, 0
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+3232]
	vpblendd ymm11, ymm15, ymm11, 192
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm7, 170
	vpaddq ymm13, ymm12, ymm12
	vpaddq ymm12, ymm12, ymm13
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm10, ymm10, ymm12, 3
	vmovdqa ymm7, ymm10
	vpblendd ymm10, ymm10, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+2976], ymm10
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
