// The functions of `src/internal/vg_p384_add_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_add_ifma:
	test r15, r15
	je 20f
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2496]
	vpsubq ymm0, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm8, YMMWORD PTR [rdi+2240]
	vpternlogq ymm0, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2528]
	vpsubq ymm1, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2272]
	vpternlogq ymm1, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
	vpsubq ymm2, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm10, YMMWORD PTR [rdi+2304]
	vpternlogq ymm2, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2592]
	vpsubq ymm3, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2336]
	vpternlogq ymm3, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2624]
	vpsubq ymm4, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2368]
	vpternlogq ymm4, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2656]
	vpsubq ymm5, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm13, YMMWORD PTR [rdi+2400]
	vpternlogq ymm5, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2688]
	vpsubq ymm6, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2432]
	vpternlogq ymm6, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2720]
	vpsubq ymm7, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm15, YMMWORD PTR [rdi+2464]
	vpternlogq ymm7, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm0, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm0, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm8, ymm17
	vpternlogq ymm8, ymm18, ymm29, 216
	vmovdqa64 ymm0, ymm17
	vpternlogq ymm0, ymm19, ymm29, 216
	vpternlogq ymm0, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm1, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm1, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm9, ymm17
	vpternlogq ymm9, ymm18, ymm29, 216
	vmovdqa64 ymm1, ymm17
	vpternlogq ymm1, ymm19, ymm29, 216
	vpternlogq ymm1, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm2, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm2, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm10, ymm17
	vpternlogq ymm10, ymm18, ymm29, 216
	vmovdqa64 ymm2, ymm17
	vpternlogq ymm2, ymm19, ymm29, 216
	vpternlogq ymm2, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm3, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm3, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm11, ymm17
	vpternlogq ymm11, ymm18, ymm29, 216
	vmovdqa64 ymm3, ymm17
	vpternlogq ymm3, ymm19, ymm29, 216
	vpternlogq ymm3, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm4, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm4, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm12, ymm17
	vpternlogq ymm12, ymm18, ymm29, 216
	vmovdqa64 ymm4, ymm17
	vpternlogq ymm4, ymm19, ymm29, 216
	vpternlogq ymm4, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm5, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm5, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm13, ymm17
	vpternlogq ymm13, ymm18, ymm29, 216
	vmovdqa64 ymm5, ymm17
	vpternlogq ymm5, ymm19, ymm29, 216
	vpternlogq ymm5, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm6, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm6, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm14, ymm17
	vpternlogq ymm14, ymm18, ymm29, 216
	vmovdqa64 ymm6, ymm17
	vpternlogq ymm6, ymm19, ymm29, 216
	vpternlogq ymm6, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm7, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm7, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm15, ymm17
	vpternlogq ymm15, ymm18, ymm29, 216
	vmovdqa64 ymm7, ymm17
	vpternlogq ymm7, ymm19, ymm29, 216
	vpternlogq ymm7, ymm20, ymm30, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpaddq ymm16, ymm0, ymm0
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm0, 170
	vpermq ymm19, ymm0, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2496]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3008]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm0, ymm22
	vmovdqa64 ymm8, ymm19
	vpaddq ymm16, ymm1, ymm1
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm1, 170
	vpermq ymm19, ymm1, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2528]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3040]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm1, ymm22
	vmovdqa64 ymm9, ymm19
	vpaddq ymm16, ymm2, ymm2
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm2, 170
	vpermq ymm19, ymm2, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2560]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3072]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm2, ymm22
	vmovdqa64 ymm10, ymm19
	vpaddq ymm16, ymm3, ymm3
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm3, 170
	vpermq ymm19, ymm3, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2592]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3104]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm3, ymm22
	vmovdqa64 ymm11, ymm19
	vpaddq ymm16, ymm4, ymm4
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm4, 170
	vpermq ymm19, ymm4, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3136]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm4, ymm22
	vmovdqa64 ymm12, ymm19
	vpaddq ymm16, ymm5, ymm5
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm5, 170
	vpermq ymm19, ymm5, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2656]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3168]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm5, ymm22
	vmovdqa64 ymm13, ymm19
	vpaddq ymm16, ymm6, ymm6
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm6, 170
	vpermq ymm19, ymm6, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2688]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3200]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm6, ymm22
	vmovdqa64 ymm14, ymm19
	vpaddq ymm16, ymm7, ymm7
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm7, 170
	vpermq ymm19, ymm7, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2720]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3232]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm18
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm20, ymm30, 216
	vpternlogq ymm22, ymm18, ymm31, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm18, ymm31, 216
	vmovdqa64 ymm7, ymm22
	vmovdqa64 ymm15, ymm19
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm16, ymm0, 85
	vpsubq ymm17, ymm0, ymm16
	vpermq ymm18, ymm0, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm0, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm8, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3008]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm0, ymm22
	vpermq ymm16, ymm1, 85
	vpsubq ymm17, ymm1, ymm16
	vpermq ymm18, ymm1, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm1, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm9, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3040]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm1, ymm22
	vpermq ymm16, ymm2, 85
	vpsubq ymm17, ymm2, ymm16
	vpermq ymm18, ymm2, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm2, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm10, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3072]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm2, ymm22
	vpermq ymm16, ymm3, 85
	vpsubq ymm17, ymm3, ymm16
	vpermq ymm18, ymm3, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm3, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm11, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3104]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm3, ymm22
	vpermq ymm16, ymm4, 85
	vpsubq ymm17, ymm4, ymm16
	vpermq ymm18, ymm4, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm4, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm12, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3136]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm4, ymm22
	vpermq ymm16, ymm5, 85
	vpsubq ymm17, ymm5, ymm16
	vpermq ymm18, ymm5, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm5, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm13, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3168]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm5, ymm22
	vpermq ymm16, ymm6, 85
	vpsubq ymm17, ymm6, ymm16
	vpermq ymm18, ymm6, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm6, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm14, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3200]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm6, ymm22
	vpermq ymm16, ymm7, 85
	vpsubq ymm17, ymm7, ymm16
	vpermq ymm18, ymm7, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm7, 255
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm21, ymm21, ymm17
	vpternlogq ymm21, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm21
	vpsubq ymm21, ymm18, ymm17
	vpsubq ymm22, ymm17, ymm20
	vpaddq ymm23, ymm17, ymm20
	vpternlogq ymm23, ymm16, ymm28, 216
	vpternlogq ymm23, ymm21, ymm29, 216
	vpternlogq ymm23, ymm17, ymm31, 216
	vmovdqa64 ymm15, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3232]
	vpternlogq ymm22, ymm25, ymm29, 216
	vpternlogq ymm22, ymm24, ymm28, 216
	vpternlogq ymm22, ymm17, ymm31, 216
	vmovdqa64 ymm7, ymm22
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm16, ymm0, 255
	vpermq ymm17, ymm0, 85
	vpsubq ymm17, ymm0, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm0, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm0, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm17
	vpermq ymm16, ymm1, 255
	vpermq ymm17, ymm1, 85
	vpsubq ymm17, ymm1, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm1, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm1, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm17
	vpermq ymm16, ymm2, 255
	vpermq ymm17, ymm2, 85
	vpsubq ymm17, ymm2, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm2, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm2, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm17
	vpermq ymm16, ymm3, 255
	vpermq ymm17, ymm3, 85
	vpsubq ymm17, ymm3, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm3, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm3, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm17
	vpermq ymm16, ymm4, 255
	vpermq ymm17, ymm4, 85
	vpsubq ymm17, ymm4, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm4, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm4, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm17
	vpermq ymm16, ymm5, 255
	vpermq ymm17, ymm5, 85
	vpsubq ymm17, ymm5, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm5, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm5, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm17
	vpermq ymm16, ymm6, 255
	vpermq ymm17, ymm6, 85
	vpsubq ymm17, ymm6, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm6, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm6, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm17
	vpermq ymm16, ymm7, 255
	vpermq ymm17, ymm7, 85
	vpsubq ymm17, ymm7, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm7, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm7, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm17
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
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
	vpermq ymm20, ymm1, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm17
	vpermq ymm20, ymm2, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm17
	vpermq ymm20, ymm3, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm17
	vpermq ymm20, ymm4, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm17
	vpermq ymm20, ymm5, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm17
	vpermq ymm20, ymm6, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vpermq ymm17, ymm16, 0
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm17, ymm18, ymm17
	vpermq ymm19, ymm16, 255
	vpternlogq ymm17, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm17
	vpermq ymm20, ymm7, 0
	vpsubq ymm21, ymm20, ymm19
	vpaddq ymm22, ymm21, ymm21
	vpaddq ymm21, ymm21, ymm22
	vpaddq ymm21, ymm21, ymm21
	vpermq ymm22, ymm16, 85
	vpaddq ymm22, ymm22, ymm22
	vpaddq ymm23, ymm22, ymm19
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm20, ymm30, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm21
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
