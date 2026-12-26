// The functions of `src/internal/vg_p384_add_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_add_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	vpbroadcastq ymm0, QWORD PTR [rdi+2512]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+2240]
	vpbroadcastq ymm1, QWORD PTR [rdi+2544]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2272]
	vpbroadcastq ymm2, QWORD PTR [rdi+2576]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+2304]
	vpbroadcastq ymm3, QWORD PTR [rdi+2608]
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2336]
	vpbroadcastq ymm4, QWORD PTR [rdi+2640]
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2368]
	vpbroadcastq ymm5, QWORD PTR [rdi+2672]
	vmovdqu64 ymm13, YMMWORD PTR [rdi+2400]
	vpbroadcastq ymm6, QWORD PTR [rdi+2704]
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2432]
	vpbroadcastq ymm7, QWORD PTR [rdi+2736]
	vmovdqu64 ymm15, YMMWORD PTR [rdi+2464]
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm29, YMMWORD PTR [r10+168]
	vpermq ymm16, ymm0, 0
	vpbroadcastq ymm17, QWORD PTR [rdi+2520]
	vpaddq ymm16, ymm16, ymm17
	vpbroadcastq ymm18, QWORD PTR [rdi+2496]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm16
	vpaddq ymm16, ymm16, ymm16
	vmovdqa64 ymm8, ymm16
	vpternlogq ymm16, ymm0, ymm30, 216
	vpternlogq ymm8, ymm18, ymm29, 216
	vmovdqa64 ymm0, ymm16
	vpermq ymm16, ymm1, 0
	vpbroadcastq ymm17, QWORD PTR [rdi+2552]
	vpaddq ymm16, ymm16, ymm17
	vpbroadcastq ymm18, QWORD PTR [rdi+2528]
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm16
	vpaddq ymm16, ymm16, ymm16
	vmovdqa64 ymm9, ymm16
	vpternlogq ymm16, ymm1, ymm30, 216
	vpternlogq ymm9, ymm18, ymm29, 216
	vmovdqa64 ymm1, ymm16
	vpermq ymm16, ymm2, 0
	vpbroadcastq ymm17, QWORD PTR [rdi+2584]
	vpaddq ymm16, ymm16, ymm17
	vpbroadcastq ymm18, QWORD PTR [rdi+2560]
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm16
	vpaddq ymm16, ymm16, ymm16
	vmovdqa64 ymm10, ymm16
	vpternlogq ymm16, ymm2, ymm30, 216
	vpternlogq ymm10, ymm18, ymm29, 216
	vmovdqa64 ymm2, ymm16
	vpermq ymm16, ymm3, 0
	vpbroadcastq ymm17, QWORD PTR [rdi+2616]
	vpaddq ymm16, ymm16, ymm17
	vpbroadcastq ymm18, QWORD PTR [rdi+2592]
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm16
	vpaddq ymm16, ymm16, ymm16
	vmovdqa64 ymm11, ymm16
	vpternlogq ymm16, ymm3, ymm30, 216
	vpternlogq ymm11, ymm18, ymm29, 216
	vmovdqa64 ymm3, ymm16
	vpermq ymm16, ymm4, 0
	vpbroadcastq ymm17, QWORD PTR [rdi+2648]
	vpaddq ymm16, ymm16, ymm17
	vpbroadcastq ymm18, QWORD PTR [rdi+2624]
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm16
	vpaddq ymm16, ymm16, ymm16
	vmovdqa64 ymm12, ymm16
	vpternlogq ymm16, ymm4, ymm30, 216
	vpternlogq ymm12, ymm18, ymm29, 216
	vmovdqa64 ymm4, ymm16
	vpermq ymm16, ymm5, 0
	vpbroadcastq ymm17, QWORD PTR [rdi+2680]
	vpaddq ymm16, ymm16, ymm17
	vpbroadcastq ymm18, QWORD PTR [rdi+2656]
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm16
	vpaddq ymm16, ymm16, ymm16
	vmovdqa64 ymm13, ymm16
	vpternlogq ymm16, ymm5, ymm30, 216
	vpternlogq ymm13, ymm18, ymm29, 216
	vmovdqa64 ymm5, ymm16
	vpermq ymm16, ymm6, 0
	vpbroadcastq ymm17, QWORD PTR [rdi+2712]
	vpaddq ymm16, ymm16, ymm17
	vpbroadcastq ymm18, QWORD PTR [rdi+2688]
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm16
	vpaddq ymm16, ymm16, ymm16
	vmovdqa64 ymm14, ymm16
	vpternlogq ymm16, ymm6, ymm30, 216
	vpternlogq ymm14, ymm18, ymm29, 216
	vmovdqa64 ymm6, ymm16
	vpermq ymm16, ymm7, 0
	vpbroadcastq ymm17, QWORD PTR [rdi+2744]
	vpaddq ymm16, ymm16, ymm17
	vpbroadcastq ymm18, QWORD PTR [rdi+2720]
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm16
	vpaddq ymm16, ymm16, ymm16
	vmovdqa64 ymm15, ymm16
	vpternlogq ymm16, ymm7, ymm30, 216
	vpternlogq ymm15, ymm18, ymm29, 216
	vmovdqa64 ymm7, ymm16
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vmovdqu64 ymm28, YMMWORD PTR [r10+152]
	vpaddq ymm16, ymm0, ymm0
	vpbroadcastq ymm17, QWORD PTR [rdi+2760]
	vpsubq ymm16, ymm16, ymm17
	vpternlogq ymm0, ymm16, ymm30, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
	vmovdqa64 ymm8, ymm0
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2496]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vpternlogq ymm0, ymm18, ymm31, 216
	vpternlogq ymm0, ymm19, ymm28, 216
	vpaddq ymm16, ymm1, ymm1
	vpbroadcastq ymm17, QWORD PTR [rdi+2792]
	vpsubq ymm16, ymm16, ymm17
	vpternlogq ymm1, ymm16, ymm30, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
	vmovdqa64 ymm9, ymm1
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2528]
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vpternlogq ymm1, ymm18, ymm31, 216
	vpternlogq ymm1, ymm19, ymm28, 216
	vpaddq ymm16, ymm2, ymm2
	vpbroadcastq ymm17, QWORD PTR [rdi+2824]
	vpsubq ymm16, ymm16, ymm17
	vpternlogq ymm2, ymm16, ymm30, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
	vmovdqa64 ymm10, ymm2
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2560]
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vpternlogq ymm2, ymm18, ymm31, 216
	vpternlogq ymm2, ymm19, ymm28, 216
	vpaddq ymm16, ymm3, ymm3
	vpbroadcastq ymm17, QWORD PTR [rdi+2856]
	vpsubq ymm16, ymm16, ymm17
	vpternlogq ymm3, ymm16, ymm30, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
	vmovdqa64 ymm11, ymm3
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vpternlogq ymm3, ymm18, ymm31, 216
	vpternlogq ymm3, ymm19, ymm28, 216
	vpaddq ymm16, ymm4, ymm4
	vpbroadcastq ymm17, QWORD PTR [rdi+2888]
	vpsubq ymm16, ymm16, ymm17
	vpternlogq ymm4, ymm16, ymm30, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
	vmovdqa64 ymm12, ymm4
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2624]
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vpternlogq ymm4, ymm18, ymm31, 216
	vpternlogq ymm4, ymm19, ymm28, 216
	vpaddq ymm16, ymm5, ymm5
	vpbroadcastq ymm17, QWORD PTR [rdi+2920]
	vpsubq ymm16, ymm16, ymm17
	vpternlogq ymm5, ymm16, ymm30, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
	vmovdqa64 ymm13, ymm5
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2656]
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vpternlogq ymm5, ymm18, ymm31, 216
	vpternlogq ymm5, ymm19, ymm28, 216
	vpaddq ymm16, ymm6, ymm6
	vpbroadcastq ymm17, QWORD PTR [rdi+2952]
	vpsubq ymm16, ymm16, ymm17
	vpternlogq ymm6, ymm16, ymm30, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
	vmovdqa64 ymm14, ymm6
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2688]
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vpternlogq ymm6, ymm18, ymm31, 216
	vpternlogq ymm6, ymm19, ymm28, 216
	vpaddq ymm16, ymm7, ymm7
	vpbroadcastq ymm17, QWORD PTR [rdi+2984]
	vpsubq ymm16, ymm16, ymm17
	vpternlogq ymm7, ymm16, ymm30, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
	vmovdqa64 ymm15, ymm7
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2720]
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vpternlogq ymm7, ymm18, ymm31, 216
	vpternlogq ymm7, ymm19, ymm28, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vmovdqu64 ymm28, YMMWORD PTR [r10+152]
	vmovdqu64 ymm27, YMMWORD PTR [r10+128]
	vpermq ymm16, ymm0, 0
	vpermq ymm17, ymm0, 85
	vpermq ymm18, ymm0, 255
	vpsubq ymm16, ymm16, ymm17
	vpaddq ymm17, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
	vpternlogq ymm19, ymm18, ymm30, 216
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3008]
	vpsubq ymm16, ymm16, ymm19
	vmovdqa64 ymm8, ymm0
	vpternlogq ymm8, ymm20, ymm30, 216
	vpternlogq ymm8, ymm16, ymm28, 216
	vpbroadcastq ymm18, QWORD PTR [rdi+2760]
	vpternlogq ymm16, ymm0, ymm27, 216
	vpternlogq ymm16, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
	vmovdqa64 ymm0, ymm16
	vpermq ymm16, ymm1, 0
	vpermq ymm17, ymm1, 85
	vpermq ymm18, ymm1, 255
	vpsubq ymm16, ymm16, ymm17
	vpaddq ymm17, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
	vpternlogq ymm19, ymm18, ymm30, 216
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3040]
	vpsubq ymm16, ymm16, ymm19
	vmovdqa64 ymm9, ymm1
	vpternlogq ymm9, ymm20, ymm30, 216
	vpternlogq ymm9, ymm16, ymm28, 216
	vpbroadcastq ymm18, QWORD PTR [rdi+2792]
	vpternlogq ymm16, ymm1, ymm27, 216
	vpternlogq ymm16, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm16
	vmovdqa64 ymm1, ymm16
	vpermq ymm16, ymm2, 0
	vpermq ymm17, ymm2, 85
	vpermq ymm18, ymm2, 255
	vpsubq ymm16, ymm16, ymm17
	vpaddq ymm17, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
	vpternlogq ymm19, ymm18, ymm30, 216
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3072]
	vpsubq ymm16, ymm16, ymm19
	vmovdqa64 ymm10, ymm2
	vpternlogq ymm10, ymm20, ymm30, 216
	vpternlogq ymm10, ymm16, ymm28, 216
	vpbroadcastq ymm18, QWORD PTR [rdi+2824]
	vpternlogq ymm16, ymm2, ymm27, 216
	vpternlogq ymm16, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm16
	vmovdqa64 ymm2, ymm16
	vpermq ymm16, ymm3, 0
	vpermq ymm17, ymm3, 85
	vpermq ymm18, ymm3, 255
	vpsubq ymm16, ymm16, ymm17
	vpaddq ymm17, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
	vpternlogq ymm19, ymm18, ymm30, 216
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3104]
	vpsubq ymm16, ymm16, ymm19
	vmovdqa64 ymm11, ymm3
	vpternlogq ymm11, ymm20, ymm30, 216
	vpternlogq ymm11, ymm16, ymm28, 216
	vpbroadcastq ymm18, QWORD PTR [rdi+2856]
	vpternlogq ymm16, ymm3, ymm27, 216
	vpternlogq ymm16, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm16
	vmovdqa64 ymm3, ymm16
	vpermq ymm16, ymm4, 0
	vpermq ymm17, ymm4, 85
	vpermq ymm18, ymm4, 255
	vpsubq ymm16, ymm16, ymm17
	vpaddq ymm17, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
	vpternlogq ymm19, ymm18, ymm30, 216
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3136]
	vpsubq ymm16, ymm16, ymm19
	vmovdqa64 ymm12, ymm4
	vpternlogq ymm12, ymm20, ymm30, 216
	vpternlogq ymm12, ymm16, ymm28, 216
	vpbroadcastq ymm18, QWORD PTR [rdi+2888]
	vpternlogq ymm16, ymm4, ymm27, 216
	vpternlogq ymm16, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm16
	vmovdqa64 ymm4, ymm16
	vpermq ymm16, ymm5, 0
	vpermq ymm17, ymm5, 85
	vpermq ymm18, ymm5, 255
	vpsubq ymm16, ymm16, ymm17
	vpaddq ymm17, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
	vpternlogq ymm19, ymm18, ymm30, 216
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3168]
	vpsubq ymm16, ymm16, ymm19
	vmovdqa64 ymm13, ymm5
	vpternlogq ymm13, ymm20, ymm30, 216
	vpternlogq ymm13, ymm16, ymm28, 216
	vpbroadcastq ymm18, QWORD PTR [rdi+2920]
	vpternlogq ymm16, ymm5, ymm27, 216
	vpternlogq ymm16, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm16
	vmovdqa64 ymm5, ymm16
	vpermq ymm16, ymm6, 0
	vpermq ymm17, ymm6, 85
	vpermq ymm18, ymm6, 255
	vpsubq ymm16, ymm16, ymm17
	vpaddq ymm17, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
	vpternlogq ymm19, ymm18, ymm30, 216
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3200]
	vpsubq ymm16, ymm16, ymm19
	vmovdqa64 ymm14, ymm6
	vpternlogq ymm14, ymm20, ymm30, 216
	vpternlogq ymm14, ymm16, ymm28, 216
	vpbroadcastq ymm18, QWORD PTR [rdi+2952]
	vpternlogq ymm16, ymm6, ymm27, 216
	vpternlogq ymm16, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm16
	vmovdqa64 ymm6, ymm16
	vpermq ymm16, ymm7, 0
	vpermq ymm17, ymm7, 85
	vpermq ymm18, ymm7, 255
	vpsubq ymm16, ymm16, ymm17
	vpaddq ymm17, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
	vpternlogq ymm19, ymm18, ymm30, 216
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3232]
	vpsubq ymm16, ymm16, ymm19
	vmovdqa64 ymm15, ymm7
	vpternlogq ymm15, ymm20, ymm30, 216
	vpternlogq ymm15, ymm16, ymm28, 216
	vpbroadcastq ymm18, QWORD PTR [rdi+2984]
	vpternlogq ymm16, ymm7, ymm27, 216
	vpternlogq ymm16, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm16
	vmovdqa64 ymm7, ymm16
	call {vg_p384_mul4_ifma}
	vmovdqu ymm11, YMMWORD PTR [r10+32]
	vpsrlq ymm10, ymm11, 61
	vpblendd ymm11, ymm11, ymm10, 240
	vpxor ymm10, ymm10, ymm10
	vpblendd ymm11, ymm10, ymm11, 240
	vpshufd ymm8, ymm0, 78
	vmovq xmm10, QWORD PTR [rdi+3024]
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vpsubq ymm0, ymm0, ymm8
	vpsllvq ymm8, ymm0, ymm11
	vmovdqu XMMWORD PTR [rdi+2496], xmm10
	vpaddq ymm0, ymm0, ymm8
	vmovdqu YMMWORD PTR [rdi+2752], ymm0
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm10
	vpshufd ymm8, ymm1, 78
	vmovq xmm10, QWORD PTR [rdi+3056]
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vpsubq ymm1, ymm1, ymm8
	vpsllvq ymm8, ymm1, ymm11
	vmovdqu XMMWORD PTR [rdi+2528], xmm10
	vpaddq ymm1, ymm1, ymm8
	vmovdqu YMMWORD PTR [rdi+2784], ymm1
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm10
	vpshufd ymm8, ymm2, 78
	vmovq xmm10, QWORD PTR [rdi+3088]
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vpsubq ymm2, ymm2, ymm8
	vpsllvq ymm8, ymm2, ymm11
	vmovdqu XMMWORD PTR [rdi+2560], xmm10
	vpaddq ymm2, ymm2, ymm8
	vmovdqu YMMWORD PTR [rdi+2816], ymm2
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm10
	vpshufd ymm8, ymm3, 78
	vmovq xmm10, QWORD PTR [rdi+3120]
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vpsubq ymm3, ymm3, ymm8
	vpsllvq ymm8, ymm3, ymm11
	vmovdqu XMMWORD PTR [rdi+2592], xmm10
	vpaddq ymm3, ymm3, ymm8
	vmovdqu YMMWORD PTR [rdi+2848], ymm3
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm10
	vpshufd ymm8, ymm4, 78
	vmovq xmm10, QWORD PTR [rdi+3152]
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vpsubq ymm4, ymm4, ymm8
	vpsllvq ymm8, ymm4, ymm11
	vmovdqu XMMWORD PTR [rdi+2624], xmm10
	vpaddq ymm4, ymm4, ymm8
	vmovdqu YMMWORD PTR [rdi+2880], ymm4
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm10
	vpshufd ymm8, ymm5, 78
	vmovq xmm10, QWORD PTR [rdi+3184]
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vpsubq ymm5, ymm5, ymm8
	vpsllvq ymm8, ymm5, ymm11
	vmovdqu XMMWORD PTR [rdi+2656], xmm10
	vpaddq ymm5, ymm5, ymm8
	vmovdqu YMMWORD PTR [rdi+2912], ymm5
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm10
	vpshufd ymm8, ymm6, 78
	vmovq xmm10, QWORD PTR [rdi+3216]
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vpsubq ymm6, ymm6, ymm8
	vpsllvq ymm8, ymm6, ymm11
	vmovdqu XMMWORD PTR [rdi+2688], xmm10
	vpaddq ymm6, ymm6, ymm8
	vmovdqu YMMWORD PTR [rdi+2944], ymm6
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm10
	vpshufd ymm8, ymm7, 78
	vmovq xmm10, QWORD PTR [rdi+3248]
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vpsubq ymm7, ymm7, ymm8
	vpsllvq ymm8, ymm7, ymm11
	vmovdqu XMMWORD PTR [rdi+2720], xmm10
	vpaddq ymm7, ymm7, ymm8
	vmovdqu YMMWORD PTR [rdi+2976], ymm7
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm10
	ret
	.cfi_endproc
	.p2align 6
