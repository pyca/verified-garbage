// The functions of `src/internal/vg_p384_add_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_add_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	vpbroadcastq ymm0, QWORD PTR [rdi+2512]
	vmovdqu ymm8, YMMWORD PTR [rdi+2240]
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpbroadcastq ymm1, QWORD PTR [rdi+2544]
	vmovdqu ymm8, YMMWORD PTR [rdi+2272]
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpbroadcastq ymm2, QWORD PTR [rdi+2576]
	vmovdqu ymm8, YMMWORD PTR [rdi+2304]
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpbroadcastq ymm3, QWORD PTR [rdi+2608]
	vmovdqu ymm8, YMMWORD PTR [rdi+2336]
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpbroadcastq ymm4, QWORD PTR [rdi+2640]
	vmovdqu ymm8, YMMWORD PTR [rdi+2368]
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpbroadcastq ymm5, QWORD PTR [rdi+2672]
	vmovdqu ymm8, YMMWORD PTR [rdi+2400]
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpbroadcastq ymm6, QWORD PTR [rdi+2704]
	vmovdqu ymm8, YMMWORD PTR [rdi+2432]
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpbroadcastq ymm7, QWORD PTR [rdi+2736]
	vmovdqu ymm8, YMMWORD PTR [rdi+2464]
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+2520]
	vpaddq ymm9, ymm9, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2496]
	vmovdqu YMMWORD PTR [rdi+3008], ymm9
	vpaddq ymm9, ymm9, ymm9
	vmovdqa ymm8, ymm9
	vpblendd ymm9, ymm9, ymm0, 12
	vpblendd ymm8, ymm8, ymm11, 60
	vmovdqa ymm0, ymm9
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+2552]
	vpaddq ymm9, ymm9, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2528]
	vmovdqu YMMWORD PTR [rdi+3040], ymm9
	vpaddq ymm9, ymm9, ymm9
	vmovdqa ymm8, ymm9
	vpblendd ymm9, ymm9, ymm1, 12
	vpblendd ymm8, ymm8, ymm11, 60
	vmovdqa ymm1, ymm9
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+2584]
	vpaddq ymm9, ymm9, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2560]
	vmovdqu YMMWORD PTR [rdi+3072], ymm9
	vpaddq ymm9, ymm9, ymm9
	vmovdqa ymm8, ymm9
	vpblendd ymm9, ymm9, ymm2, 12
	vpblendd ymm8, ymm8, ymm11, 60
	vmovdqa ymm2, ymm9
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+2616]
	vpaddq ymm9, ymm9, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2592]
	vmovdqu YMMWORD PTR [rdi+3104], ymm9
	vpaddq ymm9, ymm9, ymm9
	vmovdqa ymm8, ymm9
	vpblendd ymm9, ymm9, ymm3, 12
	vpblendd ymm8, ymm8, ymm11, 60
	vmovdqa ymm3, ymm9
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+2648]
	vpaddq ymm9, ymm9, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2624]
	vmovdqu YMMWORD PTR [rdi+3136], ymm9
	vpaddq ymm9, ymm9, ymm9
	vmovdqa ymm8, ymm9
	vpblendd ymm9, ymm9, ymm4, 12
	vpblendd ymm8, ymm8, ymm11, 60
	vmovdqa ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+2680]
	vpaddq ymm9, ymm9, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2656]
	vmovdqu YMMWORD PTR [rdi+3168], ymm9
	vpaddq ymm9, ymm9, ymm9
	vmovdqa ymm8, ymm9
	vpblendd ymm9, ymm9, ymm5, 12
	vpblendd ymm8, ymm8, ymm11, 60
	vmovdqa ymm5, ymm9
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+2712]
	vpaddq ymm9, ymm9, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2688]
	vmovdqu YMMWORD PTR [rdi+3200], ymm9
	vpaddq ymm9, ymm9, ymm9
	vmovdqa ymm8, ymm9
	vpblendd ymm9, ymm9, ymm6, 12
	vpblendd ymm8, ymm8, ymm11, 60
	vmovdqa ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 0
	vpbroadcastq ymm10, QWORD PTR [rdi+2744]
	vpaddq ymm9, ymm9, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2720]
	vmovdqu YMMWORD PTR [rdi+3232], ymm9
	vpaddq ymm9, ymm9, ymm9
	vmovdqa ymm8, ymm9
	vpblendd ymm9, ymm9, ymm7, 12
	vpblendd ymm8, ymm8, ymm11, 60
	vmovdqa ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpaddq ymm9, ymm0, ymm0
	vpbroadcastq ymm10, QWORD PTR [rdi+2760]
	vpsubq ymm9, ymm9, ymm10
	vpblendd ymm0, ymm0, ymm9, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3008]
	vmovdqa ymm8, ymm0
	vmovdqu ymm12, YMMWORD PTR [rdi+2496]
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vpblendd ymm0, ymm0, ymm11, 3
	vpblendd ymm0, ymm0, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpaddq ymm9, ymm1, ymm1
	vpbroadcastq ymm10, QWORD PTR [rdi+2792]
	vpsubq ymm9, ymm9, ymm10
	vpblendd ymm1, ymm1, ymm9, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3040]
	vmovdqa ymm8, ymm1
	vmovdqu ymm12, YMMWORD PTR [rdi+2528]
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vpblendd ymm1, ymm1, ymm11, 3
	vpblendd ymm1, ymm1, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpaddq ymm9, ymm2, ymm2
	vpbroadcastq ymm10, QWORD PTR [rdi+2824]
	vpsubq ymm9, ymm9, ymm10
	vpblendd ymm2, ymm2, ymm9, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3072]
	vmovdqa ymm8, ymm2
	vmovdqu ymm12, YMMWORD PTR [rdi+2560]
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vpblendd ymm2, ymm2, ymm11, 3
	vpblendd ymm2, ymm2, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpaddq ymm9, ymm3, ymm3
	vpbroadcastq ymm10, QWORD PTR [rdi+2856]
	vpsubq ymm9, ymm9, ymm10
	vpblendd ymm3, ymm3, ymm9, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3104]
	vmovdqa ymm8, ymm3
	vmovdqu ymm12, YMMWORD PTR [rdi+2592]
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vpblendd ymm3, ymm3, ymm11, 3
	vpblendd ymm3, ymm3, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpaddq ymm9, ymm4, ymm4
	vpbroadcastq ymm10, QWORD PTR [rdi+2888]
	vpsubq ymm9, ymm9, ymm10
	vpblendd ymm4, ymm4, ymm9, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3136]
	vmovdqa ymm8, ymm4
	vmovdqu ymm12, YMMWORD PTR [rdi+2624]
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vpblendd ymm4, ymm4, ymm11, 3
	vpblendd ymm4, ymm4, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpaddq ymm9, ymm5, ymm5
	vpbroadcastq ymm10, QWORD PTR [rdi+2920]
	vpsubq ymm9, ymm9, ymm10
	vpblendd ymm5, ymm5, ymm9, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3168]
	vmovdqa ymm8, ymm5
	vmovdqu ymm12, YMMWORD PTR [rdi+2656]
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vpblendd ymm5, ymm5, ymm11, 3
	vpblendd ymm5, ymm5, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpaddq ymm9, ymm6, ymm6
	vpbroadcastq ymm10, QWORD PTR [rdi+2952]
	vpsubq ymm9, ymm9, ymm10
	vpblendd ymm6, ymm6, ymm9, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3200]
	vmovdqa ymm8, ymm6
	vmovdqu ymm12, YMMWORD PTR [rdi+2688]
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vpblendd ymm6, ymm6, ymm11, 3
	vpblendd ymm6, ymm6, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpaddq ymm9, ymm7, ymm7
	vpbroadcastq ymm10, QWORD PTR [rdi+2984]
	vpsubq ymm9, ymm9, ymm10
	vpblendd ymm7, ymm7, ymm9, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3232]
	vmovdqa ymm8, ymm7
	vmovdqu ymm12, YMMWORD PTR [rdi+2720]
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vpblendd ymm7, ymm7, ymm11, 3
	vpblendd ymm7, ymm7, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 0
	vpermq ymm10, ymm0, 85
	vpermq ymm11, ymm0, 255
	vpsubq ymm9, ymm9, ymm10
	vpaddq ymm10, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpblendd ymm12, ymm12, ymm11, 12
	vpsubq ymm9, ymm9, ymm10
	vmovdqu ymm13, YMMWORD PTR [rdi+3008]
	vpsubq ymm9, ymm9, ymm12
	vmovdqa ymm8, ymm0
	vpblendd ymm8, ymm8, ymm13, 12
	vpblendd ymm8, ymm8, ymm9, 192
	vpbroadcastq ymm11, QWORD PTR [rdi+2760]
	vpblendd ymm9, ymm9, ymm0, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2496], ymm9
	vmovdqa ymm0, ymm9
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 0
	vpermq ymm10, ymm1, 85
	vpermq ymm11, ymm1, 255
	vpsubq ymm9, ymm9, ymm10
	vpaddq ymm10, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpblendd ymm12, ymm12, ymm11, 12
	vpsubq ymm9, ymm9, ymm10
	vmovdqu ymm13, YMMWORD PTR [rdi+3040]
	vpsubq ymm9, ymm9, ymm12
	vmovdqa ymm8, ymm1
	vpblendd ymm8, ymm8, ymm13, 12
	vpblendd ymm8, ymm8, ymm9, 192
	vpbroadcastq ymm11, QWORD PTR [rdi+2792]
	vpblendd ymm9, ymm9, ymm1, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2528], ymm9
	vmovdqa ymm1, ymm9
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 0
	vpermq ymm10, ymm2, 85
	vpermq ymm11, ymm2, 255
	vpsubq ymm9, ymm9, ymm10
	vpaddq ymm10, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpblendd ymm12, ymm12, ymm11, 12
	vpsubq ymm9, ymm9, ymm10
	vmovdqu ymm13, YMMWORD PTR [rdi+3072]
	vpsubq ymm9, ymm9, ymm12
	vmovdqa ymm8, ymm2
	vpblendd ymm8, ymm8, ymm13, 12
	vpblendd ymm8, ymm8, ymm9, 192
	vpbroadcastq ymm11, QWORD PTR [rdi+2824]
	vpblendd ymm9, ymm9, ymm2, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2560], ymm9
	vmovdqa ymm2, ymm9
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 0
	vpermq ymm10, ymm3, 85
	vpermq ymm11, ymm3, 255
	vpsubq ymm9, ymm9, ymm10
	vpaddq ymm10, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpblendd ymm12, ymm12, ymm11, 12
	vpsubq ymm9, ymm9, ymm10
	vmovdqu ymm13, YMMWORD PTR [rdi+3104]
	vpsubq ymm9, ymm9, ymm12
	vmovdqa ymm8, ymm3
	vpblendd ymm8, ymm8, ymm13, 12
	vpblendd ymm8, ymm8, ymm9, 192
	vpbroadcastq ymm11, QWORD PTR [rdi+2856]
	vpblendd ymm9, ymm9, ymm3, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2592], ymm9
	vmovdqa ymm3, ymm9
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 0
	vpermq ymm10, ymm4, 85
	vpermq ymm11, ymm4, 255
	vpsubq ymm9, ymm9, ymm10
	vpaddq ymm10, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpblendd ymm12, ymm12, ymm11, 12
	vpsubq ymm9, ymm9, ymm10
	vmovdqu ymm13, YMMWORD PTR [rdi+3136]
	vpsubq ymm9, ymm9, ymm12
	vmovdqa ymm8, ymm4
	vpblendd ymm8, ymm8, ymm13, 12
	vpblendd ymm8, ymm8, ymm9, 192
	vpbroadcastq ymm11, QWORD PTR [rdi+2888]
	vpblendd ymm9, ymm9, ymm4, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2624], ymm9
	vmovdqa ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 0
	vpermq ymm10, ymm5, 85
	vpermq ymm11, ymm5, 255
	vpsubq ymm9, ymm9, ymm10
	vpaddq ymm10, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpblendd ymm12, ymm12, ymm11, 12
	vpsubq ymm9, ymm9, ymm10
	vmovdqu ymm13, YMMWORD PTR [rdi+3168]
	vpsubq ymm9, ymm9, ymm12
	vmovdqa ymm8, ymm5
	vpblendd ymm8, ymm8, ymm13, 12
	vpblendd ymm8, ymm8, ymm9, 192
	vpbroadcastq ymm11, QWORD PTR [rdi+2920]
	vpblendd ymm9, ymm9, ymm5, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2656], ymm9
	vmovdqa ymm5, ymm9
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 0
	vpermq ymm10, ymm6, 85
	vpermq ymm11, ymm6, 255
	vpsubq ymm9, ymm9, ymm10
	vpaddq ymm10, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpblendd ymm12, ymm12, ymm11, 12
	vpsubq ymm9, ymm9, ymm10
	vmovdqu ymm13, YMMWORD PTR [rdi+3200]
	vpsubq ymm9, ymm9, ymm12
	vmovdqa ymm8, ymm6
	vpblendd ymm8, ymm8, ymm13, 12
	vpblendd ymm8, ymm8, ymm9, 192
	vpbroadcastq ymm11, QWORD PTR [rdi+2952]
	vpblendd ymm9, ymm9, ymm6, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2688], ymm9
	vmovdqa ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 0
	vpermq ymm10, ymm7, 85
	vpermq ymm11, ymm7, 255
	vpsubq ymm9, ymm9, ymm10
	vpaddq ymm10, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpblendd ymm12, ymm12, ymm11, 12
	vpsubq ymm9, ymm9, ymm10
	vmovdqu ymm13, YMMWORD PTR [rdi+3232]
	vpsubq ymm9, ymm9, ymm12
	vmovdqa ymm8, ymm7
	vpblendd ymm8, ymm8, ymm13, 12
	vpblendd ymm8, ymm8, ymm9, 192
	vpbroadcastq ymm11, QWORD PTR [rdi+2984]
	vpblendd ymm9, ymm9, ymm7, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2720], ymm9
	vmovdqa ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vmovdqu ymm11, YMMWORD PTR [r10+96]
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
