// The functions of `src/internal/vg_p384_double_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_double_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p384_sqr4_ifma}
	vpsrldq xmm8, xmm0, 8
	vmovdqu xmm9, XMMWORD PTR [rdi+2512]
	vpsubq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vmovdqu XMMWORD PTR [rdi+2752], xmm0
	vpsrldq xmm8, xmm1, 8
	vmovdqu xmm9, XMMWORD PTR [rdi+2544]
	vpsubq ymm1, ymm1, ymm8
	vpsubq ymm1, ymm1, ymm9
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vmovdqu XMMWORD PTR [rdi+2784], xmm1
	vpsrldq xmm8, xmm2, 8
	vmovdqu xmm9, XMMWORD PTR [rdi+2576]
	vpsubq ymm2, ymm2, ymm8
	vpsubq ymm2, ymm2, ymm9
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vmovdqu XMMWORD PTR [rdi+2816], xmm2
	vpsrldq xmm8, xmm3, 8
	vmovdqu xmm9, XMMWORD PTR [rdi+2608]
	vpsubq ymm3, ymm3, ymm8
	vpsubq ymm3, ymm3, ymm9
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vmovdqu XMMWORD PTR [rdi+2848], xmm3
	vpsrldq xmm8, xmm4, 8
	vmovdqu xmm9, XMMWORD PTR [rdi+2640]
	vpsubq ymm4, ymm4, ymm8
	vpsubq ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vmovdqu XMMWORD PTR [rdi+2880], xmm4
	vpsrldq xmm8, xmm5, 8
	vmovdqu xmm9, XMMWORD PTR [rdi+2672]
	vpsubq ymm5, ymm5, ymm8
	vpsubq ymm5, ymm5, ymm9
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vmovdqu XMMWORD PTR [rdi+2912], xmm5
	vpsrldq xmm8, xmm6, 8
	vmovdqu xmm9, XMMWORD PTR [rdi+2704]
	vpsubq ymm6, ymm6, ymm8
	vpsubq ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vmovdqu XMMWORD PTR [rdi+2944], xmm6
	vpsrldq xmm8, xmm7, 8
	vmovdqu xmm9, XMMWORD PTR [rdi+2736]
	vpsubq ymm7, ymm7, ymm8
	vpsubq ymm7, ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	vmovdqu XMMWORD PTR [rdi+2976], xmm7
	call {vg_p384_sqr4_ifma}
	vpermq ymm8, ymm0, 69
	vpermq ymm9, ymm0, 255
	vpsllq ymm0, ymm0, 3
	vpbroadcastq ymm10, QWORD PTR [rdi+3032]
	vpsubq ymm9, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vpbroadcastq ymm11, QWORD PTR [rdi+2512]
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm11, ymm9, ymm11
	vpaddq xmm9, xmm9, xmm9
	vpsllq ymm11, ymm11, 2
	vmovdqu xmm10, XMMWORD PTR [rdi+2768]
	vpaddq ymm9, ymm9, ymm10
	vpaddq ymm11, ymm11, ymm9
	vpblendd ymm0, ymm11, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm8, ymm1, 69
	vpermq ymm9, ymm1, 255
	vpsllq ymm1, ymm1, 3
	vpbroadcastq ymm10, QWORD PTR [rdi+3064]
	vpsubq ymm9, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vpbroadcastq ymm11, QWORD PTR [rdi+2544]
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm11, ymm9, ymm11
	vpaddq xmm9, xmm9, xmm9
	vpsllq ymm11, ymm11, 2
	vmovdqu xmm10, XMMWORD PTR [rdi+2800]
	vpaddq ymm9, ymm9, ymm10
	vpaddq ymm11, ymm11, ymm9
	vpblendd ymm1, ymm11, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm8, ymm2, 69
	vpermq ymm9, ymm2, 255
	vpsllq ymm2, ymm2, 3
	vpbroadcastq ymm10, QWORD PTR [rdi+3096]
	vpsubq ymm9, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vpbroadcastq ymm11, QWORD PTR [rdi+2576]
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm11, ymm9, ymm11
	vpaddq xmm9, xmm9, xmm9
	vpsllq ymm11, ymm11, 2
	vmovdqu xmm10, XMMWORD PTR [rdi+2832]
	vpaddq ymm9, ymm9, ymm10
	vpaddq ymm11, ymm11, ymm9
	vpblendd ymm2, ymm11, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm8, ymm3, 69
	vpermq ymm9, ymm3, 255
	vpsllq ymm3, ymm3, 3
	vpbroadcastq ymm10, QWORD PTR [rdi+3128]
	vpsubq ymm9, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vpbroadcastq ymm11, QWORD PTR [rdi+2608]
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm11, ymm9, ymm11
	vpaddq xmm9, xmm9, xmm9
	vpsllq ymm11, ymm11, 2
	vmovdqu xmm10, XMMWORD PTR [rdi+2864]
	vpaddq ymm9, ymm9, ymm10
	vpaddq ymm11, ymm11, ymm9
	vpblendd ymm3, ymm11, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm8, ymm4, 69
	vpermq ymm9, ymm4, 255
	vpsllq ymm4, ymm4, 3
	vpbroadcastq ymm10, QWORD PTR [rdi+3160]
	vpsubq ymm9, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vpbroadcastq ymm11, QWORD PTR [rdi+2640]
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm11, ymm9, ymm11
	vpaddq xmm9, xmm9, xmm9
	vpsllq ymm11, ymm11, 2
	vmovdqu xmm10, XMMWORD PTR [rdi+2896]
	vpaddq ymm9, ymm9, ymm10
	vpaddq ymm11, ymm11, ymm9
	vpblendd ymm4, ymm11, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm8, ymm5, 69
	vpermq ymm9, ymm5, 255
	vpsllq ymm5, ymm5, 3
	vpbroadcastq ymm10, QWORD PTR [rdi+3192]
	vpsubq ymm9, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vpbroadcastq ymm11, QWORD PTR [rdi+2672]
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm11, ymm9, ymm11
	vpaddq xmm9, xmm9, xmm9
	vpsllq ymm11, ymm11, 2
	vmovdqu xmm10, XMMWORD PTR [rdi+2928]
	vpaddq ymm9, ymm9, ymm10
	vpaddq ymm11, ymm11, ymm9
	vpblendd ymm5, ymm11, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm8, ymm6, 69
	vpermq ymm9, ymm6, 255
	vpsllq ymm6, ymm6, 3
	vpbroadcastq ymm10, QWORD PTR [rdi+3224]
	vpsubq ymm9, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vpbroadcastq ymm11, QWORD PTR [rdi+2704]
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm11, ymm9, ymm11
	vpaddq xmm9, xmm9, xmm9
	vpsllq ymm11, ymm11, 2
	vmovdqu xmm10, XMMWORD PTR [rdi+2960]
	vpaddq ymm9, ymm9, ymm10
	vpaddq ymm11, ymm11, ymm9
	vpblendd ymm6, ymm11, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm8, ymm7, 69
	vpermq ymm9, ymm7, 255
	vpsllq ymm7, ymm7, 3
	vpbroadcastq ymm10, QWORD PTR [rdi+3256]
	vpsubq ymm9, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vpbroadcastq ymm11, QWORD PTR [rdi+2736]
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm11, ymm9, ymm11
	vpaddq xmm9, xmm9, xmm9
	vpsllq ymm11, ymm11, 2
	vmovdqu xmm10, XMMWORD PTR [rdi+2992]
	vpaddq ymm9, ymm9, ymm10
	vpaddq ymm11, ymm11, ymm9
	vpblendd ymm7, ymm11, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	call {vg_p384_sqr4_ifma}
	vmovdqu ymm11, YMMWORD PTR [r10+32]
	vpsrlq ymm10, ymm11, 61
	vpblendd ymm11, ymm11, ymm10, 240
	vpshufd ymm8, ymm0, 78
	vmovdqu xmm9, XMMWORD PTR [rdi+3024]
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vpsubq ymm0, ymm0, ymm8
	vpsllvq ymm8, ymm0, ymm11
	vmovq xmm10, QWORD PTR [rdi+2752]
	vpsubq ymm0, ymm0, ymm9
	vmovdqu XMMWORD PTR [rdi+2496], xmm10
	vpaddq ymm0, ymm0, ymm8
	vmovdqu YMMWORD PTR [rdi+2752], ymm0
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm10
	vpshufd ymm8, ymm1, 78
	vmovdqu xmm9, XMMWORD PTR [rdi+3056]
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vpsubq ymm1, ymm1, ymm8
	vpsllvq ymm8, ymm1, ymm11
	vmovq xmm10, QWORD PTR [rdi+2784]
	vpsubq ymm1, ymm1, ymm9
	vmovdqu XMMWORD PTR [rdi+2528], xmm10
	vpaddq ymm1, ymm1, ymm8
	vmovdqu YMMWORD PTR [rdi+2784], ymm1
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm10
	vpshufd ymm8, ymm2, 78
	vmovdqu xmm9, XMMWORD PTR [rdi+3088]
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vpsubq ymm2, ymm2, ymm8
	vpsllvq ymm8, ymm2, ymm11
	vmovq xmm10, QWORD PTR [rdi+2816]
	vpsubq ymm2, ymm2, ymm9
	vmovdqu XMMWORD PTR [rdi+2560], xmm10
	vpaddq ymm2, ymm2, ymm8
	vmovdqu YMMWORD PTR [rdi+2816], ymm2
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm10
	vpshufd ymm8, ymm3, 78
	vmovdqu xmm9, XMMWORD PTR [rdi+3120]
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vpsubq ymm3, ymm3, ymm8
	vpsllvq ymm8, ymm3, ymm11
	vmovq xmm10, QWORD PTR [rdi+2848]
	vpsubq ymm3, ymm3, ymm9
	vmovdqu XMMWORD PTR [rdi+2592], xmm10
	vpaddq ymm3, ymm3, ymm8
	vmovdqu YMMWORD PTR [rdi+2848], ymm3
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm10
	vpshufd ymm8, ymm4, 78
	vmovdqu xmm9, XMMWORD PTR [rdi+3152]
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vpsubq ymm4, ymm4, ymm8
	vpsllvq ymm8, ymm4, ymm11
	vmovq xmm10, QWORD PTR [rdi+2880]
	vpsubq ymm4, ymm4, ymm9
	vmovdqu XMMWORD PTR [rdi+2624], xmm10
	vpaddq ymm4, ymm4, ymm8
	vmovdqu YMMWORD PTR [rdi+2880], ymm4
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm10
	vpshufd ymm8, ymm5, 78
	vmovdqu xmm9, XMMWORD PTR [rdi+3184]
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vpsubq ymm5, ymm5, ymm8
	vpsllvq ymm8, ymm5, ymm11
	vmovq xmm10, QWORD PTR [rdi+2912]
	vpsubq ymm5, ymm5, ymm9
	vmovdqu XMMWORD PTR [rdi+2656], xmm10
	vpaddq ymm5, ymm5, ymm8
	vmovdqu YMMWORD PTR [rdi+2912], ymm5
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm10
	vpshufd ymm8, ymm6, 78
	vmovdqu xmm9, XMMWORD PTR [rdi+3216]
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vpsubq ymm6, ymm6, ymm8
	vpsllvq ymm8, ymm6, ymm11
	vmovq xmm10, QWORD PTR [rdi+2944]
	vpsubq ymm6, ymm6, ymm9
	vmovdqu XMMWORD PTR [rdi+2688], xmm10
	vpaddq ymm6, ymm6, ymm8
	vmovdqu YMMWORD PTR [rdi+2944], ymm6
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm10
	vpshufd ymm8, ymm7, 78
	vmovdqu xmm9, XMMWORD PTR [rdi+3248]
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vpsubq ymm7, ymm7, ymm8
	vpsllvq ymm8, ymm7, ymm11
	vmovq xmm10, QWORD PTR [rdi+2976]
	vpsubq ymm7, ymm7, ymm9
	vmovdqu XMMWORD PTR [rdi+2720], xmm10
	vpaddq ymm7, ymm7, ymm8
	vmovdqu YMMWORD PTR [rdi+2976], ymm7
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm10
	ret
	.cfi_endproc
	.p2align 6
