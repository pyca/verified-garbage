// The functions of `src/internal/vg_p384_table_add_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_add_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+128]
	vpermq ymm16, ymm0, 85
	vpermq ymm17, ymm0, 170
	vpermq ymm18, ymm0, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm8, ymm16, ymm18
	vpternlogq ymm0, ymm8, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2496]
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm0, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2752]
	vpternlogq ymm0, ymm20, ymm29, 216
	vpternlogq ymm0, ymm8, ymm30, 216
	vpternlogq ymm8, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm19
	vpermq ymm16, ymm1, 85
	vpermq ymm17, ymm1, 170
	vpermq ymm18, ymm1, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm9, ymm16, ymm18
	vpternlogq ymm1, ymm9, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2528]
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm1, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2784]
	vpternlogq ymm1, ymm20, ymm29, 216
	vpternlogq ymm1, ymm9, ymm30, 216
	vpternlogq ymm9, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm19
	vpermq ymm16, ymm2, 85
	vpermq ymm17, ymm2, 170
	vpermq ymm18, ymm2, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm10, ymm16, ymm18
	vpternlogq ymm2, ymm10, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2560]
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm2, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2816]
	vpternlogq ymm2, ymm20, ymm29, 216
	vpternlogq ymm2, ymm10, ymm30, 216
	vpternlogq ymm10, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm19
	vpermq ymm16, ymm3, 85
	vpermq ymm17, ymm3, 170
	vpermq ymm18, ymm3, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm11, ymm16, ymm18
	vpternlogq ymm3, ymm11, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm3, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2848]
	vpternlogq ymm3, ymm20, ymm29, 216
	vpternlogq ymm3, ymm11, ymm30, 216
	vpternlogq ymm11, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm19
	vpermq ymm16, ymm4, 85
	vpermq ymm17, ymm4, 170
	vpermq ymm18, ymm4, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm12, ymm16, ymm18
	vpternlogq ymm4, ymm12, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2624]
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm4, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2880]
	vpternlogq ymm4, ymm20, ymm29, 216
	vpternlogq ymm4, ymm12, ymm30, 216
	vpternlogq ymm12, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm19
	vpermq ymm16, ymm5, 85
	vpermq ymm17, ymm5, 170
	vpermq ymm18, ymm5, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm13, ymm16, ymm18
	vpternlogq ymm5, ymm13, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2656]
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm5, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2912]
	vpternlogq ymm5, ymm20, ymm29, 216
	vpternlogq ymm5, ymm13, ymm30, 216
	vpternlogq ymm13, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm19
	vpermq ymm16, ymm6, 85
	vpermq ymm17, ymm6, 170
	vpermq ymm18, ymm6, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm14, ymm16, ymm18
	vpternlogq ymm6, ymm14, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2688]
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm6, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2944]
	vpternlogq ymm6, ymm20, ymm29, 216
	vpternlogq ymm6, ymm14, ymm30, 216
	vpternlogq ymm14, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm19
	vpermq ymm16, ymm7, 85
	vpermq ymm17, ymm7, 170
	vpermq ymm18, ymm7, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm15, ymm16, ymm18
	vpternlogq ymm7, ymm15, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2720]
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	vpermq ymm7, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2976]
	vpternlogq ymm7, ymm20, ymm29, 216
	vpternlogq ymm7, ymm15, ymm30, 216
	vpternlogq ymm15, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm19
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+152]
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vpermq ymm16, ymm0, 0
	vpermq ymm17, ymm0, 85
	vpermq ymm8, ymm0, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3008]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm19
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
	vpternlogq ymm0, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm19, ymm0, 170
	vpternlogq ymm8, ymm18, ymm29, 216
	vpternlogq ymm8, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm16
	vpermq ymm16, ymm1, 0
	vpermq ymm17, ymm1, 85
	vpermq ymm9, ymm1, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3040]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm19
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
	vpternlogq ymm1, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm19, ymm1, 170
	vpternlogq ymm9, ymm18, ymm29, 216
	vpternlogq ymm9, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm16
	vpermq ymm16, ymm2, 0
	vpermq ymm17, ymm2, 85
	vpermq ymm10, ymm2, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3072]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm19
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
	vpternlogq ymm2, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm19, ymm2, 170
	vpternlogq ymm10, ymm18, ymm29, 216
	vpternlogq ymm10, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm16
	vpermq ymm16, ymm3, 0
	vpermq ymm17, ymm3, 85
	vpermq ymm11, ymm3, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3104]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm19
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
	vpternlogq ymm3, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm19, ymm3, 170
	vpternlogq ymm11, ymm18, ymm29, 216
	vpternlogq ymm11, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm16
	vpermq ymm16, ymm4, 0
	vpermq ymm17, ymm4, 85
	vpermq ymm12, ymm4, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3136]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm19
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
	vpternlogq ymm4, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm19, ymm4, 170
	vpternlogq ymm12, ymm18, ymm29, 216
	vpternlogq ymm12, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm16
	vpermq ymm16, ymm5, 0
	vpermq ymm17, ymm5, 85
	vpermq ymm13, ymm5, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3168]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm19
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
	vpternlogq ymm5, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm19, ymm5, 170
	vpternlogq ymm13, ymm18, ymm29, 216
	vpternlogq ymm13, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm16
	vpermq ymm16, ymm6, 0
	vpermq ymm17, ymm6, 85
	vpermq ymm14, ymm6, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3200]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm19
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
	vpternlogq ymm6, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm19, ymm6, 170
	vpternlogq ymm14, ymm18, ymm29, 216
	vpternlogq ymm14, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm16
	vpermq ymm16, ymm7, 0
	vpermq ymm17, ymm7, 85
	vpermq ymm15, ymm7, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3232]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm19
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
	vpternlogq ymm7, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	vpermq ymm19, ymm7, 170
	vpternlogq ymm15, ymm18, ymm29, 216
	vpternlogq ymm15, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm16
	ret
	.cfi_endproc
	.p2align 6
