// The functions of `src/internal/vg_p384_table_add_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_add_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 85
	vpermq ymm10, ymm0, 170
	vpermq ymm11, ymm0, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm0, ymm0, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2496]
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm0, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2752]
	vpblendd ymm0, ymm0, ymm13, 3
	vpblendd ymm0, ymm0, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3008], ymm12
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 85
	vpermq ymm10, ymm1, 170
	vpermq ymm11, ymm1, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm1, ymm1, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2528]
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm1, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2784]
	vpblendd ymm1, ymm1, ymm13, 3
	vpblendd ymm1, ymm1, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3040], ymm12
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 85
	vpermq ymm10, ymm2, 170
	vpermq ymm11, ymm2, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm2, ymm2, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2560]
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm2, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2816]
	vpblendd ymm2, ymm2, ymm13, 3
	vpblendd ymm2, ymm2, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3072], ymm12
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 85
	vpermq ymm10, ymm3, 170
	vpermq ymm11, ymm3, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm3, ymm3, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2592]
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm3, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2848]
	vpblendd ymm3, ymm3, ymm13, 3
	vpblendd ymm3, ymm3, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3104], ymm12
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 85
	vpermq ymm10, ymm4, 170
	vpermq ymm11, ymm4, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm4, ymm4, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2624]
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm4, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2880]
	vpblendd ymm4, ymm4, ymm13, 3
	vpblendd ymm4, ymm4, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3136], ymm12
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 85
	vpermq ymm10, ymm5, 170
	vpermq ymm11, ymm5, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm5, ymm5, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2656]
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm5, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2912]
	vpblendd ymm5, ymm5, ymm13, 3
	vpblendd ymm5, ymm5, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3168], ymm12
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 85
	vpermq ymm10, ymm6, 170
	vpermq ymm11, ymm6, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm6, ymm6, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2688]
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm6, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2944]
	vpblendd ymm6, ymm6, ymm13, 3
	vpblendd ymm6, ymm6, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3200], ymm12
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 85
	vpermq ymm10, ymm7, 170
	vpermq ymm11, ymm7, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm7, ymm7, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2720]
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	vpermq ymm7, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2976]
	vpblendd ymm7, ymm7, ymm13, 3
	vpblendd ymm7, ymm7, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3232], ymm12
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 0
	vpermq ymm10, ymm0, 85
	vpermq ymm8, ymm0, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3008]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3008], ymm12
	vmovdqu ymm0, YMMWORD PTR [rdi+2496]
	vpblendd ymm0, ymm0, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm12, ymm0, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2752], ymm9
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 0
	vpermq ymm10, ymm1, 85
	vpermq ymm8, ymm1, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3040]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3040], ymm12
	vmovdqu ymm1, YMMWORD PTR [rdi+2528]
	vpblendd ymm1, ymm1, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm12, ymm1, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2784], ymm9
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 0
	vpermq ymm10, ymm2, 85
	vpermq ymm8, ymm2, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3072]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3072], ymm12
	vmovdqu ymm2, YMMWORD PTR [rdi+2560]
	vpblendd ymm2, ymm2, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm12, ymm2, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2816], ymm9
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 0
	vpermq ymm10, ymm3, 85
	vpermq ymm8, ymm3, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3104]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3104], ymm12
	vmovdqu ymm3, YMMWORD PTR [rdi+2592]
	vpblendd ymm3, ymm3, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm12, ymm3, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2848], ymm9
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 0
	vpermq ymm10, ymm4, 85
	vpermq ymm8, ymm4, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3136]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3136], ymm12
	vmovdqu ymm4, YMMWORD PTR [rdi+2624]
	vpblendd ymm4, ymm4, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm12, ymm4, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2880], ymm9
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 0
	vpermq ymm10, ymm5, 85
	vpermq ymm8, ymm5, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3168]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3168], ymm12
	vmovdqu ymm5, YMMWORD PTR [rdi+2656]
	vpblendd ymm5, ymm5, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm12, ymm5, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2912], ymm9
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 0
	vpermq ymm10, ymm6, 85
	vpermq ymm8, ymm6, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3200]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3200], ymm12
	vmovdqu ymm6, YMMWORD PTR [rdi+2688]
	vpblendd ymm6, ymm6, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm12, ymm6, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2944], ymm9
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 0
	vpermq ymm10, ymm7, 85
	vpermq ymm8, ymm7, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3232]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3232], ymm12
	vmovdqu ymm7, YMMWORD PTR [rdi+2720]
	vpblendd ymm7, ymm7, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	vpermq ymm12, ymm7, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2976], ymm9
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	ret
	.cfi_endproc
	.p2align 6
