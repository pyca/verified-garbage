// The functions of `src/internal/vg_p384_table_double_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_double_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2240]
	vpermq ymm10, ymm0, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm0, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+3008], ymm10
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2272]
	vpermq ymm10, ymm1, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm1, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm1, ymm12
	vmovdqu YMMWORD PTR [rdi+3040], ymm10
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2304]
	vpermq ymm10, ymm2, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm2, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm2, ymm12
	vmovdqu YMMWORD PTR [rdi+3072], ymm10
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2336]
	vpermq ymm10, ymm3, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm3, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm3, ymm12
	vmovdqu YMMWORD PTR [rdi+3104], ymm10
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2368]
	vpermq ymm10, ymm4, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm4, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm4, ymm12
	vmovdqu YMMWORD PTR [rdi+3136], ymm10
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2400]
	vpermq ymm10, ymm5, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm5, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm5, ymm12
	vmovdqu YMMWORD PTR [rdi+3168], ymm10
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2432]
	vpermq ymm10, ymm6, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm6, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+3200], ymm10
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2464]
	vpermq ymm10, ymm7, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm7, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm7, ymm12
	vmovdqu YMMWORD PTR [rdi+3232], ymm10
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm0, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm0, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3008]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm0, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2496], ymm13
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm1, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm1, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3040]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm1, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2528], ymm13
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm2, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm2, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3072]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm2, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2560], ymm13
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm3, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm3, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3104]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm3, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2592], ymm13
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm4, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm4, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3136]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm4, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2624], ymm13
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm5, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm5, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3168]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm5, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2656], ymm13
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm6, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm6, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3200]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm6, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2688], ymm13
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm7, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm7, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3232]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm7, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2720], ymm13
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vpermq ymm10, ymm0, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2752], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2240]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm0, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2496], ymm9
	vmovdqa ymm0, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vpermq ymm10, ymm1, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2784], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2272]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm1, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2528], ymm9
	vmovdqa ymm1, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vpermq ymm10, ymm2, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2816], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2304]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm2, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2560], ymm9
	vmovdqa ymm2, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vpermq ymm10, ymm3, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2848], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2336]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm3, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2592], ymm9
	vmovdqa ymm3, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vpermq ymm10, ymm4, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2880], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2368]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm4, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2624], ymm9
	vmovdqa ymm4, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vpermq ymm10, ymm5, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2912], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2400]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm5, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2656], ymm9
	vmovdqa ymm5, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vpermq ymm10, ymm6, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2944], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2432]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm6, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2688], ymm9
	vmovdqa ymm6, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vpermq ymm10, ymm7, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2976], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2464]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm7, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2720], ymm9
	vmovdqa ymm7, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	ret
	.cfi_endproc
	.p2align 6
