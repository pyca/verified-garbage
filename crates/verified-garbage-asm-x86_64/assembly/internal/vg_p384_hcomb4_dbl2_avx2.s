// The functions of `src/internal/vg_p384_hcomb4_dbl2_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_hcomb4_dbl2_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vmovdqu ymm10, YMMWORD PTR [rdi+2752]
	vpermq ymm9, ymm9, 136
	vpermq ymm10, ymm10, 136
	vpblendd ymm9, ymm9, ymm10, 240
	vpaddq ymm10, ymm9, ymm9
	vmovdqa ymm0, ymm9
	vpblendd ymm0, ymm0, ymm10, 204
	vpbroadcastq ymm8, QWORD PTR [rdi+5120]
	vpblendd ymm8, ymm8, ymm10, 204
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vmovdqu ymm10, YMMWORD PTR [rdi+2784]
	vpermq ymm9, ymm9, 136
	vpermq ymm10, ymm10, 136
	vpblendd ymm9, ymm9, ymm10, 240
	vpaddq ymm10, ymm9, ymm9
	vmovdqa ymm1, ymm9
	vpblendd ymm1, ymm1, ymm10, 204
	vpbroadcastq ymm8, QWORD PTR [rdi+5152]
	vpblendd ymm8, ymm8, ymm10, 204
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vmovdqu ymm10, YMMWORD PTR [rdi+2816]
	vpermq ymm9, ymm9, 136
	vpermq ymm10, ymm10, 136
	vpblendd ymm9, ymm9, ymm10, 240
	vpaddq ymm10, ymm9, ymm9
	vmovdqa ymm2, ymm9
	vpblendd ymm2, ymm2, ymm10, 204
	vpbroadcastq ymm8, QWORD PTR [rdi+5184]
	vpblendd ymm8, ymm8, ymm10, 204
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vmovdqu ymm10, YMMWORD PTR [rdi+2848]
	vpermq ymm9, ymm9, 136
	vpermq ymm10, ymm10, 136
	vpblendd ymm9, ymm9, ymm10, 240
	vpaddq ymm10, ymm9, ymm9
	vmovdqa ymm3, ymm9
	vpblendd ymm3, ymm3, ymm10, 204
	vpbroadcastq ymm8, QWORD PTR [rdi+5216]
	vpblendd ymm8, ymm8, ymm10, 204
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vmovdqu ymm10, YMMWORD PTR [rdi+2880]
	vpermq ymm9, ymm9, 136
	vpermq ymm10, ymm10, 136
	vpblendd ymm9, ymm9, ymm10, 240
	vpaddq ymm10, ymm9, ymm9
	vmovdqa ymm4, ymm9
	vpblendd ymm4, ymm4, ymm10, 204
	vpbroadcastq ymm8, QWORD PTR [rdi+5248]
	vpblendd ymm8, ymm8, ymm10, 204
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vmovdqu ymm10, YMMWORD PTR [rdi+2912]
	vpermq ymm9, ymm9, 136
	vpermq ymm10, ymm10, 136
	vpblendd ymm9, ymm9, ymm10, 240
	vpaddq ymm10, ymm9, ymm9
	vmovdqa ymm5, ymm9
	vpblendd ymm5, ymm5, ymm10, 204
	vpbroadcastq ymm8, QWORD PTR [rdi+5280]
	vpblendd ymm8, ymm8, ymm10, 204
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vmovdqu ymm10, YMMWORD PTR [rdi+2944]
	vpermq ymm9, ymm9, 136
	vpermq ymm10, ymm10, 136
	vpblendd ymm9, ymm9, ymm10, 240
	vpaddq ymm10, ymm9, ymm9
	vmovdqa ymm6, ymm9
	vpblendd ymm6, ymm6, ymm10, 204
	vpbroadcastq ymm8, QWORD PTR [rdi+5312]
	vpblendd ymm8, ymm8, ymm10, 204
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vmovdqu ymm10, YMMWORD PTR [rdi+2976]
	vpermq ymm9, ymm9, 136
	vpermq ymm10, ymm10, 136
	vpblendd ymm9, ymm9, ymm10, 240
	vpaddq ymm10, ymm9, ymm9
	vmovdqa ymm7, ymm9
	vpblendd ymm7, ymm7, ymm10, 204
	vpbroadcastq ymm8, QWORD PTR [rdi+5344]
	vpblendd ymm8, ymm8, ymm10, 204
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4n_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+4096], ymm0
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vpermq ymm10, ymm0, 0
	vpermq ymm8, ymm0, 85
	vpermq ymm0, ymm9, 255
	vpsubq ymm11, ymm0, ymm10
	vpaddq ymm10, ymm10, ymm0
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm0, ymm0, ymm11, 3
	vpblendd ymm0, ymm0, ymm12, 48
	vpblendd ymm0, ymm0, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu YMMWORD PTR [rdi+4128], ymm1
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vpermq ymm10, ymm1, 0
	vpermq ymm8, ymm1, 85
	vpermq ymm1, ymm9, 255
	vpsubq ymm11, ymm1, ymm10
	vpaddq ymm10, ymm10, ymm1
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm1, ymm1, ymm11, 3
	vpblendd ymm1, ymm1, ymm12, 48
	vpblendd ymm1, ymm1, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu YMMWORD PTR [rdi+4160], ymm2
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vpermq ymm10, ymm2, 0
	vpermq ymm8, ymm2, 85
	vpermq ymm2, ymm9, 255
	vpsubq ymm11, ymm2, ymm10
	vpaddq ymm10, ymm10, ymm2
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm2, ymm2, ymm11, 3
	vpblendd ymm2, ymm2, ymm12, 48
	vpblendd ymm2, ymm2, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu YMMWORD PTR [rdi+4192], ymm3
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vpermq ymm10, ymm3, 0
	vpermq ymm8, ymm3, 85
	vpermq ymm3, ymm9, 255
	vpsubq ymm11, ymm3, ymm10
	vpaddq ymm10, ymm10, ymm3
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm3, ymm3, ymm11, 3
	vpblendd ymm3, ymm3, ymm12, 48
	vpblendd ymm3, ymm3, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu YMMWORD PTR [rdi+4224], ymm4
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vpermq ymm10, ymm4, 0
	vpermq ymm8, ymm4, 85
	vpermq ymm4, ymm9, 255
	vpsubq ymm11, ymm4, ymm10
	vpaddq ymm10, ymm10, ymm4
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm4, ymm4, ymm11, 3
	vpblendd ymm4, ymm4, ymm12, 48
	vpblendd ymm4, ymm4, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu YMMWORD PTR [rdi+4256], ymm5
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vpermq ymm10, ymm5, 0
	vpermq ymm8, ymm5, 85
	vpermq ymm5, ymm9, 255
	vpsubq ymm11, ymm5, ymm10
	vpaddq ymm10, ymm10, ymm5
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm5, ymm5, ymm11, 3
	vpblendd ymm5, ymm5, ymm12, 48
	vpblendd ymm5, ymm5, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu YMMWORD PTR [rdi+4288], ymm6
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vpermq ymm10, ymm6, 0
	vpermq ymm8, ymm6, 85
	vpermq ymm6, ymm9, 255
	vpsubq ymm11, ymm6, ymm10
	vpaddq ymm10, ymm10, ymm6
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm6, ymm6, ymm11, 3
	vpblendd ymm6, ymm6, ymm12, 48
	vpblendd ymm6, ymm6, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu YMMWORD PTR [rdi+4320], ymm7
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vpermq ymm10, ymm7, 0
	vpermq ymm8, ymm7, 85
	vpermq ymm7, ymm9, 255
	vpsubq ymm11, ymm7, ymm10
	vpaddq ymm10, ymm10, ymm7
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm7, ymm7, ymm11, 3
	vpblendd ymm7, ymm7, ymm12, 48
	vpblendd ymm7, ymm7, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4n_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+4352], ymm0
	vmovdqu ymm14, YMMWORD PTR [rdi+4096]
	vpermq ymm14, ymm14, 238
	vmovdqu ymm9, YMMWORD PTR [rdi+2752]
	vpermq ymm10, ymm14, 0
	vpermq ymm8, ymm14, 85
	vpermq ymm0, ymm9, 255
	vpsubq ymm11, ymm0, ymm10
	vpaddq ymm10, ymm10, ymm0
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm0, ymm0, ymm11, 3
	vpblendd ymm0, ymm0, ymm12, 48
	vpblendd ymm0, ymm0, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu YMMWORD PTR [rdi+4384], ymm1
	vmovdqu ymm14, YMMWORD PTR [rdi+4128]
	vpermq ymm14, ymm14, 238
	vmovdqu ymm9, YMMWORD PTR [rdi+2784]
	vpermq ymm10, ymm14, 0
	vpermq ymm8, ymm14, 85
	vpermq ymm1, ymm9, 255
	vpsubq ymm11, ymm1, ymm10
	vpaddq ymm10, ymm10, ymm1
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm1, ymm1, ymm11, 3
	vpblendd ymm1, ymm1, ymm12, 48
	vpblendd ymm1, ymm1, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu YMMWORD PTR [rdi+4416], ymm2
	vmovdqu ymm14, YMMWORD PTR [rdi+4160]
	vpermq ymm14, ymm14, 238
	vmovdqu ymm9, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm14, 0
	vpermq ymm8, ymm14, 85
	vpermq ymm2, ymm9, 255
	vpsubq ymm11, ymm2, ymm10
	vpaddq ymm10, ymm10, ymm2
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm2, ymm2, ymm11, 3
	vpblendd ymm2, ymm2, ymm12, 48
	vpblendd ymm2, ymm2, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu YMMWORD PTR [rdi+4448], ymm3
	vmovdqu ymm14, YMMWORD PTR [rdi+4192]
	vpermq ymm14, ymm14, 238
	vmovdqu ymm9, YMMWORD PTR [rdi+2848]
	vpermq ymm10, ymm14, 0
	vpermq ymm8, ymm14, 85
	vpermq ymm3, ymm9, 255
	vpsubq ymm11, ymm3, ymm10
	vpaddq ymm10, ymm10, ymm3
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm3, ymm3, ymm11, 3
	vpblendd ymm3, ymm3, ymm12, 48
	vpblendd ymm3, ymm3, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu YMMWORD PTR [rdi+4480], ymm4
	vmovdqu ymm14, YMMWORD PTR [rdi+4224]
	vpermq ymm14, ymm14, 238
	vmovdqu ymm9, YMMWORD PTR [rdi+2880]
	vpermq ymm10, ymm14, 0
	vpermq ymm8, ymm14, 85
	vpermq ymm4, ymm9, 255
	vpsubq ymm11, ymm4, ymm10
	vpaddq ymm10, ymm10, ymm4
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm4, ymm4, ymm11, 3
	vpblendd ymm4, ymm4, ymm12, 48
	vpblendd ymm4, ymm4, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu YMMWORD PTR [rdi+4512], ymm5
	vmovdqu ymm14, YMMWORD PTR [rdi+4256]
	vpermq ymm14, ymm14, 238
	vmovdqu ymm9, YMMWORD PTR [rdi+2912]
	vpermq ymm10, ymm14, 0
	vpermq ymm8, ymm14, 85
	vpermq ymm5, ymm9, 255
	vpsubq ymm11, ymm5, ymm10
	vpaddq ymm10, ymm10, ymm5
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm5, ymm5, ymm11, 3
	vpblendd ymm5, ymm5, ymm12, 48
	vpblendd ymm5, ymm5, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu YMMWORD PTR [rdi+4544], ymm6
	vmovdqu ymm14, YMMWORD PTR [rdi+4288]
	vpermq ymm14, ymm14, 238
	vmovdqu ymm9, YMMWORD PTR [rdi+2944]
	vpermq ymm10, ymm14, 0
	vpermq ymm8, ymm14, 85
	vpermq ymm6, ymm9, 255
	vpsubq ymm11, ymm6, ymm10
	vpaddq ymm10, ymm10, ymm6
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm6, ymm6, ymm11, 3
	vpblendd ymm6, ymm6, ymm12, 48
	vpblendd ymm6, ymm6, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu YMMWORD PTR [rdi+4576], ymm7
	vmovdqu ymm14, YMMWORD PTR [rdi+4320]
	vpermq ymm14, ymm14, 238
	vmovdqu ymm9, YMMWORD PTR [rdi+2976]
	vpermq ymm10, ymm14, 0
	vpermq ymm8, ymm14, 85
	vpermq ymm7, ymm9, 255
	vpsubq ymm11, ymm7, ymm10
	vpaddq ymm10, ymm10, ymm7
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm7, ymm7, ymm11, 3
	vpblendd ymm7, ymm7, ymm12, 48
	vpblendd ymm7, ymm7, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4n_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+4608], ymm0
	vmovdqu ymm9, YMMWORD PTR [rdi+4352]
	vpaddq ymm10, ymm9, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm11, ymm0, ymm0
	vpaddq ymm11, ymm11, ymm0
	vpermq ymm10, ymm10, 0
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vmovdqu YMMWORD PTR [rdi+2240], ymm10
	vpermq ymm12, ymm9, 170
	vpermq ymm13, ymm0, 170
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm0, ymm10
	vpblendd ymm0, ymm0, ymm12, 240
	vmovdqu ymm12, YMMWORD PTR [rdi+2496]
	vpermq ymm12, ymm12, 85
	vmovdqu ymm13, YMMWORD PTR [rdi+2752]
	vpermq ymm13, ymm13, 85
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm12, 240
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu YMMWORD PTR [rdi+4640], ymm1
	vmovdqu ymm9, YMMWORD PTR [rdi+4384]
	vpaddq ymm10, ymm9, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm11, ymm1, ymm1
	vpaddq ymm11, ymm11, ymm1
	vpermq ymm10, ymm10, 0
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vmovdqu YMMWORD PTR [rdi+2272], ymm10
	vpermq ymm12, ymm9, 170
	vpermq ymm13, ymm1, 170
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm1, ymm10
	vpblendd ymm1, ymm1, ymm12, 240
	vmovdqu ymm12, YMMWORD PTR [rdi+2528]
	vpermq ymm12, ymm12, 85
	vmovdqu ymm13, YMMWORD PTR [rdi+2784]
	vpermq ymm13, ymm13, 85
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm12, 240
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu YMMWORD PTR [rdi+4672], ymm2
	vmovdqu ymm9, YMMWORD PTR [rdi+4416]
	vpaddq ymm10, ymm9, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm11, ymm2, ymm2
	vpaddq ymm11, ymm11, ymm2
	vpermq ymm10, ymm10, 0
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vmovdqu YMMWORD PTR [rdi+2304], ymm10
	vpermq ymm12, ymm9, 170
	vpermq ymm13, ymm2, 170
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm2, ymm10
	vpblendd ymm2, ymm2, ymm12, 240
	vmovdqu ymm12, YMMWORD PTR [rdi+2560]
	vpermq ymm12, ymm12, 85
	vmovdqu ymm13, YMMWORD PTR [rdi+2816]
	vpermq ymm13, ymm13, 85
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm12, 240
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu YMMWORD PTR [rdi+4704], ymm3
	vmovdqu ymm9, YMMWORD PTR [rdi+4448]
	vpaddq ymm10, ymm9, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm11, ymm3, ymm3
	vpaddq ymm11, ymm11, ymm3
	vpermq ymm10, ymm10, 0
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vmovdqu YMMWORD PTR [rdi+2336], ymm10
	vpermq ymm12, ymm9, 170
	vpermq ymm13, ymm3, 170
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm3, ymm10
	vpblendd ymm3, ymm3, ymm12, 240
	vmovdqu ymm12, YMMWORD PTR [rdi+2592]
	vpermq ymm12, ymm12, 85
	vmovdqu ymm13, YMMWORD PTR [rdi+2848]
	vpermq ymm13, ymm13, 85
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm12, 240
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu YMMWORD PTR [rdi+4736], ymm4
	vmovdqu ymm9, YMMWORD PTR [rdi+4480]
	vpaddq ymm10, ymm9, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm11, ymm4, ymm4
	vpaddq ymm11, ymm11, ymm4
	vpermq ymm10, ymm10, 0
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vmovdqu YMMWORD PTR [rdi+2368], ymm10
	vpermq ymm12, ymm9, 170
	vpermq ymm13, ymm4, 170
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm4, ymm10
	vpblendd ymm4, ymm4, ymm12, 240
	vmovdqu ymm12, YMMWORD PTR [rdi+2624]
	vpermq ymm12, ymm12, 85
	vmovdqu ymm13, YMMWORD PTR [rdi+2880]
	vpermq ymm13, ymm13, 85
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm12, 240
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu YMMWORD PTR [rdi+4768], ymm5
	vmovdqu ymm9, YMMWORD PTR [rdi+4512]
	vpaddq ymm10, ymm9, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm11, ymm5, ymm5
	vpaddq ymm11, ymm11, ymm5
	vpermq ymm10, ymm10, 0
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vmovdqu YMMWORD PTR [rdi+2400], ymm10
	vpermq ymm12, ymm9, 170
	vpermq ymm13, ymm5, 170
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm5, ymm10
	vpblendd ymm5, ymm5, ymm12, 240
	vmovdqu ymm12, YMMWORD PTR [rdi+2656]
	vpermq ymm12, ymm12, 85
	vmovdqu ymm13, YMMWORD PTR [rdi+2912]
	vpermq ymm13, ymm13, 85
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm12, 240
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu YMMWORD PTR [rdi+4800], ymm6
	vmovdqu ymm9, YMMWORD PTR [rdi+4544]
	vpaddq ymm10, ymm9, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm11, ymm6, ymm6
	vpaddq ymm11, ymm11, ymm6
	vpermq ymm10, ymm10, 0
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vmovdqu YMMWORD PTR [rdi+2432], ymm10
	vpermq ymm12, ymm9, 170
	vpermq ymm13, ymm6, 170
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm6, ymm10
	vpblendd ymm6, ymm6, ymm12, 240
	vmovdqu ymm12, YMMWORD PTR [rdi+2688]
	vpermq ymm12, ymm12, 85
	vmovdqu ymm13, YMMWORD PTR [rdi+2944]
	vpermq ymm13, ymm13, 85
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm12, 240
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu YMMWORD PTR [rdi+4832], ymm7
	vmovdqu ymm9, YMMWORD PTR [rdi+4576]
	vpaddq ymm10, ymm9, ymm9
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm11, ymm7, ymm7
	vpaddq ymm11, ymm11, ymm7
	vpermq ymm10, ymm10, 0
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vmovdqu YMMWORD PTR [rdi+2464], ymm10
	vpermq ymm12, ymm9, 170
	vpermq ymm13, ymm7, 170
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm7, ymm10
	vpblendd ymm7, ymm7, ymm12, 240
	vmovdqu ymm12, YMMWORD PTR [rdi+2720]
	vpermq ymm12, ymm12, 85
	vmovdqu ymm13, YMMWORD PTR [rdi+2976]
	vpermq ymm13, ymm13, 85
	vpblendd ymm12, ymm12, ymm13, 204
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm12, 240
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4n_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+4352]
	vmovdqu ymm10, YMMWORD PTR [rdi+4608]
	vpermq ymm11, ymm9, 85
	vpermq ymm12, ymm10, 85
	vpblendd ymm11, ymm11, ymm12, 204
	vpermq ymm12, ymm0, 68
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm11, ymm11, ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2496]
	vpermq ymm14, ymm9, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm0, 170
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 0
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2496], ymm13
	vpermq ymm8, ymm13, 170
	vmovdqu ymm13, YMMWORD PTR [rdi+2752]
	vpermq ymm14, ymm10, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm0, 255
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 85
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2752], ymm13
	vpermq ymm14, ymm13, 170
	vpblendd ymm8, ymm8, ymm14, 204
	vpblendd ymm8, ymm8, ymm11, 240
	vpermq ymm13, ymm9, 170
	vpermq ymm14, ymm10, 170
	vpblendd ymm13, ymm13, ymm14, 204
	vmovdqu ymm14, YMMWORD PTR [rdi+2240]
	vpblendd ymm13, ymm13, ymm14, 240
	vmovdqa ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+4384]
	vmovdqu ymm10, YMMWORD PTR [rdi+4640]
	vpermq ymm11, ymm9, 85
	vpermq ymm12, ymm10, 85
	vpblendd ymm11, ymm11, ymm12, 204
	vpermq ymm12, ymm1, 68
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm11, ymm11, ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2528]
	vpermq ymm14, ymm9, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm1, 170
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 0
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2528], ymm13
	vpermq ymm8, ymm13, 170
	vmovdqu ymm13, YMMWORD PTR [rdi+2784]
	vpermq ymm14, ymm10, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm1, 255
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 85
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2784], ymm13
	vpermq ymm14, ymm13, 170
	vpblendd ymm8, ymm8, ymm14, 204
	vpblendd ymm8, ymm8, ymm11, 240
	vpermq ymm13, ymm9, 170
	vpermq ymm14, ymm10, 170
	vpblendd ymm13, ymm13, ymm14, 204
	vmovdqu ymm14, YMMWORD PTR [rdi+2272]
	vpblendd ymm13, ymm13, ymm14, 240
	vmovdqa ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+4416]
	vmovdqu ymm10, YMMWORD PTR [rdi+4672]
	vpermq ymm11, ymm9, 85
	vpermq ymm12, ymm10, 85
	vpblendd ymm11, ymm11, ymm12, 204
	vpermq ymm12, ymm2, 68
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm11, ymm11, ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2560]
	vpermq ymm14, ymm9, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm2, 170
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 0
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2560], ymm13
	vpermq ymm8, ymm13, 170
	vmovdqu ymm13, YMMWORD PTR [rdi+2816]
	vpermq ymm14, ymm10, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm2, 255
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 85
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2816], ymm13
	vpermq ymm14, ymm13, 170
	vpblendd ymm8, ymm8, ymm14, 204
	vpblendd ymm8, ymm8, ymm11, 240
	vpermq ymm13, ymm9, 170
	vpermq ymm14, ymm10, 170
	vpblendd ymm13, ymm13, ymm14, 204
	vmovdqu ymm14, YMMWORD PTR [rdi+2304]
	vpblendd ymm13, ymm13, ymm14, 240
	vmovdqa ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+4448]
	vmovdqu ymm10, YMMWORD PTR [rdi+4704]
	vpermq ymm11, ymm9, 85
	vpermq ymm12, ymm10, 85
	vpblendd ymm11, ymm11, ymm12, 204
	vpermq ymm12, ymm3, 68
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm11, ymm11, ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2592]
	vpermq ymm14, ymm9, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm3, 170
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 0
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2592], ymm13
	vpermq ymm8, ymm13, 170
	vmovdqu ymm13, YMMWORD PTR [rdi+2848]
	vpermq ymm14, ymm10, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm3, 255
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 85
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2848], ymm13
	vpermq ymm14, ymm13, 170
	vpblendd ymm8, ymm8, ymm14, 204
	vpblendd ymm8, ymm8, ymm11, 240
	vpermq ymm13, ymm9, 170
	vpermq ymm14, ymm10, 170
	vpblendd ymm13, ymm13, ymm14, 204
	vmovdqu ymm14, YMMWORD PTR [rdi+2336]
	vpblendd ymm13, ymm13, ymm14, 240
	vmovdqa ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+4480]
	vmovdqu ymm10, YMMWORD PTR [rdi+4736]
	vpermq ymm11, ymm9, 85
	vpermq ymm12, ymm10, 85
	vpblendd ymm11, ymm11, ymm12, 204
	vpermq ymm12, ymm4, 68
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm11, ymm11, ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2624]
	vpermq ymm14, ymm9, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm4, 170
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 0
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2624], ymm13
	vpermq ymm8, ymm13, 170
	vmovdqu ymm13, YMMWORD PTR [rdi+2880]
	vpermq ymm14, ymm10, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm4, 255
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 85
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2880], ymm13
	vpermq ymm14, ymm13, 170
	vpblendd ymm8, ymm8, ymm14, 204
	vpblendd ymm8, ymm8, ymm11, 240
	vpermq ymm13, ymm9, 170
	vpermq ymm14, ymm10, 170
	vpblendd ymm13, ymm13, ymm14, 204
	vmovdqu ymm14, YMMWORD PTR [rdi+2368]
	vpblendd ymm13, ymm13, ymm14, 240
	vmovdqa ymm4, ymm13
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+4512]
	vmovdqu ymm10, YMMWORD PTR [rdi+4768]
	vpermq ymm11, ymm9, 85
	vpermq ymm12, ymm10, 85
	vpblendd ymm11, ymm11, ymm12, 204
	vpermq ymm12, ymm5, 68
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm11, ymm11, ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2656]
	vpermq ymm14, ymm9, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm5, 170
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 0
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2656], ymm13
	vpermq ymm8, ymm13, 170
	vmovdqu ymm13, YMMWORD PTR [rdi+2912]
	vpermq ymm14, ymm10, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm5, 255
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 85
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2912], ymm13
	vpermq ymm14, ymm13, 170
	vpblendd ymm8, ymm8, ymm14, 204
	vpblendd ymm8, ymm8, ymm11, 240
	vpermq ymm13, ymm9, 170
	vpermq ymm14, ymm10, 170
	vpblendd ymm13, ymm13, ymm14, 204
	vmovdqu ymm14, YMMWORD PTR [rdi+2400]
	vpblendd ymm13, ymm13, ymm14, 240
	vmovdqa ymm5, ymm13
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+4544]
	vmovdqu ymm10, YMMWORD PTR [rdi+4800]
	vpermq ymm11, ymm9, 85
	vpermq ymm12, ymm10, 85
	vpblendd ymm11, ymm11, ymm12, 204
	vpermq ymm12, ymm6, 68
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm11, ymm11, ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2688]
	vpermq ymm14, ymm9, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm6, 170
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 0
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2688], ymm13
	vpermq ymm8, ymm13, 170
	vmovdqu ymm13, YMMWORD PTR [rdi+2944]
	vpermq ymm14, ymm10, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm6, 255
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 85
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2944], ymm13
	vpermq ymm14, ymm13, 170
	vpblendd ymm8, ymm8, ymm14, 204
	vpblendd ymm8, ymm8, ymm11, 240
	vpermq ymm13, ymm9, 170
	vpermq ymm14, ymm10, 170
	vpblendd ymm13, ymm13, ymm14, 204
	vmovdqu ymm14, YMMWORD PTR [rdi+2432]
	vpblendd ymm13, ymm13, ymm14, 240
	vmovdqa ymm6, ymm13
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+4576]
	vmovdqu ymm10, YMMWORD PTR [rdi+4832]
	vpermq ymm11, ymm9, 85
	vpermq ymm12, ymm10, 85
	vpblendd ymm11, ymm11, ymm12, 204
	vpermq ymm12, ymm7, 68
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm11, ymm11, ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2720]
	vpermq ymm14, ymm9, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm7, 170
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 0
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2720], ymm13
	vpermq ymm8, ymm13, 170
	vmovdqu ymm13, YMMWORD PTR [rdi+2976]
	vpermq ymm14, ymm10, 255
	vpblendd ymm13, ymm13, ymm14, 3
	vpermq ymm14, ymm7, 255
	vpblendd ymm13, ymm13, ymm14, 12
	vpermq ymm14, ymm12, 85
	vpblendd ymm13, ymm13, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+2976], ymm13
	vpermq ymm14, ymm13, 170
	vpblendd ymm8, ymm8, ymm14, 204
	vpblendd ymm8, ymm8, ymm11, 240
	vpermq ymm13, ymm9, 170
	vpermq ymm14, ymm10, 170
	vpblendd ymm13, ymm13, ymm14, 204
	vmovdqu ymm14, YMMWORD PTR [rdi+2464]
	vpblendd ymm13, ymm13, ymm14, 240
	vmovdqa ymm7, ymm13
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4n_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 238
	vpsubq ymm9, ymm9, ymm0
	vmovdqu ymm10, YMMWORD PTR [rdi+2496]
	vpermq ymm11, ymm9, 0
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2496], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+2752]
	vpermq ymm11, ymm9, 85
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2752], ymm10
	vpermq ymm9, ymm1, 238
	vpsubq ymm9, ymm9, ymm1
	vmovdqu ymm10, YMMWORD PTR [rdi+2528]
	vpermq ymm11, ymm9, 0
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2528], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+2784]
	vpermq ymm11, ymm9, 85
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2784], ymm10
	vpermq ymm9, ymm2, 238
	vpsubq ymm9, ymm9, ymm2
	vmovdqu ymm10, YMMWORD PTR [rdi+2560]
	vpermq ymm11, ymm9, 0
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2560], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+2816]
	vpermq ymm11, ymm9, 85
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2816], ymm10
	vpermq ymm9, ymm3, 238
	vpsubq ymm9, ymm9, ymm3
	vmovdqu ymm10, YMMWORD PTR [rdi+2592]
	vpermq ymm11, ymm9, 0
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2592], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+2848]
	vpermq ymm11, ymm9, 85
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2848], ymm10
	vpermq ymm9, ymm4, 238
	vpsubq ymm9, ymm9, ymm4
	vmovdqu ymm10, YMMWORD PTR [rdi+2624]
	vpermq ymm11, ymm9, 0
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2624], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+2880]
	vpermq ymm11, ymm9, 85
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2880], ymm10
	vpermq ymm9, ymm5, 238
	vpsubq ymm9, ymm9, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+2656]
	vpermq ymm11, ymm9, 0
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2656], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+2912]
	vpermq ymm11, ymm9, 85
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2912], ymm10
	vpermq ymm9, ymm6, 238
	vpsubq ymm9, ymm9, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+2688]
	vpermq ymm11, ymm9, 0
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2688], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+2944]
	vpermq ymm11, ymm9, 85
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2944], ymm10
	vpermq ymm9, ymm7, 238
	vpsubq ymm9, ymm9, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+2720]
	vpermq ymm11, ymm9, 0
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2720], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+2976]
	vpermq ymm11, ymm9, 85
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+2976], ymm10
	ret
	.cfi_endproc
	.p2align 6
