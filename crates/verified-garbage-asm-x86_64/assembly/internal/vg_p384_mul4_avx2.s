// The functions of `src/internal/vg_p384_mul4_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul4_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	vmovdqu ymm15, YMMWORD PTR [r10+32]
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
	vpsrlq ymm8, ymm7, 48
	vpsllq ymm9, ymm8, 32
	vpaddq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vpaddq ymm2, ymm2, ymm8
	vpaddq ymm2, ymm2, ymm9
	vpsrlq ymm12, ymm7, 24
	vpand ymm13, ymm7, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm6, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1440], ymm10
	vmovdqu YMMWORD PTR [rdi+1472], ymm11
	vpsrlq ymm12, ymm6, 24
	vpand ymm13, ymm6, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm5, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1376], ymm10
	vmovdqu YMMWORD PTR [rdi+1408], ymm11
	vpsrlq ymm12, ymm5, 24
	vpand ymm13, ymm5, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm4, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1312], ymm10
	vmovdqu YMMWORD PTR [rdi+1344], ymm11
	vpsrlq ymm12, ymm4, 24
	vpand ymm13, ymm4, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm3, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1248], ymm10
	vmovdqu YMMWORD PTR [rdi+1280], ymm11
	vpsrlq ymm12, ymm3, 24
	vpand ymm13, ymm3, ymm15
	vpand ymm7, ymm12, ymm15
	vpsrlq ymm14, ymm2, 48
	vpaddq ymm6, ymm13, ymm14
	vpsrlq ymm12, ymm2, 24
	vpand ymm13, ymm2, ymm15
	vpand ymm5, ymm12, ymm15
	vpsrlq ymm14, ymm1, 48
	vpaddq ymm4, ymm13, ymm14
	vpsrlq ymm12, ymm1, 24
	vpand ymm13, ymm1, ymm15
	vpand ymm3, ymm12, ymm15
	vpsrlq ymm14, ymm0, 48
	vpaddq ymm2, ymm13, ymm14
	vpsrlq ymm12, ymm0, 24
	vpand ymm13, ymm0, ymm15
	vpand ymm1, ymm12, ymm15
	vmovdqa ymm0, ymm13
	vmovdqu ymm8, YMMWORD PTR [rdi+1216]
	vpaddq ymm8, ymm8, YMMWORD PTR [r10+96]
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	vpsrlq ymm8, ymm8, 48
	vpsllq ymm9, ymm8, 32
	vmovdqu ymm10, YMMWORD PTR [rdi+992]
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+64]
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm8
	vpand ymm12, ymm10, ymm15
	vpsrlq ymm13, ymm10, 24
	vpand ymm13, ymm13, ymm15
	vmovdqu YMMWORD PTR [rdi+640], ymm12
	vmovdqu YMMWORD PTR [rdi+672], ymm13
	vpsrlq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+1024]
	vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
	vpand ymm12, ymm11, ymm15
	vpsrlq ymm13, ymm11, 24
	vpand ymm13, ymm13, ymm15
	vpaddq ymm12, ymm12, ymm10
	vmovdqu YMMWORD PTR [rdi+704], ymm12
	vmovdqu YMMWORD PTR [rdi+832], ymm13
	vpsrlq ymm11, ymm11, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+128]
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm8
	vpand ymm12, ymm10, ymm15
	vpsrlq ymm13, ymm10, 24
	vpand ymm13, ymm13, ymm15
	vpaddq ymm12, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+864], ymm12
	vmovdqu YMMWORD PTR [rdi+896], ymm13
	vpsrlq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+1088]
	vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
	vpand ymm12, ymm11, ymm15
	vpsrlq ymm13, ymm11, 24
	vpand ymm13, ymm13, ymm15
	vpaddq ymm12, ymm12, ymm10
	vmovdqu YMMWORD PTR [rdi+928], ymm12
	vmovdqu YMMWORD PTR [rdi+960], ymm13
	vpsrlq ymm11, ymm11, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+96]
	vpand ymm12, ymm10, ymm15
	vpsrlq ymm13, ymm10, 24
	vpand ymm13, ymm13, ymm15
	vpaddq ymm12, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+992], ymm12
	vmovdqu YMMWORD PTR [rdi+1024], ymm13
	vpsrlq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+1152]
	vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
	vpand ymm12, ymm11, ymm15
	vpsrlq ymm13, ymm11, 24
	vpand ymm13, ymm13, ymm15
	vpaddq ymm12, ymm12, ymm10
	vmovdqu YMMWORD PTR [rdi+1056], ymm12
	vmovdqu YMMWORD PTR [rdi+1088], ymm13
	vpsrlq ymm11, ymm11, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpaddq ymm10, ymm10, YMMWORD PTR [r10+96]
	vpand ymm12, ymm10, ymm15
	vpsrlq ymm13, ymm10, 24
	vpand ymm13, ymm13, ymm15
	vpaddq ymm12, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+1120], ymm12
	vmovdqu YMMWORD PTR [rdi+1152], ymm13
	vpsrlq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+1216]
	vpand ymm12, ymm11, ymm15
	vpsrlq ymm13, ymm11, 24
	vpand ymm13, ymm13, ymm15
	vpaddq ymm12, ymm12, ymm10
	vmovdqu YMMWORD PTR [rdi+1184], ymm12
	vmovdqu YMMWORD PTR [rdi+1216], ymm13
	call {vg_p384_mul_tiles_avx2}
	ret
	.cfi_endproc
	.p2align 6
