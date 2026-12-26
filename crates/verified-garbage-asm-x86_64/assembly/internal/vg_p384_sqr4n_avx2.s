// The functions of `src/internal/vg_p384_sqr4n_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sqr4n_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	vmovdqu ymm15, YMMWORD PTR [r10+32]
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+256]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+288]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+320]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+288]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+288]
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+288]
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+288]
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+288]
	vpsrlq ymm11, ymm7, 24
	vpand ymm10, ymm7, ymm15
	vmovdqu YMMWORD PTR [rdi+1440], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1184], ymm9
	vmovdqu YMMWORD PTR [rdi+1472], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1216], ymm9
	vpsrlq ymm11, ymm6, 24
	vpand ymm10, ymm6, ymm15
	vmovdqu YMMWORD PTR [rdi+1376], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1120], ymm9
	vmovdqu YMMWORD PTR [rdi+1408], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1152], ymm9
	vpsrlq ymm11, ymm5, 24
	vpand ymm10, ymm5, ymm15
	vmovdqu YMMWORD PTR [rdi+1312], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1056], ymm9
	vmovdqu YMMWORD PTR [rdi+1344], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1088], ymm9
	vpsrlq ymm11, ymm4, 24
	vpand ymm10, ymm4, ymm15
	vmovdqu YMMWORD PTR [rdi+1248], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+992], ymm9
	vmovdqu YMMWORD PTR [rdi+1280], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1024], ymm9
	vpsrlq ymm7, ymm3, 24
	vpand ymm6, ymm3, ymm15
	vpsllq ymm9, ymm6, 1
	vmovdqu YMMWORD PTR [rdi+928], ymm9
	vpsllq ymm9, ymm7, 1
	vmovdqu YMMWORD PTR [rdi+960], ymm9
	vpsrlq ymm5, ymm2, 24
	vpand ymm4, ymm2, ymm15
	vpsllq ymm9, ymm4, 1
	vmovdqu YMMWORD PTR [rdi+864], ymm9
	vpsllq ymm9, ymm5, 1
	vmovdqu YMMWORD PTR [rdi+896], ymm9
	vpsrlq ymm3, ymm1, 24
	vpand ymm2, ymm1, ymm15
	vpsllq ymm9, ymm2, 1
	vmovdqu YMMWORD PTR [rdi+704], ymm9
	vpsllq ymm9, ymm3, 1
	vmovdqu YMMWORD PTR [rdi+832], ymm9
	vpsrlq ymm1, ymm0, 24
	vpand ymm0, ymm0, ymm15
	vpsllq ymm9, ymm1, 1
	vmovdqu YMMWORD PTR [rdi+672], ymm9
	call {vg_p384_sqr_tiles_avx2}
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+256]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+288]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+320]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+288]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+288]
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+288]
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+288]
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+288]
	vpsrlq ymm8, ymm7, 48
	vpsllq ymm9, ymm8, 32
	vpaddq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vpaddq ymm2, ymm2, ymm8
	vpaddq ymm2, ymm2, ymm9
	vmovdqu ymm15, YMMWORD PTR [r10]
	vpand ymm7, ymm7, ymm15
	vpsrlq ymm10, ymm6, 48
	vpaddq ymm7, ymm7, ymm10
	vpand ymm6, ymm6, ymm15
	vpsrlq ymm10, ymm5, 48
	vpaddq ymm6, ymm6, ymm10
	vpand ymm5, ymm5, ymm15
	vpsrlq ymm10, ymm4, 48
	vpaddq ymm5, ymm5, ymm10
	vpand ymm4, ymm4, ymm15
	vpsrlq ymm10, ymm3, 48
	vpaddq ymm4, ymm4, ymm10
	vpand ymm3, ymm3, ymm15
	vpsrlq ymm10, ymm2, 48
	vpaddq ymm3, ymm3, ymm10
	vpand ymm2, ymm2, ymm15
	vpsrlq ymm10, ymm1, 48
	vpaddq ymm2, ymm2, ymm10
	vpand ymm1, ymm1, ymm15
	vpsrlq ymm10, ymm0, 48
	vpaddq ymm1, ymm1, ymm10
	vpand ymm0, ymm0, ymm15
	ret
	.cfi_endproc
	.p2align 6
