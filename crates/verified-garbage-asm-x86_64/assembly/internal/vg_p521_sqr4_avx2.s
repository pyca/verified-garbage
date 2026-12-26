// The functions of `src/internal/vg_p521_sqr4_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_sqr4_avx2:
	.cfi_startproc
	vmovdqu ymm15, YMMWORD PTR [r10]
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpsrlq ymm13, ymm0, 58
	vpand ymm14, ymm0, ymm15
	vpsrlq ymm10, ymm0, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4512], ymm10
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+32]
	vpaddq ymm1, ymm1, ymm13
	vpsrlq ymm13, ymm1, 58
	vpand ymm9, ymm1, ymm15
	vpsrlq ymm10, ymm1, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4544], ymm9
	vmovdqu YMMWORD PTR [rdi+4576], ymm10
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+32]
	vpaddq ymm2, ymm2, ymm13
	vpsrlq ymm13, ymm2, 58
	vpand ymm9, ymm2, ymm15
	vpsrlq ymm10, ymm2, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4608], ymm9
	vmovdqu YMMWORD PTR [rdi+4640], ymm10
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+32]
	vpaddq ymm3, ymm3, ymm13
	vpsrlq ymm13, ymm3, 58
	vpand ymm9, ymm3, ymm15
	vpsrlq ymm10, ymm3, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4672], ymm9
	vmovdqu YMMWORD PTR [rdi+4704], ymm10
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+32]
	vpaddq ymm4, ymm4, ymm13
	vpsrlq ymm13, ymm4, 58
	vpand ymm9, ymm4, ymm15
	vpsrlq ymm10, ymm4, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4736], ymm9
	vmovdqu YMMWORD PTR [rdi+4768], ymm10
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+32]
	vpaddq ymm5, ymm5, ymm13
	vpsrlq ymm13, ymm5, 58
	vpand ymm9, ymm5, ymm15
	vpsrlq ymm10, ymm5, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4800], ymm9
	vpsllq ymm11, ymm9, 1
	vmovdqu YMMWORD PTR [rdi+5056], ymm11
	vmovdqu YMMWORD PTR [rdi+4832], ymm10
	vpsllq ymm11, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+5088], ymm11
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+32]
	vpaddq ymm6, ymm6, ymm13
	vpsrlq ymm13, ymm6, 58
	vpand ymm9, ymm6, ymm15
	vpsrlq ymm10, ymm6, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4864], ymm9
	vpsllq ymm11, ymm9, 1
	vmovdqu YMMWORD PTR [rdi+5120], ymm11
	vmovdqu YMMWORD PTR [rdi+4896], ymm10
	vpsllq ymm11, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+5152], ymm11
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+32]
	vpaddq ymm7, ymm7, ymm13
	vpsrlq ymm13, ymm7, 58
	vpand ymm9, ymm7, ymm15
	vpsrlq ymm10, ymm7, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+4928], ymm9
	vpsllq ymm11, ymm9, 1
	vmovdqu YMMWORD PTR [rdi+5184], ymm11
	vmovdqu YMMWORD PTR [rdi+4960], ymm10
	vpsllq ymm11, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+5216], ymm11
	vpaddq ymm8, ymm8, YMMWORD PTR [r10+32]
	vpaddq ymm8, ymm8, ymm13
	vpsrlq ymm13, ymm8, 57
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm10, ymm8, 29
	vmovdqu ymm8, YMMWORD PTR [r10+128]
	vpand ymm10, ymm10, ymm8
	vmovdqu YMMWORD PTR [rdi+4992], ymm9
	vpsllq ymm11, ymm9, 1
	vmovdqu YMMWORD PTR [rdi+5248], ymm11
	vmovdqu YMMWORD PTR [rdi+5024], ymm10
	vpsllq ymm11, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+5280], ymm11
	vpaddq ymm14, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+4480], ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi+4608]
	vpsllq ymm0, ymm0, 1
	vmovdqu ymm1, YMMWORD PTR [rdi+4640]
	vpsllq ymm1, ymm1, 1
	vmovdqu ymm2, YMMWORD PTR [rdi+4672]
	vpsllq ymm2, ymm2, 1
	vmovdqu ymm3, YMMWORD PTR [rdi+4704]
	vpsllq ymm3, ymm3, 1
	vmovdqu ymm4, YMMWORD PTR [rdi+4736]
	vpsllq ymm4, ymm4, 1
	vmovdqu ymm5, YMMWORD PTR [rdi+4768]
	vpsllq ymm5, ymm5, 1
	vmovdqu ymm6, YMMWORD PTR [rdi+4800]
	vpsllq ymm6, ymm6, 1
	vmovdqu ymm7, YMMWORD PTR [rdi+4832]
	vpsllq ymm7, ymm7, 1
	vmovdqu ymm8, YMMWORD PTR [rdi+4864]
	vpsllq ymm8, ymm8, 1
	vmovdqu ymm9, YMMWORD PTR [rdi+4896]
	vpsllq ymm9, ymm9, 1
	vmovdqu ymm10, YMMWORD PTR [rdi+4928]
	vpsllq ymm10, ymm10, 1
	vmovdqu ymm11, YMMWORD PTR [rdi+4960]
	vpsllq ymm11, ymm11, 1
	vmovdqu ymm12, YMMWORD PTR [rdi+4992]
	vpsllq ymm12, ymm12, 1
	vmovdqu ymm13, YMMWORD PTR [rdi+5024]
	vpsllq ymm13, ymm13, 1
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5184]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5056]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5312], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5216]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5056]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5344], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5248]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5376], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5088]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5408], ymm14
	vpmuludq ymm14, ymm1, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5440], ymm14
	vpmuludq ymm14, ymm2, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5120]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5472], ymm14
	vpmuludq ymm14, ymm3, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5504], ymm14
	vpmuludq ymm14, ymm4, YMMWORD PTR [rdi+5280]
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5152]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5536], ymm14
	vmovdqu ymm14, YMMWORD PTR [rdi+4608]
	vpmuludq ymm14, ymm14, ymm14
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5568], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4640]
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5184]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5600], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4672]
	vmovdqu ymm15, YMMWORD PTR [rdi+4640]
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5632], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4704]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+5216]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5664], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4736]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4672]
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5696], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4768]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+5248]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5728], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4800]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4704]
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5760], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4832]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+5280]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5792], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4864]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4736]
	vpmuludq ymm15, ymm15, ymm15
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+5024]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5824], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4896]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5856], ymm14
	vmovdqu ymm9, YMMWORD PTR [rdi+4480]
	vpsllq ymm9, ymm9, 1
	vmovdqu ymm10, YMMWORD PTR [rdi+4512]
	vpsllq ymm10, ymm10, 1
	vmovdqu ymm11, YMMWORD PTR [rdi+4544]
	vpsllq ymm11, ymm11, 1
	vmovdqu ymm12, YMMWORD PTR [rdi+4576]
	vpsllq ymm12, ymm12, 1
	vmovdqu ymm8, YMMWORD PTR [r10]
	vmovdqu ymm13, YMMWORD PTR [rdi+4480]
	vpmuludq ymm13, ymm13, ymm13
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+5248]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5216]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5312]
	vpsrlq ymm15, ymm13, 29
	vpand ymm0, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4512]
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5248]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5344]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm0, ymm0, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4544]
	vmovdqu ymm14, YMMWORD PTR [rdi+4512]
	vpmuludq ymm14, ymm14, ymm14
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5280]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5376]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm1, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4576]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5408]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm1, ymm1, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4608]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vmovdqu ymm14, YMMWORD PTR [rdi+4544]
	vpmuludq ymm14, ymm14, ymm14
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5440]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm2, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4640]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5472]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm2, ymm2, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4672]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vmovdqu ymm14, YMMWORD PTR [rdi+4576]
	vpmuludq ymm14, ymm14, ymm14
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5504]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm3, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4704]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5536]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm3, ymm3, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4736]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4640]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5568]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm4, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4768]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4672]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5600]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm4, ymm4, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4800]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4704]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5632]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm5, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4832]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4736]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5664]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm5, ymm5, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4864]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4768]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5696]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm6, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4896]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4800]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5728]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm6, ymm6, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4928]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4832]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5760]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm7, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4960]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4864]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5792]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm7, ymm7, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4992]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4896]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5824]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm8, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4928]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5856]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 28
	vmovdqu ymm14, YMMWORD PTR [r10+128]
	vpand ymm13, ymm13, ymm14
	vpsllq ymm13, ymm13, 29
	vpaddq ymm8, ymm8, ymm13
	vpaddq ymm0, ymm0, ymm15
	ret
	.cfi_endproc
	.p2align 6
