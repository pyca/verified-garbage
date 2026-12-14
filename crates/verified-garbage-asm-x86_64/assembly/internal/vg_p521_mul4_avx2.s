// The functions of `src/internal/vg_p521_mul4_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul4_avx2:
	.cfi_startproc
	vmovdqu ymm15, YMMWORD PTR [r10]
	vmovdqu ymm9, YMMWORD PTR [rdi+5056]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+64]
	vpsrlq ymm13, ymm9, 58
	vpand ymm14, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4512], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5088]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4544], ymm10
	vmovdqu YMMWORD PTR [rdi+4576], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5120]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4608], ymm10
	vmovdqu YMMWORD PTR [rdi+4640], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5152]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4672], ymm10
	vmovdqu YMMWORD PTR [rdi+4704], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5184]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4736], ymm10
	vmovdqu YMMWORD PTR [rdi+4768], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5216]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4800], ymm10
	vmovdqu YMMWORD PTR [rdi+4832], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5248]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4864], ymm10
	vmovdqu YMMWORD PTR [rdi+4896], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5280]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 58
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vpand ymm11, ymm11, ymm15
	vmovdqu YMMWORD PTR [rdi+4928], ymm10
	vmovdqu YMMWORD PTR [rdi+4960], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+5312]
	vpaddq ymm9, ymm9, YMMWORD PTR [r10+32]
	vpaddq ymm9, ymm9, ymm13
	vpsrlq ymm13, ymm9, 57
	vpand ymm10, ymm9, ymm15
	vpsrlq ymm11, ymm9, 29
	vmovdqu ymm9, YMMWORD PTR [r10+128]
	vpand ymm11, ymm11, ymm9
	vmovdqu YMMWORD PTR [rdi+4992], ymm10
	vmovdqu YMMWORD PTR [rdi+5024], ymm11
	vpaddq ymm14, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+4480], ymm14
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpsrlq ymm13, ymm0, 58
	vpand ymm14, ymm0, ymm15
	vpsrlq ymm10, ymm0, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5664], ymm10
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+32]
	vpaddq ymm1, ymm1, ymm13
	vpsrlq ymm13, ymm1, 58
	vpand ymm9, ymm1, ymm15
	vpsrlq ymm10, ymm1, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5696], ymm9
	vmovdqu YMMWORD PTR [rdi+5728], ymm10
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+32]
	vpaddq ymm2, ymm2, ymm13
	vpsrlq ymm13, ymm2, 58
	vpand ymm9, ymm2, ymm15
	vpsrlq ymm10, ymm2, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+5088], ymm10
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+32]
	vpaddq ymm3, ymm3, ymm13
	vpsrlq ymm13, ymm3, 58
	vpand ymm9, ymm3, ymm15
	vpsrlq ymm10, ymm3, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+5152], ymm10
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+32]
	vpaddq ymm4, ymm4, ymm13
	vpsrlq ymm13, ymm4, 58
	vpand ymm9, ymm4, ymm15
	vpsrlq ymm10, ymm4, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+5216], ymm10
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+32]
	vpaddq ymm5, ymm5, ymm13
	vpsrlq ymm13, ymm5, 58
	vpand ymm9, ymm5, ymm15
	vpsrlq ymm10, ymm5, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+5280], ymm10
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+32]
	vpaddq ymm6, ymm6, ymm13
	vpsrlq ymm13, ymm6, 58
	vpand ymm9, ymm6, ymm15
	vpsrlq ymm10, ymm6, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	vmovdqu YMMWORD PTR [rdi+5344], ymm10
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+32]
	vpaddq ymm7, ymm7, ymm13
	vpsrlq ymm13, ymm7, 58
	vpand ymm9, ymm7, ymm15
	vpsrlq ymm10, ymm7, 29
	vpand ymm10, ymm10, ymm15
	vmovdqu YMMWORD PTR [rdi+5376], ymm9
	vmovdqu YMMWORD PTR [rdi+5408], ymm10
	vpaddq ymm8, ymm8, YMMWORD PTR [r10+32]
	vpaddq ymm8, ymm8, ymm13
	vpsrlq ymm13, ymm8, 57
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm10, ymm8, 29
	vmovdqu ymm8, YMMWORD PTR [r10+128]
	vpand ymm10, ymm10, ymm8
	vmovdqu YMMWORD PTR [rdi+5440], ymm9
	vmovdqu YMMWORD PTR [rdi+5472], ymm10
	vpaddq ymm14, ymm14, ymm13
	vmovdqu YMMWORD PTR [rdi+5632], ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi+5056]
	vmovdqu ymm1, YMMWORD PTR [rdi+5088]
	vmovdqu ymm2, YMMWORD PTR [rdi+5120]
	vmovdqu ymm3, YMMWORD PTR [rdi+5152]
	vmovdqu ymm4, YMMWORD PTR [rdi+5184]
	vmovdqu ymm5, YMMWORD PTR [rdi+5216]
	vmovdqu ymm6, YMMWORD PTR [rdi+5248]
	vmovdqu ymm7, YMMWORD PTR [rdi+5280]
	vmovdqu ymm8, YMMWORD PTR [rdi+5312]
	vmovdqu ymm9, YMMWORD PTR [rdi+5344]
	vmovdqu ymm10, YMMWORD PTR [rdi+5376]
	vmovdqu ymm11, YMMWORD PTR [rdi+5408]
	vmovdqu ymm12, YMMWORD PTR [rdi+5440]
	vmovdqu ymm13, YMMWORD PTR [rdi+5472]
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4928]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vmovdqu YMMWORD PTR [rdi+5056], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4960]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vmovdqu YMMWORD PTR [rdi+5088], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4992]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vmovdqu YMMWORD PTR [rdi+5120], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vmovdqu YMMWORD PTR [rdi+5152], ymm14
	vpmuludq ymm14, ymm1, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5184], ymm14
	vpmuludq ymm14, ymm2, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5216], ymm14
	vpmuludq ymm14, ymm3, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5248], ymm14
	vpmuludq ymm14, ymm4, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5280], ymm14
	vpmuludq ymm14, ymm5, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5312], ymm14
	vpmuludq ymm14, ymm6, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5344], ymm14
	vpmuludq ymm14, ymm7, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5376], ymm14
	vpmuludq ymm14, ymm8, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5408], ymm14
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4896]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5440], ymm14
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4928]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5472], ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4960]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5504], ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+5024]
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4992]
	vpaddq ymm14, ymm14, ymm15
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5536], ymm14
	vpmuludq ymm14, ymm13, YMMWORD PTR [rdi+5024]
	vpsllq ymm14, ymm14, 1
	vpmuludq ymm15, ymm0, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5568], ymm14
	vpmuludq ymm14, ymm0, YMMWORD PTR [rdi+4896]
	vpmuludq ymm15, ymm1, YMMWORD PTR [rdi+4864]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm2, YMMWORD PTR [rdi+4832]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm3, YMMWORD PTR [rdi+4800]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm4, YMMWORD PTR [rdi+4768]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm5, YMMWORD PTR [rdi+4736]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm6, YMMWORD PTR [rdi+4704]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm7, YMMWORD PTR [rdi+4672]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm8, YMMWORD PTR [rdi+4640]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm9, YMMWORD PTR [rdi+4608]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm10, YMMWORD PTR [rdi+4576]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm11, YMMWORD PTR [rdi+4544]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm12, YMMWORD PTR [rdi+4512]
	vpaddq ymm14, ymm14, ymm15
	vpmuludq ymm15, ymm13, YMMWORD PTR [rdi+4480]
	vpaddq ymm14, ymm14, ymm15
	vmovdqu YMMWORD PTR [rdi+5600], ymm14
	vmovdqu ymm9, YMMWORD PTR [rdi+5632]
	vmovdqu ymm10, YMMWORD PTR [rdi+5664]
	vmovdqu ymm11, YMMWORD PTR [rdi+5696]
	vmovdqu ymm12, YMMWORD PTR [rdi+5728]
	vmovdqu ymm8, YMMWORD PTR [r10]
	vpmuludq ymm13, ymm10, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4960]
	vpaddq ymm13, ymm13, ymm14
	vpsllq ymm13, ymm13, 1
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5056]
	vpsrlq ymm15, ymm13, 29
	vpand ymm0, ymm13, ymm8
	vpmuludq ymm13, ymm11, YMMWORD PTR [rdi+5024]
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4992]
	vpaddq ymm13, ymm13, ymm14
	vpsllq ymm13, ymm13, 1
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5088]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm0, ymm0, ymm13
	vpmuludq ymm13, ymm12, YMMWORD PTR [rdi+5024]
	vpsllq ymm13, ymm13, 1
	vpmuludq ymm14, ymm9, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5120]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm1, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4576]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4480]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5152]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm13, ymm13, ymm8
	vpsllq ymm13, ymm13, 29
	vpaddq ymm1, ymm1, ymm13
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4608]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4512]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5184]
	vpaddq ymm13, ymm13, ymm15
	vpsrlq ymm15, ymm13, 29
	vpand ymm2, ymm13, ymm8
	vpmuludq ymm13, ymm9, YMMWORD PTR [rdi+4640]
	vpmuludq ymm14, ymm10, YMMWORD PTR [rdi+4608]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm11, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4544]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5216]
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
	vpmuludq ymm14, ymm12, YMMWORD PTR [rdi+4576]
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5248]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5280]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5312]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5344]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5376]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5408]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5440]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5472]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5504]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5536]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5568]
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
	vpaddq ymm13, ymm13, YMMWORD PTR [rdi+5600]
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
