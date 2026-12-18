// The functions of `src/internal/vg_mldsa_dot8_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_dot8_avx512:
	.cfi_startproc
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov eax, -58728449
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	vpbroadcastq zmm15, xmm15
	vpbroadcastq zmm14, xmm14
	mov r8, rdi
	mov r10, rsi
	mov ecx, 16
20:
	vmovdqu32 zmm0, ZMMWORD PTR [r10]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx]
	vmovshdup zmm2, ZMMWORD PTR [r10]
	vmovshdup zmm3, ZMMWORD PTR [rdx]
	vpmuludq zmm5, zmm0, zmm1
	vpmuludq zmm6, zmm2, zmm3
	vmovdqu32 zmm0, ZMMWORD PTR [r10+1024]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1024]
	vmovshdup zmm2, ZMMWORD PTR [r10+1024]
	vmovshdup zmm3, ZMMWORD PTR [rdx+1024]
	vpmuludq zmm0, zmm0, zmm1
	vpmuludq zmm2, zmm2, zmm3
	vpaddq zmm5, zmm5, zmm0
	vpaddq zmm6, zmm6, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [r10+2048]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2048]
	vmovshdup zmm2, ZMMWORD PTR [r10+2048]
	vmovshdup zmm3, ZMMWORD PTR [rdx+2048]
	vpmuludq zmm0, zmm0, zmm1
	vpmuludq zmm2, zmm2, zmm3
	vpaddq zmm5, zmm5, zmm0
	vpaddq zmm6, zmm6, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [r10+3072]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+3072]
	vmovshdup zmm2, ZMMWORD PTR [r10+3072]
	vmovshdup zmm3, ZMMWORD PTR [rdx+3072]
	vpmuludq zmm0, zmm0, zmm1
	vpmuludq zmm2, zmm2, zmm3
	vpaddq zmm5, zmm5, zmm0
	vpaddq zmm6, zmm6, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [r10+4096]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+4096]
	vmovshdup zmm2, ZMMWORD PTR [r10+4096]
	vmovshdup zmm3, ZMMWORD PTR [rdx+4096]
	vpmuludq zmm0, zmm0, zmm1
	vpmuludq zmm2, zmm2, zmm3
	vpaddq zmm5, zmm5, zmm0
	vpaddq zmm6, zmm6, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [r10+5120]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+5120]
	vmovshdup zmm2, ZMMWORD PTR [r10+5120]
	vmovshdup zmm3, ZMMWORD PTR [rdx+5120]
	vpmuludq zmm0, zmm0, zmm1
	vpmuludq zmm2, zmm2, zmm3
	vpaddq zmm5, zmm5, zmm0
	vpaddq zmm6, zmm6, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [r10+6144]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+6144]
	vmovshdup zmm2, ZMMWORD PTR [r10+6144]
	vmovshdup zmm3, ZMMWORD PTR [rdx+6144]
	vpmuludq zmm0, zmm0, zmm1
	vpmuludq zmm2, zmm2, zmm3
	vpaddq zmm5, zmm5, zmm0
	vpaddq zmm6, zmm6, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [r10+7168]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+7168]
	vmovshdup zmm2, ZMMWORD PTR [r10+7168]
	vmovshdup zmm3, ZMMWORD PTR [rdx+7168]
	vpmuludq zmm0, zmm0, zmm1
	vpmuludq zmm2, zmm2, zmm3
	vpaddq zmm5, zmm5, zmm0
	vpaddq zmm6, zmm6, zmm2
	vpmuludq zmm2, zmm5, zmm14
	vpmuludq zmm2, zmm2, zmm15
	vpaddq zmm5, zmm5, zmm2
	vpsrlq zmm5, zmm5, 32
	vpmuludq zmm2, zmm6, zmm14
	vpmuludq zmm2, zmm2, zmm15
	vpaddq zmm6, zmm6, zmm2
	vporq zmm5, zmm5, zmm6
	vpsubd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vmovdqu32 ZMMWORD PTR [r8], zmm5
	add r8, 64
	add r10, 64
	add rdx, 64
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
