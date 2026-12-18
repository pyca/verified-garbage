// The functions of `src/internal/vg_mldsa_ntt_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_ntt_avx512:
	.cfi_startproc
	lea r9, {VG_MLDSA_ZETAS_AVX512}
	vmovdqu32 zmm15, ZMMWORD PTR [r9]
	vmovdqu32 zmm9, ZMMWORD PTR [r9+64]
	mov rdx, rdi
	mov r8d, 768
	vmovdqu32 zmm7, ZMMWORD PTR [r9+r8*1]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+r8*1+64]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+r8*1+128]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+r8*1+192]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+256]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+320]
	mov ecx, 4
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+256]
	vmovdqu32 zmm5, ZMMWORD PTR [rdx+512]
	vmovdqu32 zmm6, ZMMWORD PTR [rdx+768]
	vpsrlq zmm4, zmm5, 32
	vpmuldq zmm2, zmm5, zmm8
	vpmuldq zmm5, zmm5, zmm7
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm5, zmm5, zmm2
	vpmuldq zmm2, zmm4, zmm8
	vpmuldq zmm4, zmm4, zmm7
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm4, zmm4, zmm2
	vpermt2d zmm5, zmm9, zmm4
	vpsubd zmm3, zmm0, zmm5
	vpaddd zmm0, zmm0, zmm5
	vpsrlq zmm4, zmm6, 32
	vpmuldq zmm2, zmm6, zmm8
	vpmuldq zmm6, zmm6, zmm7
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm6, zmm6, zmm2
	vpmuldq zmm2, zmm4, zmm8
	vpmuldq zmm4, zmm4, zmm7
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm4, zmm4, zmm2
	vpermt2d zmm6, zmm9, zmm4
	vpsubd zmm5, zmm1, zmm6
	vpaddd zmm1, zmm1, zmm6
	vpsrlq zmm4, zmm1, 32
	vpmuldq zmm2, zmm1, zmm11
	vpmuldq zmm1, zmm1, zmm10
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm1, zmm1, zmm2
	vpmuldq zmm2, zmm4, zmm11
	vpmuldq zmm4, zmm4, zmm10
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm4, zmm4, zmm2
	vpermt2d zmm1, zmm9, zmm4
	vpsubd zmm6, zmm0, zmm1
	vpaddd zmm0, zmm0, zmm1
	vpsrlq zmm4, zmm5, 32
	vpmuldq zmm2, zmm5, zmm13
	vpmuldq zmm5, zmm5, zmm12
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm5, zmm5, zmm2
	vpmuldq zmm2, zmm4, zmm13
	vpmuldq zmm4, zmm4, zmm12
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm4, zmm4, zmm2
	vpermt2d zmm5, zmm9, zmm4
	vpsubd zmm1, zmm3, zmm5
	vpaddd zmm3, zmm3, zmm5
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+256], zmm6
	vmovdqu32 ZMMWORD PTR [rdx+512], zmm3
	vmovdqu32 ZMMWORD PTR [rdx+768], zmm1
	add rdx, 64
	sub rcx, 1
	jne 20b
	mov rdx, rdi
	mov r8d, 1152
	mov ecx, 4
21:
	vmovdqu32 zmm7, ZMMWORD PTR [r9+r8*1]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+r8*1+64]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+r8*1+128]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+r8*1+192]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+256]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+320]
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm5, ZMMWORD PTR [rdx+128]
	vmovdqu32 zmm6, ZMMWORD PTR [rdx+192]
	vpsrlq zmm4, zmm5, 32
	vpmuldq zmm2, zmm5, zmm8
	vpmuldq zmm5, zmm5, zmm7
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm5, zmm5, zmm2
	vpmuldq zmm2, zmm4, zmm8
	vpmuldq zmm4, zmm4, zmm7
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm4, zmm4, zmm2
	vpermt2d zmm5, zmm9, zmm4
	vpsubd zmm3, zmm0, zmm5
	vpaddd zmm0, zmm0, zmm5
	vpsrlq zmm4, zmm6, 32
	vpmuldq zmm2, zmm6, zmm8
	vpmuldq zmm6, zmm6, zmm7
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm6, zmm6, zmm2
	vpmuldq zmm2, zmm4, zmm8
	vpmuldq zmm4, zmm4, zmm7
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm4, zmm4, zmm2
	vpermt2d zmm6, zmm9, zmm4
	vpsubd zmm5, zmm1, zmm6
	vpaddd zmm1, zmm1, zmm6
	vpsrlq zmm4, zmm1, 32
	vpmuldq zmm2, zmm1, zmm11
	vpmuldq zmm1, zmm1, zmm10
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm1, zmm1, zmm2
	vpmuldq zmm2, zmm4, zmm11
	vpmuldq zmm4, zmm4, zmm10
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm4, zmm4, zmm2
	vpermt2d zmm1, zmm9, zmm4
	vpsubd zmm6, zmm0, zmm1
	vpaddd zmm0, zmm0, zmm1
	vpsrlq zmm4, zmm5, 32
	vpmuldq zmm2, zmm5, zmm13
	vpmuldq zmm5, zmm5, zmm12
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm5, zmm5, zmm2
	vpmuldq zmm2, zmm4, zmm13
	vpmuldq zmm4, zmm4, zmm12
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm4, zmm4, zmm2
	vpermt2d zmm5, zmm9, zmm4
	vpsubd zmm1, zmm3, zmm5
	vpaddd zmm3, zmm3, zmm5
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+64], zmm6
	vmovdqu32 ZMMWORD PTR [rdx+128], zmm3
	vmovdqu32 ZMMWORD PTR [rdx+192], zmm1
	add rdx, 256
	add r8, 384
	sub rcx, 1
	jne 21b
	vmovdqu32 zmm5, ZMMWORD PTR [r9+256]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+320]
	mov r8d, 2944
	mov eax, 3
22:
	mov rdx, rdi
	mov ecx, 8
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+64]
	vmovdqa64 zmm1, zmm0
	vpermt2d zmm1, zmm6, zmm3
	vpermt2d zmm0, zmm5, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+64]
	vpsrlq zmm4, zmm1, 32
	vpmuldq zmm2, zmm1, zmm12
	vpmuldq zmm1, zmm1, zmm13
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm1, zmm1, zmm2
	vpmuldq zmm2, zmm4, zmm12
	vpmuldq zmm4, zmm4, zmm13
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm4, zmm4, zmm2
	vpermt2d zmm1, zmm9, zmm4
	vpsubd zmm3, zmm0, zmm1
	vpaddd zmm0, zmm0, zmm1
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+64], zmm3
	add rdx, 128
	add r8, 128
	sub rcx, 1
	jne 23b
	add r8, 128
	sub rax, 1
	jne 22b
	vmovdqu32 zmm5, ZMMWORD PTR [r9+384]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+448]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+512]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+128]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+192]
	mov rdx, rdi
	mov ecx, 8
24:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+64]
	vmovdqa64 zmm1, zmm0
	vpermt2d zmm1, zmm6, zmm3
	vpermt2d zmm0, zmm5, zmm3
	vpsrlq zmm4, zmm1, 32
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+64]
	vpmuldq zmm2, zmm1, zmm12
	vpmuldq zmm1, zmm1, zmm13
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm1, zmm1, zmm2
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+128]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+192]
	vpmuldq zmm2, zmm4, zmm12
	vpmuldq zmm4, zmm4, zmm13
	vpmuldq zmm2, zmm2, zmm15
	vpaddq zmm4, zmm4, zmm2
	vpermt2d zmm1, zmm9, zmm4
	vpsubd zmm3, zmm0, zmm1
	vpaddd zmm0, zmm0, zmm1
	vpsrlq zmm4, zmm0, 23
	vmovdqa64 zmm2, zmm10
	vpermt2d zmm2, zmm4, zmm11
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpsrlq zmm4, zmm3, 23
	vmovdqa64 zmm2, zmm10
	vpermt2d zmm2, zmm4, zmm11
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vmovdqa64 zmm1, zmm0
	vpermt2d zmm1, zmm8, zmm3
	vpermt2d zmm0, zmm7, zmm3
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+64], zmm1
	add rdx, 128
	add r8, 256
	sub rcx, 1
	jne 24b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
