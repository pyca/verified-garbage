// The functions of `src/internal/vg_mldsa_montgomery_inv_ntt_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_montgomery_inv_ntt_avx512:
	.cfi_startproc
	lea r9, {VG_MLDSA_ZETAS_AVX512}
	vmovdqu32 zmm15, ZMMWORD PTR [r9]
	vmovdqu32 zmm9, ZMMWORD PTR [r9+64]
	mov rdx, rdi
	mov r8d, 7616
	vmovdqu32 zmm5, ZMMWORD PTR [r9+512]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+256]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+320]
	mov ecx, 8
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+64]
	vmovdqa64 zmm1, zmm0
	vpermt2d zmm1, zmm6, zmm3
	vpermt2d zmm0, zmm5, zmm3
	vpaddd zmm3, zmm0, zmm1
	vpsubd zmm0, zmm0, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+64]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+r8*1+128]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vmovdqa64 zmm1, zmm0
	vpermt2d zmm1, zmm8, zmm3
	vpermt2d zmm0, zmm7, zmm3
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+64], zmm1
	add rdx, 128
	sub r8, 192
	sub rcx, 1
	jne 20b
	add r8, 64
	mov eax, 3
21:
	vmovdqu32 zmm5, ZMMWORD PTR [r9+r8*1]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+r8*1+64]
	sub r8, 128
	mov rdx, rdi
	mov ecx, 8
22:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+64]
	vpaddd zmm3, zmm0, zmm1
	vpsubd zmm0, zmm0, zmm1
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vmovdqa64 zmm1, zmm0
	vpermt2d zmm1, zmm6, zmm3
	vpermt2d zmm0, zmm5, zmm3
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+64], zmm1
	add rdx, 128
	sub r8, 128
	sub rcx, 1
	jne 22b
	sub rax, 1
	jne 21b
	mov rdx, rdi
	mov r8d, 2176
	mov ecx, 4
23:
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
	vpsubd zmm3, zmm1, zmm0
	vpaddd zmm0, zmm0, zmm1
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm13
	vpmuldq zmm4, zmm4, zmm13
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm12
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm1, zmm6, zmm5
	vpaddd zmm5, zmm5, zmm6
	vpsrlq zmm4, zmm1, 32
	vpmuldq zmm2, zmm1, zmm11
	vpmuldq zmm4, zmm4, zmm11
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm1, zmm1, zmm10
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm1, zmm1, zmm2
	vpsubd zmm6, zmm5, zmm0
	vpaddd zmm0, zmm0, zmm5
	vpsrlq zmm4, zmm6, 32
	vpmuldq zmm2, zmm6, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm6, zmm6, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm6, zmm6, zmm2
	vpsubd zmm5, zmm1, zmm3
	vpaddd zmm3, zmm3, zmm1
	vpsrlq zmm4, zmm5, 32
	vpmuldq zmm2, zmm5, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm5, zmm5, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm5, zmm5, zmm2
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+64], zmm3
	vmovdqu32 ZMMWORD PTR [rdx+128], zmm6
	vmovdqu32 ZMMWORD PTR [rdx+192], zmm5
	add rdx, 256
	sub r8, 384
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	vmovdqu32 zmm10, ZMMWORD PTR [r9+768]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+832]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+896]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+960]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+2560]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+2624]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+2688]
	mov ecx, 4
24:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+256]
	vmovdqu32 zmm5, ZMMWORD PTR [rdx+512]
	vmovdqu32 zmm6, ZMMWORD PTR [rdx+768]
	vpsubd zmm3, zmm1, zmm0
	vpaddd zmm0, zmm0, zmm1
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm13
	vpmuldq zmm4, zmm4, zmm13
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm12
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm1, zmm6, zmm5
	vpaddd zmm5, zmm5, zmm6
	vpsrlq zmm4, zmm1, 32
	vpmuldq zmm2, zmm1, zmm11
	vpmuldq zmm4, zmm4, zmm11
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm1, zmm1, zmm10
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm1, zmm1, zmm2
	vpsubd zmm6, zmm5, zmm0
	vpaddd zmm0, zmm0, zmm5
	vpsrlq zmm4, zmm6, 32
	vpmuldq zmm2, zmm6, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm6, zmm6, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm6, zmm6, zmm2
	vpsubd zmm5, zmm1, zmm3
	vpaddd zmm3, zmm3, zmm1
	vpsrlq zmm4, zmm5, 32
	vpmuldq zmm2, zmm5, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm5, zmm5, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm5, zmm5, zmm2
	vmovdqu32 zmm1, ZMMWORD PTR [r9+2752]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm1
	vpmuldq zmm4, zmm4, zmm1
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm14
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm1
	vpmuldq zmm4, zmm4, zmm1
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm14
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpaddd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpsubd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpaddd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vpsubd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vpaddd zmm2, zmm6, zmm15
	vpminud zmm6, zmm6, zmm2
	vpsubd zmm2, zmm6, zmm15
	vpminud zmm6, zmm6, zmm2
	vpaddd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vpsubd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+256], zmm3
	vmovdqu32 ZMMWORD PTR [rdx+512], zmm6
	vmovdqu32 ZMMWORD PTR [rdx+768], zmm5
	add rdx, 64
	sub rcx, 1
	jne 24b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
