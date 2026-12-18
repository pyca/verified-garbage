// The functions of `src/internal/vg_mldsa_add_windows_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_add_windows_avx512:
	.cfi_startproc
	lea rax, {VG_MLDSA_ADD_WINDOWS_AVX512}
	vmovdqu32 zmm12, ZMMWORD PTR [rax]
	vmovdqu32 zmm14, ZMMWORD PTR [rax+64]
	vpxord zmm4, zmm4, zmm4
	vpxord zmm5, zmm5, zmm5
	vpxord zmm6, zmm6, zmm6
	vpxord zmm7, zmm7, zmm7
	vpxord zmm8, zmm8, zmm8
	vpxord zmm9, zmm9, zmm9
	vpxord zmm10, zmm10, zmm10
	vpxord zmm11, zmm11, zmm11
	mov r10, rcx
20:
	vpxord zmm0, zmm0, zmm0
	vpxord zmm1, zmm1, zmm1
	vpxord zmm2, zmm2, zmm2
	vpxord zmm3, zmm3, zmm3
	mov r11, r8
	cmp r10, r8
	jb 21f
	jmp 22f
21:
	mov r11, r10
22:
	sub r10, r11
23:
	mov eax, DWORD PTR [rsi]
	add rsi, 4
	add rax, rdx
	vmovdqu32 zmm13, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+64]
	vpaddw zmm1, zmm1, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+128]
	vpaddw zmm2, zmm2, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+192]
	vpaddw zmm3, zmm3, zmm13
	sub r11, 1
	jne 23b
	vpandq zmm13, zmm0, zmm12
	vpaddw zmm4, zmm4, zmm13
	vpshufb zmm0, zmm0, zmm14
	vpaddw zmm8, zmm8, zmm0
	vpandq zmm13, zmm1, zmm12
	vpaddw zmm5, zmm5, zmm13
	vpshufb zmm1, zmm1, zmm14
	vpaddw zmm9, zmm9, zmm1
	vpandq zmm13, zmm2, zmm12
	vpaddw zmm6, zmm6, zmm13
	vpshufb zmm2, zmm2, zmm14
	vpaddw zmm10, zmm10, zmm2
	vpandq zmm13, zmm3, zmm12
	vpaddw zmm7, zmm7, zmm13
	vpshufb zmm3, zmm3, zmm14
	vpaddw zmm11, zmm11, zmm3
	test r10, r10
	jne 20b
	lea rax, {VG_MLDSA_ADD_WINDOWS_AVX512}
	vmovdqu32 zmm12, ZMMWORD PTR [rax+128]
	vmovdqu32 zmm14, ZMMWORD PTR [rax+192]
	vmovdqu32 zmm15, ZMMWORD PTR [rax+256]
	vmovq xmm13, r9
	vpbroadcastq zmm13, xmm13
	vpshufd zmm13, zmm13, 0
	vpshufb zmm0, zmm4, zmm12
	vpshufb zmm1, zmm4, zmm14
	vpshufb zmm2, zmm8, zmm12
	vpshufb zmm3, zmm8, zmm14
	vpunpckldq zmm4, zmm0, zmm2
	vpunpckhdq zmm8, zmm0, zmm2
	vpunpckldq zmm0, zmm1, zmm3
	vpunpckhdq zmm1, zmm1, zmm3
	vshufi32x4 zmm2, zmm4, zmm8, 68
	vshufi32x4 zmm4, zmm4, zmm8, 238
	vshufi32x4 zmm3, zmm0, zmm1, 68
	vshufi32x4 zmm0, zmm0, zmm1, 238
	vshufi32x4 zmm1, zmm2, zmm3, 136
	vshufi32x4 zmm2, zmm2, zmm3, 221
	vshufi32x4 zmm3, zmm4, zmm0, 136
	vshufi32x4 zmm4, zmm4, zmm0, 221
	vmovdqu32 zmm8, ZMMWORD PTR [rdi]
	vpaddd zmm1, zmm1, zmm8
	vpsubd zmm1, zmm1, zmm13
	vpaddd zmm8, zmm1, zmm15
	vpminud zmm1, zmm1, zmm8
	vpsubd zmm8, zmm1, zmm15
	vpminud zmm1, zmm1, zmm8
	vmovdqu32 ZMMWORD PTR [rdi], zmm1
	vmovdqu32 zmm8, ZMMWORD PTR [rdi+64]
	vpaddd zmm2, zmm2, zmm8
	vpsubd zmm2, zmm2, zmm13
	vpaddd zmm8, zmm2, zmm15
	vpminud zmm2, zmm2, zmm8
	vpsubd zmm8, zmm2, zmm15
	vpminud zmm2, zmm2, zmm8
	vmovdqu32 ZMMWORD PTR [rdi+64], zmm2
	vmovdqu32 zmm8, ZMMWORD PTR [rdi+128]
	vpaddd zmm3, zmm3, zmm8
	vpsubd zmm3, zmm3, zmm13
	vpaddd zmm8, zmm3, zmm15
	vpminud zmm3, zmm3, zmm8
	vpsubd zmm8, zmm3, zmm15
	vpminud zmm3, zmm3, zmm8
	vmovdqu32 ZMMWORD PTR [rdi+128], zmm3
	vmovdqu32 zmm8, ZMMWORD PTR [rdi+192]
	vpaddd zmm4, zmm4, zmm8
	vpsubd zmm4, zmm4, zmm13
	vpaddd zmm8, zmm4, zmm15
	vpminud zmm4, zmm4, zmm8
	vpsubd zmm8, zmm4, zmm15
	vpminud zmm4, zmm4, zmm8
	vmovdqu32 ZMMWORD PTR [rdi+192], zmm4
	vpshufb zmm0, zmm5, zmm12
	vpshufb zmm1, zmm5, zmm14
	vpshufb zmm2, zmm9, zmm12
	vpshufb zmm3, zmm9, zmm14
	vpunpckldq zmm5, zmm0, zmm2
	vpunpckhdq zmm9, zmm0, zmm2
	vpunpckldq zmm0, zmm1, zmm3
	vpunpckhdq zmm1, zmm1, zmm3
	vshufi32x4 zmm2, zmm5, zmm9, 68
	vshufi32x4 zmm5, zmm5, zmm9, 238
	vshufi32x4 zmm3, zmm0, zmm1, 68
	vshufi32x4 zmm0, zmm0, zmm1, 238
	vshufi32x4 zmm1, zmm2, zmm3, 136
	vshufi32x4 zmm2, zmm2, zmm3, 221
	vshufi32x4 zmm3, zmm5, zmm0, 136
	vshufi32x4 zmm5, zmm5, zmm0, 221
	vmovdqu32 zmm9, ZMMWORD PTR [rdi+256]
	vpaddd zmm1, zmm1, zmm9
	vpsubd zmm1, zmm1, zmm13
	vpaddd zmm9, zmm1, zmm15
	vpminud zmm1, zmm1, zmm9
	vpsubd zmm9, zmm1, zmm15
	vpminud zmm1, zmm1, zmm9
	vmovdqu32 ZMMWORD PTR [rdi+256], zmm1
	vmovdqu32 zmm9, ZMMWORD PTR [rdi+320]
	vpaddd zmm2, zmm2, zmm9
	vpsubd zmm2, zmm2, zmm13
	vpaddd zmm9, zmm2, zmm15
	vpminud zmm2, zmm2, zmm9
	vpsubd zmm9, zmm2, zmm15
	vpminud zmm2, zmm2, zmm9
	vmovdqu32 ZMMWORD PTR [rdi+320], zmm2
	vmovdqu32 zmm9, ZMMWORD PTR [rdi+384]
	vpaddd zmm3, zmm3, zmm9
	vpsubd zmm3, zmm3, zmm13
	vpaddd zmm9, zmm3, zmm15
	vpminud zmm3, zmm3, zmm9
	vpsubd zmm9, zmm3, zmm15
	vpminud zmm3, zmm3, zmm9
	vmovdqu32 ZMMWORD PTR [rdi+384], zmm3
	vmovdqu32 zmm9, ZMMWORD PTR [rdi+448]
	vpaddd zmm5, zmm5, zmm9
	vpsubd zmm5, zmm5, zmm13
	vpaddd zmm9, zmm5, zmm15
	vpminud zmm5, zmm5, zmm9
	vpsubd zmm9, zmm5, zmm15
	vpminud zmm5, zmm5, zmm9
	vmovdqu32 ZMMWORD PTR [rdi+448], zmm5
	vpshufb zmm0, zmm6, zmm12
	vpshufb zmm1, zmm6, zmm14
	vpshufb zmm2, zmm10, zmm12
	vpshufb zmm3, zmm10, zmm14
	vpunpckldq zmm6, zmm0, zmm2
	vpunpckhdq zmm10, zmm0, zmm2
	vpunpckldq zmm0, zmm1, zmm3
	vpunpckhdq zmm1, zmm1, zmm3
	vshufi32x4 zmm2, zmm6, zmm10, 68
	vshufi32x4 zmm6, zmm6, zmm10, 238
	vshufi32x4 zmm3, zmm0, zmm1, 68
	vshufi32x4 zmm0, zmm0, zmm1, 238
	vshufi32x4 zmm1, zmm2, zmm3, 136
	vshufi32x4 zmm2, zmm2, zmm3, 221
	vshufi32x4 zmm3, zmm6, zmm0, 136
	vshufi32x4 zmm6, zmm6, zmm0, 221
	vmovdqu32 zmm10, ZMMWORD PTR [rdi+512]
	vpaddd zmm1, zmm1, zmm10
	vpsubd zmm1, zmm1, zmm13
	vpaddd zmm10, zmm1, zmm15
	vpminud zmm1, zmm1, zmm10
	vpsubd zmm10, zmm1, zmm15
	vpminud zmm1, zmm1, zmm10
	vmovdqu32 ZMMWORD PTR [rdi+512], zmm1
	vmovdqu32 zmm10, ZMMWORD PTR [rdi+576]
	vpaddd zmm2, zmm2, zmm10
	vpsubd zmm2, zmm2, zmm13
	vpaddd zmm10, zmm2, zmm15
	vpminud zmm2, zmm2, zmm10
	vpsubd zmm10, zmm2, zmm15
	vpminud zmm2, zmm2, zmm10
	vmovdqu32 ZMMWORD PTR [rdi+576], zmm2
	vmovdqu32 zmm10, ZMMWORD PTR [rdi+640]
	vpaddd zmm3, zmm3, zmm10
	vpsubd zmm3, zmm3, zmm13
	vpaddd zmm10, zmm3, zmm15
	vpminud zmm3, zmm3, zmm10
	vpsubd zmm10, zmm3, zmm15
	vpminud zmm3, zmm3, zmm10
	vmovdqu32 ZMMWORD PTR [rdi+640], zmm3
	vmovdqu32 zmm10, ZMMWORD PTR [rdi+704]
	vpaddd zmm6, zmm6, zmm10
	vpsubd zmm6, zmm6, zmm13
	vpaddd zmm10, zmm6, zmm15
	vpminud zmm6, zmm6, zmm10
	vpsubd zmm10, zmm6, zmm15
	vpminud zmm6, zmm6, zmm10
	vmovdqu32 ZMMWORD PTR [rdi+704], zmm6
	vpshufb zmm0, zmm7, zmm12
	vpshufb zmm1, zmm7, zmm14
	vpshufb zmm2, zmm11, zmm12
	vpshufb zmm3, zmm11, zmm14
	vpunpckldq zmm7, zmm0, zmm2
	vpunpckhdq zmm11, zmm0, zmm2
	vpunpckldq zmm0, zmm1, zmm3
	vpunpckhdq zmm1, zmm1, zmm3
	vshufi32x4 zmm2, zmm7, zmm11, 68
	vshufi32x4 zmm7, zmm7, zmm11, 238
	vshufi32x4 zmm3, zmm0, zmm1, 68
	vshufi32x4 zmm0, zmm0, zmm1, 238
	vshufi32x4 zmm1, zmm2, zmm3, 136
	vshufi32x4 zmm2, zmm2, zmm3, 221
	vshufi32x4 zmm3, zmm7, zmm0, 136
	vshufi32x4 zmm7, zmm7, zmm0, 221
	vmovdqu32 zmm11, ZMMWORD PTR [rdi+768]
	vpaddd zmm1, zmm1, zmm11
	vpsubd zmm1, zmm1, zmm13
	vpaddd zmm11, zmm1, zmm15
	vpminud zmm1, zmm1, zmm11
	vpsubd zmm11, zmm1, zmm15
	vpminud zmm1, zmm1, zmm11
	vmovdqu32 ZMMWORD PTR [rdi+768], zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [rdi+832]
	vpaddd zmm2, zmm2, zmm11
	vpsubd zmm2, zmm2, zmm13
	vpaddd zmm11, zmm2, zmm15
	vpminud zmm2, zmm2, zmm11
	vpsubd zmm11, zmm2, zmm15
	vpminud zmm2, zmm2, zmm11
	vmovdqu32 ZMMWORD PTR [rdi+832], zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [rdi+896]
	vpaddd zmm3, zmm3, zmm11
	vpsubd zmm3, zmm3, zmm13
	vpaddd zmm11, zmm3, zmm15
	vpminud zmm3, zmm3, zmm11
	vpsubd zmm11, zmm3, zmm15
	vpminud zmm3, zmm3, zmm11
	vmovdqu32 ZMMWORD PTR [rdi+896], zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [rdi+960]
	vpaddd zmm7, zmm7, zmm11
	vpsubd zmm7, zmm7, zmm13
	vpaddd zmm11, zmm7, zmm15
	vpminud zmm7, zmm7, zmm11
	vpsubd zmm11, zmm7, zmm15
	vpminud zmm7, zmm7, zmm11
	vmovdqu32 ZMMWORD PTR [rdi+960], zmm7
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
