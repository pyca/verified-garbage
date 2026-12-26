// The functions of `src/internal/vg_mldsa_add_windows_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_add_windows_avx512:
	.cfi_startproc
	cmp r8, 16
	jb 20f
	mov r10, rcx
	and r8, 1
	shl r8, 10
	mov rax, rsi
	add rax, 2400
	sub rax, r8
	mov r8, rax
	lea rax, {VG_MLDSA_ADD_WINDOWS_AVX512}
	vmovdqu32 zmm0, ZMMWORD PTR [rax+320]
	vmovdqu32 zmm1, ZMMWORD PTR [rax+320]
	vmovdqu32 zmm2, ZMMWORD PTR [rax+384]
	vmovdqu32 zmm3, ZMMWORD PTR [rax+384]
	vmovdqu32 zmm4, ZMMWORD PTR [rax+320]
	vmovdqu32 zmm5, ZMMWORD PTR [rax+320]
	vmovdqu32 zmm6, ZMMWORD PTR [rax+384]
	vmovdqu32 zmm7, ZMMWORD PTR [rax+384]
22:
	mov eax, DWORD PTR [rsi]
	add rax, rdx
	mov r11d, DWORD PTR [rsi+4]
	add r11, rdx
	mov ecx, DWORD PTR [rsi+8]
	add rcx, rdx
	mov r9d, DWORD PTR [rsi+12]
	add r9, rdx
	vmovdqu32 zmm12, ZMMWORD PTR [rax]
	vmovdqu32 zmm13, ZMMWORD PTR [r11]
	vpaddb zmm12, zmm12, zmm13
	vpaddb zmm0, zmm0, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm2, zmm2, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [rax+64]
	vmovdqu32 zmm13, ZMMWORD PTR [r11+64]
	vpaddb zmm12, zmm12, zmm13
	vpaddb zmm1, zmm1, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm3, zmm3, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [rcx]
	vmovdqu32 zmm13, ZMMWORD PTR [r9]
	vpaddb zmm12, zmm12, zmm13
	vpaddb zmm4, zmm4, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm6, zmm6, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [rcx+64]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+64]
	vpaddb zmm12, zmm12, zmm13
	vpaddb zmm5, zmm5, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm7, zmm7, zmm12
	add rsi, 16
	sub r10, 4
	cmp r10, 4
	jae 22b
	test r10, r10
	je 23f
	mov eax, DWORD PTR [rsi]
	add rax, rdx
	mov r11d, DWORD PTR [rsi+4]
	add r11, rdx
	mov ecx, DWORD PTR [rsi+8]
	add rcx, rdx
	vmovdqu32 zmm12, ZMMWORD PTR [rax]
	vmovdqu32 zmm13, ZMMWORD PTR [r11]
	vpaddb zmm12, zmm12, zmm13
	vpaddb zmm0, zmm0, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm2, zmm2, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [rax+64]
	vmovdqu32 zmm13, ZMMWORD PTR [r11+64]
	vpaddb zmm12, zmm12, zmm13
	vpaddb zmm1, zmm1, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm3, zmm3, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [rcx]
	vpaddb zmm4, zmm4, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm6, zmm6, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [rcx+64]
	vpaddb zmm5, zmm5, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm7, zmm7, zmm12
23:
	lea rax, {VG_MLDSA_ADD_WINDOWS_AVX512}
	vmovdqu32 zmm13, ZMMWORD PTR [rax+448]
	vmovdqu32 zmm14, ZMMWORD PTR [rax+512]
	vpsrlq zmm12, zmm0, 4
	vpandnq zmm12, zmm12, zmm14
	vpaddb zmm2, zmm2, zmm12
	vpsllq zmm12, zmm2, 4
	vpandnq zmm12, zmm12, zmm13
	vpaddb zmm0, zmm0, zmm12
	vpsrlq zmm12, zmm1, 4
	vpandnq zmm12, zmm12, zmm14
	vpaddb zmm3, zmm3, zmm12
	vpsllq zmm12, zmm3, 4
	vpandnq zmm12, zmm12, zmm13
	vpaddb zmm1, zmm1, zmm12
	vpsrlq zmm12, zmm4, 4
	vpandnq zmm12, zmm12, zmm14
	vpaddb zmm6, zmm6, zmm12
	vpsllq zmm12, zmm6, 4
	vpandnq zmm12, zmm12, zmm13
	vpaddb zmm4, zmm4, zmm12
	vpsrlq zmm12, zmm5, 4
	vpandnq zmm12, zmm12, zmm14
	vpaddb zmm7, zmm7, zmm12
	vpsllq zmm12, zmm7, 4
	vpandnq zmm12, zmm12, zmm13
	vpaddb zmm5, zmm5, zmm12
	vmovdqu32 zmm14, ZMMWORD PTR [rax+576]
	vpermt2d zmm0, zmm14, zmm0
	vpermt2d zmm1, zmm14, zmm1
	vpermt2d zmm2, zmm14, zmm2
	vpermt2d zmm3, zmm14, zmm3
	vpermt2d zmm4, zmm14, zmm4
	vpermt2d zmm5, zmm14, zmm5
	vpermt2d zmm6, zmm14, zmm6
	vpermt2d zmm7, zmm14, zmm7
	vmovdqu32 zmm15, ZMMWORD PTR [rax+256]
	mov r11d, 0
24:
	vmovdqu32 zmm14, ZMMWORD PTR [rax+r11*1]
	vpshufb zmm12, zmm0, zmm14
	vpshufb zmm13, zmm4, zmm14
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [r8+r11*1]
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rdi+r11*1]
	vpaddd zmm12, zmm12, zmm13
	vpaddd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vpsubd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+r11*1], zmm12
	vpshufb zmm12, zmm1, zmm14
	vpshufb zmm13, zmm5, zmm14
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [r8+r11*1+256]
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rdi+r11*1+256]
	vpaddd zmm12, zmm12, zmm13
	vpaddd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vpsubd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+r11*1+256], zmm12
	vpshufb zmm12, zmm2, zmm14
	vpshufb zmm13, zmm6, zmm14
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [r8+r11*1+512]
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rdi+r11*1+512]
	vpaddd zmm12, zmm12, zmm13
	vpaddd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vpsubd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+r11*1+512], zmm12
	vpshufb zmm12, zmm3, zmm14
	vpshufb zmm13, zmm7, zmm14
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [r8+r11*1+768]
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rdi+r11*1+768]
	vpaddd zmm12, zmm12, zmm13
	vpaddd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vpsubd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+r11*1+768], zmm12
	add r11, 64
	cmp r11, 256
	jne 24b
	jmp 21f
20:
	mov r10, rcx
	and r8, 1
	shl r8, 10
	mov rax, rsi
	add rax, 2400
	sub rax, r8
	mov r8, rax
	lea rax, {VG_MLDSA_ADD_WINDOWS_AVX512}
	vmovdqu32 zmm0, ZMMWORD PTR [rax+320]
	vmovdqu32 zmm1, ZMMWORD PTR [rax+320]
	vmovdqu32 zmm2, ZMMWORD PTR [rax+384]
	vmovdqu32 zmm3, ZMMWORD PTR [rax+384]
	vmovdqu32 zmm4, ZMMWORD PTR [rax+320]
	vmovdqu32 zmm5, ZMMWORD PTR [rax+320]
	vmovdqu32 zmm6, ZMMWORD PTR [rax+384]
	vmovdqu32 zmm7, ZMMWORD PTR [rax+384]
	vmovdqu32 zmm8, ZMMWORD PTR [rax+320]
	vmovdqu32 zmm9, ZMMWORD PTR [rax+320]
	vmovdqu32 zmm10, ZMMWORD PTR [rax+384]
	vmovdqu32 zmm11, ZMMWORD PTR [rax+384]
25:
	mov eax, DWORD PTR [rsi]
	add rax, rdx
	mov r11d, DWORD PTR [rsi+4]
	add r11, rdx
	mov ecx, DWORD PTR [rsi+8]
	add rcx, rdx
	vmovdqu32 zmm12, ZMMWORD PTR [rax]
	vpaddb zmm0, zmm0, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm2, zmm2, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [rax+64]
	vpaddb zmm1, zmm1, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm3, zmm3, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [r11]
	vpaddb zmm4, zmm4, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm6, zmm6, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [r11+64]
	vpaddb zmm5, zmm5, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm7, zmm7, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [rcx]
	vpaddb zmm8, zmm8, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm10, zmm10, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [rcx+64]
	vpaddb zmm9, zmm9, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm11, zmm11, zmm12
	add rsi, 12
	sub r10, 3
	cmp r10, 3
	jae 25b
	test r10, r10
	je 26f
	mov eax, DWORD PTR [rsi]
	add rax, rdx
	vmovdqu32 zmm12, ZMMWORD PTR [rax]
	vpaddb zmm0, zmm0, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm2, zmm2, zmm12
	vmovdqu32 zmm12, ZMMWORD PTR [rax+64]
	vpaddb zmm1, zmm1, zmm12
	vpsrlq zmm12, zmm12, 4
	vpaddb zmm3, zmm3, zmm12
26:
	lea rax, {VG_MLDSA_ADD_WINDOWS_AVX512}
	vmovdqu32 zmm13, ZMMWORD PTR [rax+448]
	vmovdqu32 zmm14, ZMMWORD PTR [rax+512]
	vpsrlq zmm12, zmm0, 4
	vpandnq zmm12, zmm12, zmm14
	vpaddb zmm2, zmm2, zmm12
	vpsllq zmm12, zmm2, 4
	vpandnq zmm12, zmm12, zmm13
	vpaddb zmm0, zmm0, zmm12
	vpsrlq zmm12, zmm1, 4
	vpandnq zmm12, zmm12, zmm14
	vpaddb zmm3, zmm3, zmm12
	vpsllq zmm12, zmm3, 4
	vpandnq zmm12, zmm12, zmm13
	vpaddb zmm1, zmm1, zmm12
	vpsrlq zmm12, zmm4, 4
	vpandnq zmm12, zmm12, zmm14
	vpaddb zmm6, zmm6, zmm12
	vpsllq zmm12, zmm6, 4
	vpandnq zmm12, zmm12, zmm13
	vpaddb zmm4, zmm4, zmm12
	vpsrlq zmm12, zmm5, 4
	vpandnq zmm12, zmm12, zmm14
	vpaddb zmm7, zmm7, zmm12
	vpsllq zmm12, zmm7, 4
	vpandnq zmm12, zmm12, zmm13
	vpaddb zmm5, zmm5, zmm12
	vpsrlq zmm12, zmm8, 4
	vpandnq zmm12, zmm12, zmm14
	vpaddb zmm10, zmm10, zmm12
	vpsllq zmm12, zmm10, 4
	vpandnq zmm12, zmm12, zmm13
	vpaddb zmm8, zmm8, zmm12
	vpsrlq zmm12, zmm9, 4
	vpandnq zmm12, zmm12, zmm14
	vpaddb zmm11, zmm11, zmm12
	vpsllq zmm12, zmm11, 4
	vpandnq zmm12, zmm12, zmm13
	vpaddb zmm9, zmm9, zmm12
	vmovdqu32 zmm14, ZMMWORD PTR [rax+576]
	vpermt2d zmm0, zmm14, zmm0
	vpermt2d zmm1, zmm14, zmm1
	vpermt2d zmm2, zmm14, zmm2
	vpermt2d zmm3, zmm14, zmm3
	vpermt2d zmm4, zmm14, zmm4
	vpermt2d zmm5, zmm14, zmm5
	vpermt2d zmm6, zmm14, zmm6
	vpermt2d zmm7, zmm14, zmm7
	vpermt2d zmm8, zmm14, zmm8
	vpermt2d zmm9, zmm14, zmm9
	vpermt2d zmm10, zmm14, zmm10
	vpermt2d zmm11, zmm14, zmm11
	vmovdqu32 zmm15, ZMMWORD PTR [rax+256]
	mov r11d, 0
27:
	vmovdqu32 zmm14, ZMMWORD PTR [rax+r11*1]
	vpshufb zmm12, zmm0, zmm14
	vpshufb zmm13, zmm4, zmm14
	vpaddd zmm12, zmm12, zmm13
	vpshufb zmm13, zmm8, zmm14
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [r8+r11*1]
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rdi+r11*1]
	vpaddd zmm12, zmm12, zmm13
	vpaddd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vpsubd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+r11*1], zmm12
	vpshufb zmm12, zmm1, zmm14
	vpshufb zmm13, zmm5, zmm14
	vpaddd zmm12, zmm12, zmm13
	vpshufb zmm13, zmm9, zmm14
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [r8+r11*1+256]
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rdi+r11*1+256]
	vpaddd zmm12, zmm12, zmm13
	vpaddd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vpsubd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+r11*1+256], zmm12
	vpshufb zmm12, zmm2, zmm14
	vpshufb zmm13, zmm6, zmm14
	vpaddd zmm12, zmm12, zmm13
	vpshufb zmm13, zmm10, zmm14
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [r8+r11*1+512]
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rdi+r11*1+512]
	vpaddd zmm12, zmm12, zmm13
	vpaddd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vpsubd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+r11*1+512], zmm12
	vpshufb zmm12, zmm3, zmm14
	vpshufb zmm13, zmm7, zmm14
	vpaddd zmm12, zmm12, zmm13
	vpshufb zmm13, zmm11, zmm14
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [r8+r11*1+768]
	vpaddd zmm12, zmm12, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rdi+r11*1+768]
	vpaddd zmm12, zmm12, zmm13
	vpaddd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vpsubd zmm13, zmm12, zmm15
	vpminud zmm12, zmm12, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+r11*1+768], zmm12
	add r11, 64
	cmp r11, 256
	jne 27b
21:
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
