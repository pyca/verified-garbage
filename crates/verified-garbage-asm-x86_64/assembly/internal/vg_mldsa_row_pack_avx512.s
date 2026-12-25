// The functions of `src/internal/vg_mldsa_row_pack_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_row_pack_avx512:
	mov r9, rcx
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpbroadcastq zmm15, xmm15
	mov eax, 4095
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	vpbroadcastq zmm14, xmm14
	mov eax, 1023
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	vpbroadcastq zmm12, xmm12
	mov eax, 8191
	vmovq xmm7, rax
	vpbroadcastd ymm7, xmm7
	vpbroadcastq zmm7, xmm7
	lea r11, {VG_MLDSA_ROW_PACK_AVX512}
	vmovdqu32 zmm13, ZMMWORD PTR [r11]
	vmovdqu32 zmm9, ZMMWORD PTR [r11+64]
	vmovdqu32 zmm10, ZMMWORD PTR [r11+128]
	vmovdqu32 zmm11, ZMMWORD PTR [r11+192]
	vmovdqu32 zmm8, ZMMWORD PTR [r11+256]
	movabs rax, 1099511627775
	movabs r8, 4503599627370495
	mov ecx, 8
20:
	vmovdqu32 zmm3, ZMMWORD PTR [rdi]
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpaddd zmm3, zmm3, zmm0
	vpsubd zmm0, zmm3, zmm15
	vpminud zmm3, zmm3, zmm0
	vpaddd zmm3, zmm3, zmm14
	vmovdqu32 zmm4, ZMMWORD PTR [rdi+64]
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+64]
	vpaddd zmm4, zmm4, zmm0
	vpsubd zmm0, zmm4, zmm15
	vpminud zmm4, zmm4, zmm0
	vpaddd zmm4, zmm4, zmm14
	vpsrlq zmm0, zmm3, 13
	vpsrlq zmm1, zmm0, 22
	vpternlogd zmm0, zmm1, zmm12, 228
	vpsrlq zmm2, zmm4, 13
	vpsrlq zmm1, zmm2, 22
	vpternlogd zmm2, zmm1, zmm12, 228
	vpermt2d zmm0, zmm13, zmm2
	vpsrlq zmm1, zmm0, 12
	vpternlogd zmm0, zmm1, zmm9, 228
	vpshufb zmm0, zmm0, zmm10
	vpermw zmm1, zmm11, zmm0
	kmovq k1, rax
	vmovdqu8 ZMMWORD PTR [rdx] {k1}, zmm1
	vpsrlq zmm1, zmm3, 19
	vpternlogd zmm3, zmm1, zmm7, 228
	vpsrlq zmm1, zmm4, 19
	vpternlogd zmm4, zmm1, zmm7, 228
	vpermt2d zmm3, zmm13, zmm4
	vpsrlq zmm1, zmm3, 6
	vpternlogd zmm3, zmm1, zmm8, 228
	vmovdqu32 zmm2, ZMMWORD PTR [r11+320]
	vprolvq zmm3, zmm3, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [r11+384]
	vpermw zmm0, zmm0, zmm3
	vmovdqu32 zmm1, ZMMWORD PTR [r11+448]
	vpermw zmm1, zmm1, zmm3
	vmovdqu32 zmm2, ZMMWORD PTR [r11+512]
	vpternlogd zmm0, zmm1, zmm2, 27
	kmovq k1, r8
	vmovdqu8 ZMMWORD PTR [r9] {k1}, zmm0
	add rdi, 128
	add rsi, 128
	add rdx, 40
	add r9, 52
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6
