// The functions of `src/internal/vg_mlkem16_cbd2_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_cbd2_avx512:
	.cfi_startproc
	lea r9, {VG_MLKEM_ZETAS_AVX512}
	vmovdqu32 zmm1, ZMMWORD PTR [r9+10560]
	vmovdqu32 zmm2, ZMMWORD PTR [r9+10624]
	vmovdqu32 zmm3, ZMMWORD PTR [r9+10688]
	mov ecx, 8
20:
	vmovdqu xmm0, XMMWORD PTR [rdi]
	vpermw zmm0, zmm1, zmm0
	vpsrlvw zmm0, zmm0, zmm2
	vpermw zmm0, zmm0, zmm3
	vmovdqu32 ZMMWORD PTR [rsi], zmm0
	add rdi, 16
	add rsi, 64
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
