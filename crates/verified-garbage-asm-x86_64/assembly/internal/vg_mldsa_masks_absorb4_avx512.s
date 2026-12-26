// The functions of `src/internal/vg_mldsa_masks_absorb4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_absorb4_avx512:
	.cfi_startproc
	vmovq xmm10, QWORD PTR [r11]
	vpxorq zmm0, zmm0, zmm10
	vmovq xmm10, QWORD PTR [r11+8]
	vpxorq zmm1, zmm1, zmm10
	vmovq xmm10, QWORD PTR [r11+16]
	vpxorq zmm16, zmm16, zmm10
	vmovq xmm10, QWORD PTR [r11+24]
	vpxorq zmm17, zmm17, zmm10
	vmovq xmm10, QWORD PTR [r11+32]
	vpxorq zmm18, zmm18, zmm10
	vmovq xmm10, QWORD PTR [r11+40]
	vpxorq zmm19, zmm19, zmm10
	vmovq xmm10, QWORD PTR [r11+48]
	vpxorq zmm20, zmm20, zmm10
	vmovq xmm10, QWORD PTR [r11+56]
	vpxorq zmm2, zmm2, zmm10
	vmovq xmm10, QWORD PTR [r11+64]
	vpxorq zmm3, zmm3, zmm10
	vmovq xmm10, QWORD PTR [r11+72]
	vpxorq zmm21, zmm21, zmm10
	vmovq xmm10, QWORD PTR [r11+80]
	vpxorq zmm5, zmm5, zmm10
	vmovq xmm10, QWORD PTR [r11+88]
	vpxorq zmm22, zmm22, zmm10
	vmovq xmm10, QWORD PTR [r11+96]
	vpxorq zmm23, zmm23, zmm10
	vmovq xmm10, QWORD PTR [r11+104]
	vpxorq zmm24, zmm24, zmm10
	vmovq xmm10, QWORD PTR [r11+112]
	vpxorq zmm4, zmm4, zmm10
	vmovq xmm10, QWORD PTR [r11+120]
	vpxorq zmm25, zmm25, zmm10
	vmovq xmm10, QWORD PTR [r11+128]
	vpxorq zmm6, zmm6, zmm10
	add r11, 136
	ret
	.cfi_endproc
	.p2align 6
