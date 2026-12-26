// The functions of `src/internal/vg_mlkem1024_kpke_keygen_row_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_kpke_keygen_row_avx512:
	.cfi_startproc
	mov r11, rdi
	mov rdi, r8
	mov r8, rdx
	mov rdx, rcx
	lea r9, {VG_MLKEM_ZETAS_AVX512}
	vmovdqu32 zmm15, ZMMWORD PTR [r9]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5312]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+5376]
	vmovdqu32 zmm5, ZMMWORD PTR [r9+5248]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+9856]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+9920]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+9984]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	movabs r9, 281474976710655
	mov eax, 0
	mov ecx, 8
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+512]
	vpmaddwd zmm3, zmm0, zmm1
	vpmaddwd zmm4, zmm0, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1+512]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+1024]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+1536]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1+1024]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+2048]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+2560]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1+1536]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+3584]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vpmullw zmm1, zmm3, zmm13
	vpmullw zmm2, zmm4, zmm13
	vpmaddwd zmm1, zmm1, zmm14
	vpmaddwd zmm2, zmm2, zmm14
	vpsubd zmm3, zmm3, zmm1
	vpsubd zmm4, zmm4, zmm2
	vprold zmm3, zmm3, 16
	vporq zmm3, zmm3, zmm4
	vmovdqu32 ZMMWORD PTR [rdi+rax*1], zmm3
	add rax, 64
	sub rcx, 1
	jne 20b
	mov ecx, 8
21:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx]
	vpaddw zmm0, zmm0, zmm1
	vpmullw zmm1, zmm0, zmm12
	vpmulhw zmm0, zmm0, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm0, zmm0, zmm1
	vpmulhw zmm1, zmm0, zmm5
	vpandq zmm1, zmm1, zmm15
	vpaddw zmm0, zmm0, zmm1
	vpmaddwd zmm0, zmm0, zmm6
	vpshufb zmm0, zmm0, zmm7
	vpermw zmm0, zmm8, zmm0
	kmovq k1, r9
	vmovdqu8 ZMMWORD PTR [r11] {k1}, zmm0
	add r11, 48
	add rdx, 64
	add rdi, 64
	sub rcx, 1
	jne 21b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
