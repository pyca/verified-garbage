// The functions of `src/internal/vg_mlkem1024_kpke_keygen_row.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_kpke_keygen_row:
	.cfi_startproc
	mov r11, rdi
	mov r8, rdx
	mov rdx, rcx
	lea r9, {VG_MLKEM_ZETAS_AVX2}
	vmovdqu ymm15, YMMWORD PTR [r9]
	vmovdqu ymm13, YMMWORD PTR [r9+6304]
	vmovdqu ymm14, YMMWORD PTR [r9+6336]
	vmovdqu ymm12, YMMWORD PTR [r9+160]
	vmovdqu ymm11, YMMWORD PTR [r9+192]
	vmovdqu ymm10, YMMWORD PTR [r9+8032]
	vmovdqu ymm9, YMMWORD PTR [r9+8064]
	mov eax, 0
20:
	vmovdqu ymm0, YMMWORD PTR [rsi+rax*1]
	vpmaddwd ymm3, ymm0, YMMWORD PTR [r8+rax*1]
	vpmaddwd ymm4, ymm0, YMMWORD PTR [r8+rax*1+512]
	vmovdqu ymm0, YMMWORD PTR [rsi+rax*1+512]
	vpmaddwd ymm1, ymm0, YMMWORD PTR [r8+rax*1+1024]
	vpmaddwd ymm2, ymm0, YMMWORD PTR [r8+rax*1+1536]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+rax*1+1024]
	vpmaddwd ymm1, ymm0, YMMWORD PTR [r8+rax*1+2048]
	vpmaddwd ymm2, ymm0, YMMWORD PTR [r8+rax*1+2560]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+rax*1+1536]
	vpmaddwd ymm1, ymm0, YMMWORD PTR [r8+rax*1+3072]
	vpmaddwd ymm2, ymm0, YMMWORD PTR [r8+rax*1+3584]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vpmullw ymm1, ymm3, ymm13
	vpmullw ymm2, ymm4, ymm13
	vpmaddwd ymm1, ymm1, ymm14
	vpmaddwd ymm2, ymm2, ymm14
	vpsubd ymm3, ymm3, ymm1
	vpsubd ymm4, ymm4, ymm2
	vpsrld ymm3, ymm3, 16
	vpblendw ymm0, ymm3, ymm4, 170
	vpaddw ymm0, ymm0, YMMWORD PTR [rdx+rax*1]
	vpmullw ymm1, ymm0, ymm11
	vpmulhw ymm0, ymm0, ymm12
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm0, ymm0, ymm1
	vpsraw ymm1, ymm0, 15
	vpand ymm1, ymm1, ymm15
	vpaddw ymm0, ymm0, ymm1
	vpmaddwd ymm0, ymm0, ymm10
	vpshufb ymm0, ymm0, ymm9
	vextracti128 xmm1, ymm0, 1
	vpsrldq xmm2, xmm0, 8
	vpslldq xmm1, xmm1, 4
	vpor xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [r11], xmm0
	vmovdqu XMMWORD PTR [r11+8], xmm1
	add r11, 24
	add rax, 32
	cmp rax, 512
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
