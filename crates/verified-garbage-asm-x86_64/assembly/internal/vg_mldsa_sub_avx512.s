// The functions of `src/internal/vg_mldsa_sub_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_sub_avx512:
	.cfi_startproc
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpbroadcastq zmm15, xmm15
	mov ecx, 16
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi]
	vpsubd zmm0, zmm0, zmm1
	vpaddd zmm1, zmm0, zmm15
	vpminud zmm0, zmm0, zmm1
	vmovdqu32 ZMMWORD PTR [rdi], zmm0
	add rdi, 64
	add rsi, 64
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
