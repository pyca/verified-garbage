// The functions of `src/internal/vg_mldsa_norm_lt_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_norm_lt_avx512:
	.cfi_startproc
	mov esi, esi
	cmp esi, 4190209
	jb 20f
	mov esi, 4190209
20:
	mov eax, esi
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpbroadcastq zmm15, xmm15
	mov eax, -1
	vmovq xmm0, rax
	vpbroadcastd ymm0, xmm0
	vpbroadcastq zmm0, xmm0
	mov ecx, 16
21:
	vmovdqu32 zmm1, ZMMWORD PTR [rdi]
	vpsubd zmm1, zmm1, zmm15
	vpminud zmm0, zmm0, zmm1
	add rdi, 64
	sub rcx, 1
	jne 21b
	vshufi32x4 zmm1, zmm0, zmm0, 78
	vpminud zmm0, zmm0, zmm1
	vshufi32x4 zmm1, zmm0, zmm0, 177
	vpminud zmm0, zmm0, zmm1
	vpshufd zmm1, zmm0, 78
	vpminud zmm0, zmm0, zmm1
	vpshufd zmm1, zmm0, 177
	vpminud zmm0, zmm0, zmm1
	movq rax, xmm0
	mov eax, eax
	add rsi, rsi
	add rax, rsi
	sub rax, 8380418
	shr rax, 63
	xor rax, 1
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
