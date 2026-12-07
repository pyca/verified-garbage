// The functions of `src/internal/vg_mldsa_norm_lt_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_norm_lt_avx512:
	mov esi, esi
	cmp esi, 8380417
	jb 20f
	mov esi, 8380417
20:
	mov eax, esi
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 8380417
	sub eax, esi
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, -1
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	vshufi32x4 zmm8, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
	mov ecx, 16
21:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vpsubd zmm1, zmm0, zmm8
	vpsubd zmm2, zmm9, zmm0
	vporq zmm1, zmm1, zmm2
	vpandq zmm10, zmm10, zmm1
	add rdi, 64
	sub rcx, 1
	jne 21b
	vshufi32x4 zmm1, zmm10, zmm10, 78
	vpandq zmm10, zmm10, zmm1
	vpsrad ymm10, ymm10, 31
	vpmovmskb eax, ymm10
	vzeroupper
	add rax, 1
	shr rax, 32
	ret
	.p2align 6
