// The functions of `src/internal/vg_mldsa_unpack_t1_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_unpack_t1_avx512:
	lea rax, {VG_MLDSA_UNPACK_T1_AVX512}
	vmovdqu32 zmm2, ZMMWORD PTR [rax]
	vmovdqu32 zmm3, ZMMWORD PTR [rax+64]
	vmovdqu32 zmm4, ZMMWORD PTR [rax+128]
	mov ecx, 8
20:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+8]
	vshufi32x4 zmm0, zmm0, zmm1, 68
	vpermw zmm1, zmm2, zmm0
	vpermw zmm0, zmm3, zmm0
	vpsllvd zmm1, zmm1, zmm4
	vpsllvd zmm0, zmm0, zmm4
	vpsrld zmm1, zmm1, 22
	vpslld zmm1, zmm1, 13
	vpsrld zmm0, zmm0, 22
	vpslld zmm0, zmm0, 13
	vmovdqu32 ZMMWORD PTR [rsi], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+64], zmm0
	add rdi, 40
	add rsi, 128
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6
