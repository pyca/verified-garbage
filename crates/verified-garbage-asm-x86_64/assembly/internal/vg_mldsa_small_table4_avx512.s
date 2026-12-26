// The functions of `src/internal/vg_mldsa_small_table4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_small_table4_avx512:
	.cfi_startproc
	lea rax, {VG_MLDSA_SMALL_TBL}
	vmovdqu ymm4, YMMWORD PTR [rax+64]
	mov eax, 252645135
	vmovq xmm2, rax
	vpbroadcastd ymm2, xmm2
	mov eax, 0
	vmovq xmm3, rax
	vpbroadcastd ymm3, xmm3
	mov ecx, 2
20:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm4
	vpsllq ymm1, ymm0, 4
	vpor ymm0, ymm0, ymm1
	vpand ymm0, ymm0, ymm2
	vmovdqa ymm8, ymm0
	vbroadcasti128 ymm0, XMMWORD PTR [rdi+64]
	vpshufb ymm0, ymm0, ymm4
	vpsllq ymm1, ymm0, 4
	vpor ymm0, ymm0, ymm1
	vpand ymm0, ymm0, ymm2
	vmovdqa ymm9, ymm0
	vpxor ymm10, ymm8, ymm2
	vpxor ymm11, ymm9, ymm2
	vpsllq ymm1, ymm9, 4
	vpor ymm1, ymm1, ymm8
	vmovdqu YMMWORD PTR [rsi], ymm1
	vmovdqu YMMWORD PTR [rsi+512], ymm1
	vpsllq ymm1, ymm10, 4
	vpor ymm1, ymm1, ymm9
	vmovdqu YMMWORD PTR [rsi+128], ymm1
	vmovdqu YMMWORD PTR [rsi+640], ymm1
	vpsllq ymm1, ymm11, 4
	vpor ymm1, ymm1, ymm10
	vmovdqu YMMWORD PTR [rsi+256], ymm1
	vmovdqu YMMWORD PTR [rsi+768], ymm1
	vpsllq ymm1, ymm8, 4
	vpor ymm1, ymm1, ymm11
	vmovdqu YMMWORD PTR [rsi+384], ymm1
	vbroadcasti128 ymm0, XMMWORD PTR [rdi+16]
	vpshufb ymm0, ymm0, ymm4
	vpsllq ymm1, ymm0, 4
	vpor ymm0, ymm0, ymm1
	vpand ymm0, ymm0, ymm2
	vmovdqa ymm8, ymm0
	vbroadcasti128 ymm0, XMMWORD PTR [rdi+80]
	vpshufb ymm0, ymm0, ymm4
	vpsllq ymm1, ymm0, 4
	vpor ymm0, ymm0, ymm1
	vpand ymm0, ymm0, ymm2
	vmovdqa ymm9, ymm0
	vpxor ymm10, ymm8, ymm2
	vpxor ymm11, ymm9, ymm2
	vpsllq ymm1, ymm9, 4
	vpor ymm1, ymm1, ymm8
	vmovdqu YMMWORD PTR [rsi+32], ymm1
	vmovdqu YMMWORD PTR [rsi+544], ymm1
	vpsllq ymm1, ymm10, 4
	vpor ymm1, ymm1, ymm9
	vmovdqu YMMWORD PTR [rsi+160], ymm1
	vmovdqu YMMWORD PTR [rsi+672], ymm1
	vpsllq ymm1, ymm11, 4
	vpor ymm1, ymm1, ymm10
	vmovdqu YMMWORD PTR [rsi+288], ymm1
	vmovdqu YMMWORD PTR [rsi+800], ymm1
	vpsllq ymm1, ymm8, 4
	vpor ymm1, ymm1, ymm11
	vmovdqu YMMWORD PTR [rsi+416], ymm1
	add rdi, 32
	add rsi, 64
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
