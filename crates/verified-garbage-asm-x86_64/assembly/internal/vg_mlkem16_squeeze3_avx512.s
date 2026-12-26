// The functions of `src/internal/vg_mlkem16_squeeze3_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_squeeze3_avx512:
	mov eax, dword ptr {VG_CPU_FEATURES}
	test rax, 285212672
	lea rdx, {VG_KECCAK_RC_X8}
	mov rax, -1536
	jne 20f
22:
	vmovdqa64 ymm14, ymm17
	vmovdqa64 ymm13, ymm1
	vpternlogq ymm14, ymm3, ymm24, 150
	vmovdqa64 ymm12, ymm18
	vpternlogq ymm12, ymm21, ymm4, 150
	vmovdqa64 ymm10, ymm0
	vpternlogq ymm10, ymm19, ymm5, 150
	vmovdqa64 ymm11, ymm16
	vpternlogq ymm11, ymm2, ymm23, 150
	vpternlogq ymm11, ymm7, ymm30, 150
	vprorq ymm31, ymm11, 63
	vpternlogq ymm13, ymm20, ymm22, 150
	vpternlogq ymm10, ymm25, ymm28, 150
	vpternlogq ymm22, ymm10, ymm31, 150
	vpternlogq ymm13, ymm6, ymm29, 150
	vpternlogq ymm6, ymm10, ymm31, 150
	vpternlogq ymm12, ymm27, ymm9, 150
	vpternlogq ymm20, ymm10, ymm31, 150
	vpternlogq ymm29, ymm10, ymm31, 150
	vpternlogq ymm1, ymm10, ymm31, 150
	vprorq ymm31, ymm12, 63
	vpternlogq ymm3, ymm11, ymm31, 150
	vpternlogq ymm14, ymm26, ymm8, 150
	vpternlogq ymm8, ymm11, ymm31, 150
	vprorq ymm10, ymm10, 63
	vpternlogq ymm18, ymm14, ymm10, 150
	vpternlogq ymm17, ymm11, ymm31, 150
	vpternlogq ymm26, ymm11, ymm31, 150
	vpternlogq ymm24, ymm11, ymm31, 150
	vprorq ymm11, ymm14, 63
	vpternlogq ymm30, ymm13, ymm11, 150
	vpternlogq ymm9, ymm14, ymm10, 150
	vpternlogq ymm16, ymm13, ymm11, 150
	vprorq ymm31, ymm13, 63
	vpternlogq ymm28, ymm12, ymm31, 150
	vpternlogq ymm25, ymm12, ymm31, 150
	vpternlogq ymm0, ymm12, ymm31, 150
	vpternlogq ymm19, ymm12, ymm31, 150
	vpternlogq ymm5, ymm12, ymm31, 150
	vprorq ymm12, ymm20, 20
	vpternlogq ymm23, ymm13, ymm11, 150
	vprorq ymm31, ymm22, 54
	vprorq ymm20, ymm26, 43
	vprorq ymm26, ymm9, 50
	vprorq ymm9, ymm23, 21
	vpternlogq ymm21, ymm14, ymm10, 150
	vprorq ymm22, ymm6, 19
	vprorq ymm5, ymm5, 61
	vpternlogq ymm4, ymm14, ymm10, 150
	vmovdqa64 ymm23, ymm12
	vprorq ymm6, ymm17, 36
	vpternlogq ymm27, ymm14, ymm10, 150
	vprorq ymm14, ymm1, 63
	vprorq ymm1, ymm24, 39
	vpternlogq ymm23, ymm9, ymm20, 210
	vprorq ymm17, ymm21, 44
	vprorq ymm21, ymm30, 3
	vpternlogq ymm7, ymm13, ymm11, 150
	vpternlogq ymm2, ymm13, ymm11, 150
	vprorq ymm24, ymm27, 56
	vprorq ymm27, ymm2, 58
	vprorq ymm13, ymm29, 62
	vmovdqu ymm15, YMMWORD PTR [rdx+rax*1+1536]
	vmovdqa64 ymm2, ymm9
	vpternlogq ymm9, ymm20, ymm26, 210
	vmovdqa64 ymm11, ymm21
	vmovdqa64 ymm30, ymm22
	vpternlogq ymm30, ymm21, ymm6, 210
	vpternlogq ymm21, ymm6, ymm17, 210
	vpternlogq ymm6, ymm17, ymm5, 210
	vpternlogq ymm17, ymm5, ymm22, 210
	vpternlogq ymm5, ymm22, ymm11, 210
	vmovdqa64 ymm11, ymm9
	vprorq ymm22, ymm8, 8
	vprorq ymm8, ymm18, 37
	vpternlogq ymm20, ymm26, ymm0, 210
	vprorq ymm28, ymm28, 46
	vprorq ymm19, ymm19, 28
	vprorq ymm18, ymm7, 49
	vpternlogq ymm26, ymm0, ymm12, 210
	vmovdqa64 ymm7, ymm31
	vprorq ymm29, ymm3, 9
	vpternlogq ymm0, ymm12, ymm2, 210
	vmovdqa64 ymm2, ymm14
	vmovdqa64 ymm10, ymm27
	vprorq ymm3, ymm4, 25
	vpternlogq ymm2, ymm27, ymm1, 210
	vpternlogq ymm27, ymm1, ymm24, 210
	vpternlogq ymm1, ymm24, ymm28, 210
	vpternlogq ymm11, ymm5, ymm1, 150
	vprorq ymm25, ymm25, 23
	vpxorq ymm0, ymm0, ymm15
	vprorq ymm4, ymm16, 2
	vmovdqa64 ymm16, ymm13
	vpternlogq ymm24, ymm28, ymm14, 210
	vpternlogq ymm28, ymm14, ymm10, 210
	vmovdqa64 ymm10, ymm18
	vmovdqa64 ymm14, ymm4
	vmovdqa64 ymm12, ymm26
	vpternlogq ymm12, ymm21, ymm28, 150
	vpternlogq ymm7, ymm18, ymm22, 210
	vpternlogq ymm18, ymm22, ymm8, 210
	vpternlogq ymm22, ymm8, ymm19, 210
	vpternlogq ymm8, ymm19, ymm31, 210
	vpternlogq ymm19, ymm31, ymm10, 210
	vpternlogq ymm16, ymm4, ymm29, 210
	vpternlogq ymm4, ymm29, ymm3, 210
	vpternlogq ymm29, ymm3, ymm25, 210
	vpternlogq ymm12, ymm22, ymm16, 150
	vpternlogq ymm3, ymm25, ymm13, 210
	vmovdqa64 ymm10, ymm0
	vprorq ymm31, ymm12, 63
	vpternlogq ymm25, ymm13, ymm14, 210
	vmovdqa64 ymm13, ymm23
	vpternlogq ymm13, ymm17, ymm27, 150
	vpternlogq ymm11, ymm7, ymm3, 150
	vprorq ymm14, ymm11, 63
	vpternlogq ymm10, ymm6, ymm2, 150
	vpternlogq ymm13, ymm19, ymm29, 150
	vpternlogq ymm10, ymm8, ymm4, 150
	vpternlogq ymm17, ymm10, ymm14, 150
	vpternlogq ymm23, ymm10, ymm14, 150
	vpternlogq ymm19, ymm10, ymm14, 150
	vpternlogq ymm29, ymm10, ymm14, 150
	vpternlogq ymm27, ymm10, ymm14, 150
	vmovdqa64 ymm14, ymm20
	vpternlogq ymm14, ymm30, ymm24, 150
	vpternlogq ymm30, ymm11, ymm31, 150
	vpternlogq ymm14, ymm18, ymm25, 150
	vprorq ymm10, ymm10, 63
	vpternlogq ymm16, ymm14, ymm10, 150
	vpternlogq ymm25, ymm11, ymm31, 150
	vpternlogq ymm18, ymm11, ymm31, 150
	vpternlogq ymm20, ymm11, ymm31, 150
	vpternlogq ymm24, ymm11, ymm31, 150
	vprorq ymm11, ymm14, 63
	vpternlogq ymm3, ymm13, ymm11, 150
	vprorq ymm31, ymm29, 62
	vpternlogq ymm22, ymm14, ymm10, 150
	vprorq ymm29, ymm13, 63
	vpternlogq ymm6, ymm12, ymm29, 150
	vpternlogq ymm0, ymm12, ymm29, 150
	vpternlogq ymm28, ymm14, ymm10, 150
	vpternlogq ymm21, ymm14, ymm10, 150
	vpternlogq ymm26, ymm14, ymm10, 150
	vprorq ymm10, ymm19, 19
	vprorq ymm19, ymm20, 36
	vprorq ymm20, ymm21, 44
	vprorq ymm21, ymm3, 3
	vpternlogq ymm4, ymm12, ymm29, 150
	vpternlogq ymm2, ymm12, ymm29, 150
	vprorq ymm2, ymm2, 61
	vmovdqu ymm15, YMMWORD PTR [rdx+rax*1+1600]
	vpternlogq ymm8, ymm12, ymm29, 150
	vprorq ymm12, ymm23, 63
	vprorq ymm29, ymm17, 20
	vprorq ymm17, ymm18, 43
	vprorq ymm4, ymm4, 46
	vpternlogq ymm1, ymm13, ymm11, 150
	vprorq ymm18, ymm16, 50
	vprorq ymm16, ymm1, 21
	vpternlogq ymm5, ymm13, ymm11, 150
	vmovdqa64 ymm3, ymm10
	vpternlogq ymm3, ymm21, ymm19, 210
	vprorq ymm23, ymm24, 39
	vprorq ymm24, ymm22, 56
	vprorq ymm22, ymm5, 58
	vmovdqa64 ymm5, ymm16
	vprorq ymm14, ymm27, 54
	vmovdqa64 ymm1, ymm29
	vpternlogq ymm1, ymm16, ymm17, 210
	vpternlogq ymm16, ymm17, ymm18, 210
	vpternlogq ymm9, ymm13, ymm11, 150
	vpternlogq ymm17, ymm18, ymm0, 210
	vpternlogq ymm7, ymm13, ymm11, 150
	vpternlogq ymm18, ymm0, ymm29, 210
	vpternlogq ymm0, ymm29, ymm5, 210
	vmovdqa64 ymm13, ymm21
	vmovdqa64 ymm5, ymm12
	vprorq ymm6, ymm6, 28
	vprorq ymm29, ymm30, 9
	vprorq ymm30, ymm28, 25
	vprorq ymm28, ymm9, 2
	vprorq ymm27, ymm25, 8
	vprorq ymm25, ymm26, 37
	vprorq ymm26, ymm7, 49
	vpxorq ymm0, ymm0, ymm15
	vpternlogq ymm5, ymm22, ymm23, 210
	vmovdqa64 ymm11, ymm22
	vpternlogq ymm22, ymm23, ymm24, 210
	vpternlogq ymm23, ymm24, ymm4, 210
	vpternlogq ymm24, ymm4, ymm12, 210
	vpternlogq ymm4, ymm12, ymm11, 210
	vpternlogq ymm21, ymm19, ymm20, 210
	vpternlogq ymm19, ymm20, ymm2, 210
	vmovdqa64 ymm9, ymm31
	vmovdqa64 ymm12, ymm28
	vpternlogq ymm20, ymm2, ymm10, 210
	vmovdqa64 ymm11, ymm26
	vmovdqa64 ymm7, ymm14
	vpternlogq ymm7, ymm26, ymm27, 210
	vpternlogq ymm26, ymm27, ymm25, 210
	vprorq ymm8, ymm8, 23
	vpternlogq ymm9, ymm28, ymm29, 210
	vpternlogq ymm28, ymm29, ymm30, 210
	vpternlogq ymm27, ymm25, ymm6, 210
	vpternlogq ymm29, ymm30, ymm8, 210
	vpternlogq ymm30, ymm8, ymm31, 210
	vpternlogq ymm2, ymm10, ymm13, 210
	vpternlogq ymm25, ymm6, ymm14, 210
	vpternlogq ymm6, ymm14, ymm11, 210
	vpternlogq ymm8, ymm31, ymm12, 210
	add rax, 128
	jne 22b
	jmp 21f
20:
23:
	vpxorq ymm12, ymm0, ymm19
	vpxorq ymm11, ymm16, ymm2
	vpxorq ymm10, ymm18, ymm21
	vpxorq ymm10, ymm10, ymm4
	vpxorq ymm11, ymm11, ymm23
	vpternlogq ymm10, ymm27, ymm9, 150
	vpxorq ymm15, ymm1, ymm20
	vprorq ymm31, ymm10, 63
	vpxorq ymm15, ymm15, ymm22
	vpxorq ymm14, ymm17, ymm3
	vpxorq ymm13, ymm14, ymm24
	vpternlogq ymm15, ymm6, ymm29, 150
	vprorq ymm14, ymm15, 63
	vpxorq ymm14, ymm14, ymm10
	vpxorq ymm12, ymm12, ymm5
	vpxorq ymm0, ymm0, ymm14
	vpternlogq ymm11, ymm7, ymm30, 150
	vpxorq ymm10, ymm31, ymm11
	vprorq ymm11, ymm11, 63
	vpternlogq ymm12, ymm25, ymm28, 150
	vpxorq ymm11, ymm11, ymm12
	vprorq ymm12, ymm12, 63
	vpternlogq ymm13, ymm26, ymm8, 150
	vpxorq ymm12, ymm12, ymm13
	vpxorq ymm20, ymm20, ymm11
	vprorq ymm13, ymm13, 63
	vpxorq ymm13, ymm13, ymm15
	vpxorq ymm9, ymm9, ymm12
	vprorq ymm15, ymm20, 20
	vpxorq ymm27, ymm27, ymm12
	vpxorq ymm31, ymm26, ymm10
	vprorq ymm26, ymm9, 50
	vpxorq ymm9, ymm23, ymm13
	vmovdqa64 ymm23, ymm15
	vprorq ymm9, ymm9, 21
	vpxorq ymm18, ymm18, ymm12
	vprorq ymm20, ymm31, 43
	vpternlogq ymm23, ymm9, ymm20, 210
	vpxorq ymm4, ymm4, ymm12
	vpxorq ymm12, ymm21, ymm12
	vpxorq ymm31, ymm5, ymm14
	vpxorq ymm21, ymm30, ymm13
	vprorq ymm5, ymm31, 61
	vpxorq ymm28, ymm28, ymm14
	vpxorq ymm31, ymm17, ymm10
	vprorq ymm17, ymm12, 44
	vmovdqa64 ymm30, ymm9
	vprorq ymm28, ymm28, 46
	vpxorq ymm12, ymm6, ymm11
	vprorq ymm6, ymm31, 36
	vpxorq ymm31, ymm8, ymm10
	vpxorq ymm1, ymm1, ymm11
	vpternlogq ymm9, ymm20, ymm26, 210
	vpternlogq ymm20, ymm26, ymm0, 210
	vprorq ymm21, ymm21, 3
	vpternlogq ymm26, ymm0, ymm15, 210
	vpternlogq ymm0, ymm15, ymm30, 210
	vmovdqu ymm15, YMMWORD PTR [rdx+rax*1+1536]
	vpxorq ymm0, ymm0, ymm15
	vprorq ymm15, ymm12, 19
	vprorq ymm12, ymm1, 63
	vpxorq ymm2, ymm2, ymm13
	vmovdqa64 ymm30, ymm15
	vpxorq ymm25, ymm25, ymm14
	vprorq ymm25, ymm25, 23
	vpxorq ymm1, ymm24, ymm10
	vprorq ymm24, ymm27, 56
	vpternlogq ymm30, ymm21, ymm6, 210
	vprorq ymm1, ymm1, 39
	vpxorq ymm7, ymm7, ymm13
	vprorq ymm27, ymm2, 58
	vprorq ymm8, ymm18, 37
	vprorq ymm18, ymm7, 49
	vpxorq ymm3, ymm3, ymm10
	vmovdqa64 ymm2, ymm21
	vpxorq ymm22, ymm22, ymm11
	vprorq ymm10, ymm22, 54
	vpternlogq ymm21, ymm6, ymm17, 210
	vpternlogq ymm6, ymm17, ymm5, 210
	vpternlogq ymm17, ymm5, ymm15, 210
	vpternlogq ymm5, ymm15, ymm2, 210
	vmovdqa64 ymm7, ymm10
	vpxorq ymm19, ymm19, ymm14
	vprorq ymm19, ymm19, 28
	vprorq ymm22, ymm31, 8
	vmovdqa64 ymm31, ymm27
	vpxorq ymm11, ymm29, ymm11
	vprorq ymm29, ymm3, 9
	vmovdqa64 ymm2, ymm12
	vpxorq ymm16, ymm16, ymm13
	vpternlogq ymm2, ymm27, ymm1, 210
	vpternlogq ymm27, ymm1, ymm24, 210
	vpternlogq ymm1, ymm24, ymm28, 210
	vpternlogq ymm24, ymm28, ymm12, 210
	vprorq ymm3, ymm4, 25
	vprorq ymm4, ymm16, 2
	vpternlogq ymm7, ymm18, ymm22, 210
	vpternlogq ymm28, ymm12, ymm31, 210
	vmovdqa64 ymm12, ymm18
	vpternlogq ymm18, ymm22, ymm8, 210
	vpternlogq ymm22, ymm8, ymm19, 210
	vpternlogq ymm8, ymm19, ymm10, 210
	vpternlogq ymm19, ymm10, ymm12, 210
	vprorq ymm14, ymm11, 62
	vmovdqa64 ymm16, ymm14
	vpxorq ymm11, ymm26, ymm21
	vpternlogq ymm16, ymm4, ymm29, 210
	vmovdqa64 ymm10, ymm4
	vpternlogq ymm4, ymm29, ymm3, 210
	vpternlogq ymm29, ymm3, ymm25, 210
	vpxorq ymm31, ymm23, ymm17
	vpternlogq ymm3, ymm25, ymm14, 210
	vpxorq ymm12, ymm0, ymm6
	vpxorq ymm15, ymm31, ymm27
	vpternlogq ymm15, ymm19, ymm29, 150
	vprorq ymm13, ymm15, 63
	vpternlogq ymm25, ymm14, ymm10, 210
	vpxorq ymm31, ymm11, ymm28
	vpxorq ymm10, ymm9, ymm5
	vpternlogq ymm31, ymm22, ymm16, 150
	vpxorq ymm14, ymm13, ymm31
	vpxorq ymm13, ymm10, ymm1
	vpternlogq ymm13, ymm7, ymm3, 150
	vprorq ymm11, ymm13, 63
	vprorq ymm10, ymm31, 63
	vpxorq ymm31, ymm20, ymm30
	vpxorq ymm10, ymm10, ymm13
	vpxorq ymm13, ymm31, ymm24
	vpxorq ymm31, ymm12, ymm2
	vpternlogq ymm13, ymm18, ymm25, 150
	vpternlogq ymm31, ymm8, ymm4, 150
	vprorq ymm12, ymm31, 63
	vpxorq ymm11, ymm11, ymm31
	vprorq ymm31, ymm13, 63
	vpxorq ymm12, ymm12, ymm13
	vpxorq ymm13, ymm31, ymm15
	vpxorq ymm15, ymm17, ymm11
	vpxorq ymm31, ymm1, ymm13
	vpxorq ymm0, ymm0, ymm14
	vpxorq ymm17, ymm18, ymm10
	vpxorq ymm18, ymm16, ymm12
	vprorq ymm16, ymm31, 21
	vprorq ymm17, ymm17, 43
	vprorq ymm15, ymm15, 20
	vmovdqa64 ymm1, ymm15
	vpternlogq ymm1, ymm16, ymm17, 210
	vprorq ymm18, ymm18, 50
	vmovdqa64 ymm31, ymm16
	vpxorq ymm4, ymm4, ymm14
	vpxorq ymm2, ymm2, ymm14
	vpternlogq ymm16, ymm17, ymm18, 210
	vpternlogq ymm17, ymm18, ymm0, 210
	vpternlogq ymm18, ymm0, ymm15, 210
	vpxorq ymm20, ymm20, ymm10
	vpternlogq ymm0, ymm15, ymm31, 210
	vpxorq ymm15, ymm19, ymm11
	vprorq ymm19, ymm20, 36
	vprorq ymm31, ymm15, 19
	vpxorq ymm20, ymm21, ymm12
	vprorq ymm20, ymm20, 44
	vmovdqu ymm15, YMMWORD PTR [rdx+rax*1+1600]
	vpxorq ymm0, ymm0, ymm15
	vpxorq ymm21, ymm3, ymm13
	vprorq ymm21, ymm21, 3
	vpxorq ymm3, ymm23, ymm11
	vprorq ymm2, ymm2, 61
	vpxorq ymm7, ymm7, ymm13
	vpxorq ymm6, ymm6, ymm14
	vpxorq ymm23, ymm24, ymm10
	vpxorq ymm24, ymm22, ymm12
	vpxorq ymm15, ymm5, ymm13
	vprorq ymm22, ymm15, 58
	vpxorq ymm5, ymm25, ymm10
	vprorq ymm23, ymm23, 39
	vmovdqa64 ymm15, ymm21
	vpxorq ymm14, ymm8, ymm14
	vprorq ymm8, ymm3, 63
	vpxorq ymm27, ymm27, ymm11
	vpxorq ymm29, ymm29, ymm11
	vmovdqa64 ymm3, ymm31
	vprorq ymm24, ymm24, 56
	vprorq ymm4, ymm4, 46
	vpternlogq ymm3, ymm21, ymm19, 210
	vpternlogq ymm21, ymm19, ymm20, 210
	vpternlogq ymm19, ymm20, ymm2, 210
	vpternlogq ymm20, ymm2, ymm31, 210
	vpxorq ymm11, ymm26, ymm12
	vprorq ymm26, ymm7, 49
	vprorq ymm25, ymm11, 37
	vpxorq ymm9, ymm9, ymm13
	vprorq ymm6, ymm6, 28
	vprorq ymm13, ymm27, 54
	vpxorq ymm12, ymm28, ymm12
	vprorq ymm28, ymm9, 2
	vmovdqa64 ymm7, ymm13
	vprorq ymm27, ymm5, 8
	vpternlogq ymm2, ymm31, ymm15, 210
	vmovdqa64 ymm15, ymm26
	vprorq ymm11, ymm29, 62
	vpxorq ymm29, ymm30, ymm10
	vprorq ymm30, ymm12, 25
	vmovdqa64 ymm5, ymm8
	vpternlogq ymm5, ymm22, ymm23, 210
	vmovdqa64 ymm12, ymm22
	vpternlogq ymm22, ymm23, ymm24, 210
	vpternlogq ymm23, ymm24, ymm4, 210
	vpternlogq ymm24, ymm4, ymm8, 210
	vpternlogq ymm4, ymm8, ymm12, 210
	vmovdqa64 ymm9, ymm11
	vprorq ymm29, ymm29, 9
	vmovdqa64 ymm31, ymm28
	vpternlogq ymm9, ymm28, ymm29, 210
	vpternlogq ymm7, ymm26, ymm27, 210
	vpternlogq ymm26, ymm27, ymm25, 210
	vpternlogq ymm27, ymm25, ymm6, 210
	vprorq ymm8, ymm14, 23
	vpternlogq ymm25, ymm6, ymm13, 210
	vpternlogq ymm6, ymm13, ymm15, 210
	vpternlogq ymm28, ymm29, ymm30, 210
	vpternlogq ymm29, ymm30, ymm8, 210
	vpternlogq ymm30, ymm8, ymm11, 210
	vpternlogq ymm8, ymm11, ymm31, 210
	add rax, 128
	jne 23b
21:
	vmovdqa64 ymm10, ymm0
	vmovdqa64 ymm11, ymm1
	vmovdqa64 ymm12, ymm16
	vmovdqa64 ymm13, ymm17
	vpunpcklqdq ymm14, ymm10, ymm11
	vpunpckhqdq ymm10, ymm10, ymm11
	vpunpcklqdq ymm15, ymm12, ymm13
	vpunpckhqdq ymm11, ymm12, ymm13
	vperm2i128 ymm12, ymm10, ymm11, 32
	vmovdqu64 YMMWORD PTR [r15], ymm12
	vperm2i128 ymm12, ymm14, ymm15, 49
	vmovdqu64 YMMWORD PTR [r15+504], ymm12
	vperm2i128 ymm12, ymm10, ymm11, 49
	vmovdqu64 YMMWORD PTR [r15+1008], ymm12
	vmovdqa64 ymm10, ymm18
	vmovdqa64 ymm11, ymm19
	vmovdqa64 ymm12, ymm20
	vmovdqa64 ymm13, ymm2
	vpunpcklqdq ymm14, ymm10, ymm11
	vpunpckhqdq ymm10, ymm10, ymm11
	vpunpcklqdq ymm15, ymm12, ymm13
	vpunpckhqdq ymm11, ymm12, ymm13
	vperm2i128 ymm12, ymm10, ymm11, 32
	vmovdqu64 YMMWORD PTR [r15+32], ymm12
	vperm2i128 ymm12, ymm14, ymm15, 49
	vmovdqu64 YMMWORD PTR [r15+536], ymm12
	vperm2i128 ymm12, ymm10, ymm11, 49
	vmovdqu64 YMMWORD PTR [r15+1040], ymm12
	vmovdqa64 ymm10, ymm3
	vmovdqa64 ymm11, ymm21
	vmovdqa64 ymm12, ymm5
	vmovdqa64 ymm13, ymm22
	vpunpcklqdq ymm14, ymm10, ymm11
	vpunpckhqdq ymm10, ymm10, ymm11
	vpunpcklqdq ymm15, ymm12, ymm13
	vpunpckhqdq ymm11, ymm12, ymm13
	vperm2i128 ymm12, ymm10, ymm11, 32
	vmovdqu64 YMMWORD PTR [r15+64], ymm12
	vperm2i128 ymm12, ymm14, ymm15, 49
	vmovdqu64 YMMWORD PTR [r15+568], ymm12
	vperm2i128 ymm12, ymm10, ymm11, 49
	vmovdqu64 YMMWORD PTR [r15+1072], ymm12
	vmovdqa64 ymm10, ymm23
	vmovdqa64 ymm11, ymm24
	vmovdqa64 ymm12, ymm4
	vmovdqa64 ymm13, ymm25
	vpunpcklqdq ymm14, ymm10, ymm11
	vpunpckhqdq ymm10, ymm10, ymm11
	vpunpcklqdq ymm15, ymm12, ymm13
	vpunpckhqdq ymm11, ymm12, ymm13
	vperm2i128 ymm12, ymm10, ymm11, 32
	vmovdqu64 YMMWORD PTR [r15+96], ymm12
	vperm2i128 ymm12, ymm14, ymm15, 49
	vmovdqu64 YMMWORD PTR [r15+600], ymm12
	vperm2i128 ymm12, ymm10, ymm11, 49
	vmovdqu64 YMMWORD PTR [r15+1104], ymm12
	vmovdqa64 ymm10, ymm6
	vmovdqa64 ymm11, ymm7
	vmovdqa64 ymm12, ymm26
	vmovdqa64 ymm13, ymm27
	vpunpcklqdq ymm14, ymm10, ymm11
	vpunpckhqdq ymm10, ymm10, ymm11
	vpunpcklqdq ymm15, ymm12, ymm13
	vpunpckhqdq ymm11, ymm12, ymm13
	vperm2i128 ymm12, ymm10, ymm11, 32
	vmovdqu64 YMMWORD PTR [r15+128], ymm12
	vperm2i128 ymm12, ymm14, ymm15, 49
	vmovdqu64 YMMWORD PTR [r15+632], ymm12
	vperm2i128 ymm12, ymm10, ymm11, 49
	vmovdqu64 YMMWORD PTR [r15+1136], ymm12
	vpermq ymm10, ymm28, 1
	vmovq QWORD PTR [r15+160], xmm10
	vpermq ymm10, ymm28, 2
	vmovq QWORD PTR [r15+664], xmm10
	vpermq ymm10, ymm28, 3
	vmovq QWORD PTR [r15+1168], xmm10
	ret
	.p2align 6
