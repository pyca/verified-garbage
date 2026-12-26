// The functions of `src/internal/vg_rsa_amm_ifma512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_amm_ifma512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	mov r10, rbx
	mov ecx, 3
	movabs rax, 4503599627370495
	vmovq xmm30, rax
	vpermq zmm30, zmm30, 64
	vinserti64x4 zmm30, zmm30, ymm30, 1
	vmovdqu64 ymm17, YMMWORD PTR [r8]
	vinserti64x4 zmm17, zmm17, YMMWORD PTR [r8+4800], 1
	vmovdqu64 ymm18, YMMWORD PTR [r8+32]
	vinserti64x4 zmm18, zmm18, YMMWORD PTR [r8+4832], 1
	vmovdqu64 ymm19, YMMWORD PTR [r8+64]
	vinserti64x4 zmm19, zmm19, YMMWORD PTR [r8+4864], 1
	vmovdqu64 ymm20, YMMWORD PTR [r8+96]
	vinserti64x4 zmm20, zmm20, YMMWORD PTR [r8+4896], 1
	vmovdqu64 ymm21, YMMWORD PTR [r8+128]
	vinserti64x4 zmm21, zmm21, YMMWORD PTR [r8+4928], 1
	vmovdqu64 ymm22, YMMWORD PTR [r8+160]
	vinserti64x4 zmm22, zmm22, YMMWORD PTR [r8+4960], 1
	vmovdqu64 ymm24, YMMWORD PTR [r10+4416]
	vinserti64x4 zmm24, zmm24, YMMWORD PTR [r10+9216], 1
	vmovdqu64 ymm25, YMMWORD PTR [r10+4448]
	vinserti64x4 zmm25, zmm25, YMMWORD PTR [r10+9248], 1
	vmovdqu64 ymm26, YMMWORD PTR [r10+4480]
	vinserti64x4 zmm26, zmm26, YMMWORD PTR [r10+9280], 1
	vmovdqu64 ymm27, YMMWORD PTR [r10+4512]
	vinserti64x4 zmm27, zmm27, YMMWORD PTR [r10+9312], 1
	vmovdqu64 ymm28, YMMWORD PTR [r10+4544]
	vinserti64x4 zmm28, zmm28, YMMWORD PTR [r10+9344], 1
	vmovdqu64 ymm29, YMMWORD PTR [r10+4576]
	vinserti64x4 zmm29, zmm29, YMMWORD PTR [r10+9376], 1
	vpermq zmm23, zmm29, 147
	vpxorq zmm0, zmm0, zmm0
	vpxorq zmm1, zmm1, zmm1
	vpxorq zmm2, zmm2, zmm2
	vpxorq zmm3, zmm3, zmm3
	vpxorq zmm4, zmm4, zmm4
	vpxorq zmm5, zmm5, zmm5
	vpxorq zmm6, zmm6, zmm6
	vpxorq zmm7, zmm7, zmm7
	vpxorq zmm8, zmm8, zmm8
	vpxorq zmm9, zmm9, zmm9
	vpxorq zmm10, zmm10, zmm10
	vpxorq zmm11, zmm11, zmm11
	vpxorq zmm15, zmm15, zmm15
	vpbroadcastq ymm12, QWORD PTR [r9]
	vpbroadcastq ymm31, QWORD PTR [r9+4800]
	vinserti64x4 zmm12, zmm12, ymm31, 1
	vpmadd52luq zmm0, zmm12, zmm17
20:
	vpaddq zmm6, zmm6, zmm0
	vpermq zmm14, zmm6, 0
	vpsrlq zmm16, zmm6, 52
	vpbroadcastq ymm13, QWORD PTR [r9+32]
	vpbroadcastq ymm31, QWORD PTR [r9+4832]
	vinserti64x4 zmm13, zmm13, ymm31, 1
	vpmadd52luq zmm1, zmm13, zmm17
	vpmadd52luq zmm1, zmm12, zmm18
	vpmadd52huq zmm1, zmm12, zmm17
	vpaddq zmm1, zmm1, zmm16
	vpermq zmm6, zmm6, 249
	vpandq zmm6, zmm6, zmm30
	vpxorq zmm0, zmm0, zmm0
	vpmadd52huq zmm6, zmm15, zmm28
	vpmadd52luq zmm6, zmm15, zmm29
	vpmadd52luq zmm6, zmm14, zmm28
	vpmadd52luq zmm2, zmm12, zmm19
	vpmadd52huq zmm2, zmm12, zmm18
	vpmadd52luq zmm8, zmm14, zmm24
	vpmadd52huq zmm8, zmm14, zmm23
	vpmadd52luq zmm3, zmm12, zmm20
	vpmadd52huq zmm3, zmm12, zmm19
	vpmadd52luq zmm9, zmm14, zmm25
	vpmadd52huq zmm9, zmm14, zmm24
	vpmadd52luq zmm4, zmm12, zmm21
	vpmadd52huq zmm4, zmm12, zmm20
	vpmadd52luq zmm10, zmm14, zmm26
	vpmadd52huq zmm10, zmm14, zmm25
	vpmadd52luq zmm5, zmm12, zmm22
	vpmadd52huq zmm5, zmm12, zmm21
	vpmadd52luq zmm11, zmm14, zmm27
	vpmadd52huq zmm11, zmm14, zmm26
	vpmadd52huq zmm0, zmm12, zmm22
	vpmadd52huq zmm6, zmm14, zmm27
	vpaddq zmm7, zmm7, zmm1
	vpermq zmm15, zmm7, 0
	vpsrlq zmm16, zmm7, 52
	vpbroadcastq ymm12, QWORD PTR [r9+64]
	vpbroadcastq ymm31, QWORD PTR [r9+4864]
	vinserti64x4 zmm12, zmm12, ymm31, 1
	vpmadd52luq zmm2, zmm12, zmm17
	vpmadd52luq zmm2, zmm13, zmm18
	vpmadd52huq zmm2, zmm13, zmm17
	vpaddq zmm2, zmm2, zmm16
	vpermq zmm7, zmm7, 249
	vpandq zmm7, zmm7, zmm30
	vpxorq zmm1, zmm1, zmm1
	vpmadd52huq zmm7, zmm14, zmm28
	vpmadd52luq zmm7, zmm14, zmm29
	vpmadd52luq zmm7, zmm15, zmm28
	vpmadd52luq zmm3, zmm13, zmm19
	vpmadd52huq zmm3, zmm13, zmm18
	vpmadd52luq zmm9, zmm15, zmm24
	vpmadd52huq zmm9, zmm15, zmm23
	vpmadd52luq zmm4, zmm13, zmm20
	vpmadd52huq zmm4, zmm13, zmm19
	vpmadd52luq zmm10, zmm15, zmm25
	vpmadd52huq zmm10, zmm15, zmm24
	vpmadd52luq zmm5, zmm13, zmm21
	vpmadd52huq zmm5, zmm13, zmm20
	vpmadd52luq zmm11, zmm15, zmm26
	vpmadd52huq zmm11, zmm15, zmm25
	vpmadd52luq zmm0, zmm13, zmm22
	vpmadd52huq zmm0, zmm13, zmm21
	vpmadd52luq zmm6, zmm15, zmm27
	vpmadd52huq zmm6, zmm15, zmm26
	vpmadd52huq zmm1, zmm13, zmm22
	vpmadd52huq zmm7, zmm15, zmm27
	vpaddq zmm8, zmm8, zmm2
	vpermq zmm14, zmm8, 0
	vpsrlq zmm16, zmm8, 52
	vpbroadcastq ymm13, QWORD PTR [r9+96]
	vpbroadcastq ymm31, QWORD PTR [r9+4896]
	vinserti64x4 zmm13, zmm13, ymm31, 1
	vpmadd52luq zmm3, zmm13, zmm17
	vpmadd52luq zmm3, zmm12, zmm18
	vpmadd52huq zmm3, zmm12, zmm17
	vpaddq zmm3, zmm3, zmm16
	vpermq zmm8, zmm8, 249
	vpandq zmm8, zmm8, zmm30
	vpxorq zmm2, zmm2, zmm2
	vpmadd52huq zmm8, zmm15, zmm28
	vpmadd52luq zmm8, zmm15, zmm29
	vpmadd52luq zmm8, zmm14, zmm28
	vpmadd52luq zmm4, zmm12, zmm19
	vpmadd52huq zmm4, zmm12, zmm18
	vpmadd52luq zmm10, zmm14, zmm24
	vpmadd52huq zmm10, zmm14, zmm23
	vpmadd52luq zmm5, zmm12, zmm20
	vpmadd52huq zmm5, zmm12, zmm19
	vpmadd52luq zmm11, zmm14, zmm25
	vpmadd52huq zmm11, zmm14, zmm24
	vpmadd52luq zmm0, zmm12, zmm21
	vpmadd52huq zmm0, zmm12, zmm20
	vpmadd52luq zmm6, zmm14, zmm26
	vpmadd52huq zmm6, zmm14, zmm25
	vpmadd52luq zmm1, zmm12, zmm22
	vpmadd52huq zmm1, zmm12, zmm21
	vpmadd52luq zmm7, zmm14, zmm27
	vpmadd52huq zmm7, zmm14, zmm26
	vpmadd52huq zmm2, zmm12, zmm22
	vpmadd52huq zmm8, zmm14, zmm27
	vpaddq zmm9, zmm9, zmm3
	vpermq zmm15, zmm9, 0
	vpsrlq zmm16, zmm9, 52
	vpbroadcastq ymm12, QWORD PTR [r9+128]
	vpbroadcastq ymm31, QWORD PTR [r9+4928]
	vinserti64x4 zmm12, zmm12, ymm31, 1
	vpmadd52luq zmm4, zmm12, zmm17
	vpmadd52luq zmm4, zmm13, zmm18
	vpmadd52huq zmm4, zmm13, zmm17
	vpaddq zmm4, zmm4, zmm16
	vpermq zmm9, zmm9, 249
	vpandq zmm9, zmm9, zmm30
	vpxorq zmm3, zmm3, zmm3
	vpmadd52huq zmm9, zmm14, zmm28
	vpmadd52luq zmm9, zmm14, zmm29
	vpmadd52luq zmm9, zmm15, zmm28
	vpmadd52luq zmm5, zmm13, zmm19
	vpmadd52huq zmm5, zmm13, zmm18
	vpmadd52luq zmm11, zmm15, zmm24
	vpmadd52huq zmm11, zmm15, zmm23
	vpmadd52luq zmm0, zmm13, zmm20
	vpmadd52huq zmm0, zmm13, zmm19
	vpmadd52luq zmm6, zmm15, zmm25
	vpmadd52huq zmm6, zmm15, zmm24
	vpmadd52luq zmm1, zmm13, zmm21
	vpmadd52huq zmm1, zmm13, zmm20
	vpmadd52luq zmm7, zmm15, zmm26
	vpmadd52huq zmm7, zmm15, zmm25
	vpmadd52luq zmm2, zmm13, zmm22
	vpmadd52huq zmm2, zmm13, zmm21
	vpmadd52luq zmm8, zmm15, zmm27
	vpmadd52huq zmm8, zmm15, zmm26
	vpmadd52huq zmm3, zmm13, zmm22
	vpmadd52huq zmm9, zmm15, zmm27
	vpaddq zmm10, zmm10, zmm4
	vpermq zmm14, zmm10, 0
	vpsrlq zmm16, zmm10, 52
	vpbroadcastq ymm13, QWORD PTR [r9+160]
	vpbroadcastq ymm31, QWORD PTR [r9+4960]
	vinserti64x4 zmm13, zmm13, ymm31, 1
	vpmadd52luq zmm5, zmm13, zmm17
	vpmadd52luq zmm5, zmm12, zmm18
	vpmadd52huq zmm5, zmm12, zmm17
	vpaddq zmm5, zmm5, zmm16
	vpermq zmm10, zmm10, 249
	vpandq zmm10, zmm10, zmm30
	vpxorq zmm4, zmm4, zmm4
	vpmadd52huq zmm10, zmm15, zmm28
	vpmadd52luq zmm10, zmm15, zmm29
	vpmadd52luq zmm10, zmm14, zmm28
	vpmadd52luq zmm0, zmm12, zmm19
	vpmadd52huq zmm0, zmm12, zmm18
	vpmadd52luq zmm6, zmm14, zmm24
	vpmadd52huq zmm6, zmm14, zmm23
	vpmadd52luq zmm1, zmm12, zmm20
	vpmadd52huq zmm1, zmm12, zmm19
	vpmadd52luq zmm7, zmm14, zmm25
	vpmadd52huq zmm7, zmm14, zmm24
	vpmadd52luq zmm2, zmm12, zmm21
	vpmadd52huq zmm2, zmm12, zmm20
	vpmadd52luq zmm8, zmm14, zmm26
	vpmadd52huq zmm8, zmm14, zmm25
	vpmadd52luq zmm3, zmm12, zmm22
	vpmadd52huq zmm3, zmm12, zmm21
	vpmadd52luq zmm9, zmm14, zmm27
	vpmadd52huq zmm9, zmm14, zmm26
	vpmadd52huq zmm4, zmm12, zmm22
	vpmadd52huq zmm10, zmm14, zmm27
	vpaddq zmm11, zmm11, zmm5
	vpermq zmm15, zmm11, 0
	vpsrlq zmm16, zmm11, 52
	vpbroadcastq ymm12, QWORD PTR [r9+8]
	vpbroadcastq ymm31, QWORD PTR [r9+4808]
	vinserti64x4 zmm12, zmm12, ymm31, 1
	vpmadd52luq zmm0, zmm12, zmm17
	vpmadd52luq zmm0, zmm13, zmm18
	vpmadd52huq zmm0, zmm13, zmm17
	vpaddq zmm0, zmm0, zmm16
	vpermq zmm11, zmm11, 249
	vpandq zmm11, zmm11, zmm30
	vpxorq zmm5, zmm5, zmm5
	vpmadd52huq zmm11, zmm14, zmm28
	vpmadd52luq zmm11, zmm14, zmm29
	vpmadd52luq zmm11, zmm15, zmm28
	vpmadd52luq zmm1, zmm13, zmm19
	vpmadd52huq zmm1, zmm13, zmm18
	vpmadd52luq zmm7, zmm15, zmm24
	vpmadd52huq zmm7, zmm15, zmm23
	vpmadd52luq zmm2, zmm13, zmm20
	vpmadd52huq zmm2, zmm13, zmm19
	vpmadd52luq zmm8, zmm15, zmm25
	vpmadd52huq zmm8, zmm15, zmm24
	vpmadd52luq zmm3, zmm13, zmm21
	vpmadd52huq zmm3, zmm13, zmm20
	vpmadd52luq zmm9, zmm15, zmm26
	vpmadd52huq zmm9, zmm15, zmm25
	vpmadd52luq zmm4, zmm13, zmm22
	vpmadd52huq zmm4, zmm13, zmm21
	vpmadd52luq zmm10, zmm15, zmm27
	vpmadd52huq zmm10, zmm15, zmm26
	vpmadd52huq zmm5, zmm13, zmm22
	vpmadd52huq zmm11, zmm15, zmm27
	add r9, 8
	sub rcx, 1
	jne 20b
	vpaddq zmm6, zmm6, zmm0
	vpermq zmm14, zmm6, 0
	vpsrlq zmm16, zmm6, 52
	vpbroadcastq ymm13, QWORD PTR [r9+32]
	vpbroadcastq ymm31, QWORD PTR [r9+4832]
	vinserti64x4 zmm13, zmm13, ymm31, 1
	vpmadd52luq zmm1, zmm13, zmm17
	vpmadd52luq zmm1, zmm12, zmm18
	vpmadd52huq zmm1, zmm12, zmm17
	vpaddq zmm1, zmm1, zmm16
	vpermq zmm6, zmm6, 249
	vpandq zmm6, zmm6, zmm30
	vpxorq zmm0, zmm0, zmm0
	vpmadd52huq zmm6, zmm15, zmm28
	vpmadd52luq zmm6, zmm15, zmm29
	vpmadd52luq zmm6, zmm14, zmm28
	vpmadd52luq zmm2, zmm12, zmm19
	vpmadd52huq zmm2, zmm12, zmm18
	vpmadd52luq zmm8, zmm14, zmm24
	vpmadd52huq zmm8, zmm14, zmm23
	vpmadd52luq zmm3, zmm12, zmm20
	vpmadd52huq zmm3, zmm12, zmm19
	vpmadd52luq zmm9, zmm14, zmm25
	vpmadd52huq zmm9, zmm14, zmm24
	vpmadd52luq zmm4, zmm12, zmm21
	vpmadd52huq zmm4, zmm12, zmm20
	vpmadd52luq zmm10, zmm14, zmm26
	vpmadd52huq zmm10, zmm14, zmm25
	vpmadd52luq zmm5, zmm12, zmm22
	vpmadd52huq zmm5, zmm12, zmm21
	vpmadd52luq zmm11, zmm14, zmm27
	vpmadd52huq zmm11, zmm14, zmm26
	vpmadd52huq zmm0, zmm12, zmm22
	vpmadd52huq zmm6, zmm14, zmm27
	vpaddq zmm7, zmm7, zmm1
	vpermq zmm15, zmm7, 0
	vpsrlq zmm16, zmm7, 52
	vpbroadcastq ymm12, QWORD PTR [r9+64]
	vpbroadcastq ymm31, QWORD PTR [r9+4864]
	vinserti64x4 zmm12, zmm12, ymm31, 1
	vpmadd52luq zmm2, zmm12, zmm17
	vpmadd52luq zmm2, zmm13, zmm18
	vpmadd52huq zmm2, zmm13, zmm17
	vpaddq zmm2, zmm2, zmm16
	vpermq zmm7, zmm7, 249
	vpandq zmm7, zmm7, zmm30
	vpxorq zmm1, zmm1, zmm1
	vpmadd52huq zmm7, zmm14, zmm28
	vpmadd52luq zmm7, zmm14, zmm29
	vpmadd52luq zmm7, zmm15, zmm28
	vpmadd52luq zmm3, zmm13, zmm19
	vpmadd52huq zmm3, zmm13, zmm18
	vpmadd52luq zmm9, zmm15, zmm24
	vpmadd52huq zmm9, zmm15, zmm23
	vpmadd52luq zmm4, zmm13, zmm20
	vpmadd52huq zmm4, zmm13, zmm19
	vpmadd52luq zmm10, zmm15, zmm25
	vpmadd52huq zmm10, zmm15, zmm24
	vpmadd52luq zmm5, zmm13, zmm21
	vpmadd52huq zmm5, zmm13, zmm20
	vpmadd52luq zmm11, zmm15, zmm26
	vpmadd52huq zmm11, zmm15, zmm25
	vpmadd52luq zmm0, zmm13, zmm22
	vpmadd52huq zmm0, zmm13, zmm21
	vpmadd52luq zmm6, zmm15, zmm27
	vpmadd52huq zmm6, zmm15, zmm26
	vpmadd52huq zmm1, zmm13, zmm22
	vpmadd52huq zmm7, zmm15, zmm27
	vpaddq zmm8, zmm8, zmm2
	vpermq zmm14, zmm8, 0
	vpsrlq zmm16, zmm8, 52
	vpbroadcastq ymm13, QWORD PTR [r9+96]
	vpbroadcastq ymm31, QWORD PTR [r9+4896]
	vinserti64x4 zmm13, zmm13, ymm31, 1
	vpmadd52luq zmm3, zmm13, zmm17
	vpmadd52luq zmm3, zmm12, zmm18
	vpmadd52huq zmm3, zmm12, zmm17
	vpaddq zmm3, zmm3, zmm16
	vpermq zmm8, zmm8, 249
	vpandq zmm8, zmm8, zmm30
	vpxorq zmm2, zmm2, zmm2
	vpmadd52huq zmm8, zmm15, zmm28
	vpmadd52luq zmm8, zmm15, zmm29
	vpmadd52luq zmm8, zmm14, zmm28
	vpmadd52luq zmm4, zmm12, zmm19
	vpmadd52huq zmm4, zmm12, zmm18
	vpmadd52luq zmm10, zmm14, zmm24
	vpmadd52huq zmm10, zmm14, zmm23
	vpmadd52luq zmm5, zmm12, zmm20
	vpmadd52huq zmm5, zmm12, zmm19
	vpmadd52luq zmm11, zmm14, zmm25
	vpmadd52huq zmm11, zmm14, zmm24
	vpmadd52luq zmm0, zmm12, zmm21
	vpmadd52huq zmm0, zmm12, zmm20
	vpmadd52luq zmm6, zmm14, zmm26
	vpmadd52huq zmm6, zmm14, zmm25
	vpmadd52luq zmm1, zmm12, zmm22
	vpmadd52huq zmm1, zmm12, zmm21
	vpmadd52luq zmm7, zmm14, zmm27
	vpmadd52huq zmm7, zmm14, zmm26
	vpmadd52huq zmm2, zmm12, zmm22
	vpmadd52huq zmm8, zmm14, zmm27
	vpaddq zmm9, zmm9, zmm3
	vpermq zmm15, zmm9, 0
	vpsrlq zmm16, zmm9, 52
	vpmadd52luq zmm4, zmm13, zmm18
	vpmadd52huq zmm4, zmm13, zmm17
	vpaddq zmm4, zmm4, zmm16
	vpermq zmm9, zmm9, 249
	vpandq zmm9, zmm9, zmm30
	vpxorq zmm3, zmm3, zmm3
	vpmadd52huq zmm9, zmm14, zmm28
	vpmadd52luq zmm9, zmm14, zmm29
	vpmadd52luq zmm9, zmm15, zmm28
	vpmadd52luq zmm5, zmm13, zmm19
	vpmadd52huq zmm5, zmm13, zmm18
	vpmadd52luq zmm11, zmm15, zmm24
	vpmadd52huq zmm11, zmm15, zmm23
	vpmadd52luq zmm0, zmm13, zmm20
	vpmadd52huq zmm0, zmm13, zmm19
	vpmadd52luq zmm6, zmm15, zmm25
	vpmadd52huq zmm6, zmm15, zmm24
	vpmadd52luq zmm1, zmm13, zmm21
	vpmadd52huq zmm1, zmm13, zmm20
	vpmadd52luq zmm7, zmm15, zmm26
	vpmadd52huq zmm7, zmm15, zmm25
	vpmadd52luq zmm2, zmm13, zmm22
	vpmadd52huq zmm2, zmm13, zmm21
	vpmadd52luq zmm8, zmm15, zmm27
	vpmadd52huq zmm8, zmm15, zmm26
	vpmadd52huq zmm3, zmm13, zmm22
	vpmadd52huq zmm9, zmm15, zmm27
	vpermq zmm31, zmm28, 147
	vpmadd52huq zmm10, zmm15, zmm31
	vpmadd52luq zmm10, zmm15, zmm23
	vpaddq zmm4, zmm4, zmm10
	vpaddq zmm5, zmm5, zmm11
	vpaddq zmm0, zmm0, zmm6
	vpaddq zmm1, zmm1, zmm7
	vpaddq zmm2, zmm2, zmm8
	vpaddq zmm3, zmm3, zmm9
	vmovdqu64 YMMWORD PTR [r11], ymm4
	vextracti64x4 YMMWORD PTR [r11+4800], zmm4, 1
	vmovdqu64 YMMWORD PTR [r11+32], ymm5
	vextracti64x4 YMMWORD PTR [r11+4832], zmm5, 1
	vmovdqu64 YMMWORD PTR [r11+64], ymm0
	vextracti64x4 YMMWORD PTR [r11+4864], zmm0, 1
	vmovdqu64 YMMWORD PTR [r11+96], ymm1
	vextracti64x4 YMMWORD PTR [r11+4896], zmm1, 1
	vmovdqu64 YMMWORD PTR [r11+128], ymm2
	vextracti64x4 YMMWORD PTR [r11+4928], zmm2, 1
	vmovdqu64 YMMWORD PTR [r11+160], ymm3
	vextracti64x4 YMMWORD PTR [r11+4960], zmm3, 1
	movabs r12, 4503599627370495
	mov edx, 0
	mov esi, 0
	add rdx, QWORD PTR [r11]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4800]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4800], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+32]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+32], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4832]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4832], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+64]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+64], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4864]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4864], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+96]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+96], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4896]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4896], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+128]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+128], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4928]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4928], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+160]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+160], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4960]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4960], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+8], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4808]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4808], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+40]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+40], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4840]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4840], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+72]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+72], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4872]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4872], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+104]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+104], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4904]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4904], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+136]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+136], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4936]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4936], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+168]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+168], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4968]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4968], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+16]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+16], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4816]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4816], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+48]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+48], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4848]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4848], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+80]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+80], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4880]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4880], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+112]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+112], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4912]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4912], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+144]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+144], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4944]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4944], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+176]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+176], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4976]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4976], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+24]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+24], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4824]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4824], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+56]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+56], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4856]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4856], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+88]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+88], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4888]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4888], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+120]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+120], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4920]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4920], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+152]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+152], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4952]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4952], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+184]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+184], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4984]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4984], rcx
	shr rsi, 52
	ret
	.cfi_endproc
	.p2align 6
