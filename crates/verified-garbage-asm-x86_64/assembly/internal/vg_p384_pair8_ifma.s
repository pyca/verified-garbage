// The functions of `src/internal/vg_p384_pair8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_pair8_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10]
	vpaddq zmm31, zmm0, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+32]
	vpaddq zmm30, zmm1, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+64]
	vpaddq zmm29, zmm2, zmm29
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+32]
	vpaddq zmm28, zmm3, zmm28
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+32]
	vpaddq zmm27, zmm4, zmm27
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10+32]
	vpaddq zmm26, zmm5, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+32]
	vpaddq zmm25, zmm6, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+32]
	vpaddq zmm24, zmm7, zmm24
	vpsrlq zmm23, zmm24, 48
	vpsllq zmm22, zmm23, 32
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+96]
	vpandq zmm21, zmm24, zmm21
	vpsubq zmm31, zmm31, zmm22
	vpaddq zmm31, zmm31, zmm23
	vpaddq zmm29, zmm29, zmm22
	vpaddq zmm29, zmm29, zmm23
	vbroadcasti64x4 zmm0, YMMWORD PTR [r10+96]
	vpandq zmm0, zmm31, zmm0
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+96]
	vpandq zmm24, zmm30, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+96]
	vpandq zmm23, zmm29, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+96]
	vpandq zmm22, zmm28, zmm22
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+96]
	vpandq zmm20, zmm27, zmm20
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+96]
	vpandq zmm19, zmm26, zmm19
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+96]
	vpandq zmm18, zmm25, zmm18
	vpsrlq zmm31, zmm31, 48
	vpsrlq zmm30, zmm30, 48
	vpsrlq zmm29, zmm29, 48
	vpsrlq zmm28, zmm28, 48
	vpsrlq zmm27, zmm27, 48
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 48
	vpaddq zmm1, zmm24, zmm31
	vpaddq zmm2, zmm23, zmm30
	vpaddq zmm3, zmm22, zmm29
	vpaddq zmm4, zmm20, zmm28
	vpaddq zmm5, zmm19, zmm27
	vpaddq zmm6, zmm18, zmm26
	vpaddq zmm7, zmm21, zmm25
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10]
	vpaddq zmm31, zmm8, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+32]
	vpaddq zmm30, zmm9, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+64]
	vpaddq zmm29, zmm10, zmm29
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+32]
	vpaddq zmm28, zmm11, zmm28
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+32]
	vpaddq zmm27, zmm12, zmm27
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10+32]
	vpaddq zmm26, zmm13, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+32]
	vpaddq zmm25, zmm14, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+32]
	vpaddq zmm24, zmm15, zmm24
	vpsrlq zmm23, zmm24, 48
	vpsllq zmm22, zmm23, 32
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+96]
	vpandq zmm21, zmm24, zmm21
	vpsubq zmm31, zmm31, zmm22
	vpaddq zmm31, zmm31, zmm23
	vpaddq zmm29, zmm29, zmm22
	vpaddq zmm29, zmm29, zmm23
	vbroadcasti64x4 zmm8, YMMWORD PTR [r10+96]
	vpandq zmm8, zmm31, zmm8
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+96]
	vpandq zmm24, zmm30, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+96]
	vpandq zmm23, zmm29, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+96]
	vpandq zmm22, zmm28, zmm22
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+96]
	vpandq zmm20, zmm27, zmm20
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+96]
	vpandq zmm19, zmm26, zmm19
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+96]
	vpandq zmm18, zmm25, zmm18
	vpsrlq zmm31, zmm31, 48
	vpsrlq zmm30, zmm30, 48
	vpsrlq zmm29, zmm29, 48
	vpsrlq zmm28, zmm28, 48
	vpsrlq zmm27, zmm27, 48
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 48
	vpaddq zmm9, zmm24, zmm31
	vpaddq zmm10, zmm23, zmm30
	vpaddq zmm11, zmm22, zmm29
	vpaddq zmm12, zmm20, zmm28
	vpaddq zmm13, zmm19, zmm27
	vpaddq zmm14, zmm18, zmm26
	vpaddq zmm15, zmm21, zmm25
	vpxorq zmm31, zmm31, zmm31
	vpmadd52luq zmm31, zmm7, zmm9
	vpxorq zmm30, zmm30, zmm30
	vpmadd52huq zmm30, zmm7, zmm9
	vpxorq zmm29, zmm29, zmm29
	vpmadd52luq zmm29, zmm7, zmm10
	vpxorq zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm7, zmm10
	vpxorq zmm27, zmm27, zmm27
	vpmadd52luq zmm27, zmm7, zmm11
	vpxorq zmm26, zmm26, zmm26
	vpmadd52huq zmm26, zmm7, zmm11
	vpxorq zmm25, zmm25, zmm25
	vpmadd52luq zmm25, zmm7, zmm12
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm7, zmm12
	vpxorq zmm23, zmm23, zmm23
	vpmadd52luq zmm23, zmm7, zmm13
	vpxorq zmm22, zmm22, zmm22
	vpmadd52huq zmm22, zmm7, zmm13
	vpxorq zmm21, zmm21, zmm21
	vpmadd52luq zmm21, zmm7, zmm14
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm7, zmm14
	vpxorq zmm19, zmm19, zmm19
	vpmadd52luq zmm19, zmm7, zmm15
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm7, zmm15
	vpxorq zmm17, zmm17, zmm17
	vpmadd52huq zmm17, zmm7, zmm8
	vpmadd52luq zmm31, zmm6, zmm10
	vpmadd52huq zmm30, zmm6, zmm10
	vpmadd52luq zmm29, zmm6, zmm11
	vpmadd52huq zmm28, zmm6, zmm11
	vpmadd52luq zmm27, zmm6, zmm12
	vpmadd52huq zmm26, zmm6, zmm12
	vpmadd52luq zmm25, zmm6, zmm13
	vpmadd52huq zmm24, zmm6, zmm13
	vpmadd52luq zmm23, zmm6, zmm14
	vpmadd52huq zmm22, zmm6, zmm14
	vpmadd52luq zmm21, zmm6, zmm15
	vpmadd52huq zmm20, zmm6, zmm15
	vpmadd52huq zmm17, zmm6, zmm9
	vpmadd52luq zmm31, zmm5, zmm11
	vpmadd52huq zmm30, zmm5, zmm11
	vpmadd52luq zmm29, zmm5, zmm12
	vpmadd52huq zmm28, zmm5, zmm12
	vpmadd52luq zmm27, zmm5, zmm13
	vpmadd52huq zmm26, zmm5, zmm13
	vpmadd52luq zmm25, zmm5, zmm14
	vpmadd52huq zmm24, zmm5, zmm14
	vpmadd52luq zmm23, zmm5, zmm15
	vpmadd52huq zmm22, zmm5, zmm15
	vpmadd52huq zmm17, zmm5, zmm10
	vpmadd52luq zmm31, zmm4, zmm12
	vpmadd52huq zmm30, zmm4, zmm12
	vpmadd52luq zmm29, zmm4, zmm13
	vpmadd52huq zmm28, zmm4, zmm13
	vpmadd52luq zmm27, zmm4, zmm14
	vpmadd52huq zmm26, zmm4, zmm14
	vpmadd52luq zmm25, zmm4, zmm15
	vpmadd52huq zmm24, zmm4, zmm15
	vpmadd52huq zmm17, zmm4, zmm11
	vpmadd52luq zmm31, zmm3, zmm13
	vpmadd52huq zmm30, zmm3, zmm13
	vpmadd52luq zmm29, zmm3, zmm14
	vpmadd52huq zmm28, zmm3, zmm14
	vpmadd52luq zmm27, zmm3, zmm15
	vpmadd52huq zmm26, zmm3, zmm15
	vpmadd52huq zmm17, zmm3, zmm12
	vpmadd52luq zmm31, zmm2, zmm14
	vpmadd52huq zmm30, zmm2, zmm14
	vpmadd52luq zmm29, zmm2, zmm15
	vpmadd52huq zmm28, zmm2, zmm15
	vpmadd52huq zmm17, zmm2, zmm13
	vpmadd52luq zmm31, zmm1, zmm15
	vpmadd52huq zmm30, zmm1, zmm15
	vpmadd52huq zmm17, zmm1, zmm14
	vpmadd52huq zmm17, zmm0, zmm15
	vpsllq zmm17, zmm17, 4
	vpaddq zmm31, zmm31, zmm17
	vpsllq zmm30, zmm30, 4
	vpaddq zmm30, zmm29, zmm30
	vpsllq zmm29, zmm28, 4
	vpaddq zmm29, zmm27, zmm29
	vpsllq zmm28, zmm26, 4
	vpaddq zmm28, zmm25, zmm28
	vpsllq zmm27, zmm24, 4
	vpaddq zmm27, zmm23, zmm27
	vpsllq zmm26, zmm22, 4
	vpaddq zmm26, zmm21, zmm26
	vpsllq zmm25, zmm20, 4
	vpaddq zmm25, zmm19, zmm25
	vpsllq zmm24, zmm18, 4
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+208]
	vpshufb zmm23, zmm25, zmm23
	vpsrlq zmm22, zmm26, 16
	vpaddq zmm23, zmm23, zmm22
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+208]
	vpshufb zmm22, zmm24, zmm22
	vpsrlq zmm21, zmm25, 16
	vpaddq zmm22, zmm22, zmm21
	vpsrlq zmm21, zmm24, 16
	vpaddq zmm20, zmm25, zmm23
	vpsubq zmm20, zmm20, zmm21
	vpaddq zmm31, zmm31, zmm20
	vpaddq zmm20, zmm24, zmm22
	vpaddq zmm30, zmm30, zmm20
	vpaddq zmm29, zmm29, zmm21
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+208]
	vpshufb zmm21, zmm31, zmm21
	vpsubq zmm20, zmm31, zmm21
	vpaddq zmm21, zmm31, zmm21
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+208]
	vpshufb zmm19, zmm30, zmm19
	vpsraq zmm31, zmm31, 16
	vpaddq zmm31, zmm19, zmm31
	vpsubq zmm19, zmm30, zmm31
	vpaddq zmm31, zmm30, zmm31
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
	vpshufb zmm18, zmm29, zmm18
	vpsrlq zmm30, zmm30, 16
	vpaddq zmm30, zmm18, zmm30
	vpsubq zmm18, zmm29, zmm30
	vpaddq zmm30, zmm29, zmm30
	vpaddq zmm21, zmm18, zmm21
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
	vpshufb zmm18, zmm28, zmm18
	vpsrlq zmm29, zmm29, 16
	vpaddq zmm29, zmm18, zmm29
	vpsubq zmm18, zmm28, zmm29
	vpaddq zmm29, zmm28, zmm29
	vpaddq zmm31, zmm18, zmm31
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
	vpshufb zmm18, zmm27, zmm18
	vpsrlq zmm28, zmm28, 16
	vpaddq zmm28, zmm18, zmm28
	vpsubq zmm18, zmm27, zmm28
	vpaddq zmm28, zmm27, zmm28
	vpaddq zmm30, zmm18, zmm30
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
	vpshufb zmm18, zmm26, zmm18
	vpsrlq zmm27, zmm27, 16
	vpaddq zmm27, zmm18, zmm27
	vpsubq zmm18, zmm26, zmm27
	vpaddq zmm27, zmm26, zmm27
	vpaddq zmm29, zmm18, zmm29
	vpsubq zmm26, zmm25, zmm23
	vpaddq zmm28, zmm26, zmm28
	vpsubq zmm26, zmm24, zmm22
	vpaddq zmm27, zmm26, zmm27
	vpxorq zmm26, zmm26, zmm26
	vpmadd52luq zmm26, zmm4, zmm8
	vpxorq zmm25, zmm25, zmm25
	vpmadd52huq zmm25, zmm4, zmm8
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm5, zmm8
	vpxorq zmm23, zmm23, zmm23
	vpmadd52huq zmm23, zmm5, zmm8
	vpxorq zmm22, zmm22, zmm22
	vpmadd52luq zmm22, zmm6, zmm8
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm6, zmm8
	vpxorq zmm17, zmm17, zmm17
	vpmadd52luq zmm17, zmm7, zmm8
	vpmadd52luq zmm26, zmm3, zmm9
	vpmadd52huq zmm25, zmm3, zmm9
	vpmadd52luq zmm24, zmm4, zmm9
	vpmadd52huq zmm23, zmm4, zmm9
	vpmadd52luq zmm22, zmm5, zmm9
	vpmadd52huq zmm18, zmm5, zmm9
	vpmadd52luq zmm17, zmm6, zmm9
	vpmadd52luq zmm26, zmm2, zmm10
	vpmadd52huq zmm25, zmm2, zmm10
	vpmadd52luq zmm24, zmm3, zmm10
	vpmadd52huq zmm23, zmm3, zmm10
	vpmadd52luq zmm22, zmm4, zmm10
	vpmadd52huq zmm18, zmm4, zmm10
	vpmadd52luq zmm17, zmm5, zmm10
	vpmadd52luq zmm26, zmm1, zmm11
	vpmadd52huq zmm25, zmm1, zmm11
	vpmadd52luq zmm24, zmm2, zmm11
	vpmadd52huq zmm23, zmm2, zmm11
	vpmadd52luq zmm22, zmm3, zmm11
	vpmadd52huq zmm18, zmm3, zmm11
	vpmadd52luq zmm17, zmm4, zmm11
	vpmadd52luq zmm26, zmm0, zmm12
	vpmadd52huq zmm25, zmm0, zmm12
	vpmadd52luq zmm24, zmm1, zmm12
	vpmadd52huq zmm23, zmm1, zmm12
	vpmadd52luq zmm22, zmm2, zmm12
	vpmadd52huq zmm18, zmm2, zmm12
	vpmadd52luq zmm17, zmm3, zmm12
	vpmadd52luq zmm24, zmm0, zmm13
	vpmadd52huq zmm23, zmm0, zmm13
	vpmadd52luq zmm22, zmm1, zmm13
	vpmadd52huq zmm18, zmm1, zmm13
	vpmadd52luq zmm17, zmm2, zmm13
	vpmadd52luq zmm22, zmm0, zmm14
	vpmadd52huq zmm18, zmm0, zmm14
	vpmadd52luq zmm17, zmm1, zmm14
	vpmadd52luq zmm17, zmm0, zmm15
	vpsllq zmm25, zmm25, 4
	vpaddq zmm25, zmm24, zmm25
	vpaddq zmm5, zmm25, zmm29
	vpsllq zmm29, zmm23, 4
	vpaddq zmm29, zmm22, zmm29
	vpaddq zmm6, zmm29, zmm28
	vpsllq zmm29, zmm18, 4
	vpaddq zmm29, zmm17, zmm29
	vpaddq zmm7, zmm29, zmm27
	vpxorq zmm29, zmm29, zmm29
	vpmadd52luq zmm29, zmm0, zmm8
	vpxorq zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm0, zmm8
	vpxorq zmm27, zmm27, zmm27
	vpmadd52luq zmm27, zmm1, zmm8
	vpxorq zmm25, zmm25, zmm25
	vpmadd52huq zmm25, zmm1, zmm8
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm2, zmm8
	vpxorq zmm23, zmm23, zmm23
	vpmadd52huq zmm23, zmm2, zmm8
	vpxorq zmm22, zmm22, zmm22
	vpmadd52luq zmm22, zmm3, zmm8
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm3, zmm8
	vpmadd52luq zmm27, zmm0, zmm9
	vpmadd52huq zmm25, zmm0, zmm9
	vpmadd52luq zmm24, zmm1, zmm9
	vpmadd52huq zmm23, zmm1, zmm9
	vpmadd52luq zmm22, zmm2, zmm9
	vpmadd52huq zmm18, zmm2, zmm9
	vpmadd52luq zmm24, zmm0, zmm10
	vpmadd52huq zmm23, zmm0, zmm10
	vpmadd52luq zmm22, zmm1, zmm10
	vpmadd52huq zmm18, zmm1, zmm10
	vpmadd52luq zmm22, zmm0, zmm11
	vpmadd52huq zmm18, zmm0, zmm11
	vpaddq zmm0, zmm29, zmm20
	vpsllq zmm29, zmm28, 4
	vpaddq zmm29, zmm27, zmm29
	vpaddq zmm1, zmm29, zmm19
	vpsllq zmm29, zmm25, 4
	vpaddq zmm29, zmm24, zmm29
	vpaddq zmm2, zmm29, zmm21
	vpsllq zmm29, zmm23, 4
	vpaddq zmm29, zmm22, zmm29
	vpaddq zmm3, zmm29, zmm31
	vpsllq zmm31, zmm18, 4
	vpaddq zmm31, zmm26, zmm31
	vpaddq zmm4, zmm31, zmm30
	vextracti64x4 YMMWORD PTR [r12], zmm0, 1
	vextracti64x4 YMMWORD PTR [r12+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [r12+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [r12+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [r12+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [r12+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [r12+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [r12+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rax], ymm0
	vmovdqu64 YMMWORD PTR [rax+32], ymm1
	vmovdqu64 YMMWORD PTR [rax+64], ymm2
	vmovdqu64 YMMWORD PTR [rax+96], ymm3
	vmovdqu64 YMMWORD PTR [rax+128], ymm4
	vmovdqu64 YMMWORD PTR [rax+160], ymm5
	vmovdqu64 YMMWORD PTR [rax+192], ymm6
	vmovdqu64 YMMWORD PTR [rax+224], ymm7
	ret
	.cfi_endproc
	.p2align 6
