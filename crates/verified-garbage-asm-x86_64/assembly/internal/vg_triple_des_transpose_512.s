// The functions of `src/internal/vg_triple_des_transpose_512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_transpose_512:
	.cfi_startproc
	.cfi_undefined rbx
	mov r11, 8
20:
	movabs rbx, 4294967295
	vmovq xmm13, rbx
	vpbroadcastq zmm13, xmm13
	movabs rbx, 281470681808895
	vmovq xmm14, rbx
	vpbroadcastq zmm14, xmm14
	movabs rbx, 71777214294589695
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+512]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+1024]
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+1536]
	vmovdqu32 zmm4, ZMMWORD PTR [rsi+2048]
	vmovdqu32 zmm5, ZMMWORD PTR [rsi+2560]
	vmovdqu32 zmm6, ZMMWORD PTR [rsi+3072]
	vmovdqu32 zmm7, ZMMWORD PTR [rsi+3584]
	vpsrlq zmm8, zmm0, 32
	vpxord zmm8, zmm8, zmm4
	vpandq zmm8, zmm8, zmm13
	vpxord zmm4, zmm4, zmm8
	vpsllq zmm8, zmm8, 32
	vpxord zmm0, zmm0, zmm8
	vpsrlq zmm8, zmm1, 32
	vpxord zmm8, zmm8, zmm5
	vpandq zmm8, zmm8, zmm13
	vpxord zmm5, zmm5, zmm8
	vpsllq zmm8, zmm8, 32
	vpxord zmm1, zmm1, zmm8
	vpsrlq zmm8, zmm2, 32
	vpxord zmm8, zmm8, zmm6
	vpandq zmm8, zmm8, zmm13
	vpxord zmm6, zmm6, zmm8
	vpsllq zmm8, zmm8, 32
	vpxord zmm2, zmm2, zmm8
	vpsrlq zmm8, zmm3, 32
	vpxord zmm8, zmm8, zmm7
	vpandq zmm8, zmm8, zmm13
	vpxord zmm7, zmm7, zmm8
	vpsllq zmm8, zmm8, 32
	vpxord zmm3, zmm3, zmm8
	vpsrlq zmm8, zmm0, 16
	vpxord zmm8, zmm8, zmm2
	vpandq zmm8, zmm8, zmm14
	vpxord zmm2, zmm2, zmm8
	vpsllq zmm8, zmm8, 16
	vpxord zmm0, zmm0, zmm8
	vpsrlq zmm8, zmm1, 16
	vpxord zmm8, zmm8, zmm3
	vpandq zmm8, zmm8, zmm14
	vpxord zmm3, zmm3, zmm8
	vpsllq zmm8, zmm8, 16
	vpxord zmm1, zmm1, zmm8
	vpsrlq zmm8, zmm4, 16
	vpxord zmm8, zmm8, zmm6
	vpandq zmm8, zmm8, zmm14
	vpxord zmm6, zmm6, zmm8
	vpsllq zmm8, zmm8, 16
	vpxord zmm4, zmm4, zmm8
	vpsrlq zmm8, zmm5, 16
	vpxord zmm8, zmm8, zmm7
	vpandq zmm8, zmm8, zmm14
	vpxord zmm7, zmm7, zmm8
	vpsllq zmm8, zmm8, 16
	vpxord zmm5, zmm5, zmm8
	vpsrlq zmm8, zmm0, 8
	vpxord zmm8, zmm8, zmm1
	vpandq zmm8, zmm8, zmm15
	vpxord zmm1, zmm1, zmm8
	vpsllq zmm8, zmm8, 8
	vpxord zmm0, zmm0, zmm8
	vpsrlq zmm8, zmm2, 8
	vpxord zmm8, zmm8, zmm3
	vpandq zmm8, zmm8, zmm15
	vpxord zmm3, zmm3, zmm8
	vpsllq zmm8, zmm8, 8
	vpxord zmm2, zmm2, zmm8
	vpsrlq zmm8, zmm4, 8
	vpxord zmm8, zmm8, zmm5
	vpandq zmm8, zmm8, zmm15
	vpxord zmm5, zmm5, zmm8
	vpsllq zmm8, zmm8, 8
	vpxord zmm4, zmm4, zmm8
	vpsrlq zmm8, zmm6, 8
	vpxord zmm8, zmm8, zmm7
	vpandq zmm8, zmm8, zmm15
	vpxord zmm7, zmm7, zmm8
	vpsllq zmm8, zmm8, 8
	vpxord zmm6, zmm6, zmm8
	vmovdqu32 ZMMWORD PTR [rsi], zmm0
	vmovdqu32 ZMMWORD PTR [rsi+512], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+1024], zmm2
	vmovdqu32 ZMMWORD PTR [rsi+1536], zmm3
	vmovdqu32 ZMMWORD PTR [rsi+2048], zmm4
	vmovdqu32 ZMMWORD PTR [rsi+2560], zmm5
	vmovdqu32 ZMMWORD PTR [rsi+3072], zmm6
	vmovdqu32 ZMMWORD PTR [rsi+3584], zmm7
	add rsi, 64
	sub r11, 1
	jne 20b
	sub rsi, 512
	mov r11, 8
21:
	movabs rbx, 1085102592571150095
	vmovq xmm13, rbx
	vpbroadcastq zmm13, xmm13
	movabs rbx, 3689348814741910323
	vmovq xmm14, rbx
	vpbroadcastq zmm14, xmm14
	movabs rbx, 6148914691236517205
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+64]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+128]
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+192]
	vmovdqu32 zmm4, ZMMWORD PTR [rsi+256]
	vmovdqu32 zmm5, ZMMWORD PTR [rsi+320]
	vmovdqu32 zmm6, ZMMWORD PTR [rsi+384]
	vmovdqu32 zmm7, ZMMWORD PTR [rsi+448]
	vpsrlq zmm8, zmm0, 4
	vpxord zmm8, zmm8, zmm4
	vpandq zmm8, zmm8, zmm13
	vpxord zmm4, zmm4, zmm8
	vpsllq zmm8, zmm8, 4
	vpxord zmm0, zmm0, zmm8
	vpsrlq zmm8, zmm1, 4
	vpxord zmm8, zmm8, zmm5
	vpandq zmm8, zmm8, zmm13
	vpxord zmm5, zmm5, zmm8
	vpsllq zmm8, zmm8, 4
	vpxord zmm1, zmm1, zmm8
	vpsrlq zmm8, zmm2, 4
	vpxord zmm8, zmm8, zmm6
	vpandq zmm8, zmm8, zmm13
	vpxord zmm6, zmm6, zmm8
	vpsllq zmm8, zmm8, 4
	vpxord zmm2, zmm2, zmm8
	vpsrlq zmm8, zmm3, 4
	vpxord zmm8, zmm8, zmm7
	vpandq zmm8, zmm8, zmm13
	vpxord zmm7, zmm7, zmm8
	vpsllq zmm8, zmm8, 4
	vpxord zmm3, zmm3, zmm8
	vpsrlq zmm8, zmm0, 2
	vpxord zmm8, zmm8, zmm2
	vpandq zmm8, zmm8, zmm14
	vpxord zmm2, zmm2, zmm8
	vpsllq zmm8, zmm8, 2
	vpxord zmm0, zmm0, zmm8
	vpsrlq zmm8, zmm1, 2
	vpxord zmm8, zmm8, zmm3
	vpandq zmm8, zmm8, zmm14
	vpxord zmm3, zmm3, zmm8
	vpsllq zmm8, zmm8, 2
	vpxord zmm1, zmm1, zmm8
	vpsrlq zmm8, zmm4, 2
	vpxord zmm8, zmm8, zmm6
	vpandq zmm8, zmm8, zmm14
	vpxord zmm6, zmm6, zmm8
	vpsllq zmm8, zmm8, 2
	vpxord zmm4, zmm4, zmm8
	vpsrlq zmm8, zmm5, 2
	vpxord zmm8, zmm8, zmm7
	vpandq zmm8, zmm8, zmm14
	vpxord zmm7, zmm7, zmm8
	vpsllq zmm8, zmm8, 2
	vpxord zmm5, zmm5, zmm8
	vpsrlq zmm8, zmm0, 1
	vpxord zmm8, zmm8, zmm1
	vpandq zmm8, zmm8, zmm15
	vpxord zmm1, zmm1, zmm8
	vpsllq zmm8, zmm8, 1
	vpxord zmm0, zmm0, zmm8
	vpsrlq zmm8, zmm2, 1
	vpxord zmm8, zmm8, zmm3
	vpandq zmm8, zmm8, zmm15
	vpxord zmm3, zmm3, zmm8
	vpsllq zmm8, zmm8, 1
	vpxord zmm2, zmm2, zmm8
	vpsrlq zmm8, zmm4, 1
	vpxord zmm8, zmm8, zmm5
	vpandq zmm8, zmm8, zmm15
	vpxord zmm5, zmm5, zmm8
	vpsllq zmm8, zmm8, 1
	vpxord zmm4, zmm4, zmm8
	vpsrlq zmm8, zmm6, 1
	vpxord zmm8, zmm8, zmm7
	vpandq zmm8, zmm8, zmm15
	vpxord zmm7, zmm7, zmm8
	vpsllq zmm8, zmm8, 1
	vpxord zmm6, zmm6, zmm8
	vmovdqu32 ZMMWORD PTR [rsi], zmm0
	vmovdqu32 ZMMWORD PTR [rsi+64], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+128], zmm2
	vmovdqu32 ZMMWORD PTR [rsi+192], zmm3
	vmovdqu32 ZMMWORD PTR [rsi+256], zmm4
	vmovdqu32 ZMMWORD PTR [rsi+320], zmm5
	vmovdqu32 ZMMWORD PTR [rsi+384], zmm6
	vmovdqu32 ZMMWORD PTR [rsi+448], zmm7
	add rsi, 512
	sub r11, 1
	jne 21b
	sub rsi, 4096
	ret
	.cfi_endproc
	.p2align 6
