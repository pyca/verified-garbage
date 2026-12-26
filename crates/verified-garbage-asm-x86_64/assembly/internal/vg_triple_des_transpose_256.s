// The functions of `src/internal/vg_triple_des_transpose_256.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_transpose_256:
	.cfi_startproc
	.cfi_undefined rbx
	mov r11, 8
20:
	movabs rbx, 4294967295
	vmovq xmm13, rbx
	vpbroadcastq ymm13, xmm13
	movabs rbx, 281470681808895
	vmovq xmm14, rbx
	vpbroadcastq ymm14, xmm14
	movabs rbx, 71777214294589695
	vmovq xmm15, rbx
	vpbroadcastq ymm15, xmm15
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+256]
	vmovdqu ymm2, YMMWORD PTR [rsi+512]
	vmovdqu ymm3, YMMWORD PTR [rsi+768]
	vmovdqu ymm4, YMMWORD PTR [rsi+1024]
	vmovdqu ymm5, YMMWORD PTR [rsi+1280]
	vmovdqu ymm6, YMMWORD PTR [rsi+1536]
	vmovdqu ymm7, YMMWORD PTR [rsi+1792]
	vpsrlq ymm8, ymm0, 32
	vpxor ymm8, ymm8, ymm4
	vpand ymm8, ymm8, ymm13
	vpxor ymm4, ymm4, ymm8
	vpsllq ymm8, ymm8, 32
	vpxor ymm0, ymm0, ymm8
	vpsrlq ymm8, ymm1, 32
	vpxor ymm8, ymm8, ymm5
	vpand ymm8, ymm8, ymm13
	vpxor ymm5, ymm5, ymm8
	vpsllq ymm8, ymm8, 32
	vpxor ymm1, ymm1, ymm8
	vpsrlq ymm8, ymm2, 32
	vpxor ymm8, ymm8, ymm6
	vpand ymm8, ymm8, ymm13
	vpxor ymm6, ymm6, ymm8
	vpsllq ymm8, ymm8, 32
	vpxor ymm2, ymm2, ymm8
	vpsrlq ymm8, ymm3, 32
	vpxor ymm8, ymm8, ymm7
	vpand ymm8, ymm8, ymm13
	vpxor ymm7, ymm7, ymm8
	vpsllq ymm8, ymm8, 32
	vpxor ymm3, ymm3, ymm8
	vpsrlq ymm8, ymm0, 16
	vpxor ymm8, ymm8, ymm2
	vpand ymm8, ymm8, ymm14
	vpxor ymm2, ymm2, ymm8
	vpsllq ymm8, ymm8, 16
	vpxor ymm0, ymm0, ymm8
	vpsrlq ymm8, ymm1, 16
	vpxor ymm8, ymm8, ymm3
	vpand ymm8, ymm8, ymm14
	vpxor ymm3, ymm3, ymm8
	vpsllq ymm8, ymm8, 16
	vpxor ymm1, ymm1, ymm8
	vpsrlq ymm8, ymm4, 16
	vpxor ymm8, ymm8, ymm6
	vpand ymm8, ymm8, ymm14
	vpxor ymm6, ymm6, ymm8
	vpsllq ymm8, ymm8, 16
	vpxor ymm4, ymm4, ymm8
	vpsrlq ymm8, ymm5, 16
	vpxor ymm8, ymm8, ymm7
	vpand ymm8, ymm8, ymm14
	vpxor ymm7, ymm7, ymm8
	vpsllq ymm8, ymm8, 16
	vpxor ymm5, ymm5, ymm8
	vpsrlq ymm8, ymm0, 8
	vpxor ymm8, ymm8, ymm1
	vpand ymm8, ymm8, ymm15
	vpxor ymm1, ymm1, ymm8
	vpsllq ymm8, ymm8, 8
	vpxor ymm0, ymm0, ymm8
	vpsrlq ymm8, ymm2, 8
	vpxor ymm8, ymm8, ymm3
	vpand ymm8, ymm8, ymm15
	vpxor ymm3, ymm3, ymm8
	vpsllq ymm8, ymm8, 8
	vpxor ymm2, ymm2, ymm8
	vpsrlq ymm8, ymm4, 8
	vpxor ymm8, ymm8, ymm5
	vpand ymm8, ymm8, ymm15
	vpxor ymm5, ymm5, ymm8
	vpsllq ymm8, ymm8, 8
	vpxor ymm4, ymm4, ymm8
	vpsrlq ymm8, ymm6, 8
	vpxor ymm8, ymm8, ymm7
	vpand ymm8, ymm8, ymm15
	vpxor ymm7, ymm7, ymm8
	vpsllq ymm8, ymm8, 8
	vpxor ymm6, ymm6, ymm8
	vmovdqu YMMWORD PTR [rsi], ymm0
	vmovdqu YMMWORD PTR [rsi+256], ymm1
	vmovdqu YMMWORD PTR [rsi+512], ymm2
	vmovdqu YMMWORD PTR [rsi+768], ymm3
	vmovdqu YMMWORD PTR [rsi+1024], ymm4
	vmovdqu YMMWORD PTR [rsi+1280], ymm5
	vmovdqu YMMWORD PTR [rsi+1536], ymm6
	vmovdqu YMMWORD PTR [rsi+1792], ymm7
	add rsi, 32
	sub r11, 1
	jne 20b
	sub rsi, 256
	mov r11, 8
21:
	movabs rbx, 1085102592571150095
	vmovq xmm13, rbx
	vpbroadcastq ymm13, xmm13
	movabs rbx, 3689348814741910323
	vmovq xmm14, rbx
	vpbroadcastq ymm14, xmm14
	movabs rbx, 6148914691236517205
	vmovq xmm15, rbx
	vpbroadcastq ymm15, xmm15
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+32]
	vmovdqu ymm2, YMMWORD PTR [rsi+64]
	vmovdqu ymm3, YMMWORD PTR [rsi+96]
	vmovdqu ymm4, YMMWORD PTR [rsi+128]
	vmovdqu ymm5, YMMWORD PTR [rsi+160]
	vmovdqu ymm6, YMMWORD PTR [rsi+192]
	vmovdqu ymm7, YMMWORD PTR [rsi+224]
	vpsrlq ymm8, ymm0, 4
	vpxor ymm8, ymm8, ymm4
	vpand ymm8, ymm8, ymm13
	vpxor ymm4, ymm4, ymm8
	vpsllq ymm8, ymm8, 4
	vpxor ymm0, ymm0, ymm8
	vpsrlq ymm8, ymm1, 4
	vpxor ymm8, ymm8, ymm5
	vpand ymm8, ymm8, ymm13
	vpxor ymm5, ymm5, ymm8
	vpsllq ymm8, ymm8, 4
	vpxor ymm1, ymm1, ymm8
	vpsrlq ymm8, ymm2, 4
	vpxor ymm8, ymm8, ymm6
	vpand ymm8, ymm8, ymm13
	vpxor ymm6, ymm6, ymm8
	vpsllq ymm8, ymm8, 4
	vpxor ymm2, ymm2, ymm8
	vpsrlq ymm8, ymm3, 4
	vpxor ymm8, ymm8, ymm7
	vpand ymm8, ymm8, ymm13
	vpxor ymm7, ymm7, ymm8
	vpsllq ymm8, ymm8, 4
	vpxor ymm3, ymm3, ymm8
	vpsrlq ymm8, ymm0, 2
	vpxor ymm8, ymm8, ymm2
	vpand ymm8, ymm8, ymm14
	vpxor ymm2, ymm2, ymm8
	vpsllq ymm8, ymm8, 2
	vpxor ymm0, ymm0, ymm8
	vpsrlq ymm8, ymm1, 2
	vpxor ymm8, ymm8, ymm3
	vpand ymm8, ymm8, ymm14
	vpxor ymm3, ymm3, ymm8
	vpsllq ymm8, ymm8, 2
	vpxor ymm1, ymm1, ymm8
	vpsrlq ymm8, ymm4, 2
	vpxor ymm8, ymm8, ymm6
	vpand ymm8, ymm8, ymm14
	vpxor ymm6, ymm6, ymm8
	vpsllq ymm8, ymm8, 2
	vpxor ymm4, ymm4, ymm8
	vpsrlq ymm8, ymm5, 2
	vpxor ymm8, ymm8, ymm7
	vpand ymm8, ymm8, ymm14
	vpxor ymm7, ymm7, ymm8
	vpsllq ymm8, ymm8, 2
	vpxor ymm5, ymm5, ymm8
	vpsrlq ymm8, ymm0, 1
	vpxor ymm8, ymm8, ymm1
	vpand ymm8, ymm8, ymm15
	vpxor ymm1, ymm1, ymm8
	vpsllq ymm8, ymm8, 1
	vpxor ymm0, ymm0, ymm8
	vpsrlq ymm8, ymm2, 1
	vpxor ymm8, ymm8, ymm3
	vpand ymm8, ymm8, ymm15
	vpxor ymm3, ymm3, ymm8
	vpsllq ymm8, ymm8, 1
	vpxor ymm2, ymm2, ymm8
	vpsrlq ymm8, ymm4, 1
	vpxor ymm8, ymm8, ymm5
	vpand ymm8, ymm8, ymm15
	vpxor ymm5, ymm5, ymm8
	vpsllq ymm8, ymm8, 1
	vpxor ymm4, ymm4, ymm8
	vpsrlq ymm8, ymm6, 1
	vpxor ymm8, ymm8, ymm7
	vpand ymm8, ymm8, ymm15
	vpxor ymm7, ymm7, ymm8
	vpsllq ymm8, ymm8, 1
	vpxor ymm6, ymm6, ymm8
	vmovdqu YMMWORD PTR [rsi], ymm0
	vmovdqu YMMWORD PTR [rsi+32], ymm1
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vmovdqu YMMWORD PTR [rsi+96], ymm3
	vmovdqu YMMWORD PTR [rsi+128], ymm4
	vmovdqu YMMWORD PTR [rsi+160], ymm5
	vmovdqu YMMWORD PTR [rsi+192], ymm6
	vmovdqu YMMWORD PTR [rsi+224], ymm7
	add rsi, 256
	sub r11, 1
	jne 21b
	sub rsi, 2048
	ret
	.cfi_endproc
	.p2align 6
