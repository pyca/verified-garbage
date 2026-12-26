// The functions of `src/internal/vg_triple_des_transpose_128.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_transpose_128:
	.cfi_startproc
	.cfi_undefined rbx
	mov r11, 8
20:
	movabs rbx, 4294967295
	movq xmm13, rbx
	punpcklqdq xmm13, xmm13
	movabs rbx, 281470681808895
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movabs rbx, 71777214294589695
	movq xmm15, rbx
	punpcklqdq xmm15, xmm15
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu xmm1, XMMWORD PTR [rsi+128]
	movdqu xmm2, XMMWORD PTR [rsi+256]
	movdqu xmm3, XMMWORD PTR [rsi+384]
	movdqu xmm4, XMMWORD PTR [rsi+512]
	movdqu xmm5, XMMWORD PTR [rsi+640]
	movdqu xmm6, XMMWORD PTR [rsi+768]
	movdqu xmm7, XMMWORD PTR [rsi+896]
	movdqa xmm8, xmm0
	psrlq xmm8, 32
	pxor xmm8, xmm4
	pand xmm8, xmm13
	pxor xmm4, xmm8
	psllq xmm8, 32
	pxor xmm0, xmm8
	movdqa xmm8, xmm1
	psrlq xmm8, 32
	pxor xmm8, xmm5
	pand xmm8, xmm13
	pxor xmm5, xmm8
	psllq xmm8, 32
	pxor xmm1, xmm8
	movdqa xmm8, xmm2
	psrlq xmm8, 32
	pxor xmm8, xmm6
	pand xmm8, xmm13
	pxor xmm6, xmm8
	psllq xmm8, 32
	pxor xmm2, xmm8
	movdqa xmm8, xmm3
	psrlq xmm8, 32
	pxor xmm8, xmm7
	pand xmm8, xmm13
	pxor xmm7, xmm8
	psllq xmm8, 32
	pxor xmm3, xmm8
	movdqa xmm8, xmm0
	psrlq xmm8, 16
	pxor xmm8, xmm2
	pand xmm8, xmm14
	pxor xmm2, xmm8
	psllq xmm8, 16
	pxor xmm0, xmm8
	movdqa xmm8, xmm1
	psrlq xmm8, 16
	pxor xmm8, xmm3
	pand xmm8, xmm14
	pxor xmm3, xmm8
	psllq xmm8, 16
	pxor xmm1, xmm8
	movdqa xmm8, xmm4
	psrlq xmm8, 16
	pxor xmm8, xmm6
	pand xmm8, xmm14
	pxor xmm6, xmm8
	psllq xmm8, 16
	pxor xmm4, xmm8
	movdqa xmm8, xmm5
	psrlq xmm8, 16
	pxor xmm8, xmm7
	pand xmm8, xmm14
	pxor xmm7, xmm8
	psllq xmm8, 16
	pxor xmm5, xmm8
	movdqa xmm8, xmm0
	psrlq xmm8, 8
	pxor xmm8, xmm1
	pand xmm8, xmm15
	pxor xmm1, xmm8
	psllq xmm8, 8
	pxor xmm0, xmm8
	movdqa xmm8, xmm2
	psrlq xmm8, 8
	pxor xmm8, xmm3
	pand xmm8, xmm15
	pxor xmm3, xmm8
	psllq xmm8, 8
	pxor xmm2, xmm8
	movdqa xmm8, xmm4
	psrlq xmm8, 8
	pxor xmm8, xmm5
	pand xmm8, xmm15
	pxor xmm5, xmm8
	psllq xmm8, 8
	pxor xmm4, xmm8
	movdqa xmm8, xmm6
	psrlq xmm8, 8
	pxor xmm8, xmm7
	pand xmm8, xmm15
	pxor xmm7, xmm8
	psllq xmm8, 8
	pxor xmm6, xmm8
	movdqu XMMWORD PTR [rsi], xmm0
	movdqu XMMWORD PTR [rsi+128], xmm1
	movdqu XMMWORD PTR [rsi+256], xmm2
	movdqu XMMWORD PTR [rsi+384], xmm3
	movdqu XMMWORD PTR [rsi+512], xmm4
	movdqu XMMWORD PTR [rsi+640], xmm5
	movdqu XMMWORD PTR [rsi+768], xmm6
	movdqu XMMWORD PTR [rsi+896], xmm7
	add rsi, 16
	sub r11, 1
	jne 20b
	sub rsi, 128
	mov r11, 8
21:
	movabs rbx, 1085102592571150095
	movq xmm13, rbx
	punpcklqdq xmm13, xmm13
	movabs rbx, 3689348814741910323
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movabs rbx, 6148914691236517205
	movq xmm15, rbx
	punpcklqdq xmm15, xmm15
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu xmm1, XMMWORD PTR [rsi+16]
	movdqu xmm2, XMMWORD PTR [rsi+32]
	movdqu xmm3, XMMWORD PTR [rsi+48]
	movdqu xmm4, XMMWORD PTR [rsi+64]
	movdqu xmm5, XMMWORD PTR [rsi+80]
	movdqu xmm6, XMMWORD PTR [rsi+96]
	movdqu xmm7, XMMWORD PTR [rsi+112]
	movdqa xmm8, xmm0
	psrlq xmm8, 4
	pxor xmm8, xmm4
	pand xmm8, xmm13
	pxor xmm4, xmm8
	psllq xmm8, 4
	pxor xmm0, xmm8
	movdqa xmm8, xmm1
	psrlq xmm8, 4
	pxor xmm8, xmm5
	pand xmm8, xmm13
	pxor xmm5, xmm8
	psllq xmm8, 4
	pxor xmm1, xmm8
	movdqa xmm8, xmm2
	psrlq xmm8, 4
	pxor xmm8, xmm6
	pand xmm8, xmm13
	pxor xmm6, xmm8
	psllq xmm8, 4
	pxor xmm2, xmm8
	movdqa xmm8, xmm3
	psrlq xmm8, 4
	pxor xmm8, xmm7
	pand xmm8, xmm13
	pxor xmm7, xmm8
	psllq xmm8, 4
	pxor xmm3, xmm8
	movdqa xmm8, xmm0
	psrlq xmm8, 2
	pxor xmm8, xmm2
	pand xmm8, xmm14
	pxor xmm2, xmm8
	psllq xmm8, 2
	pxor xmm0, xmm8
	movdqa xmm8, xmm1
	psrlq xmm8, 2
	pxor xmm8, xmm3
	pand xmm8, xmm14
	pxor xmm3, xmm8
	psllq xmm8, 2
	pxor xmm1, xmm8
	movdqa xmm8, xmm4
	psrlq xmm8, 2
	pxor xmm8, xmm6
	pand xmm8, xmm14
	pxor xmm6, xmm8
	psllq xmm8, 2
	pxor xmm4, xmm8
	movdqa xmm8, xmm5
	psrlq xmm8, 2
	pxor xmm8, xmm7
	pand xmm8, xmm14
	pxor xmm7, xmm8
	psllq xmm8, 2
	pxor xmm5, xmm8
	movdqa xmm8, xmm0
	psrlq xmm8, 1
	pxor xmm8, xmm1
	pand xmm8, xmm15
	pxor xmm1, xmm8
	psllq xmm8, 1
	pxor xmm0, xmm8
	movdqa xmm8, xmm2
	psrlq xmm8, 1
	pxor xmm8, xmm3
	pand xmm8, xmm15
	pxor xmm3, xmm8
	psllq xmm8, 1
	pxor xmm2, xmm8
	movdqa xmm8, xmm4
	psrlq xmm8, 1
	pxor xmm8, xmm5
	pand xmm8, xmm15
	pxor xmm5, xmm8
	psllq xmm8, 1
	pxor xmm4, xmm8
	movdqa xmm8, xmm6
	psrlq xmm8, 1
	pxor xmm8, xmm7
	pand xmm8, xmm15
	pxor xmm7, xmm8
	psllq xmm8, 1
	pxor xmm6, xmm8
	movdqu XMMWORD PTR [rsi], xmm0
	movdqu XMMWORD PTR [rsi+16], xmm1
	movdqu XMMWORD PTR [rsi+32], xmm2
	movdqu XMMWORD PTR [rsi+48], xmm3
	movdqu XMMWORD PTR [rsi+64], xmm4
	movdqu XMMWORD PTR [rsi+80], xmm5
	movdqu XMMWORD PTR [rsi+96], xmm6
	movdqu XMMWORD PTR [rsi+112], xmm7
	add rsi, 128
	sub r11, 1
	jne 21b
	sub rsi, 1024
	ret
	.cfi_endproc
	.p2align 6
