// The functions of `src/internal/vg_triple_des_rounds_128.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_rounds_128:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
20:
	mov rax, QWORD PTR [r8]
	add r8, r9
	ror rax, 48
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm5, XMMWORD PTR [r12]
	pxor xmm5, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm4, XMMWORD PTR [r12+992]
	pxor xmm4, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm3, XMMWORD PTR [r12+864]
	pxor xmm3, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm2, XMMWORD PTR [r12+736]
	pxor xmm2, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm1, XMMWORD PTR [r12+608]
	pxor xmm1, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm0, XMMWORD PTR [r12+480]
	pxor xmm0, xmm14
	movdqa xmm6, xmm1
	pandn xmm6, xmm5
	movdqa xmm7, xmm2
	pxor xmm7, xmm6
	movdqa xmm8, xmm3
	por xmm8, xmm0
	movdqa xmm9, xmm5
	pxor xmm9, xmm3
	movdqa xmm10, xmm8
	pand xmm10, xmm9
	movdqa xmm11, xmm2
	pxor xmm11, xmm10
	movdqa xmm12, xmm7
	pandn xmm12, xmm11
	movdqa xmm13, xmm1
	pxor xmm13, xmm0
	movdqa xmm14, xmm3
	pxor xmm14, xmm13
	pandn xmm14, xmm7
	por xmm10, xmm0
	pxor xmm14, xmm10
	movdqa xmm10, xmm12
	pandn xmm10, xmm14
	por xmm0, xmm5
	movdqu XMMWORD PTR [rcx], xmm10
	movdqa xmm10, xmm14
	por xmm10, xmm0
	pandn xmm11, xmm1
	movdqu XMMWORD PTR [rcx+16], xmm1
	movdqa xmm1, xmm10
	pxor xmm1, xmm11
	pandn xmm0, xmm2
	pxor xmm0, xmm11
	pandn xmm9, xmm13
	por xmm0, xmm9
	pandn xmm6, xmm3
	movdqa xmm3, xmm7
	pxor xmm3, xmm10
	pandn xmm6, xmm3
	movdqa xmm3, xmm6
	pxor xmm3, xmm15
	pand xmm14, xmm8
	pxor xmm3, xmm14
	por xmm1, xmm4
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	pxor xmm6, xmm13
	por xmm11, xmm6
	pxor xmm11, xmm8
	pxor xmm5, xmm11
	pxor xmm3, xmm5
	por xmm12, xmm4
	pxor xmm12, xmm3
	pxor xmm8, xmm10
	por xmm8, xmm0
	pxor xmm8, xmm5
	por xmm13, xmm3
	pxor xmm13, xmm8
	movdqu xmm3, XMMWORD PTR [rcx]
	movdqa xmm10, xmm3
	por xmm10, xmm4
	pxor xmm10, xmm13
	movdqu xmm13, XMMWORD PTR [rcx+16]
	por xmm13, xmm7
	pandn xmm8, xmm13
	pand xmm3, xmm5
	pxor xmm8, xmm3
	por xmm8, xmm4
	pxor xmm8, xmm0
	movdqa xmm0, xmm8
	movdqa xmm2, xmm10
	movdqa xmm3, xmm12
	movdqu xmm14, XMMWORD PTR [r13+128]
	pxor xmm0, xmm14
	movdqu XMMWORD PTR [r13+128], xmm0
	movdqu xmm14, XMMWORD PTR [r13+160]
	pxor xmm1, xmm14
	movdqu XMMWORD PTR [r13+160], xmm1
	movdqu xmm14, XMMWORD PTR [r13+928]
	pxor xmm2, xmm14
	movdqu XMMWORD PTR [r13+928], xmm2
	movdqu xmm14, XMMWORD PTR [r13+960]
	pxor xmm3, xmm14
	movdqu XMMWORD PTR [r13+960], xmm3
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm5, XMMWORD PTR [r12+608]
	pxor xmm5, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm4, XMMWORD PTR [r12+480]
	pxor xmm4, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm3, XMMWORD PTR [r12+352]
	pxor xmm3, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm2, XMMWORD PTR [r12+224]
	pxor xmm2, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm1, XMMWORD PTR [r12+96]
	pxor xmm1, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm0, XMMWORD PTR [r12+960]
	pxor xmm0, xmm14
	movdqa xmm6, xmm4
	pxor xmm6, xmm1
	movdqa xmm7, xmm0
	pandn xmm7, xmm5
	pandn xmm7, xmm1
	movdqa xmm8, xmm4
	por xmm8, xmm7
	movdqa xmm9, xmm0
	pandn xmm9, xmm6
	movdqa xmm10, xmm5
	pand xmm10, xmm6
	pxor xmm1, xmm10
	movdqa xmm10, xmm9
	pandn xmm10, xmm1
	movdqa xmm11, xmm3
	pand xmm11, xmm0
	pxor xmm7, xmm9
	pand xmm7, xmm8
	movdqa xmm9, xmm11
	pandn xmm9, xmm7
	movdqa xmm12, xmm3
	pand xmm12, xmm7
	pxor xmm5, xmm15
	pxor xmm5, xmm12
	pxor xmm0, xmm6
	movdqa xmm13, xmm11
	pandn xmm13, xmm0
	movdqa xmm14, xmm5
	pxor xmm14, xmm13
	pandn xmm9, xmm2
	pxor xmm9, xmm14
	pandn xmm13, xmm4
	pxor xmm1, xmm13
	por xmm5, xmm1
	pxor xmm5, xmm1
	pxor xmm3, xmm0
	pxor xmm5, xmm3
	movdqa xmm4, xmm2
	pandn xmm4, xmm8
	pxor xmm4, xmm5
	pxor xmm12, xmm13
	por xmm3, xmm12
	pxor xmm8, xmm14
	por xmm11, xmm8
	movdqa xmm12, xmm3
	pxor xmm12, xmm11
	pxor xmm7, xmm14
	pxor xmm5, xmm7
	pand xmm11, xmm5
	pand xmm6, xmm3
	pxor xmm11, xmm6
	movdqa xmm6, xmm11
	por xmm6, xmm2
	pxor xmm6, xmm12
	pandn xmm1, xmm11
	por xmm0, xmm8
	pxor xmm1, xmm0
	por xmm10, xmm2
	pxor xmm10, xmm1
	movdqa xmm0, xmm10
	movdqa xmm1, xmm6
	movdqa xmm2, xmm9
	movdqa xmm3, xmm4
	movdqu xmm14, XMMWORD PTR [r13+800]
	pxor xmm0, xmm14
	movdqu XMMWORD PTR [r13+800], xmm0
	movdqu xmm14, XMMWORD PTR [r13+864]
	pxor xmm1, xmm14
	movdqu XMMWORD PTR [r13+864], xmm1
	movdqu xmm14, XMMWORD PTR [r13+512]
	pxor xmm2, xmm14
	movdqu XMMWORD PTR [r13+512], xmm2
	movdqu xmm14, XMMWORD PTR [r13+448]
	pxor xmm3, xmm14
	movdqu XMMWORD PTR [r13+448], xmm3
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm5, XMMWORD PTR [r12+96]
	pxor xmm5, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm4, XMMWORD PTR [r12+960]
	pxor xmm4, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm3, XMMWORD PTR [r12+832]
	pxor xmm3, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm2, XMMWORD PTR [r12+704]
	pxor xmm2, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm1, XMMWORD PTR [r12+576]
	pxor xmm1, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm0, XMMWORD PTR [r12+448]
	pxor xmm0, xmm14
	movdqa xmm6, xmm4
	pandn xmm6, xmm5
	movdqa xmm7, xmm3
	pxor xmm7, xmm0
	movdqa xmm8, xmm6
	por xmm8, xmm7
	movdqa xmm9, xmm2
	pxor xmm9, xmm0
	movdqa xmm10, xmm5
	pandn xmm10, xmm9
	movdqa xmm11, xmm8
	pxor xmm11, xmm10
	movdqa xmm12, xmm4
	pxor xmm12, xmm7
	movdqa xmm13, xmm0
	pandn xmm13, xmm12
	pxor xmm8, xmm13
	movdqa xmm13, xmm8
	pandn xmm13, xmm11
	movdqa xmm14, xmm0
	pand xmm14, xmm11
	por xmm14, xmm2
	pand xmm14, xmm5
	pxor xmm14, xmm12
	movdqu XMMWORD PTR [rcx], xmm6
	movdqa xmm6, xmm1
	pandn xmm6, xmm11
	pxor xmm6, xmm14
	pand xmm7, xmm9
	movdqa xmm9, xmm5
	pxor xmm9, xmm2
	movdqu XMMWORD PTR [rcx+16], xmm6
	movdqa xmm6, xmm8
	pxor xmm6, xmm9
	por xmm6, xmm3
	pandn xmm7, xmm6
	por xmm10, xmm9
	movdqa xmm9, xmm10
	pandn xmm9, xmm14
	pand xmm0, xmm2
	movdqa xmm6, xmm4
	pandn xmm6, xmm0
	pxor xmm9, xmm6
	pand xmm8, xmm9
	por xmm0, xmm12
	pandn xmm8, xmm0
	pxor xmm5, xmm8
	pand xmm7, xmm1
	pxor xmm7, xmm5
	pxor xmm11, xmm15
	por xmm4, xmm11
	por xmm3, xmm4
	pxor xmm12, xmm3
	pxor xmm10, xmm12
	pandn xmm13, xmm1
	pxor xmm13, xmm10
	pand xmm2, xmm11
	pxor xmm14, xmm2
	por xmm12, xmm14
	movdqu xmm14, XMMWORD PTR [rcx]
	pxor xmm14, xmm5
	pxor xmm12, xmm14
	por xmm9, xmm1
	pxor xmm9, xmm12
	movdqu xmm0, XMMWORD PTR [rcx+16]
	movdqa xmm1, xmm9
	movdqa xmm2, xmm7
	movdqa xmm3, xmm13
	movdqu xmm14, XMMWORD PTR [r13+352]
	pxor xmm0, xmm14
	movdqu XMMWORD PTR [r13+352], xmm0
	movdqu xmm14, XMMWORD PTR [r13+256]
	pxor xmm1, xmm14
	movdqu XMMWORD PTR [r13+256], xmm1
	movdqu xmm14, XMMWORD PTR [r13+64]
	pxor xmm2, xmm14
	movdqu XMMWORD PTR [r13+64], xmm2
	movdqu xmm14, XMMWORD PTR [r13+32]
	pxor xmm3, xmm14
	movdqu XMMWORD PTR [r13+32], xmm3
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm5, XMMWORD PTR [r12+576]
	pxor xmm5, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm4, XMMWORD PTR [r12+448]
	pxor xmm4, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm3, XMMWORD PTR [r12+320]
	pxor xmm3, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm2, XMMWORD PTR [r12+192]
	pxor xmm2, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm1, XMMWORD PTR [r12+64]
	pxor xmm1, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm0, XMMWORD PTR [r12+928]
	pxor xmm0, xmm14
	pxor xmm5, xmm3
	pxor xmm3, xmm1
	movdqa xmm6, xmm4
	por xmm6, xmm2
	pxor xmm6, xmm1
	pandn xmm6, xmm3
	movdqa xmm7, xmm4
	pandn xmm7, xmm3
	movdqa xmm8, xmm2
	pxor xmm8, xmm7
	movdqa xmm9, xmm5
	por xmm9, xmm8
	por xmm9, xmm6
	pxor xmm9, xmm6
	movdqa xmm10, xmm4
	pxor xmm10, xmm9
	pand xmm8, xmm10
	por xmm3, xmm8
	pxor xmm3, xmm8
	pxor xmm5, xmm10
	pandn xmm3, xmm5
	pxor xmm6, xmm3
	pxor xmm4, xmm2
	por xmm1, xmm7
	pxor xmm5, xmm1
	movdqa xmm1, xmm4
	pandn xmm1, xmm5
	pxor xmm9, xmm1
	movdqa xmm1, xmm6
	pandn xmm1, xmm0
	pxor xmm1, xmm9
	pxor xmm9, xmm15
	movdqa xmm7, xmm0
	pandn xmm7, xmm6
	pxor xmm7, xmm9
	pxor xmm6, xmm9
	pandn xmm4, xmm6
	por xmm8, xmm4
	pxor xmm5, xmm8
	movdqa xmm8, xmm10
	por xmm8, xmm0
	pxor xmm8, xmm5
	pand xmm0, xmm10
	pxor xmm0, xmm5
	movdqu XMMWORD PTR [rcx], xmm1
	movdqa xmm1, xmm8
	movdqa xmm2, xmm7
	movdqu xmm3, XMMWORD PTR [rcx]
	movdqu xmm14, XMMWORD PTR [r13+992]
	pxor xmm0, xmm14
	movdqu XMMWORD PTR [r13+992], xmm0
	movdqu xmm14, XMMWORD PTR [r13+832]
	pxor xmm1, xmm14
	movdqu XMMWORD PTR [r13+832], xmm1
	movdqu xmm14, XMMWORD PTR [r13+544]
	pxor xmm2, xmm14
	movdqu XMMWORD PTR [r13+544], xmm2
	movdqu xmm14, XMMWORD PTR [r13+768]
	pxor xmm3, xmm14
	movdqu XMMWORD PTR [r13+768], xmm3
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm5, XMMWORD PTR [r12+64]
	pxor xmm5, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm4, XMMWORD PTR [r12+928]
	pxor xmm4, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm3, XMMWORD PTR [r12+800]
	pxor xmm3, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm2, XMMWORD PTR [r12+672]
	pxor xmm2, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm1, XMMWORD PTR [r12+544]
	pxor xmm1, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm0, XMMWORD PTR [r12+416]
	pxor xmm0, xmm14
	movdqa xmm6, xmm5
	por xmm6, xmm3
	movdqa xmm7, xmm0
	pandn xmm7, xmm6
	movdqa xmm8, xmm5
	pxor xmm8, xmm7
	movdqa xmm9, xmm3
	pxor xmm9, xmm8
	movdqa xmm10, xmm2
	por xmm10, xmm9
	por xmm7, xmm2
	pxor xmm7, xmm2
	pxor xmm3, xmm7
	movdqa xmm7, xmm1
	pand xmm7, xmm3
	por xmm9, xmm5
	pxor xmm7, xmm9
	pxor xmm7, xmm2
	pxor xmm0, xmm7
	movdqa xmm11, xmm8
	por xmm11, xmm0
	movdqa xmm12, xmm1
	pand xmm12, xmm11
	movdqa xmm13, xmm8
	pxor xmm13, xmm12
	movdqa xmm14, xmm2
	pand xmm14, xmm9
	pxor xmm13, xmm14
	por xmm11, xmm5
	pxor xmm11, xmm5
	movdqa xmm14, xmm3
	pxor xmm14, xmm11
	pxor xmm1, xmm10
	pandn xmm14, xmm1
	pxor xmm14, xmm15
	por xmm14, xmm4
	pxor xmm14, xmm4
	pxor xmm14, xmm7
	movdqa xmm7, xmm12
	pandn xmm7, xmm3
	pxor xmm11, xmm1
	por xmm11, xmm13
	pandn xmm7, xmm11
	movdqa xmm11, xmm7
	pandn xmm11, xmm10
	pand xmm0, xmm7
	pxor xmm1, xmm0
	pand xmm9, xmm3
	por xmm9, xmm1
	pxor xmm12, xmm9
	pand xmm12, xmm4
	pxor xmm12, xmm13
	pxor xmm5, xmm6
	pxor xmm7, xmm5
	pand xmm2, xmm1
	pxor xmm7, xmm2
	por xmm11, xmm4
	pxor xmm11, xmm7
	pxor xmm3, xmm10
	pandn xmm7, xmm3
	pxor xmm8, xmm1
	pxor xmm7, xmm8
	pand xmm10, xmm4
	pxor xmm10, xmm7
	movdqa xmm0, xmm12
	movdqa xmm1, xmm14
	movdqa xmm2, xmm10
	movdqa xmm3, xmm11
	movdqu xmm14, XMMWORD PTR [r13+736]
	pxor xmm0, xmm14
	movdqu XMMWORD PTR [r13+736], xmm0
	movdqu xmm14, XMMWORD PTR [r13+896]
	pxor xmm1, xmm14
	movdqu XMMWORD PTR [r13+896], xmm1
	movdqu xmm14, XMMWORD PTR [r13+320]
	pxor xmm2, xmm14
	movdqu XMMWORD PTR [r13+320], xmm2
	movdqu xmm14, XMMWORD PTR [r13+96]
	pxor xmm3, xmm14
	movdqu XMMWORD PTR [r13+96], xmm3
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm5, XMMWORD PTR [r12+544]
	pxor xmm5, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm4, XMMWORD PTR [r12+416]
	pxor xmm4, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm3, XMMWORD PTR [r12+288]
	pxor xmm3, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm2, XMMWORD PTR [r12+160]
	pxor xmm2, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm1, XMMWORD PTR [r12+32]
	pxor xmm1, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm0, XMMWORD PTR [r12+896]
	pxor xmm0, xmm14
	movdqa xmm6, xmm4
	pxor xmm6, xmm1
	movdqa xmm7, xmm4
	por xmm7, xmm0
	pand xmm7, xmm5
	pxor xmm6, xmm7
	movdqa xmm8, xmm0
	pxor xmm8, xmm6
	movdqa xmm9, xmm8
	pandn xmm9, xmm1
	pand xmm8, xmm5
	movdqa xmm10, xmm4
	pxor xmm10, xmm8
	movdqa xmm11, xmm5
	pxor xmm11, xmm3
	movdqa xmm12, xmm10
	por xmm12, xmm11
	movdqa xmm13, xmm6
	pxor xmm13, xmm12
	movdqa xmm14, xmm3
	pand xmm14, xmm13
	movdqu XMMWORD PTR [rcx], xmm8
	movdqa xmm8, xmm0
	pandn xmm8, xmm14
	por xmm10, xmm9
	movdqu XMMWORD PTR [rcx+16], xmm6
	movdqa xmm6, xmm8
	pxor xmm6, xmm10
	movdqu XMMWORD PTR [rcx+32], xmm9
	movdqa xmm9, xmm6
	pand xmm9, xmm2
	pxor xmm9, xmm13
	pxor xmm12, xmm4
	movdqu XMMWORD PTR [rcx+48], xmm9
	movdqa xmm9, xmm12
	pandn xmm9, xmm0
	pxor xmm3, xmm9
	movdqa xmm9, xmm14
	pandn xmm9, xmm1
	por xmm9, xmm3
	por xmm4, xmm11
	pxor xmm6, xmm4
	por xmm7, xmm9
	pxor xmm6, xmm7
	por xmm13, xmm5
	pand xmm10, xmm13
	pxor xmm10, xmm3
	pandn xmm8, xmm10
	movdqu xmm13, XMMWORD PTR [rcx+32]
	por xmm13, xmm2
	pxor xmm13, xmm8
	movdqu xmm8, XMMWORD PTR [rcx+16]
	pxor xmm8, xmm10
	pandn xmm8, xmm1
	pxor xmm4, xmm15
	pxor xmm12, xmm4
	pxor xmm8, xmm12
	por xmm8, xmm2
	pxor xmm8, xmm2
	pxor xmm8, xmm6
	movdqu xmm6, XMMWORD PTR [rcx]
	pxor xmm0, xmm6
	pxor xmm5, xmm3
	pand xmm0, xmm5
	pxor xmm14, xmm12
	pxor xmm0, xmm14
	pandn xmm2, xmm9
	pxor xmm2, xmm0
	movdqu xmm0, XMMWORD PTR [rcx+48]
	movdqa xmm1, xmm13
	movdqu XMMWORD PTR [rcx], xmm2
	movdqa xmm2, xmm8
	movdqu xmm3, XMMWORD PTR [rcx]
	movdqu xmm14, XMMWORD PTR [r13+672]
	pxor xmm0, xmm14
	movdqu XMMWORD PTR [r13+672], xmm0
	movdqu xmm14, XMMWORD PTR [r13+704]
	pxor xmm1, xmm14
	movdqu XMMWORD PTR [r13+704], xmm1
	movdqu xmm14, XMMWORD PTR [r13+384]
	pxor xmm2, xmm14
	movdqu XMMWORD PTR [r13+384], xmm2
	movdqu xmm14, XMMWORD PTR [r13+608]
	pxor xmm3, xmm14
	movdqu XMMWORD PTR [r13+608], xmm3
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm5, XMMWORD PTR [r12+32]
	pxor xmm5, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm4, XMMWORD PTR [r12+896]
	pxor xmm4, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm3, XMMWORD PTR [r12+768]
	pxor xmm3, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm2, XMMWORD PTR [r12+640]
	pxor xmm2, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm1, XMMWORD PTR [r12+512]
	pxor xmm1, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm0, XMMWORD PTR [r12+384]
	pxor xmm0, xmm14
	movdqa xmm6, xmm2
	pxor xmm6, xmm1
	movdqa xmm7, xmm3
	pxor xmm7, xmm6
	movdqa xmm8, xmm0
	pand xmm8, xmm7
	movdqa xmm9, xmm2
	pand xmm9, xmm6
	movdqa xmm10, xmm4
	pxor xmm10, xmm9
	movdqa xmm11, xmm8
	pand xmm11, xmm10
	movdqa xmm12, xmm0
	pand xmm12, xmm9
	movdqa xmm13, xmm3
	pxor xmm13, xmm12
	movdqa xmm14, xmm10
	por xmm14, xmm13
	pxor xmm6, xmm0
	movdqu XMMWORD PTR [rcx], xmm0
	movdqa xmm0, xmm14
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [rcx+16], xmm9
	movdqa xmm9, xmm11
	pandn xmm9, xmm5
	pxor xmm9, xmm0
	pandn xmm7, xmm1
	movdqa xmm0, xmm10
	por xmm0, xmm7
	pxor xmm13, xmm8
	pxor xmm0, xmm13
	pxor xmm8, xmm6
	por xmm2, xmm8
	pxor xmm2, xmm8
	movdqa xmm6, xmm2
	pandn xmm6, xmm10
	pxor xmm1, xmm13
	pxor xmm6, xmm1
	pandn xmm12, xmm8
	por xmm2, xmm12
	pxor xmm14, xmm4
	pand xmm14, xmm6
	pxor xmm14, xmm2
	movdqa xmm8, xmm14
	pand xmm8, xmm5
	pxor xmm8, xmm6
	pandn xmm3, xmm10
	por xmm12, xmm3
	movdqu xmm3, XMMWORD PTR [rcx+16]
	por xmm3, xmm6
	pand xmm12, xmm3
	pxor xmm14, xmm12
	pxor xmm7, xmm2
	movdqu xmm2, XMMWORD PTR [rcx]
	pand xmm2, xmm7
	por xmm11, xmm2
	pxor xmm12, xmm11
	movdqa xmm2, xmm5
	pandn xmm2, xmm12
	pxor xmm2, xmm0
	pand xmm4, xmm11
	pxor xmm0, xmm15
	pxor xmm4, xmm0
	pxor xmm12, xmm4
	por xmm14, xmm5
	pxor xmm14, xmm12
	movdqa xmm0, xmm9
	movdqa xmm1, xmm8
	movdqu XMMWORD PTR [rcx], xmm2
	movdqa xmm2, xmm14
	movdqu xmm3, XMMWORD PTR [rcx]
	movdqu xmm14, XMMWORD PTR [r13+224]
	pxor xmm0, xmm14
	movdqu XMMWORD PTR [r13+224], xmm0
	movdqu xmm14, XMMWORD PTR [r13+288]
	pxor xmm1, xmm14
	movdqu XMMWORD PTR [r13+288], xmm1
	movdqu xmm14, XMMWORD PTR [r13+576]
	pxor xmm2, xmm14
	movdqu XMMWORD PTR [r13+576], xmm2
	movdqu xmm14, XMMWORD PTR [r13]
	pxor xmm3, xmm14
	movdqu XMMWORD PTR [r13], xmm3
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm5, XMMWORD PTR [r12+512]
	pxor xmm5, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm4, XMMWORD PTR [r12+384]
	pxor xmm4, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm3, XMMWORD PTR [r12+256]
	pxor xmm3, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm2, XMMWORD PTR [r12+128]
	pxor xmm2, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm1, XMMWORD PTR [r12]
	pxor xmm1, xmm14
	add rax, rax
	sbb rbx, rbx
	movq xmm14, rbx
	punpcklqdq xmm14, xmm14
	movdqu xmm0, XMMWORD PTR [r12+992]
	pxor xmm0, xmm14
	movdqa xmm6, xmm4
	pandn xmm6, xmm3
	movdqa xmm7, xmm3
	pandn xmm7, xmm1
	pxor xmm7, xmm2
	movdqa xmm8, xmm5
	pand xmm8, xmm7
	movdqa xmm9, xmm6
	pandn xmm9, xmm8
	movdqa xmm10, xmm7
	pandn xmm10, xmm4
	movdqa xmm11, xmm5
	por xmm11, xmm10
	movdqa xmm12, xmm3
	pandn xmm12, xmm4
	pxor xmm12, xmm1
	movdqa xmm13, xmm11
	pand xmm13, xmm12
	por xmm8, xmm13
	pxor xmm7, xmm15
	pxor xmm13, xmm7
	pandn xmm11, xmm3
	pxor xmm13, xmm11
	pxor xmm6, xmm13
	movdqa xmm11, xmm9
	por xmm11, xmm0
	pxor xmm11, xmm6
	pxor xmm6, xmm5
	movdqa xmm3, xmm1
	pand xmm3, xmm6
	pxor xmm13, xmm4
	pxor xmm3, xmm13
	pxor xmm10, xmm3
	pxor xmm3, xmm8
	por xmm4, xmm3
	pxor xmm1, xmm6
	pxor xmm4, xmm1
	pand xmm8, xmm0
	pxor xmm8, xmm4
	pxor xmm12, xmm10
	por xmm13, xmm2
	pxor xmm13, xmm12
	pxor xmm5, xmm13
	pand xmm5, xmm0
	pxor xmm5, xmm10
	pandn xmm2, xmm12
	pand xmm4, xmm2
	pxor xmm9, xmm13
	pxor xmm4, xmm9
	por xmm4, xmm0
	pxor xmm4, xmm10
	movdqa xmm0, xmm5
	movdqa xmm1, xmm8
	movdqa xmm2, xmm11
	movdqa xmm3, xmm4
	movdqu xmm14, XMMWORD PTR [r13+416]
	pxor xmm0, xmm14
	movdqu XMMWORD PTR [r13+416], xmm0
	movdqu xmm14, XMMWORD PTR [r13+192]
	pxor xmm1, xmm14
	movdqu XMMWORD PTR [r13+192], xmm1
	movdqu xmm14, XMMWORD PTR [r13+640]
	pxor xmm2, xmm14
	movdqu XMMWORD PTR [r13+640], xmm2
	movdqu xmm14, XMMWORD PTR [r13+480]
	pxor xmm3, xmm14
	movdqu XMMWORD PTR [r13+480], xmm3
	mov rbx, r12
	mov r12, r13
	mov r13, rbx
	sub r10, 1
	jne 20b
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu xmm1, XMMWORD PTR [rsi+16]
	movdqu XMMWORD PTR [rsi], xmm1
	movdqu XMMWORD PTR [rsi+16], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+128]
	movdqu xmm1, XMMWORD PTR [rsi+144]
	movdqu XMMWORD PTR [rsi+128], xmm1
	movdqu XMMWORD PTR [rsi+144], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+256]
	movdqu xmm1, XMMWORD PTR [rsi+272]
	movdqu XMMWORD PTR [rsi+256], xmm1
	movdqu XMMWORD PTR [rsi+272], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+384]
	movdqu xmm1, XMMWORD PTR [rsi+400]
	movdqu XMMWORD PTR [rsi+384], xmm1
	movdqu XMMWORD PTR [rsi+400], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+512]
	movdqu xmm1, XMMWORD PTR [rsi+528]
	movdqu XMMWORD PTR [rsi+512], xmm1
	movdqu XMMWORD PTR [rsi+528], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+640]
	movdqu xmm1, XMMWORD PTR [rsi+656]
	movdqu XMMWORD PTR [rsi+640], xmm1
	movdqu XMMWORD PTR [rsi+656], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+768]
	movdqu xmm1, XMMWORD PTR [rsi+784]
	movdqu XMMWORD PTR [rsi+768], xmm1
	movdqu XMMWORD PTR [rsi+784], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+896]
	movdqu xmm1, XMMWORD PTR [rsi+912]
	movdqu XMMWORD PTR [rsi+896], xmm1
	movdqu XMMWORD PTR [rsi+912], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+32]
	movdqu xmm1, XMMWORD PTR [rsi+48]
	movdqu XMMWORD PTR [rsi+32], xmm1
	movdqu XMMWORD PTR [rsi+48], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+160]
	movdqu xmm1, XMMWORD PTR [rsi+176]
	movdqu XMMWORD PTR [rsi+160], xmm1
	movdqu XMMWORD PTR [rsi+176], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+288]
	movdqu xmm1, XMMWORD PTR [rsi+304]
	movdqu XMMWORD PTR [rsi+288], xmm1
	movdqu XMMWORD PTR [rsi+304], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+416]
	movdqu xmm1, XMMWORD PTR [rsi+432]
	movdqu XMMWORD PTR [rsi+416], xmm1
	movdqu XMMWORD PTR [rsi+432], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+544]
	movdqu xmm1, XMMWORD PTR [rsi+560]
	movdqu XMMWORD PTR [rsi+544], xmm1
	movdqu XMMWORD PTR [rsi+560], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+672]
	movdqu xmm1, XMMWORD PTR [rsi+688]
	movdqu XMMWORD PTR [rsi+672], xmm1
	movdqu XMMWORD PTR [rsi+688], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+800]
	movdqu xmm1, XMMWORD PTR [rsi+816]
	movdqu XMMWORD PTR [rsi+800], xmm1
	movdqu XMMWORD PTR [rsi+816], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+928]
	movdqu xmm1, XMMWORD PTR [rsi+944]
	movdqu XMMWORD PTR [rsi+928], xmm1
	movdqu XMMWORD PTR [rsi+944], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+64]
	movdqu xmm1, XMMWORD PTR [rsi+80]
	movdqu XMMWORD PTR [rsi+64], xmm1
	movdqu XMMWORD PTR [rsi+80], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+192]
	movdqu xmm1, XMMWORD PTR [rsi+208]
	movdqu XMMWORD PTR [rsi+192], xmm1
	movdqu XMMWORD PTR [rsi+208], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+320]
	movdqu xmm1, XMMWORD PTR [rsi+336]
	movdqu XMMWORD PTR [rsi+320], xmm1
	movdqu XMMWORD PTR [rsi+336], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+448]
	movdqu xmm1, XMMWORD PTR [rsi+464]
	movdqu XMMWORD PTR [rsi+448], xmm1
	movdqu XMMWORD PTR [rsi+464], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+576]
	movdqu xmm1, XMMWORD PTR [rsi+592]
	movdqu XMMWORD PTR [rsi+576], xmm1
	movdqu XMMWORD PTR [rsi+592], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+704]
	movdqu xmm1, XMMWORD PTR [rsi+720]
	movdqu XMMWORD PTR [rsi+704], xmm1
	movdqu XMMWORD PTR [rsi+720], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+832]
	movdqu xmm1, XMMWORD PTR [rsi+848]
	movdqu XMMWORD PTR [rsi+832], xmm1
	movdqu XMMWORD PTR [rsi+848], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+960]
	movdqu xmm1, XMMWORD PTR [rsi+976]
	movdqu XMMWORD PTR [rsi+960], xmm1
	movdqu XMMWORD PTR [rsi+976], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+96]
	movdqu xmm1, XMMWORD PTR [rsi+112]
	movdqu XMMWORD PTR [rsi+96], xmm1
	movdqu XMMWORD PTR [rsi+112], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+224]
	movdqu xmm1, XMMWORD PTR [rsi+240]
	movdqu XMMWORD PTR [rsi+224], xmm1
	movdqu XMMWORD PTR [rsi+240], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+352]
	movdqu xmm1, XMMWORD PTR [rsi+368]
	movdqu XMMWORD PTR [rsi+352], xmm1
	movdqu XMMWORD PTR [rsi+368], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+480]
	movdqu xmm1, XMMWORD PTR [rsi+496]
	movdqu XMMWORD PTR [rsi+480], xmm1
	movdqu XMMWORD PTR [rsi+496], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+608]
	movdqu xmm1, XMMWORD PTR [rsi+624]
	movdqu XMMWORD PTR [rsi+608], xmm1
	movdqu XMMWORD PTR [rsi+624], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+736]
	movdqu xmm1, XMMWORD PTR [rsi+752]
	movdqu XMMWORD PTR [rsi+736], xmm1
	movdqu XMMWORD PTR [rsi+752], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+864]
	movdqu xmm1, XMMWORD PTR [rsi+880]
	movdqu XMMWORD PTR [rsi+864], xmm1
	movdqu XMMWORD PTR [rsi+880], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+992]
	movdqu xmm1, XMMWORD PTR [rsi+1008]
	movdqu XMMWORD PTR [rsi+992], xmm1
	movdqu XMMWORD PTR [rsi+1008], xmm0
	sub r11, 1
	ret
	.cfi_endproc
	.p2align 6
