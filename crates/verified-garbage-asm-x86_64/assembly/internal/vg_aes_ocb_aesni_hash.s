// The functions of `src/internal/vg_aes_ocb_aesni_hash.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ocb_aesni_hash:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r15
	mov r11, QWORD PTR [r15+240]
	mov r12, QWORD PTR [r15+248]
	shr r12, 4
	pxor xmm12, xmm12
	pxor xmm10, xmm10
	xor r13d, r13d
	cmp r12, 8
	jb 20f
21:
	mov rax, QWORD PTR [r15+320]
	mov rdx, QWORD PTR [r15+328]
	mov QWORD PTR [r15+336], rax
	mov QWORD PTR [r15+344], rdx
	mov r9, r13
	add r9, 1
	test r9, 1
	jne 22f
23:
	mov rax, QWORD PTR [r15+336]
	bswap rax
	mov rdx, QWORD PTR [r15+344]
	bswap rdx
	mov rcx, rax
	shr rcx, 63
	xor r8, r8
	sub r8, rcx
	and r8, 135
	mov rcx, rdx
	shr rcx, 63
	add rax, rax
	or rax, rcx
	add rdx, rdx
	xor rdx, r8
	bswap rax
	mov QWORD PTR [r15+336], rax
	bswap rdx
	mov QWORD PTR [r15+344], rdx
	shr r9, 1
	test r9, 1
	je 23b
22:
	mov rax, QWORD PTR [r15+336]
	mov rdx, QWORD PTR [r15+344]
	xor rax, QWORD PTR [r15+144]
	xor rdx, QWORD PTR [r15+152]
	movq xmm11, rax
	movq xmm13, rdx
	punpcklqdq xmm11, xmm13
	movdqu XMMWORD PTR [r15+496], xmm11
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu xmm11, XMMWORD PTR [r15+384]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+512], xmm11
	pxor xmm0, xmm11
	movdqu xmm1, XMMWORD PTR [r11+16]
	movdqu xmm11, XMMWORD PTR [r15+400]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+528], xmm11
	pxor xmm1, xmm11
	movdqu xmm2, XMMWORD PTR [r11+32]
	movdqu xmm11, XMMWORD PTR [r15+416]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+544], xmm11
	pxor xmm2, xmm11
	movdqu xmm3, XMMWORD PTR [r11+48]
	movdqu xmm11, XMMWORD PTR [r15+432]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+560], xmm11
	pxor xmm3, xmm11
	movdqu xmm4, XMMWORD PTR [r11+64]
	movdqu xmm11, XMMWORD PTR [r15+448]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+576], xmm11
	pxor xmm4, xmm11
	movdqu xmm5, XMMWORD PTR [r11+80]
	movdqu xmm11, XMMWORD PTR [r15+464]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+592], xmm11
	pxor xmm5, xmm11
	movdqu xmm6, XMMWORD PTR [r11+96]
	movdqu xmm11, XMMWORD PTR [r15+480]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+608], xmm11
	pxor xmm6, xmm11
	movdqu xmm7, XMMWORD PTR [r11+112]
	movdqu xmm11, XMMWORD PTR [r15+496]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+624], xmm11
	pxor xmm7, xmm11
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	pxor xmm1, xmm8
	pxor xmm2, xmm8
	pxor xmm3, xmm8
	pxor xmm4, xmm8
	pxor xmm5, xmm8
	pxor xmm6, xmm8
	pxor xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	cmp rsi, 10
	je 24f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	cmp rsi, 12
	je 25f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	aesenc xmm7, xmm8
25:
24:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	aesenclast xmm1, xmm8
	aesenclast xmm2, xmm8
	aesenclast xmm3, xmm8
	aesenclast xmm4, xmm8
	aesenclast xmm5, xmm8
	aesenclast xmm6, xmm8
	aesenclast xmm7, xmm8
	pxor xmm10, xmm0
	pxor xmm10, xmm1
	pxor xmm10, xmm2
	pxor xmm10, xmm3
	pxor xmm10, xmm4
	pxor xmm10, xmm5
	pxor xmm10, xmm6
	pxor xmm10, xmm7
	movdqu xmm12, XMMWORD PTR [r15+624]
	add r11, 128
	add r13, 1
	sub r12, 8
	cmp r12, 8
	jae 21b
20:
	test r12, r12
	je 26f
	cmp r12, 1
	je 27f
	cmp r12, 2
	je 29f
	cmp r12, 3
	je 211f
	cmp r12, 4
	je 213f
	cmp r12, 5
	je 215f
	cmp r12, 6
	je 217f
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu xmm11, XMMWORD PTR [r15+384]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+512], xmm11
	pxor xmm0, xmm11
	movdqu xmm1, XMMWORD PTR [r11+16]
	movdqu xmm11, XMMWORD PTR [r15+400]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+528], xmm11
	pxor xmm1, xmm11
	movdqu xmm2, XMMWORD PTR [r11+32]
	movdqu xmm11, XMMWORD PTR [r15+416]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+544], xmm11
	pxor xmm2, xmm11
	movdqu xmm3, XMMWORD PTR [r11+48]
	movdqu xmm11, XMMWORD PTR [r15+432]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+560], xmm11
	pxor xmm3, xmm11
	movdqu xmm4, XMMWORD PTR [r11+64]
	movdqu xmm11, XMMWORD PTR [r15+448]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+576], xmm11
	pxor xmm4, xmm11
	movdqu xmm5, XMMWORD PTR [r11+80]
	movdqu xmm11, XMMWORD PTR [r15+464]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+592], xmm11
	pxor xmm5, xmm11
	movdqu xmm6, XMMWORD PTR [r11+96]
	movdqu xmm11, XMMWORD PTR [r15+480]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+608], xmm11
	pxor xmm6, xmm11
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	pxor xmm1, xmm8
	pxor xmm2, xmm8
	pxor xmm3, xmm8
	pxor xmm4, xmm8
	pxor xmm5, xmm8
	pxor xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	cmp rsi, 10
	je 219f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	cmp rsi, 12
	je 220f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	aesenc xmm6, xmm8
220:
219:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	aesenclast xmm1, xmm8
	aesenclast xmm2, xmm8
	aesenclast xmm3, xmm8
	aesenclast xmm4, xmm8
	aesenclast xmm5, xmm8
	aesenclast xmm6, xmm8
	pxor xmm10, xmm0
	pxor xmm10, xmm1
	pxor xmm10, xmm2
	pxor xmm10, xmm3
	pxor xmm10, xmm4
	pxor xmm10, xmm5
	pxor xmm10, xmm6
	movdqu xmm12, XMMWORD PTR [r15+608]
	add r11, 112
	jmp 218f
217:
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu xmm11, XMMWORD PTR [r15+384]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+512], xmm11
	pxor xmm0, xmm11
	movdqu xmm1, XMMWORD PTR [r11+16]
	movdqu xmm11, XMMWORD PTR [r15+400]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+528], xmm11
	pxor xmm1, xmm11
	movdqu xmm2, XMMWORD PTR [r11+32]
	movdqu xmm11, XMMWORD PTR [r15+416]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+544], xmm11
	pxor xmm2, xmm11
	movdqu xmm3, XMMWORD PTR [r11+48]
	movdqu xmm11, XMMWORD PTR [r15+432]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+560], xmm11
	pxor xmm3, xmm11
	movdqu xmm4, XMMWORD PTR [r11+64]
	movdqu xmm11, XMMWORD PTR [r15+448]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+576], xmm11
	pxor xmm4, xmm11
	movdqu xmm5, XMMWORD PTR [r11+80]
	movdqu xmm11, XMMWORD PTR [r15+464]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+592], xmm11
	pxor xmm5, xmm11
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	pxor xmm1, xmm8
	pxor xmm2, xmm8
	pxor xmm3, xmm8
	pxor xmm4, xmm8
	pxor xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	cmp rsi, 10
	je 221f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	cmp rsi, 12
	je 222f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	aesenc xmm5, xmm8
222:
221:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	aesenclast xmm1, xmm8
	aesenclast xmm2, xmm8
	aesenclast xmm3, xmm8
	aesenclast xmm4, xmm8
	aesenclast xmm5, xmm8
	pxor xmm10, xmm0
	pxor xmm10, xmm1
	pxor xmm10, xmm2
	pxor xmm10, xmm3
	pxor xmm10, xmm4
	pxor xmm10, xmm5
	movdqu xmm12, XMMWORD PTR [r15+592]
	add r11, 96
218:
	jmp 216f
215:
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu xmm11, XMMWORD PTR [r15+384]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+512], xmm11
	pxor xmm0, xmm11
	movdqu xmm1, XMMWORD PTR [r11+16]
	movdqu xmm11, XMMWORD PTR [r15+400]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+528], xmm11
	pxor xmm1, xmm11
	movdqu xmm2, XMMWORD PTR [r11+32]
	movdqu xmm11, XMMWORD PTR [r15+416]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+544], xmm11
	pxor xmm2, xmm11
	movdqu xmm3, XMMWORD PTR [r11+48]
	movdqu xmm11, XMMWORD PTR [r15+432]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+560], xmm11
	pxor xmm3, xmm11
	movdqu xmm4, XMMWORD PTR [r11+64]
	movdqu xmm11, XMMWORD PTR [r15+448]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+576], xmm11
	pxor xmm4, xmm11
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	pxor xmm1, xmm8
	pxor xmm2, xmm8
	pxor xmm3, xmm8
	pxor xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	cmp rsi, 10
	je 223f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	cmp rsi, 12
	je 224f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	aesenc xmm4, xmm8
224:
223:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	aesenclast xmm1, xmm8
	aesenclast xmm2, xmm8
	aesenclast xmm3, xmm8
	aesenclast xmm4, xmm8
	pxor xmm10, xmm0
	pxor xmm10, xmm1
	pxor xmm10, xmm2
	pxor xmm10, xmm3
	pxor xmm10, xmm4
	movdqu xmm12, XMMWORD PTR [r15+576]
	add r11, 80
216:
	jmp 214f
213:
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu xmm11, XMMWORD PTR [r15+384]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+512], xmm11
	pxor xmm0, xmm11
	movdqu xmm1, XMMWORD PTR [r11+16]
	movdqu xmm11, XMMWORD PTR [r15+400]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+528], xmm11
	pxor xmm1, xmm11
	movdqu xmm2, XMMWORD PTR [r11+32]
	movdqu xmm11, XMMWORD PTR [r15+416]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+544], xmm11
	pxor xmm2, xmm11
	movdqu xmm3, XMMWORD PTR [r11+48]
	movdqu xmm11, XMMWORD PTR [r15+432]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+560], xmm11
	pxor xmm3, xmm11
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	pxor xmm1, xmm8
	pxor xmm2, xmm8
	pxor xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	cmp rsi, 10
	je 225f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	cmp rsi, 12
	je 226f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	aesenc xmm3, xmm8
226:
225:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	aesenclast xmm1, xmm8
	aesenclast xmm2, xmm8
	aesenclast xmm3, xmm8
	pxor xmm10, xmm0
	pxor xmm10, xmm1
	pxor xmm10, xmm2
	pxor xmm10, xmm3
	movdqu xmm12, XMMWORD PTR [r15+560]
	add r11, 64
214:
	jmp 212f
211:
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu xmm11, XMMWORD PTR [r15+384]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+512], xmm11
	pxor xmm0, xmm11
	movdqu xmm1, XMMWORD PTR [r11+16]
	movdqu xmm11, XMMWORD PTR [r15+400]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+528], xmm11
	pxor xmm1, xmm11
	movdqu xmm2, XMMWORD PTR [r11+32]
	movdqu xmm11, XMMWORD PTR [r15+416]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+544], xmm11
	pxor xmm2, xmm11
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	pxor xmm1, xmm8
	pxor xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	cmp rsi, 10
	je 227f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	cmp rsi, 12
	je 228f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
228:
227:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	aesenclast xmm1, xmm8
	aesenclast xmm2, xmm8
	pxor xmm10, xmm0
	pxor xmm10, xmm1
	pxor xmm10, xmm2
	movdqu xmm12, XMMWORD PTR [r15+544]
	add r11, 48
212:
	jmp 210f
29:
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu xmm11, XMMWORD PTR [r15+384]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+512], xmm11
	pxor xmm0, xmm11
	movdqu xmm1, XMMWORD PTR [r11+16]
	movdqu xmm11, XMMWORD PTR [r15+400]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+528], xmm11
	pxor xmm1, xmm11
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	pxor xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	cmp rsi, 10
	je 229f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	cmp rsi, 12
	je 230f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
230:
229:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	aesenclast xmm1, xmm8
	pxor xmm10, xmm0
	pxor xmm10, xmm1
	movdqu xmm12, XMMWORD PTR [r15+528]
	add r11, 32
210:
	jmp 28f
27:
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu xmm11, XMMWORD PTR [r15+384]
	pxor xmm11, xmm12
	movdqu XMMWORD PTR [r15+512], xmm11
	pxor xmm0, xmm11
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	cmp rsi, 10
	je 231f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	cmp rsi, 12
	je 232f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
232:
231:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	pxor xmm10, xmm0
	movdqu xmm12, XMMWORD PTR [r15+512]
	add r11, 16
28:
26:
	mov rbx, r11
	mov r12, QWORD PTR [r15+248]
	and r12, 15
	je 233f
	xor rax, rax
	mov QWORD PTR [r15+128], rax
	mov QWORD PTR [r15+136], rax
	mov rsi, r15
	add rsi, 128
	xor ecx, ecx
234:
	movzx eax, BYTE PTR [rbx+rcx*1]
	mov BYTE PTR [rsi+rcx*1], al
	add rcx, 1
	cmp rcx, r12
	jne 234b
	mov rax, 128
	mov BYTE PTR [rsi+rcx*1], al
	movdqu xmm11, XMMWORD PTR [rdi+240]
	pxor xmm12, xmm11
	movdqu xmm0, XMMWORD PTR [r15+128]
	pxor xmm0, xmm12
	mov rsi, r10
	sub rsi, rdi
	shr rsi, 4
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	cmp rsi, 10
	je 235f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	cmp rsi, 12
	je 236f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
236:
235:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	pxor xmm10, xmm0
233:
	movdqu XMMWORD PTR [r15+48], xmm10
	ret
	.cfi_endproc
	.p2align 6
