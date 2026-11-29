// The functions of `src/internal/vg_aes_ocb_aesni_hash.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ocb_aesni_hash:
	mov r11, QWORD PTR [r15+240]
	mov r12, QWORD PTR [r15+248]
	shr r12, 4
	pxor xmm12, xmm12
	pxor xmm10, xmm10
	xor r13d, r13d
	cmp r12, 8
	jb 20f
22:
	mov rax, QWORD PTR [r15+320]
	mov rdx, QWORD PTR [r15+328]
	mov QWORD PTR [r15+336], rax
	mov QWORD PTR [r15+344], rdx
	mov r9, r13
	add r9, 1
	test r9, 1
	jne 23f
25:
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
	je 25b
	jmp 24f
23:
24:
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
	je 26f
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
	je 28f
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
	jmp 29f
28:
29:
	jmp 27f
26:
27:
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
	jae 22b
	jmp 21f
20:
21:
	test r12, r12
	je 210f
	cmp r12, 1
	je 212f
	cmp r12, 2
	je 214f
	cmp r12, 3
	je 216f
	cmp r12, 4
	je 218f
	cmp r12, 5
	je 220f
	cmp r12, 6
	je 222f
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
	je 224f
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
	je 226f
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
	jmp 227f
226:
227:
	jmp 225f
224:
225:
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
	jmp 223f
222:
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
	je 228f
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
	je 230f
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
	jmp 231f
230:
231:
	jmp 229f
228:
229:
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
223:
	jmp 221f
220:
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
	je 232f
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
	je 234f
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
	jmp 235f
234:
235:
	jmp 233f
232:
233:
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
221:
	jmp 219f
218:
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
	je 236f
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
	je 238f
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
	jmp 239f
238:
239:
	jmp 237f
236:
237:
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
219:
	jmp 217f
216:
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
	je 240f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	cmp rsi, 12
	je 242f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	aesenc xmm2, xmm8
	jmp 243f
242:
243:
	jmp 241f
240:
241:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	aesenclast xmm1, xmm8
	aesenclast xmm2, xmm8
	pxor xmm10, xmm0
	pxor xmm10, xmm1
	pxor xmm10, xmm2
	movdqu xmm12, XMMWORD PTR [r15+544]
	add r11, 48
217:
	jmp 215f
214:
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
	je 244f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	cmp rsi, 12
	je 246f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	jmp 247f
246:
247:
	jmp 245f
244:
245:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	aesenclast xmm1, xmm8
	pxor xmm10, xmm0
	pxor xmm10, xmm1
	movdqu xmm12, XMMWORD PTR [r15+528]
	add r11, 32
215:
	jmp 213f
212:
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
	je 248f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	cmp rsi, 12
	je 250f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	jmp 251f
250:
251:
	jmp 249f
248:
249:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	pxor xmm10, xmm0
	movdqu xmm12, XMMWORD PTR [r15+512]
	add r11, 16
213:
	jmp 211f
210:
211:
	mov rbx, r11
	mov r12, QWORD PTR [r15+248]
	and r12, 15
	je 252f
	xor rax, rax
	mov QWORD PTR [r15+128], rax
	mov QWORD PTR [r15+136], rax
	mov rsi, r15
	add rsi, 128
	xor ecx, ecx
254:
	movzx eax, BYTE PTR [rbx+rcx*1]
	mov BYTE PTR [rsi+rcx*1], al
	add rcx, 1
	cmp rcx, r12
	jne 254b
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
	je 255f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	cmp rsi, 12
	je 257f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	jmp 258f
257:
258:
	jmp 256f
255:
256:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	pxor xmm10, xmm0
	jmp 253f
252:
253:
	movdqu XMMWORD PTR [r15+48], xmm10
	ret
	.p2align 6
