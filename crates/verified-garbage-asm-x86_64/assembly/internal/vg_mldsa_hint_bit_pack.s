// The functions of `src/internal/vg_mldsa_hint_bit_pack.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_hint_bit_pack:
	.cfi_startproc
	mov rdx, rcx
	add rdx, r8
	sub rdx, 48
	mov eax, 0
	movq xmm0, rax
	movdqu XMMWORD PTR [rcx], xmm0
	movdqu XMMWORD PTR [rcx+16], xmm0
	movdqu XMMWORD PTR [rcx+32], xmm0
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu XMMWORD PTR [rdx+16], xmm0
	movdqu XMMWORD PTR [rdx+32], xmm0
	movq xmm0, rax
	movabs r8, 1153220576333074433
	movq xmm4, r8
	punpcklqdq xmm4, xmm4
	movabs r8, 71777214294589695
	movq xmm5, r8
	punpcklqdq xmm5, xmm5
	mov r9d, 0
20:
21:
	movdqu xmm1, XMMWORD PTR [rdi]
	movdqu xmm2, XMMWORD PTR [rdi+16]
	movdqu xmm3, XMMWORD PTR [rdi+32]
	pcmpeqd xmm1, xmm0
	pcmpeqd xmm2, xmm0
	pcmpeqd xmm3, xmm0
	packssdw xmm1, xmm2
	movdqu xmm2, XMMWORD PTR [rdi+48]
	pcmpeqd xmm2, xmm0
	packssdw xmm3, xmm2
	packsswb xmm1, xmm3
	pandn xmm1, xmm4
	movdqa xmm2, xmm1
	psrlw xmm2, 8
	por xmm1, xmm2
	pand xmm1, xmm5
	packsswb xmm1, xmm1
	movq r10, xmm1
22:
	mov r11, r10
	sub r11, 1
	and r11, r10
	xor r10, r11
	movabs r8, 81985529216486895
	imul r8, r10
	shr r8, 60
	sub r8, rsi
	mov BYTE PTR [rcx+rax*1], r8b
	cmp r10, 1
	sbb rax, -1
	mov r10, r11
	cmp r10, 0
	jne 22b
	add rdi, 64
	sub rsi, 16
	mov r8d, esi
	and r8d, 255
	jne 21b
	or r9, rax
	ror r9, 8
	cmp rsi, 0
	jne 20b
	mov r8d, 0
	mov BYTE PTR [rcx+rax*1], r8b
	or r9, QWORD PTR [rdx+40]
	mov QWORD PTR [rdx+40], r9
	ret
	.cfi_endproc
	.p2align 6
