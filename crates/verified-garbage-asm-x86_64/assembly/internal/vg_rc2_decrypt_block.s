// The functions of `src/internal/vg_rc2_decrypt_block.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_decrypt_block:
	mov QWORD PTR [rdx], r12
	mov QWORD PTR [rdx+8], r13
	mov QWORD PTR [rdx+16], r14
	mov QWORD PTR [rdx+24], r15
	mov rax, QWORD PTR [rsi]
	mov r12, rax
	and r12, 65535
	mov r13, rax
	shr r13, 16
	and r13, 65535
	mov r14, rax
	shr r14, 32
	and r14, 65535
	mov r15, rax
	shr r15, 48
	and r15, 65535
	mov rcx, rdi
	add rcx, 120
	mov r9, 66576
20:
	mov rax, r15
	shr rax, 5
	ror r15, 53
	or r15, rax
	and r15, 65535
	mov r10, r14
	and r10, r13
	mov r11, r14
	xor r11, -1
	and r11, r12
	add r10, r11
	movzx r8d, WORD PTR [rcx+6]
	sub r15, r8
	sub r15, r10
	and r15, 65535
	mov rax, r14
	shr rax, 3
	ror r14, 51
	or r14, rax
	and r14, 65535
	mov r10, r13
	and r10, r12
	mov r11, r13
	xor r11, -1
	and r11, r15
	add r10, r11
	movzx r8d, WORD PTR [rcx+4]
	sub r14, r8
	sub r14, r10
	and r14, 65535
	mov rax, r13
	shr rax, 2
	ror r13, 50
	or r13, rax
	and r13, 65535
	mov r10, r12
	and r10, r15
	mov r11, r12
	xor r11, -1
	and r11, r14
	add r10, r11
	movzx r8d, WORD PTR [rcx+2]
	sub r13, r8
	sub r13, r10
	and r13, 65535
	mov rax, r12
	shr rax, 1
	ror r12, 49
	or r12, rax
	and r12, 65535
	mov r10, r15
	and r10, r14
	mov r11, r15
	xor r11, -1
	and r11, r13
	add r10, r11
	movzx r8d, WORD PTR [rcx]
	sub r12, r8
	sub r12, r10
	and r12, 65535
	sub rcx, 8
	mov rax, r9
	shr r9, 1
	and rax, 1
	jne 21f
	jmp 22f
21:
	mov rax, r14
	and rax, 63
	movq xmm0, rax
	punpcklwd xmm0, xmm0
	pshufd xmm0, xmm0, 0
	pxor xmm1, xmm1
	movabs r10, 844433520132096
	movq xmm2, r10
	movabs r10, 1970350607106052
	movq xmm5, r10
	punpcklqdq xmm2, xmm5
	movabs r10, 281479271743489
	movq xmm6, r10
	movabs r10, 281479271743489
	movq xmm5, r10
	punpcklqdq xmm6, xmm5
	movabs r10, 2251834173947912
	movq xmm7, r10
	movabs r10, 2251834173947912
	movq xmm5, r10
	punpcklqdq xmm7, xmm5
	movdqu xmm4, XMMWORD PTR [rdi]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+16]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+32]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+48]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+64]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+80]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+96]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+112]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqa xmm3, xmm1
	psrldq xmm3, 8
	por xmm1, xmm3
	movdqa xmm3, xmm1
	psrldq xmm3, 4
	por xmm1, xmm3
	movdqa xmm3, xmm1
	psrldq xmm3, 2
	por xmm1, xmm3
	movq rax, xmm1
	and rax, 65535
	sub r15, rax
	and r15, 65535
	mov rax, r13
	and rax, 63
	movq xmm0, rax
	punpcklwd xmm0, xmm0
	pshufd xmm0, xmm0, 0
	pxor xmm1, xmm1
	movabs r10, 844433520132096
	movq xmm2, r10
	movabs r10, 1970350607106052
	movq xmm5, r10
	punpcklqdq xmm2, xmm5
	movabs r10, 281479271743489
	movq xmm6, r10
	movabs r10, 281479271743489
	movq xmm5, r10
	punpcklqdq xmm6, xmm5
	movabs r10, 2251834173947912
	movq xmm7, r10
	movabs r10, 2251834173947912
	movq xmm5, r10
	punpcklqdq xmm7, xmm5
	movdqu xmm4, XMMWORD PTR [rdi]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+16]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+32]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+48]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+64]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+80]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+96]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+112]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqa xmm3, xmm1
	psrldq xmm3, 8
	por xmm1, xmm3
	movdqa xmm3, xmm1
	psrldq xmm3, 4
	por xmm1, xmm3
	movdqa xmm3, xmm1
	psrldq xmm3, 2
	por xmm1, xmm3
	movq rax, xmm1
	and rax, 65535
	sub r14, rax
	and r14, 65535
	mov rax, r12
	and rax, 63
	movq xmm0, rax
	punpcklwd xmm0, xmm0
	pshufd xmm0, xmm0, 0
	pxor xmm1, xmm1
	movabs r10, 844433520132096
	movq xmm2, r10
	movabs r10, 1970350607106052
	movq xmm5, r10
	punpcklqdq xmm2, xmm5
	movabs r10, 281479271743489
	movq xmm6, r10
	movabs r10, 281479271743489
	movq xmm5, r10
	punpcklqdq xmm6, xmm5
	movabs r10, 2251834173947912
	movq xmm7, r10
	movabs r10, 2251834173947912
	movq xmm5, r10
	punpcklqdq xmm7, xmm5
	movdqu xmm4, XMMWORD PTR [rdi]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+16]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+32]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+48]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+64]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+80]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+96]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+112]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqa xmm3, xmm1
	psrldq xmm3, 8
	por xmm1, xmm3
	movdqa xmm3, xmm1
	psrldq xmm3, 4
	por xmm1, xmm3
	movdqa xmm3, xmm1
	psrldq xmm3, 2
	por xmm1, xmm3
	movq rax, xmm1
	and rax, 65535
	sub r13, rax
	and r13, 65535
	mov rax, r15
	and rax, 63
	movq xmm0, rax
	punpcklwd xmm0, xmm0
	pshufd xmm0, xmm0, 0
	pxor xmm1, xmm1
	movabs r10, 844433520132096
	movq xmm2, r10
	movabs r10, 1970350607106052
	movq xmm5, r10
	punpcklqdq xmm2, xmm5
	movabs r10, 281479271743489
	movq xmm6, r10
	movabs r10, 281479271743489
	movq xmm5, r10
	punpcklqdq xmm6, xmm5
	movabs r10, 2251834173947912
	movq xmm7, r10
	movabs r10, 2251834173947912
	movq xmm5, r10
	punpcklqdq xmm7, xmm5
	movdqu xmm4, XMMWORD PTR [rdi]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+16]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+32]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+48]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+64]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+80]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+96]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqu xmm4, XMMWORD PTR [rdi+112]
	movdqa xmm3, xmm0
	pxor xmm3, xmm2
	psubw xmm3, xmm6
	psraw xmm3, 15
	pand xmm3, xmm4
	por xmm1, xmm3
	paddw xmm2, xmm7
	movdqa xmm3, xmm1
	psrldq xmm3, 8
	por xmm1, xmm3
	movdqa xmm3, xmm1
	psrldq xmm3, 4
	por xmm1, xmm3
	movdqa xmm3, xmm1
	psrldq xmm3, 2
	por xmm1, xmm3
	movq rax, xmm1
	and rax, 65535
	sub r12, rax
	and r12, 65535
22:
	cmp r9, 1
	jne 20b
	mov rax, r12
	mov rcx, r13
	ror rcx, 48
	or rax, rcx
	mov rcx, r14
	ror rcx, 32
	or rax, rcx
	mov rcx, r15
	ror rcx, 16
	or rax, rcx
	mov QWORD PTR [rsi], rax
	mov r12, QWORD PTR [rdx]
	mov r13, QWORD PTR [rdx+8]
	mov r14, QWORD PTR [rdx+16]
	mov r15, QWORD PTR [rdx+24]
	ret
	.p2align 6
