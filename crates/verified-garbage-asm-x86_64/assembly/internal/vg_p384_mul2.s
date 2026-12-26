// The functions of `src/internal/vg_p384_mul2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	test r12, r12
	je 20f
	mov QWORD PTR [rdi+1984], rbx
	mov QWORD PTR [rdi+1992], r13
	xor ecx, ecx
	xor r8d, r8d
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+r12*1]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+880], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+r12*1+8]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+r12*1]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+888], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+r12*1+16]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+r12*1+8]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+r12*1]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+896], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+r12*1+24]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+r12*1+16]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+r12*1+8]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+r12*1]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+904], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+r12*1+32]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+r12*1+24]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+r12*1+16]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+r12*1+8]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+r12*1]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+912], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+r12*1+40]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+r12*1+32]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+r12*1+24]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+r12*1+16]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+r12*1+8]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+r12*1]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+920], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+r12*1+40]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+r12*1+32]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+r12*1+24]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+r12*1+16]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+r12*1+8]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+928], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+r12*1+40]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+r12*1+32]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+r12*1+24]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+r12*1+16]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+936], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+r12*1+40]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+r12*1+32]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+r12*1+24]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+944], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+r12*1+40]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+r12*1+32]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+952], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+r12*1+40]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+960], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+968], r9
	xor r9d, r9d
	jmp 21f
20:
	mov QWORD PTR [rdi+1984], rbx
	mov QWORD PTR [rdi+1992], r13
	xor ecx, ecx
	xor r8d, r8d
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rsi*1]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+880], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rsi*1+8]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+888], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rsi*1+16]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rsi*1+8]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+896], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rsi*1+24]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rsi*1+16]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+904], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rsi*1+32]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rsi*1+24]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+rsi*1+16]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+912], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rsi*1+40]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rsi*1+32]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+rsi*1+24]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+920], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rsi*1+40]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+rsi*1+32]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+rsi*1+24]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+928], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+rsi*1+40]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+rsi*1+32]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+936], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+rsi*1+40]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+rsi*1+32]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+944], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+rsi*1+40]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+952], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+rsi*1+40]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+960], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+968], r9
	xor r9d, r9d
21:
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm13, XMMWORD PTR [rdi+2008]
	pcmpeqd xmm13, xmm15
	movdqu xmm12, XMMWORD PTR [rax]
	pand xmm12, xmm13
	por xmm0, xmm12
	movdqu xmm12, XMMWORD PTR [rax+256]
	pand xmm12, xmm13
	por xmm1, xmm12
	movdqu xmm12, XMMWORD PTR [rax+512]
	pand xmm12, xmm13
	por xmm2, xmm12
	movdqu xmm12, XMMWORD PTR [rax+768]
	pand xmm12, xmm13
	por xmm3, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1024]
	pand xmm12, xmm13
	por xmm4, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1280]
	pand xmm12, xmm13
	por xmm5, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1536]
	pand xmm12, xmm13
	por xmm6, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1792]
	pand xmm12, xmm13
	por xmm7, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2048]
	pand xmm12, xmm13
	por xmm8, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2304]
	pand xmm12, xmm13
	por xmm9, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2560]
	pand xmm12, xmm13
	por xmm11, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm14, xmm12
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	pcmpeqd xmm13, xmm13
	psrld xmm13, 31
	pslld xmm13, 1
	paddd xmm12, xmm13
	movdqu XMMWORD PTR [rdi+2008], xmm12
	add rax, 16
	mov QWORD PTR [rdi+2000], rax
	test r12, r12
	je 22f
	mov rbx, QWORD PTR [rdi+880]
	mov rsi, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	xor ecx, ecx
	xor r8d, r8d
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r15*1]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+976], rcx
	xor ecx, ecx
	mov rcx, rbx
	shl rcx, 32
	add rbx, rcx
	movabs rax, -4294967295
	mul rbx
	mov rcx, rdx
	mov eax, -1
	mul rbx
	add rcx, rax
	adc rdx, rbx
	mov eax, 0
	adc eax, eax
	sub rsi, rcx
	sbb r10, rdx
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb rbx, 0
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r15*1+8]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r15*1]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+984], r8
	xor r8d, r8d
	mov r8, rsi
	shl r8, 32
	add rsi, r8
	movabs rax, -4294967295
	mul rsi
	mov r8, rdx
	mov eax, -1
	mul rsi
	add r8, rax
	adc rdx, rsi
	mov eax, 0
	adc eax, eax
	sub r10, r8
	sbb r11, rdx
	sbb r12, rax
	sbb r13, 0
	sbb rbx, 0
	sbb rsi, 0
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r15*1+16]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r15*1+8]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r15*1]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+992], r9
	xor r9d, r9d
	mov r9, r10
	shl r9, 32
	add r10, r9
	movabs rax, -4294967295
	mul r10
	mov r9, rdx
	mov eax, -1
	mul r10
	add r9, rax
	adc rdx, r10
	mov eax, 0
	adc eax, eax
	sub r11, r9
	sbb r12, rdx
	sbb r13, rax
	sbb rbx, 0
	sbb rsi, 0
	sbb r10, 0
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r15*1+24]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r15*1+16]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r15*1+8]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+24]
	mov rdx, QWORD PTR [rdi+r15*1]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+1000], rcx
	xor ecx, ecx
	mov rcx, r11
	shl rcx, 32
	add r11, rcx
	movabs rax, -4294967295
	mul r11
	mov rcx, rdx
	mov eax, -1
	mul r11
	add rcx, rax
	adc rdx, r11
	mov eax, 0
	adc eax, eax
	sub r12, rcx
	sbb r13, rdx
	sbb rbx, rax
	sbb rsi, 0
	sbb r10, 0
	sbb r11, 0
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r15*1+32]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r15*1+24]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r15*1+16]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+24]
	mov rdx, QWORD PTR [rdi+r15*1+8]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+32]
	mov rdx, QWORD PTR [rdi+r15*1]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1008], r8
	xor r8d, r8d
	mov r8, r12
	shl r8, 32
	add r12, r8
	movabs rax, -4294967295
	mul r12
	mov r8, rdx
	mov eax, -1
	mul r12
	add r8, rax
	adc rdx, r12
	mov eax, 0
	adc eax, eax
	sub r13, r8
	sbb rbx, rdx
	sbb rsi, rax
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r15*1+40]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r15*1+32]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r15*1+24]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+24]
	mov rdx, QWORD PTR [rdi+r15*1+16]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+32]
	mov rdx, QWORD PTR [rdi+r15*1+8]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+40]
	mov rdx, QWORD PTR [rdi+r15*1]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+1016], r9
	xor r9d, r9d
	mov r9, r13
	shl r9, 32
	add r13, r9
	movabs rax, -4294967295
	mul r13
	mov r9, rdx
	mov eax, -1
	mul r13
	add r9, rax
	adc rdx, r13
	mov eax, 0
	adc eax, eax
	sub rbx, r9
	sbb rsi, rdx
	sbb r10, rax
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r15*1+40]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r15*1+32]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+24]
	mov rdx, QWORD PTR [rdi+r15*1+24]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+32]
	mov rdx, QWORD PTR [rdi+r15*1+16]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+40]
	mov rdx, QWORD PTR [rdi+r15*1+8]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+4048], rcx
	xor ecx, ecx
	xor ecx, ecx
	add rbx, QWORD PTR [rdi+928]
	adc rsi, QWORD PTR [rdi+936]
	adc r10, QWORD PTR [rdi+944]
	adc r11, QWORD PTR [rdi+952]
	adc r12, QWORD PTR [rdi+960]
	adc r13, QWORD PTR [rdi+968]
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1984]
	mov QWORD PTR [rdi+rax*1], rbx
	mov QWORD PTR [rdi+rax*1+8], rsi
	mov QWORD PTR [rdi+rax*1+16], r10
	mov QWORD PTR [rdi+rax*1+24], r11
	mov QWORD PTR [rdi+rax*1+32], r12
	mov QWORD PTR [rdi+rax*1+40], r13
	sub rbx, QWORD PTR [rdi+64]
	sbb rsi, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb rcx, 0
	cmovb rbx, QWORD PTR [rdi+rax*1]
	cmovb rsi, QWORD PTR [rdi+rax*1+8]
	cmovb r10, QWORD PTR [rdi+rax*1+16]
	cmovb r11, QWORD PTR [rdi+rax*1+24]
	cmovb r12, QWORD PTR [rdi+rax*1+32]
	cmovb r13, QWORD PTR [rdi+rax*1+40]
	mov QWORD PTR [rdi+rax*1], rbx
	mov QWORD PTR [rdi+rax*1+8], rsi
	mov QWORD PTR [rdi+rax*1+16], r10
	mov QWORD PTR [rdi+rax*1+24], r11
	mov QWORD PTR [rdi+rax*1+32], r12
	mov QWORD PTR [rdi+rax*1+40], r13
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r15*1+40]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+24]
	mov rdx, QWORD PTR [rdi+r15*1+32]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+32]
	mov rdx, QWORD PTR [rdi+r15*1+24]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+40]
	mov rdx, QWORD PTR [rdi+r15*1+16]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+4056], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+r14*1+24]
	mov rdx, QWORD PTR [rdi+r15*1+40]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+32]
	mov rdx, QWORD PTR [rdi+r15*1+32]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+40]
	mov rdx, QWORD PTR [rdi+r15*1+24]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+4064], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+r14*1+32]
	mov rdx, QWORD PTR [rdi+r15*1+40]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+40]
	mov rdx, QWORD PTR [rdi+r15*1+32]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+4072], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+r14*1+40]
	mov rdx, QWORD PTR [rdi+r15*1+40]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+4080], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+4088], r9
	xor r9d, r9d
	jmp 23f
22:
	mov rbx, QWORD PTR [rdi+880]
	mov rsi, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	xor ecx, ecx
	xor r8d, r8d
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r14*1]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+976], rcx
	xor ecx, ecx
	mov rcx, rbx
	shl rcx, 32
	add rbx, rcx
	movabs rax, -4294967295
	mul rbx
	mov rcx, rdx
	mov eax, -1
	mul rbx
	add rcx, rax
	adc rdx, rbx
	mov eax, 0
	adc eax, eax
	sub rsi, rcx
	sbb r10, rdx
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb rbx, 0
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r14*1+8]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+984], r8
	xor r8d, r8d
	mov r8, rsi
	shl r8, 32
	add rsi, r8
	movabs rax, -4294967295
	mul rsi
	mov r8, rdx
	mov eax, -1
	mul rsi
	add r8, rax
	adc rdx, rsi
	mov eax, 0
	adc eax, eax
	sub r10, r8
	sbb r11, rdx
	sbb r12, rax
	sbb r13, 0
	sbb rbx, 0
	sbb rsi, 0
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r14*1+16]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r14*1+8]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+992], r9
	xor r9d, r9d
	mov r9, r10
	shl r9, 32
	add r10, r9
	movabs rax, -4294967295
	mul r10
	mov r9, rdx
	mov eax, -1
	mul r10
	add r9, rax
	adc rdx, r10
	mov eax, 0
	adc eax, eax
	sub r11, r9
	sbb r12, rdx
	sbb r13, rax
	sbb rbx, 0
	sbb rsi, 0
	sbb r10, 0
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r14*1+24]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r14*1+16]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+1000], rcx
	xor ecx, ecx
	mov rcx, r11
	shl rcx, 32
	add r11, rcx
	movabs rax, -4294967295
	mul r11
	mov rcx, rdx
	mov eax, -1
	mul r11
	add rcx, rax
	adc rdx, r11
	mov eax, 0
	adc eax, eax
	sub r12, rcx
	sbb r13, rdx
	sbb rbx, rax
	sbb rsi, 0
	sbb r10, 0
	sbb r11, 0
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm13, XMMWORD PTR [rdi+2008]
	pcmpeqd xmm13, xmm15
	movdqu xmm12, XMMWORD PTR [rax]
	pand xmm12, xmm13
	por xmm0, xmm12
	movdqu xmm12, XMMWORD PTR [rax+256]
	pand xmm12, xmm13
	por xmm1, xmm12
	movdqu xmm12, XMMWORD PTR [rax+512]
	pand xmm12, xmm13
	por xmm2, xmm12
	movdqu xmm12, XMMWORD PTR [rax+768]
	pand xmm12, xmm13
	por xmm3, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1024]
	pand xmm12, xmm13
	por xmm4, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1280]
	pand xmm12, xmm13
	por xmm5, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1536]
	pand xmm12, xmm13
	por xmm6, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1792]
	pand xmm12, xmm13
	por xmm7, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2048]
	pand xmm12, xmm13
	por xmm8, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2304]
	pand xmm12, xmm13
	por xmm9, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2560]
	pand xmm12, xmm13
	por xmm11, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm14, xmm12
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	pcmpeqd xmm13, xmm13
	psrld xmm13, 31
	pslld xmm13, 1
	paddd xmm12, xmm13
	movdqu XMMWORD PTR [rdi+2008], xmm12
	add rax, 16
	mov QWORD PTR [rdi+2000], rax
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r14*1+32]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r14*1+24]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r14*1+16]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1008], r8
	xor r8d, r8d
	mov r8, r12
	shl r8, 32
	add r12, r8
	movabs rax, -4294967295
	mul r12
	mov r8, rdx
	mov eax, -1
	mul r12
	add r8, rax
	adc rdx, r12
	mov eax, 0
	adc eax, eax
	sub r13, r8
	sbb rbx, rdx
	sbb rsi, rax
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r14*1+40]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r14*1+32]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r14*1+24]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+1016], r9
	xor r9d, r9d
	mov r9, r13
	shl r9, 32
	add r13, r9
	movabs rax, -4294967295
	mul r13
	mov r9, rdx
	mov eax, -1
	mul r13
	add r9, rax
	adc rdx, r13
	mov eax, 0
	adc eax, eax
	sub rbx, r9
	sbb rsi, rdx
	sbb r10, rax
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r14*1+40]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r14*1+32]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+r14*1+24]
	mov rdx, QWORD PTR [rdi+r14*1+24]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+4048], rcx
	xor ecx, ecx
	xor ecx, ecx
	add rbx, QWORD PTR [rdi+928]
	adc rsi, QWORD PTR [rdi+936]
	adc r10, QWORD PTR [rdi+944]
	adc r11, QWORD PTR [rdi+952]
	adc r12, QWORD PTR [rdi+960]
	adc r13, QWORD PTR [rdi+968]
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1984]
	mov QWORD PTR [rdi+rax*1], rbx
	mov QWORD PTR [rdi+rax*1+8], rsi
	mov QWORD PTR [rdi+rax*1+16], r10
	mov QWORD PTR [rdi+rax*1+24], r11
	mov QWORD PTR [rdi+rax*1+32], r12
	mov QWORD PTR [rdi+rax*1+40], r13
	sub rbx, QWORD PTR [rdi+64]
	sbb rsi, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb rcx, 0
	cmovb rbx, QWORD PTR [rdi+rax*1]
	cmovb rsi, QWORD PTR [rdi+rax*1+8]
	cmovb r10, QWORD PTR [rdi+rax*1+16]
	cmovb r11, QWORD PTR [rdi+rax*1+24]
	cmovb r12, QWORD PTR [rdi+rax*1+32]
	cmovb r13, QWORD PTR [rdi+rax*1+40]
	mov QWORD PTR [rdi+rax*1], rbx
	mov QWORD PTR [rdi+rax*1+8], rsi
	mov QWORD PTR [rdi+rax*1+16], r10
	mov QWORD PTR [rdi+rax*1+24], r11
	mov QWORD PTR [rdi+rax*1+32], r12
	mov QWORD PTR [rdi+rax*1+40], r13
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r14*1+40]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+r14*1+24]
	mov rdx, QWORD PTR [rdi+r14*1+32]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+4056], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+r14*1+24]
	mov rdx, QWORD PTR [rdi+r14*1+40]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+r14*1+32]
	mov rdx, QWORD PTR [rdi+r14*1+32]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+4064], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+r14*1+32]
	mov rdx, QWORD PTR [rdi+r14*1+40]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+4072], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+r14*1+40]
	mov rdx, QWORD PTR [rdi+r14*1+40]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+4080], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+4088], r9
	xor r9d, r9d
23:
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm13, XMMWORD PTR [rdi+2008]
	pcmpeqd xmm13, xmm15
	movdqu xmm12, XMMWORD PTR [rax]
	pand xmm12, xmm13
	por xmm0, xmm12
	movdqu xmm12, XMMWORD PTR [rax+256]
	pand xmm12, xmm13
	por xmm1, xmm12
	movdqu xmm12, XMMWORD PTR [rax+512]
	pand xmm12, xmm13
	por xmm2, xmm12
	movdqu xmm12, XMMWORD PTR [rax+768]
	pand xmm12, xmm13
	por xmm3, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1024]
	pand xmm12, xmm13
	por xmm4, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1280]
	pand xmm12, xmm13
	por xmm5, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1536]
	pand xmm12, xmm13
	por xmm6, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1792]
	pand xmm12, xmm13
	por xmm7, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2048]
	pand xmm12, xmm13
	por xmm8, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2304]
	pand xmm12, xmm13
	por xmm9, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2560]
	pand xmm12, xmm13
	por xmm11, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm14, xmm12
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	pcmpeqd xmm13, xmm13
	psrld xmm13, 31
	pslld xmm13, 1
	paddd xmm12, xmm13
	movdqu XMMWORD PTR [rdi+2008], xmm12
	add rax, 16
	mov QWORD PTR [rdi+2000], rax
	mov rbx, QWORD PTR [rdi+976]
	mov rsi, QWORD PTR [rdi+984]
	mov r10, QWORD PTR [rdi+992]
	mov r11, QWORD PTR [rdi+1000]
	mov r12, QWORD PTR [rdi+1008]
	mov r13, QWORD PTR [rdi+1016]
	mov rcx, rbx
	shl rcx, 32
	add rbx, rcx
	movabs rax, -4294967295
	mul rbx
	mov rcx, rdx
	mov eax, -1
	mul rbx
	add rcx, rax
	adc rdx, rbx
	mov eax, 0
	adc eax, eax
	sub rsi, rcx
	sbb r10, rdx
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb rbx, 0
	xor ecx, ecx
	mov rcx, rsi
	shl rcx, 32
	add rsi, rcx
	movabs rax, -4294967295
	mul rsi
	mov rcx, rdx
	mov eax, -1
	mul rsi
	add rcx, rax
	adc rdx, rsi
	mov eax, 0
	adc eax, eax
	sub r10, rcx
	sbb r11, rdx
	sbb r12, rax
	sbb r13, 0
	sbb rbx, 0
	sbb rsi, 0
	xor ecx, ecx
	mov rcx, r10
	shl rcx, 32
	add r10, rcx
	movabs rax, -4294967295
	mul r10
	mov rcx, rdx
	mov eax, -1
	mul r10
	add rcx, rax
	adc rdx, r10
	mov eax, 0
	adc eax, eax
	sub r11, rcx
	sbb r12, rdx
	sbb r13, rax
	sbb rbx, 0
	sbb rsi, 0
	sbb r10, 0
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm13, XMMWORD PTR [rdi+2008]
	pcmpeqd xmm13, xmm15
	movdqu xmm12, XMMWORD PTR [rax]
	pand xmm12, xmm13
	por xmm0, xmm12
	movdqu xmm12, XMMWORD PTR [rax+256]
	pand xmm12, xmm13
	por xmm1, xmm12
	movdqu xmm12, XMMWORD PTR [rax+512]
	pand xmm12, xmm13
	por xmm2, xmm12
	movdqu xmm12, XMMWORD PTR [rax+768]
	pand xmm12, xmm13
	por xmm3, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1024]
	pand xmm12, xmm13
	por xmm4, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1280]
	pand xmm12, xmm13
	por xmm5, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1536]
	pand xmm12, xmm13
	por xmm6, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1792]
	pand xmm12, xmm13
	por xmm7, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2048]
	pand xmm12, xmm13
	por xmm8, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2304]
	pand xmm12, xmm13
	por xmm9, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2560]
	pand xmm12, xmm13
	por xmm11, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm14, xmm12
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	pcmpeqd xmm13, xmm13
	psrld xmm13, 31
	pslld xmm13, 1
	paddd xmm12, xmm13
	movdqu XMMWORD PTR [rdi+2008], xmm12
	add rax, 16
	mov QWORD PTR [rdi+2000], rax
	mov rcx, r11
	shl rcx, 32
	add r11, rcx
	movabs rax, -4294967295
	mul r11
	mov rcx, rdx
	mov eax, -1
	mul r11
	add rcx, rax
	adc rdx, r11
	mov eax, 0
	adc eax, eax
	sub r12, rcx
	sbb r13, rdx
	sbb rbx, rax
	sbb rsi, 0
	sbb r10, 0
	sbb r11, 0
	xor ecx, ecx
	mov rcx, r12
	shl rcx, 32
	add r12, rcx
	movabs rax, -4294967295
	mul r12
	mov rcx, rdx
	mov eax, -1
	mul r12
	add rcx, rax
	adc rdx, r12
	mov eax, 0
	adc eax, eax
	sub r13, rcx
	sbb rbx, rdx
	sbb rsi, rax
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	xor ecx, ecx
	mov rcx, r13
	shl rcx, 32
	add r13, rcx
	movabs rax, -4294967295
	mul r13
	mov rcx, rdx
	mov eax, -1
	mul r13
	add rcx, rax
	adc rdx, r13
	mov eax, 0
	adc eax, eax
	sub rbx, rcx
	sbb rsi, rdx
	sbb r10, rax
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	xor ecx, ecx
	xor ecx, ecx
	add rbx, QWORD PTR [rdi+4048]
	adc rsi, QWORD PTR [rdi+4056]
	adc r10, QWORD PTR [rdi+4064]
	adc r11, QWORD PTR [rdi+4072]
	adc r12, QWORD PTR [rdi+4080]
	adc r13, QWORD PTR [rdi+4088]
	adc rcx, 0
	mov rax, QWORD PTR [rdi+1992]
	mov QWORD PTR [rdi+rax*1], rbx
	mov QWORD PTR [rdi+rax*1+8], rsi
	mov QWORD PTR [rdi+rax*1+16], r10
	mov QWORD PTR [rdi+rax*1+24], r11
	mov QWORD PTR [rdi+rax*1+32], r12
	mov QWORD PTR [rdi+rax*1+40], r13
	sub rbx, QWORD PTR [rdi+64]
	sbb rsi, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb rcx, 0
	cmovb rbx, QWORD PTR [rdi+rax*1]
	cmovb rsi, QWORD PTR [rdi+rax*1+8]
	cmovb r10, QWORD PTR [rdi+rax*1+16]
	cmovb r11, QWORD PTR [rdi+rax*1+24]
	cmovb r12, QWORD PTR [rdi+rax*1+32]
	cmovb r13, QWORD PTR [rdi+rax*1+40]
	mov QWORD PTR [rdi+rax*1], rbx
	mov QWORD PTR [rdi+rax*1+8], rsi
	mov QWORD PTR [rdi+rax*1+16], r10
	mov QWORD PTR [rdi+rax*1+24], r11
	mov QWORD PTR [rdi+rax*1+32], r12
	mov QWORD PTR [rdi+rax*1+40], r13
	ret
	.cfi_endproc
	.p2align 6
