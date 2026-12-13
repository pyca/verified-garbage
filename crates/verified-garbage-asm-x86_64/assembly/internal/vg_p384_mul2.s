// The functions of `src/internal/vg_p384_mul2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul2:
	test rbp, rbp
	je 20f
	mov QWORD PTR [rdi+1984], rbx
	mov QWORD PTR [rdi+1992], r13
	xor ecx, ecx
	xor r8d, r8d
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rbp*1]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+880], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rbp*1+8]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rbp*1]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+888], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rbp*1+16]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rbp*1+8]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+rbp*1]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+896], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rbp*1+24]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rbp*1+16]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+rbp*1+8]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+rbp*1]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+904], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rbp*1+32]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rbp*1+24]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+rbp*1+16]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+rbp*1+8]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+rbp*1]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+912], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+rbp*1+40]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rbp*1+32]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+rbp*1+24]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+rbp*1+16]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+rbp*1+8]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+rbp*1]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+920], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	movdqa xmm13, xmm12
	pcmpeqd xmm13, xmm15
	paddd xmm12, xmm14
	movdqu XMMWORD PTR [rdi+2008], xmm12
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
	por xmm10, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm11, xmm12
	add rax, 16
	mov QWORD PTR [rdi+2000], rax
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+rbp*1+40]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+rbp*1+32]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+rbp*1+24]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+rbp*1+16]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+rbp*1+8]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+928], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+rbp*1+40]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+rbp*1+32]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+rbp*1+24]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+rbp*1+16]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+936], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+rbp*1+40]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+rbp*1+32]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+rbp*1+24]
	mul rdx
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rdi+944], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+rbp*1+40]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+rbp*1+32]
	mul rdx
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rdi+952], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+rbp*1+40]
	mul rdx
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+960], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+968], r9
	xor r9d, r9d
	mov rbx, QWORD PTR [rdi+880]
	mov rbp, QWORD PTR [rdi+888]
	mov rsi, QWORD PTR [rdi+896]
	mov r10, QWORD PTR [rdi+904]
	mov r11, QWORD PTR [rdi+912]
	mov r12, QWORD PTR [rdi+920]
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
	mov r13, rbx
	shl r13, 32
	add r13, rbx
	movabs rax, -4294967295
	mul r13
	mov rbx, rdx
	mov eax, -1
	mul r13
	add rbx, rax
	adc rdx, r13
	mov eax, 0
	adc eax, eax
	sub rbp, rbx
	sbb rsi, rdx
	sbb r10, rax
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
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
	mov rbx, rbp
	shl rbx, 32
	add rbx, rbp
	movabs rax, -4294967295
	mul rbx
	mov rbp, rdx
	mov eax, -1
	mul rbx
	add rbp, rax
	adc rdx, rbx
	mov eax, 0
	adc eax, eax
	sub rsi, rbp
	sbb r10, rdx
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb rbx, 0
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
	mov rbp, rsi
	shl rbp, 32
	add rbp, rsi
	movabs rax, -4294967295
	mul rbp
	mov rsi, rdx
	mov eax, -1
	mul rbp
	add rsi, rax
	adc rdx, rbp
	mov eax, 0
	adc eax, eax
	sub r10, rsi
	sbb r11, rdx
	sbb r12, rax
	sbb r13, 0
	sbb rbx, 0
	sbb rbp, 0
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
	mov rsi, r10
	shl rsi, 32
	add rsi, r10
	movabs rax, -4294967295
	mul rsi
	mov r10, rdx
	mov eax, -1
	mul rsi
	add r10, rax
	adc rdx, rsi
	mov eax, 0
	adc eax, eax
	sub r11, r10
	sbb r12, rdx
	sbb r13, rax
	sbb rbx, 0
	sbb rbp, 0
	sbb rsi, 0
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
	mov r10, r11
	shl r10, 32
	add r10, r11
	movabs rax, -4294967295
	mul r10
	mov r11, rdx
	mov eax, -1
	mul r10
	add r11, rax
	adc rdx, r10
	mov eax, 0
	adc eax, eax
	sub r12, r11
	sbb r13, rdx
	sbb rbx, rax
	sbb rbp, 0
	sbb rsi, 0
	sbb r10, 0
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
	mov r11, r12
	shl r11, 32
	add r11, r12
	movabs rax, -4294967295
	mul r11
	mov r12, rdx
	mov eax, -1
	mul r11
	add r12, rax
	adc rdx, r11
	mov eax, 0
	adc eax, eax
	sub r13, r12
	sbb rbx, rdx
	sbb rbp, rax
	sbb rsi, 0
	sbb r10, 0
	sbb r11, 0
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	movdqa xmm13, xmm12
	pcmpeqd xmm13, xmm15
	paddd xmm12, xmm14
	movdqu XMMWORD PTR [rdi+2008], xmm12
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
	por xmm10, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm11, xmm12
	add rax, 16
	mov QWORD PTR [rdi+2000], rax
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
	xor r12d, r12d
	add r13, QWORD PTR [rdi+928]
	adc rbx, QWORD PTR [rdi+936]
	adc rbp, QWORD PTR [rdi+944]
	adc rsi, QWORD PTR [rdi+952]
	adc r10, QWORD PTR [rdi+960]
	adc r11, QWORD PTR [rdi+968]
	adc r12, 0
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
	mov rax, QWORD PTR [rdi+1984]
	mov QWORD PTR [rdi+rax*1], r13
	mov QWORD PTR [rdi+rax*1+8], rbx
	mov QWORD PTR [rdi+rax*1+16], rbp
	mov QWORD PTR [rdi+rax*1+24], rsi
	mov QWORD PTR [rdi+rax*1+32], r10
	mov QWORD PTR [rdi+rax*1+40], r11
	sub r13, QWORD PTR [rdi+64]
	sbb rbx, QWORD PTR [rdi+72]
	sbb rbp, QWORD PTR [rdi+80]
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	cmovb r13, QWORD PTR [rdi+rax*1]
	cmovb rbx, QWORD PTR [rdi+rax*1+8]
	cmovb rbp, QWORD PTR [rdi+rax*1+16]
	cmovb rsi, QWORD PTR [rdi+rax*1+24]
	cmovb r10, QWORD PTR [rdi+rax*1+32]
	cmovb r11, QWORD PTR [rdi+rax*1+40]
	mov QWORD PTR [rdi+rax*1], r13
	mov QWORD PTR [rdi+rax*1+8], rbx
	mov QWORD PTR [rdi+rax*1+16], rbp
	mov QWORD PTR [rdi+rax*1+24], rsi
	mov QWORD PTR [rdi+rax*1+32], r10
	mov QWORD PTR [rdi+rax*1+40], r11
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
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	movdqa xmm13, xmm12
	pcmpeqd xmm13, xmm15
	paddd xmm12, xmm14
	movdqu XMMWORD PTR [rdi+2008], xmm12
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
	por xmm10, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm11, xmm12
	add rax, 16
	mov QWORD PTR [rdi+2000], rax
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
	mov rbx, QWORD PTR [rdi+880]
	mov rbp, QWORD PTR [rdi+888]
	mov rsi, QWORD PTR [rdi+896]
	mov r10, QWORD PTR [rdi+904]
	mov r11, QWORD PTR [rdi+912]
	mov r12, QWORD PTR [rdi+920]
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
	mov r13, rbx
	shl r13, 32
	add r13, rbx
	movabs rax, -4294967295
	mul r13
	mov rbx, rdx
	mov eax, -1
	mul r13
	add rbx, rax
	adc rdx, r13
	mov eax, 0
	adc eax, eax
	sub rbp, rbx
	sbb rsi, rdx
	sbb r10, rax
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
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
	mov rbx, rbp
	shl rbx, 32
	add rbx, rbp
	movabs rax, -4294967295
	mul rbx
	mov rbp, rdx
	mov eax, -1
	mul rbx
	add rbp, rax
	adc rdx, rbx
	mov eax, 0
	adc eax, eax
	sub rsi, rbp
	sbb r10, rdx
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb rbx, 0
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
	mov rbp, rsi
	shl rbp, 32
	add rbp, rsi
	movabs rax, -4294967295
	mul rbp
	mov rsi, rdx
	mov eax, -1
	mul rbp
	add rsi, rax
	adc rdx, rbp
	mov eax, 0
	adc eax, eax
	sub r10, rsi
	sbb r11, rdx
	sbb r12, rax
	sbb r13, 0
	sbb rbx, 0
	sbb rbp, 0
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
	mov rsi, r10
	shl rsi, 32
	add rsi, r10
	movabs rax, -4294967295
	mul rsi
	mov r10, rdx
	mov eax, -1
	mul rsi
	add r10, rax
	adc rdx, rsi
	mov eax, 0
	adc eax, eax
	sub r11, r10
	sbb r12, rdx
	sbb r13, rax
	sbb rbx, 0
	sbb rbp, 0
	sbb rsi, 0
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	movdqa xmm13, xmm12
	pcmpeqd xmm13, xmm15
	paddd xmm12, xmm14
	movdqu XMMWORD PTR [rdi+2008], xmm12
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
	por xmm10, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm11, xmm12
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
	mov r10, r11
	shl r10, 32
	add r10, r11
	movabs rax, -4294967295
	mul r10
	mov r11, rdx
	mov eax, -1
	mul r10
	add r11, rax
	adc rdx, r10
	mov eax, 0
	adc eax, eax
	sub r12, r11
	sbb r13, rdx
	sbb rbx, rax
	sbb rbp, 0
	sbb rsi, 0
	sbb r10, 0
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
	mov r11, r12
	shl r11, 32
	add r11, r12
	movabs rax, -4294967295
	mul r11
	mov r12, rdx
	mov eax, -1
	mul r11
	add r12, rax
	adc rdx, r11
	mov eax, 0
	adc eax, eax
	sub r13, r12
	sbb rbx, rdx
	sbb rbp, rax
	sbb rsi, 0
	sbb r10, 0
	sbb r11, 0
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
	xor r12d, r12d
	add r13, QWORD PTR [rdi+928]
	adc rbx, QWORD PTR [rdi+936]
	adc rbp, QWORD PTR [rdi+944]
	adc rsi, QWORD PTR [rdi+952]
	adc r10, QWORD PTR [rdi+960]
	adc r11, QWORD PTR [rdi+968]
	adc r12, 0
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
	mov rax, QWORD PTR [rdi+1984]
	mov QWORD PTR [rdi+rax*1], r13
	mov QWORD PTR [rdi+rax*1+8], rbx
	mov QWORD PTR [rdi+rax*1+16], rbp
	mov QWORD PTR [rdi+rax*1+24], rsi
	mov QWORD PTR [rdi+rax*1+32], r10
	mov QWORD PTR [rdi+rax*1+40], r11
	sub r13, QWORD PTR [rdi+64]
	sbb rbx, QWORD PTR [rdi+72]
	sbb rbp, QWORD PTR [rdi+80]
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	cmovb r13, QWORD PTR [rdi+rax*1]
	cmovb rbx, QWORD PTR [rdi+rax*1+8]
	cmovb rbp, QWORD PTR [rdi+rax*1+16]
	cmovb rsi, QWORD PTR [rdi+rax*1+24]
	cmovb r10, QWORD PTR [rdi+rax*1+32]
	cmovb r11, QWORD PTR [rdi+rax*1+40]
	mov QWORD PTR [rdi+rax*1], r13
	mov QWORD PTR [rdi+rax*1+8], rbx
	mov QWORD PTR [rdi+rax*1+16], rbp
	mov QWORD PTR [rdi+rax*1+24], rsi
	mov QWORD PTR [rdi+rax*1+32], r10
	mov QWORD PTR [rdi+rax*1+40], r11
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
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	movdqa xmm13, xmm12
	pcmpeqd xmm13, xmm15
	paddd xmm12, xmm14
	movdqu XMMWORD PTR [rdi+2008], xmm12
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
	por xmm10, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm11, xmm12
	add rax, 16
	mov QWORD PTR [rdi+2000], rax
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
21:
	mov rbx, QWORD PTR [rdi+976]
	mov rbp, QWORD PTR [rdi+984]
	mov rsi, QWORD PTR [rdi+992]
	mov r10, QWORD PTR [rdi+1000]
	mov r11, QWORD PTR [rdi+1008]
	mov r12, QWORD PTR [rdi+1016]
	mov r13, rbx
	shl r13, 32
	add r13, rbx
	movabs rax, -4294967295
	mul r13
	mov rbx, rdx
	mov eax, -1
	mul r13
	add rbx, rax
	adc rdx, r13
	mov eax, 0
	adc eax, eax
	sub rbp, rbx
	sbb rsi, rdx
	sbb r10, rax
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	mov rbx, rbp
	shl rbx, 32
	add rbx, rbp
	movabs rax, -4294967295
	mul rbx
	mov rbp, rdx
	mov eax, -1
	mul rbx
	add rbp, rax
	adc rdx, rbx
	mov eax, 0
	adc eax, eax
	sub rsi, rbp
	sbb r10, rdx
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb rbx, 0
	mov rbp, rsi
	shl rbp, 32
	add rbp, rsi
	movabs rax, -4294967295
	mul rbp
	mov rsi, rdx
	mov eax, -1
	mul rbp
	add rsi, rax
	adc rdx, rbp
	mov eax, 0
	adc eax, eax
	sub r10, rsi
	sbb r11, rdx
	sbb r12, rax
	sbb r13, 0
	sbb rbx, 0
	sbb rbp, 0
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	movdqa xmm13, xmm12
	pcmpeqd xmm13, xmm15
	paddd xmm12, xmm14
	movdqu XMMWORD PTR [rdi+2008], xmm12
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
	por xmm10, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm11, xmm12
	add rax, 16
	mov QWORD PTR [rdi+2000], rax
	mov rsi, r10
	shl rsi, 32
	add rsi, r10
	movabs rax, -4294967295
	mul rsi
	mov r10, rdx
	mov eax, -1
	mul rsi
	add r10, rax
	adc rdx, rsi
	mov eax, 0
	adc eax, eax
	sub r11, r10
	sbb r12, rdx
	sbb r13, rax
	sbb rbx, 0
	sbb rbp, 0
	sbb rsi, 0
	mov r10, r11
	shl r10, 32
	add r10, r11
	movabs rax, -4294967295
	mul r10
	mov r11, rdx
	mov eax, -1
	mul r10
	add r11, rax
	adc rdx, r10
	mov eax, 0
	adc eax, eax
	sub r12, r11
	sbb r13, rdx
	sbb rbx, rax
	sbb rbp, 0
	sbb rsi, 0
	sbb r10, 0
	mov r11, r12
	shl r11, 32
	add r11, r12
	movabs rax, -4294967295
	mul r11
	mov r12, rdx
	mov eax, -1
	mul r11
	add r12, rax
	adc rdx, r11
	mov eax, 0
	adc eax, eax
	sub r13, r12
	sbb rbx, rdx
	sbb rbp, rax
	sbb rsi, 0
	sbb r10, 0
	sbb r11, 0
	xor r12d, r12d
	add r13, QWORD PTR [rdi+4048]
	adc rbx, QWORD PTR [rdi+4056]
	adc rbp, QWORD PTR [rdi+4064]
	adc rsi, QWORD PTR [rdi+4072]
	adc r10, QWORD PTR [rdi+4080]
	adc r11, QWORD PTR [rdi+4088]
	adc r12, 0
	mov rax, QWORD PTR [rdi+1992]
	mov QWORD PTR [rdi+rax*1], r13
	mov QWORD PTR [rdi+rax*1+8], rbx
	mov QWORD PTR [rdi+rax*1+16], rbp
	mov QWORD PTR [rdi+rax*1+24], rsi
	mov QWORD PTR [rdi+rax*1+32], r10
	mov QWORD PTR [rdi+rax*1+40], r11
	sub r13, QWORD PTR [rdi+64]
	sbb rbx, QWORD PTR [rdi+72]
	sbb rbp, QWORD PTR [rdi+80]
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	cmovb r13, QWORD PTR [rdi+rax*1]
	cmovb rbx, QWORD PTR [rdi+rax*1+8]
	cmovb rbp, QWORD PTR [rdi+rax*1+16]
	cmovb rsi, QWORD PTR [rdi+rax*1+24]
	cmovb r10, QWORD PTR [rdi+rax*1+32]
	cmovb r11, QWORD PTR [rdi+rax*1+40]
	mov QWORD PTR [rdi+rax*1], r13
	mov QWORD PTR [rdi+rax*1+8], rbx
	mov QWORD PTR [rdi+rax*1+16], rbp
	mov QWORD PTR [rdi+rax*1+24], rsi
	mov QWORD PTR [rdi+rax*1+32], r10
	mov QWORD PTR [rdi+rax*1+40], r11
	ret
	.p2align 6
