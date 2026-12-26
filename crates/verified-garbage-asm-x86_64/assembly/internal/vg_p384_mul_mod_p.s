// The functions of `src/internal/vg_p384_mul_mod_p.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_mod_p:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov esi, esi
	mov edx, edx
	mov ecx, ecx
	movq xmm0, rbx
	movq xmm1, r12
	movq xmm2, r13
	movq xmm3, r14
	movq xmm4, r15
	movq xmm5, rsi
	mov rbx, rdx
	add rbx, rdi
	add rcx, rdi
	cmp rbx, rcx
	je 20f
	mov r14, QWORD PTR [rcx]
	mov r15, QWORD PTR [rcx+8]
	mov r8, QWORD PTR [rcx+16]
	mov r9, QWORD PTR [rcx+24]
	mov r10, QWORD PTR [rcx+32]
	mov r11, QWORD PTR [rcx+40]
	mov QWORD PTR [rdi+4048], r14
	mov QWORD PTR [rdi+4056], r15
	mov QWORD PTR [rdi+4064], r8
	mov QWORD PTR [rdi+4072], r9
	mov QWORD PTR [rdi+4080], r10
	mov QWORD PTR [rdi+4088], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rbx]
	xor esi, esi
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r14, rsi
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rsi
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rbx+8]
	xor esi, esi
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	add r15, rsi
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rsi
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rbx+16]
	xor esi, esi
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rsi
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rbx+24]
	xor esi, esi
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rsi
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rbx+32]
	xor esi, esi
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	add r10, rsi
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rsi
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rbx+40]
	xor esi, esi
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	add r11, rsi
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rsi
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	mov rax, -1
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rsi, rax
	shl rsi, 1
	sub r14, rcx
	sbb r15, rdx
	sbb r8, rsi
	sbb r9, rax
	sbb r10, rax
	sbb r11, rax
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rsi, rax
	shl rsi, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rsi
	adc r9, rax
	adc r10, rax
	adc r11, rax
	movq rbx, xmm5
	add rbx, rdi
	mov QWORD PTR [rbx], r14
	mov QWORD PTR [rbx+8], r15
	mov QWORD PTR [rbx+16], r8
	mov QWORD PTR [rbx+24], r9
	mov QWORD PTR [rbx+32], r10
	mov QWORD PTR [rbx+40], r11
	jmp 21f
20:
	add rsi, rdi
	mov r13, QWORD PTR [rbx]
	mov r14, QWORD PTR [rbx+8]
	mov r15, QWORD PTR [rbx+16]
	mov r10, QWORD PTR [rbx+24]
	mov r11, QWORD PTR [rbx+32]
	mov r12, QWORD PTR [rbx+40]
	mov QWORD PTR [rsi], r13
	mov QWORD PTR [rsi+8], r14
	mov QWORD PTR [rsi+16], r15
	mov QWORD PTR [rsi+24], r10
	mov QWORD PTR [rsi+32], r11
	mov QWORD PTR [rsi+40], r12
	mov rbx, rsi
	mov rcx, QWORD PTR [rbx]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor esi, esi
	mov rax, QWORD PTR [rbx+8]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rbx+16]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rbx+24]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rbx+32]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rbx+40]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov r13, rsi
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rbx+8]
	xor esi, esi
	mov rax, QWORD PTR [rbx+16]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rbx+24]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rbx+32]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rbx+40]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov r14, rsi
	mov rcx, QWORD PTR [rbx+16]
	xor esi, esi
	mov rax, QWORD PTR [rbx+24]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rbx+32]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rbx+40]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov r15, rsi
	mov rcx, QWORD PTR [rbx+24]
	xor esi, esi
	mov rax, QWORD PTR [rbx+32]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rbx+40]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	mov r8, rsi
	mov rcx, QWORD PTR [rbx+32]
	xor esi, esi
	mov rax, QWORD PTR [rbx+40]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov r9, rsi
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rbx]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rbx+8]
	mul rax
	add rax, rsi
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rbx+16]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rbx+24]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rbx+32]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rbx+40]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov esi, 0
	adc rsi, 0
	mov QWORD PTR [rbx], r13
	mov QWORD PTR [rbx+8], r14
	mov QWORD PTR [rbx+16], r15
	mov QWORD PTR [rbx+24], r8
	mov QWORD PTR [rbx+32], r9
	mov QWORD PTR [rbx+40], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rsi
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rsi
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rsi
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rsi
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rsi
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rsi, rdx
	mov eax, -1
	mul rcx
	add rsi, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rsi
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rbx]
	adc r14, QWORD PTR [rbx+8]
	adc r15, QWORD PTR [rbx+16]
	adc r10, QWORD PTR [rbx+24]
	adc r11, QWORD PTR [rbx+32]
	adc r12, QWORD PTR [rbx+40]
	adc r8, 0
	mov rax, -1
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rsi, rax
	shl rsi, 1
	sub r13, rcx
	sbb r14, rdx
	sbb r15, rsi
	sbb r10, rax
	sbb r11, rax
	sbb r12, rax
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rsi, rax
	shl rsi, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rsi
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rbx], r13
	mov QWORD PTR [rbx+8], r14
	mov QWORD PTR [rbx+16], r15
	mov QWORD PTR [rbx+24], r10
	mov QWORD PTR [rbx+32], r11
	mov QWORD PTR [rbx+40], r12
21:
	movq rbx, xmm0
	movq r12, xmm1
	movq r13, xmm2
	movq r14, xmm3
	movq r15, xmm4
	ret
	.cfi_endproc
	.p2align 6
