// The functions of `src/internal/vg_p384_sqr_n.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sqr_n:
20:
	mov rcx, QWORD PTR [rdi+1312]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor esi, esi
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov r13, rsi
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+1320]
	xor esi, esi
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov r14, rsi
	mov rcx, QWORD PTR [rdi+1328]
	xor esi, esi
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov r15, rsi
	mov rcx, QWORD PTR [rdi+1336]
	xor esi, esi
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rsi, rdx
	mov r8, rsi
	mov rcx, QWORD PTR [rdi+1344]
	xor esi, esi
	mov rax, QWORD PTR [rdi+1352]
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
	mov rax, QWORD PTR [rdi+1312]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rdi+1320]
	mul rax
	add rax, rsi
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rdi+1328]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rdi+1336]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rdi+1344]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov esi, 0
	adc rsi, 0
	mov rax, QWORD PTR [rdi+1352]
	mul rax
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov esi, 0
	adc rsi, 0
	mov QWORD PTR [rdi+1312], r13
	mov QWORD PTR [rdi+1320], r14
	mov QWORD PTR [rdi+1328], r15
	mov QWORD PTR [rdi+1336], r8
	mov QWORD PTR [rdi+1344], r9
	mov QWORD PTR [rdi+1352], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	mov rsi, rcx
	shl rsi, 32
	mov rdx, rcx
	shr rdx, 32
	cmp rcx, rsi
	sbb rsi, rdx
	sbb rdx, 0
	add rdx, rcx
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
	mov rsi, rcx
	shl rsi, 32
	mov rdx, rcx
	shr rdx, 32
	cmp rcx, rsi
	sbb rsi, rdx
	sbb rdx, 0
	add rdx, rcx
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
	mov rsi, rcx
	shl rsi, 32
	mov rdx, rcx
	shr rdx, 32
	cmp rcx, rsi
	sbb rsi, rdx
	sbb rdx, 0
	add rdx, rcx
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
	mov rsi, rcx
	shl rsi, 32
	mov rdx, rcx
	shr rdx, 32
	cmp rcx, rsi
	sbb rsi, rdx
	sbb rdx, 0
	add rdx, rcx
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
	mov rsi, rcx
	shl rsi, 32
	mov rdx, rcx
	shr rdx, 32
	cmp rcx, rsi
	sbb rsi, rdx
	sbb rdx, 0
	add rdx, rcx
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
	mov rsi, rcx
	shl rsi, 32
	mov rdx, rcx
	shr rdx, 32
	cmp rcx, rsi
	sbb rsi, rdx
	sbb rdx, 0
	add rdx, rcx
	adc r12, 0
	sub r13, rsi
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1312]
	adc r14, QWORD PTR [rdi+1320]
	adc r15, QWORD PTR [rdi+1328]
	adc r10, QWORD PTR [rdi+1336]
	adc r11, QWORD PTR [rdi+1344]
	adc r12, QWORD PTR [rdi+1352]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r8, rax
	shl r8, 1
	add r13, rcx
	adc r14, rdx
	adc r15, r8
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1312], r13
	mov QWORD PTR [rdi+1320], r14
	mov QWORD PTR [rdi+1328], r15
	mov QWORD PTR [rdi+1336], r10
	mov QWORD PTR [rdi+1344], r11
	mov QWORD PTR [rdi+1352], r12
	sub rbx, 1
	test rbx, rbx
	jne 20b
	ret
	.p2align 6
