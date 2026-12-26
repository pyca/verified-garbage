// The functions of `src/internal/vg_gf448_r64_mul.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf448_r64_mul:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r8, QWORD PTR [rcx]
	mov r9, QWORD PTR [rcx+8]
	mov r10, QWORD PTR [rcx+16]
	mov r11, QWORD PTR [rcx+24]
	mov r12, QWORD PTR [rcx+32]
	mov r13, QWORD PTR [rcx+40]
	mov r14, QWORD PTR [rcx+48]
	xor r15d, r15d
	xor ecx, ecx
	xor ebx, ebx
	mov rax, QWORD PTR [rsi]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1536], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rsi]
	mul r9
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+8]
	mul r8
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1544], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rsi]
	mul r10
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+8]
	mul r9
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+16]
	mul r8
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1552], rbx
	xor ebx, ebx
	mov rax, QWORD PTR [rsi]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+8]
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+16]
	mul r9
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+24]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1560], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rsi]
	mul r12
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+8]
	mul r11
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+16]
	mul r10
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+24]
	mul r9
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+32]
	mul r8
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1568], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rsi]
	mul r13
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+8]
	mul r12
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+16]
	mul r11
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+24]
	mul r10
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+32]
	mul r9
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+40]
	mul r8
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1576], rbx
	xor ebx, ebx
	mov rax, QWORD PTR [rsi]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+8]
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+16]
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+24]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+32]
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+40]
	mul r9
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+48]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1584], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rsi+8]
	mul r14
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+16]
	mul r13
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+24]
	mul r12
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+32]
	mul r11
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+40]
	mul r10
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+48]
	mul r9
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1592], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rsi+16]
	mul r14
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+24]
	mul r13
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+32]
	mul r12
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+40]
	mul r11
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+48]
	mul r10
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1600], rbx
	xor ebx, ebx
	mov rax, QWORD PTR [rsi+24]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+32]
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+40]
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov rax, QWORD PTR [rsi+48]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1608], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rsi+32]
	mul r14
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+40]
	mul r13
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov rax, QWORD PTR [rsi+48]
	mul r12
	add rcx, rax
	adc rbx, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1616], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rsi+40]
	mul r14
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+48]
	mul r13
	add rbx, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1624], rbx
	xor ebx, ebx
	mov rax, QWORD PTR [rsi+48]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbx, 0
	mov QWORD PTR [rdi+1632], r15
	xor r15d, r15d
	mov QWORD PTR [rdi+1640], rcx
	xor ecx, ecx
	xor r15d, r15d
	mov r8, QWORD PTR [rdi+1536]
	mov r9, QWORD PTR [rdi+1544]
	mov r10, QWORD PTR [rdi+1552]
	mov r11, QWORD PTR [rdi+1560]
	mov r12, QWORD PTR [rdi+1568]
	mov r13, QWORD PTR [rdi+1576]
	mov r14, QWORD PTR [rdi+1584]
	add r8, QWORD PTR [rdi+1592]
	adc r9, QWORD PTR [rdi+1600]
	adc r10, QWORD PTR [rdi+1608]
	adc r11, QWORD PTR [rdi+1616]
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rax, QWORD PTR [rdi+1616]
	mov edx, eax
	sub rax, rdx
	add r11, rax
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rcx, QWORD PTR [rdi+1588]
	mov edx, ecx
	sub rcx, rdx
	mov edx, DWORD PTR [rdi+1644]
	add rcx, rdx
	add r8, QWORD PTR [rdi+1620]
	adc r9, QWORD PTR [rdi+1628]
	adc r10, QWORD PTR [rdi+1636]
	adc r11, rcx
	adc r12, QWORD PTR [rdi+1596]
	adc r13, QWORD PTR [rdi+1604]
	adc r14, QWORD PTR [rdi+1612]
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	ret
	.cfi_endproc
	.p2align 6
