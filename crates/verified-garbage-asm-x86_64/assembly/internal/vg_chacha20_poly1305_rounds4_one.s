// The functions of `src/internal/vg_chacha20_poly1305_rounds4_one.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_rounds4_one:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
20:
	vpaddd ymm0, ymm0, ymm1
	vpxor ymm3, ymm3, ymm0
	vpshufb ymm3, ymm3, ymm8
	vpaddd ymm2, ymm2, ymm3
	vpxor ymm1, ymm1, ymm2
	vpslld ymm10, ymm1, 12
	vpsrld ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	add r11, QWORD PTR [rsi]
	adc rbx, QWORD PTR [rsi+8]
	adc rbp, 1
	mov rax, r11
	mul r8
	mov r12, rax
	mov r13, rdx
	mov rax, rbx
	mul r10
	add r12, rax
	adc r13, rdx
	mov rax, r11
	mul r9
	mov r14, rax
	mov r15, rdx
	mov rax, rbx
	mul r8
	add r14, rax
	adc r15, rdx
	mov rax, rbp
	mul r10
	add r14, rax
	adc r15, rdx
	mov rax, rbp
	mul r8
	add r14, r13
	adc r15, rax
	mov r11, r12
	mov rbx, r14
	mov rbp, r15
	and rbp, 3
	mov rax, r15
	sub rax, rbp
	shr r15, 2
	add rax, r15
	add r11, rax
	adc rbx, 0
	adc rbp, 0
	vpaddd ymm0, ymm0, ymm1
	vpxor ymm3, ymm3, ymm0
	vpshufb ymm3, ymm3, ymm9
	vpaddd ymm2, ymm2, ymm3
	vpxor ymm1, ymm1, ymm2
	vpslld ymm10, ymm1, 7
	vpsrld ymm1, ymm1, 25
	vpor ymm1, ymm1, ymm10
	add r11, QWORD PTR [rsi+16]
	adc rbx, QWORD PTR [rsi+24]
	adc rbp, 1
	mov rax, r11
	mul r8
	mov r12, rax
	mov r13, rdx
	mov rax, rbx
	mul r10
	add r12, rax
	adc r13, rdx
	mov rax, r11
	mul r9
	mov r14, rax
	mov r15, rdx
	mov rax, rbx
	mul r8
	add r14, rax
	adc r15, rdx
	mov rax, rbp
	mul r10
	add r14, rax
	adc r15, rdx
	mov rax, rbp
	mul r8
	add r14, r13
	adc r15, rax
	mov r11, r12
	mov rbx, r14
	mov rbp, r15
	and rbp, 3
	mov rax, r15
	sub rax, rbp
	shr r15, 2
	add rax, r15
	add r11, rax
	adc rbx, 0
	adc rbp, 0
	vpshufd ymm1, ymm1, 57
	vpshufd ymm2, ymm2, 78
	vpshufd ymm3, ymm3, 147
	vpaddd ymm0, ymm0, ymm1
	vpxor ymm3, ymm3, ymm0
	vpshufb ymm3, ymm3, ymm8
	vpaddd ymm2, ymm2, ymm3
	vpxor ymm1, ymm1, ymm2
	vpslld ymm10, ymm1, 12
	vpsrld ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	add r11, QWORD PTR [rsi+32]
	adc rbx, QWORD PTR [rsi+40]
	adc rbp, 1
	mov rax, r11
	mul r8
	mov r12, rax
	mov r13, rdx
	mov rax, rbx
	mul r10
	add r12, rax
	adc r13, rdx
	mov rax, r11
	mul r9
	mov r14, rax
	mov r15, rdx
	mov rax, rbx
	mul r8
	add r14, rax
	adc r15, rdx
	mov rax, rbp
	mul r10
	add r14, rax
	adc r15, rdx
	mov rax, rbp
	mul r8
	add r14, r13
	adc r15, rax
	mov r11, r12
	mov rbx, r14
	mov rbp, r15
	and rbp, 3
	mov rax, r15
	sub rax, rbp
	shr r15, 2
	add rax, r15
	add r11, rax
	adc rbx, 0
	adc rbp, 0
	vpaddd ymm0, ymm0, ymm1
	vpxor ymm3, ymm3, ymm0
	vpshufb ymm3, ymm3, ymm9
	vpaddd ymm2, ymm2, ymm3
	vpxor ymm1, ymm1, ymm2
	vpslld ymm10, ymm1, 7
	vpsrld ymm1, ymm1, 25
	vpor ymm1, ymm1, ymm10
	add r11, QWORD PTR [rsi+48]
	adc rbx, QWORD PTR [rsi+56]
	adc rbp, 1
	mov rax, r11
	mul r8
	mov r12, rax
	mov r13, rdx
	mov rax, rbx
	mul r10
	add r12, rax
	adc r13, rdx
	mov rax, r11
	mul r9
	mov r14, rax
	mov r15, rdx
	mov rax, rbx
	mul r8
	add r14, rax
	adc r15, rdx
	mov rax, rbp
	mul r10
	add r14, rax
	adc r15, rdx
	mov rax, rbp
	mul r8
	add r14, r13
	adc r15, rax
	mov r11, r12
	mov rbx, r14
	mov rbp, r15
	and rbp, 3
	mov rax, r15
	sub rax, rbp
	shr r15, 2
	add rax, r15
	add r11, rax
	adc rbx, 0
	adc rbp, 0
	vpshufd ymm1, ymm1, 147
	vpshufd ymm2, ymm2, 78
	vpshufd ymm3, ymm3, 57
	add rsi, 64
	sub rdi, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
