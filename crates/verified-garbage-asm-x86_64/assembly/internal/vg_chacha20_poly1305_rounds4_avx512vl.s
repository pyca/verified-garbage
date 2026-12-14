// The functions of `src/internal/vg_chacha20_poly1305_rounds4_avx512vl.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_rounds4_avx512vl:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
20:
	vpaddd ymm0, ymm0, ymm4
	vpxor ymm8, ymm8, ymm0
	vprold ymm8, ymm8, 16
	vpaddd ymm12, ymm12, ymm8
	vpxor ymm4, ymm4, ymm12
	vprold ymm4, ymm4, 12
	vpaddd ymm0, ymm0, ymm4
	vpxor ymm8, ymm8, ymm0
	vprold ymm8, ymm8, 8
	vpaddd ymm12, ymm12, ymm8
	vpxor ymm4, ymm4, ymm12
	vprold ymm4, ymm4, 7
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
	vpaddd ymm1, ymm1, ymm5
	vpxor ymm9, ymm9, ymm1
	vprold ymm9, ymm9, 16
	vpaddd ymm13, ymm13, ymm9
	vpxor ymm5, ymm5, ymm13
	vprold ymm5, ymm5, 12
	vpaddd ymm1, ymm1, ymm5
	vpxor ymm9, ymm9, ymm1
	vprold ymm9, ymm9, 8
	vpaddd ymm13, ymm13, ymm9
	vpxor ymm5, ymm5, ymm13
	vprold ymm5, ymm5, 7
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
	vpaddd ymm2, ymm2, ymm6
	vpxor ymm10, ymm10, ymm2
	vprold ymm10, ymm10, 16
	vpaddd ymm14, ymm14, ymm10
	vpxor ymm6, ymm6, ymm14
	vprold ymm6, ymm6, 12
	vpaddd ymm2, ymm2, ymm6
	vpxor ymm10, ymm10, ymm2
	vprold ymm10, ymm10, 8
	vpaddd ymm14, ymm14, ymm10
	vpxor ymm6, ymm6, ymm14
	vprold ymm6, ymm6, 7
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
	vpaddd ymm3, ymm3, ymm7
	vpxor ymm11, ymm11, ymm3
	vprold ymm11, ymm11, 16
	vpaddd ymm15, ymm15, ymm11
	vpxor ymm7, ymm7, ymm15
	vprold ymm7, ymm7, 12
	vpaddd ymm3, ymm3, ymm7
	vpxor ymm11, ymm11, ymm3
	vprold ymm11, ymm11, 8
	vpaddd ymm15, ymm15, ymm11
	vpxor ymm7, ymm7, ymm15
	vprold ymm7, ymm7, 7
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
	vpaddd ymm0, ymm0, ymm5
	vpxor ymm11, ymm11, ymm0
	vprold ymm11, ymm11, 16
	vpaddd ymm14, ymm14, ymm11
	vpxor ymm5, ymm5, ymm14
	vprold ymm5, ymm5, 12
	vpaddd ymm0, ymm0, ymm5
	vpxor ymm11, ymm11, ymm0
	vprold ymm11, ymm11, 8
	vpaddd ymm14, ymm14, ymm11
	vpxor ymm5, ymm5, ymm14
	vprold ymm5, ymm5, 7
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
	vpaddd ymm1, ymm1, ymm6
	vpxor ymm8, ymm8, ymm1
	vprold ymm8, ymm8, 16
	vpaddd ymm15, ymm15, ymm8
	vpxor ymm6, ymm6, ymm15
	vprold ymm6, ymm6, 12
	vpaddd ymm1, ymm1, ymm6
	vpxor ymm8, ymm8, ymm1
	vprold ymm8, ymm8, 8
	vpaddd ymm15, ymm15, ymm8
	vpxor ymm6, ymm6, ymm15
	vprold ymm6, ymm6, 7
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
	vpaddd ymm2, ymm2, ymm7
	vpxor ymm9, ymm9, ymm2
	vprold ymm9, ymm9, 16
	vpaddd ymm12, ymm12, ymm9
	vpxor ymm7, ymm7, ymm12
	vprold ymm7, ymm7, 12
	vpaddd ymm2, ymm2, ymm7
	vpxor ymm9, ymm9, ymm2
	vprold ymm9, ymm9, 8
	vpaddd ymm12, ymm12, ymm9
	vpxor ymm7, ymm7, ymm12
	vprold ymm7, ymm7, 7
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
	vpaddd ymm3, ymm3, ymm4
	vpxor ymm10, ymm10, ymm3
	vprold ymm10, ymm10, 16
	vpaddd ymm13, ymm13, ymm10
	vpxor ymm4, ymm4, ymm13
	vprold ymm4, ymm4, 12
	vpaddd ymm3, ymm3, ymm4
	vpxor ymm10, ymm10, ymm3
	vprold ymm10, ymm10, 8
	vpaddd ymm13, ymm13, ymm10
	vpxor ymm4, ymm4, ymm13
	vprold ymm4, ymm4, 7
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
	add rsi, 64
	sub rdi, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
