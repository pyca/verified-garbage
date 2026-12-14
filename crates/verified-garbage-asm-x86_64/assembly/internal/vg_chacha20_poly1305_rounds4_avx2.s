// The functions of `src/internal/vg_chacha20_poly1305_rounds4_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_rounds4_avx2:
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
	vpshufb ymm8, ymm8, ymm15
	vpaddd ymm12, ymm12, ymm8
	vpxor ymm4, ymm4, ymm12
	vpslld ymm14, ymm4, 12
	vpsrld ymm4, ymm4, 20
	vpor ymm4, ymm4, ymm14
	vpaddd ymm0, ymm0, ymm4
	vpxor ymm8, ymm8, ymm0
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm8, ymm8, ymm14
	vpaddd ymm12, ymm12, ymm8
	vpxor ymm4, ymm4, ymm12
	vpslld ymm14, ymm4, 7
	vpsrld ymm4, ymm4, 25
	vpor ymm4, ymm4, ymm14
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
	vpshufb ymm9, ymm9, ymm15
	vpaddd ymm13, ymm13, ymm9
	vpxor ymm5, ymm5, ymm13
	vpslld ymm14, ymm5, 12
	vpsrld ymm5, ymm5, 20
	vpor ymm5, ymm5, ymm14
	vpaddd ymm1, ymm1, ymm5
	vpxor ymm9, ymm9, ymm1
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm9, ymm9, ymm14
	vpaddd ymm13, ymm13, ymm9
	vpxor ymm5, ymm5, ymm13
	vpslld ymm14, ymm5, 7
	vpsrld ymm5, ymm5, 25
	vpor ymm5, ymm5, ymm14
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
	vmovdqu YMMWORD PTR [rcx], ymm12
	vmovdqu YMMWORD PTR [rcx+32], ymm13
	vmovdqu ymm12, YMMWORD PTR [rcx+64]
	vmovdqu ymm13, YMMWORD PTR [rcx+96]
	vpaddd ymm2, ymm2, ymm6
	vpxor ymm10, ymm10, ymm2
	vpshufb ymm10, ymm10, ymm15
	vpaddd ymm12, ymm12, ymm10
	vpxor ymm6, ymm6, ymm12
	vpslld ymm14, ymm6, 12
	vpsrld ymm6, ymm6, 20
	vpor ymm6, ymm6, ymm14
	vpaddd ymm2, ymm2, ymm6
	vpxor ymm10, ymm10, ymm2
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm10, ymm10, ymm14
	vpaddd ymm12, ymm12, ymm10
	vpxor ymm6, ymm6, ymm12
	vpslld ymm14, ymm6, 7
	vpsrld ymm6, ymm6, 25
	vpor ymm6, ymm6, ymm14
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
	vpshufb ymm11, ymm11, ymm15
	vpaddd ymm13, ymm13, ymm11
	vpxor ymm7, ymm7, ymm13
	vpslld ymm14, ymm7, 12
	vpsrld ymm7, ymm7, 20
	vpor ymm7, ymm7, ymm14
	vpaddd ymm3, ymm3, ymm7
	vpxor ymm11, ymm11, ymm3
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm11, ymm11, ymm14
	vpaddd ymm13, ymm13, ymm11
	vpxor ymm7, ymm7, ymm13
	vpslld ymm14, ymm7, 7
	vpsrld ymm7, ymm7, 25
	vpor ymm7, ymm7, ymm14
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
	vpshufb ymm11, ymm11, ymm15
	vpaddd ymm12, ymm12, ymm11
	vpxor ymm5, ymm5, ymm12
	vpslld ymm14, ymm5, 12
	vpsrld ymm5, ymm5, 20
	vpor ymm5, ymm5, ymm14
	vpaddd ymm0, ymm0, ymm5
	vpxor ymm11, ymm11, ymm0
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm11, ymm11, ymm14
	vpaddd ymm12, ymm12, ymm11
	vpxor ymm5, ymm5, ymm12
	vpslld ymm14, ymm5, 7
	vpsrld ymm5, ymm5, 25
	vpor ymm5, ymm5, ymm14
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
	vpshufb ymm8, ymm8, ymm15
	vpaddd ymm13, ymm13, ymm8
	vpxor ymm6, ymm6, ymm13
	vpslld ymm14, ymm6, 12
	vpsrld ymm6, ymm6, 20
	vpor ymm6, ymm6, ymm14
	vpaddd ymm1, ymm1, ymm6
	vpxor ymm8, ymm8, ymm1
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm8, ymm8, ymm14
	vpaddd ymm13, ymm13, ymm8
	vpxor ymm6, ymm6, ymm13
	vpslld ymm14, ymm6, 7
	vpsrld ymm6, ymm6, 25
	vpor ymm6, ymm6, ymm14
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
	vmovdqu YMMWORD PTR [rcx+64], ymm12
	vmovdqu YMMWORD PTR [rcx+96], ymm13
	vmovdqu ymm12, YMMWORD PTR [rcx]
	vmovdqu ymm13, YMMWORD PTR [rcx+32]
	vpaddd ymm2, ymm2, ymm7
	vpxor ymm9, ymm9, ymm2
	vpshufb ymm9, ymm9, ymm15
	vpaddd ymm12, ymm12, ymm9
	vpxor ymm7, ymm7, ymm12
	vpslld ymm14, ymm7, 12
	vpsrld ymm7, ymm7, 20
	vpor ymm7, ymm7, ymm14
	vpaddd ymm2, ymm2, ymm7
	vpxor ymm9, ymm9, ymm2
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm9, ymm9, ymm14
	vpaddd ymm12, ymm12, ymm9
	vpxor ymm7, ymm7, ymm12
	vpslld ymm14, ymm7, 7
	vpsrld ymm7, ymm7, 25
	vpor ymm7, ymm7, ymm14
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
	vpshufb ymm10, ymm10, ymm15
	vpaddd ymm13, ymm13, ymm10
	vpxor ymm4, ymm4, ymm13
	vpslld ymm14, ymm4, 12
	vpsrld ymm4, ymm4, 20
	vpor ymm4, ymm4, ymm14
	vpaddd ymm3, ymm3, ymm4
	vpxor ymm10, ymm10, ymm3
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm10, ymm10, ymm14
	vpaddd ymm13, ymm13, ymm10
	vpxor ymm4, ymm4, ymm13
	vpslld ymm14, ymm4, 7
	vpsrld ymm4, ymm4, 25
	vpor ymm4, ymm4, ymm14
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
