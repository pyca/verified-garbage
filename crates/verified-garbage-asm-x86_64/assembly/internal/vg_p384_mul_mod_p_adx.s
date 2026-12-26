// The functions of `src/internal/vg_p384_mul_mod_p_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_mod_p_adx:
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
	mov rdx, QWORD PTR [rbx]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+4048]
	mulx r10, rax, QWORD PTR [rdi+4056]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+4064]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+4072]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+4080]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+4088]
	adcx r13, rax
	adcx r14, rsi
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor esi, esi
	add rax, r8
	adc rcx, rdx
	adc rsi, rsi
	sub r9, rax
	sbb r10, rcx
	sbb r11, rsi
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rbx+8]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r14, rax
	adcx r15, rcx
	adox r15, rsi
	adcx r8, rsi
	adox r8, rsi
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor esi, esi
	add rax, r9
	adc rcx, rdx
	adc rsi, rsi
	sub r10, rax
	sbb r11, rcx
	sbb r12, rsi
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rbx+16]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r15, rax
	adcx r8, rcx
	adox r8, rsi
	adcx r9, rsi
	adox r9, rsi
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor esi, esi
	add rax, r10
	adc rcx, rdx
	adc rsi, rsi
	sub r11, rax
	sbb r12, rcx
	sbb r13, rsi
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rbx+24]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r8, rax
	adcx r9, rcx
	adox r9, rsi
	adcx r10, rsi
	adox r10, rsi
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor esi, esi
	add rax, r11
	adc rcx, rdx
	adc rsi, rsi
	sub r12, rax
	sbb r13, rcx
	sbb r14, rsi
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rbx+32]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r9, rax
	adcx r10, rcx
	adox r10, rsi
	adcx r11, rsi
	adox r11, rsi
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor esi, esi
	add rax, r12
	adc rcx, rdx
	adc rsi, rsi
	sub r13, rax
	sbb r14, rcx
	sbb r15, rsi
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rbx+40]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r10, rax
	adcx r11, rcx
	adox r11, rsi
	adcx r12, rsi
	adox r12, rsi
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor esi, esi
	add rax, r13
	adc rcx, rdx
	adc rsi, rsi
	sub r14, rax
	sbb r15, rcx
	sbb r8, rsi
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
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
	mov rdx, QWORD PTR [rbx]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rbx+8]
	mulx r10, rax, QWORD PTR [rbx+16]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rbx+24]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rbx+32]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rbx+40]
	adcx r12, rax
	adcx r13, rsi
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rdx, QWORD PTR [rbx+8]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rbx+40]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rbx+16]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rbx+40]
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov rdx, QWORD PTR [rbx+24]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r14, rax
	adcx r15, rcx
	mulx r8, rax, QWORD PTR [rbx+40]
	adox r15, rax
	adcx r8, rsi
	adox r8, rsi
	mov rdx, QWORD PTR [rbx+32]
	xor esi, esi
	mulx r9, rax, QWORD PTR [rbx+40]
	adox r8, rax
	adcx r9, rsi
	adox r9, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rbx]
	mulx rcx, rax, rdx
	adcx rsi, rsi
	adox rsi, rax
	mov QWORD PTR [rdi+4048], rsi
	mov rdx, QWORD PTR [rdi+4056]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4056], rdx
	mov rdx, QWORD PTR [rbx+8]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4064]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4064], rdx
	adcx r10, r10
	adox r10, rcx
	mov rdx, QWORD PTR [rbx+16]
	mulx rcx, rax, rdx
	adcx r11, r11
	adox r11, rax
	adcx r12, r12
	adox r12, rcx
	mov rdx, QWORD PTR [rbx+24]
	mulx rcx, rax, rdx
	adcx r13, r13
	adox r13, rax
	adcx r14, r14
	adox r14, rcx
	mov rdx, QWORD PTR [rbx+32]
	mulx rcx, rax, rdx
	adcx r15, r15
	adox r15, rax
	adcx r8, r8
	adox r8, rcx
	mov rdx, QWORD PTR [rbx+40]
	mulx rcx, rax, rdx
	adcx r9, r9
	adox r9, rax
	mov edx, 0
	adcx rcx, rdx
	adox rcx, rdx
	mov QWORD PTR [rbx], r13
	mov QWORD PTR [rbx+8], r14
	mov QWORD PTR [rbx+16], r15
	mov QWORD PTR [rbx+24], r8
	mov QWORD PTR [rbx+32], r9
	mov QWORD PTR [rbx+40], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor esi, esi
	add rax, r13
	adc rcx, rdx
	adc rsi, rsi
	sub r14, rax
	sbb r15, rcx
	sbb r10, rsi
	sbb r11, 0
	sbb r12, 0
	mov r13, rdx
	sbb r13, 0
	movabs rdx, 4294967297
	imul rdx, r14
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r14, rcx
	xor esi, esi
	add rax, r14
	adc rcx, rdx
	adc rsi, rsi
	sub r15, rax
	sbb r10, rcx
	sbb r11, rsi
	sbb r12, 0
	sbb r13, 0
	mov r14, rdx
	sbb r14, 0
	movabs rdx, 4294967297
	imul rdx, r15
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r15, rcx
	xor esi, esi
	add rax, r15
	adc rcx, rdx
	adc rsi, rsi
	sub r10, rax
	sbb r11, rcx
	sbb r12, rsi
	sbb r13, 0
	sbb r14, 0
	mov r15, rdx
	sbb r15, 0
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor esi, esi
	add rax, r10
	adc rcx, rdx
	adc rsi, rsi
	sub r11, rax
	sbb r12, rcx
	sbb r13, rsi
	sbb r14, 0
	sbb r15, 0
	mov r10, rdx
	sbb r10, 0
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor esi, esi
	add rax, r11
	adc rcx, rdx
	adc rsi, rsi
	sub r12, rax
	sbb r13, rcx
	sbb r14, rsi
	sbb r15, 0
	sbb r10, 0
	mov r11, rdx
	sbb r11, 0
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor esi, esi
	add rax, r12
	adc rcx, rdx
	adc rsi, rsi
	sub r13, rax
	sbb r14, rcx
	sbb r15, rsi
	sbb r10, 0
	sbb r11, 0
	mov r12, rdx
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
