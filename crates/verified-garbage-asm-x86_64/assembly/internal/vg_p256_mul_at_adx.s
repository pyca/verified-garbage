// The functions of `src/internal/vg_p256_mul_at_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_mul_at_adx:
	rorx rdx, r15, 32
	mov edx, edx
	mov rdx, QWORD PTR [rdi+rdx*1]
	xor esi, esi
	mov r9d, r15d
	mulx r9, r8, QWORD PTR [rdi+r9*1]
	mov r10d, r15d
	mulx r10, rax, QWORD PTR [rdi+r10*1+8]
	adcx r9, rax
	mov r11d, r15d
	mulx r11, rax, QWORD PTR [rdi+r11*1+16]
	adcx r10, rax
	mov r12d, r15d
	mulx r12, rax, QWORD PTR [rdi+r12*1+24]
	adcx r11, rax
	adcx r12, rsi
	rorx rdx, r15, 32
	mov edx, edx
	mov rdx, QWORD PTR [rdi+rdx*1+8]
	xor esi, esi
	mov ecx, r15d
	mulx rcx, rax, QWORD PTR [rdi+rcx*1]
	adox r9, rax
	adcx r10, rcx
	mov ecx, r15d
	mulx rcx, rax, QWORD PTR [rdi+rcx*1+8]
	adox r10, rax
	adcx r11, rcx
	mov ecx, r15d
	mulx rcx, rax, QWORD PTR [rdi+rcx*1+16]
	adox r11, rax
	adcx r12, rcx
	mov r13d, r15d
	mulx r13, rax, QWORD PTR [rdi+r13*1+24]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	rorx rdx, r15, 32
	mov edx, edx
	mov rdx, QWORD PTR [rdi+rdx*1+16]
	xor esi, esi
	mov ecx, r15d
	mulx rcx, rax, QWORD PTR [rdi+rcx*1]
	adox r10, rax
	adcx r11, rcx
	mov ecx, r15d
	mulx rcx, rax, QWORD PTR [rdi+rcx*1+8]
	adox r11, rax
	adcx r12, rcx
	mov ecx, r15d
	mulx rcx, rax, QWORD PTR [rdi+rcx*1+16]
	adox r12, rax
	adcx r13, rcx
	mov r14d, r15d
	mulx r14, rax, QWORD PTR [rdi+r14*1+24]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	rorx rdx, r15, 32
	mov edx, edx
	mov rdx, QWORD PTR [rdi+rdx*1+24]
	xor esi, esi
	mov ecx, r15d
	mulx rcx, rax, QWORD PTR [rdi+rcx*1]
	adox r11, rax
	adcx r12, rcx
	mov ecx, r15d
	mulx rcx, rax, QWORD PTR [rdi+rcx*1+8]
	adox r12, rax
	adcx r13, rcx
	mov ecx, r15d
	mulx rcx, rax, QWORD PTR [rdi+rcx*1+16]
	adox r13, rax
	adcx r14, rcx
	mov r15d, r15d
	mulx r15, rax, QWORD PTR [rdi+r15*1+24]
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov rdx, r8
	mov rax, r8
	shl rax, 32
	mov rsi, r8
	shr rsi, 32
	movabs rcx, -4294967295
	mulx r8, rcx, rcx
	add r9, rax
	adc r10, rsi
	adc r11, rcx
	adc r8, 0
	mov rdx, r9
	mov rax, r9
	shl rax, 32
	mov rsi, r9
	shr rsi, 32
	movabs rcx, -4294967295
	mulx r9, rcx, rcx
	add r10, rax
	adc r11, rsi
	adc r8, rcx
	adc r9, 0
	mov rdx, r10
	mov rax, r10
	shl rax, 32
	mov rsi, r10
	shr rsi, 32
	movabs rcx, -4294967295
	mulx r10, rcx, rcx
	add r11, rax
	adc r8, rsi
	adc r9, rcx
	adc r10, 0
	mov rdx, r11
	mov rax, r11
	shl rax, 32
	mov rsi, r11
	shr rsi, 32
	movabs rcx, -4294967295
	mulx r11, rcx, rcx
	add r8, rax
	adc r9, rsi
	adc r10, rcx
	adc r11, 0
	add r12, r8
	adc r13, r9
	adc r14, r10
	adc r15, r11
	mov r8d, 0
	adc r8, 0
	mov rax, r12
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r14
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r15
	sbb rsi, QWORD PTR [rdi+88]
	sbb r8, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r14, rdx
	cmovae r15, rsi
	ret
	.p2align 6
