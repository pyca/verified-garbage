// The functions of `src/internal/vg_gf25519_mul2_at_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf25519_mul2_at_adx:
	mov edx, ebx
	mov rdx, QWORD PTR [rdi+rdx*1]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+r15*1]
	mulx r10, rax, QWORD PTR [rdi+r15*1+8]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+r15*1+16]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+r15*1+24]
	adcx r11, rax
	adcx r12, rsi
	mov edx, ebx
	mov rdx, QWORD PTR [rdi+rdx*1+8]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+r15*1]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+r15*1+8]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+r15*1+16]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+r15*1+24]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov edx, ebx
	mov rdx, QWORD PTR [rdi+rdx*1+16]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+r15*1]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+r15*1+8]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+r15*1+16]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+r15*1+24]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov edx, ebx
	mov rdx, QWORD PTR [rdi+rdx*1+24]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+r15*1]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+r15*1+8]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+r15*1+16]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+r15*1+24]
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov edx, 38
	xor esi, esi
	mulx rcx, rax, r12
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, r13
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, r14
	adox r10, rax
	adcx r11, rcx
	mulx r12, rax, r15
	adox r11, rax
	adcx r12, rsi
	adox r12, rsi
	add r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	mulx rcx, rax, r12
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	sbb rax, rax
	and rax, 38
	add r8, rax
	bswap rbx
	mov ebx, ebx
	mov QWORD PTR [rdi+rbx*1], r8
	mov QWORD PTR [rdi+rbx*1+8], r9
	mov QWORD PTR [rdi+rbx*1+16], r10
	mov QWORD PTR [rdi+rbx*1+24], r11
	ret
	.p2align 6
