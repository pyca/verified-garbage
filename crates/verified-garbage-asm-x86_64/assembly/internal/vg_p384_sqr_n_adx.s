// The functions of `src/internal/vg_p384_sqr_n_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sqr_n_adx:
20:
	mov rdx, QWORD PTR [rdi+1312]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+1320]
	mulx r10, rax, QWORD PTR [rdi+1328]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+1336]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+1344]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+1352]
	adcx r12, rax
	adcx r13, rsi
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rdx, QWORD PTR [rdi+1320]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+1328]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+1352]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rdi+1328]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+1336]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+1352]
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov rdx, QWORD PTR [rdi+1336]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+1344]
	adox r14, rax
	adcx r15, rcx
	mulx r8, rax, QWORD PTR [rdi+1352]
	adox r15, rax
	adcx r8, rsi
	adox r8, rsi
	mov rdx, QWORD PTR [rdi+1344]
	xor esi, esi
	mulx r9, rax, QWORD PTR [rdi+1352]
	adox r8, rax
	adcx r9, rsi
	adox r9, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rdi+1312]
	mulx rcx, rax, rdx
	adcx rsi, rsi
	adox rsi, rax
	mov QWORD PTR [rdi+4048], rsi
	mov rdx, QWORD PTR [rdi+4056]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4056], rdx
	mov rdx, QWORD PTR [rdi+1320]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4064]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4064], rdx
	adcx r10, r10
	adox r10, rcx
	mov rdx, QWORD PTR [rdi+1328]
	mulx rcx, rax, rdx
	adcx r11, r11
	adox r11, rax
	adcx r12, r12
	adox r12, rcx
	mov rdx, QWORD PTR [rdi+1336]
	mulx rcx, rax, rdx
	adcx r13, r13
	adox r13, rax
	adcx r14, r14
	adox r14, rcx
	mov rdx, QWORD PTR [rdi+1344]
	mulx rcx, rax, rdx
	adcx r15, r15
	adox r15, rax
	adcx r8, r8
	adox r8, rcx
	mov rdx, QWORD PTR [rdi+1352]
	mulx rcx, rax, rdx
	adcx r9, r9
	adox r9, rax
	mov edx, 0
	adcx rcx, rdx
	adox rcx, rdx
	mov QWORD PTR [rdi+1312], r13
	mov QWORD PTR [rdi+1320], r14
	mov QWORD PTR [rdi+1328], r15
	mov QWORD PTR [rdi+1336], r8
	mov QWORD PTR [rdi+1344], r9
	mov QWORD PTR [rdi+1352], rcx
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
