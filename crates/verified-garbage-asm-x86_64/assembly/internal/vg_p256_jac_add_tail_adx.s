// The functions of `src/internal/vg_p256_jac_add_tail_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_jac_add_tail_adx:
	mov rdx, QWORD PTR [rdi+896]
	or rdx, QWORD PTR [rdi+904]
	or rdx, QWORD PTR [rdi+912]
	or rdx, QWORD PTR [rdi+920]
	test rdx, rdx
	je 20f
	mov r15d, 896
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r14
	mov QWORD PTR [rdi+824], r15
	mov rdx, r12
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+896]
	mulx r10, rax, QWORD PTR [rdi+904]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+912]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+920]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, r13
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+896]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+904]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+912]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+920]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, r14
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+896]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+904]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+912]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+920]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, r15
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+896]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+904]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+912]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+920]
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
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r14
	mov QWORD PTR [rdi+856], r15
	movabs r15, 3710851744544
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	mov QWORD PTR [rdi+888], r15
	mov r15d, 960
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	mov QWORD PTR [rdi+632], r15
	mov r8, r12
	mov r9, r13
	mov r10, r14
	mov r11, r15
	sub r8, QWORD PTR [rdi+832]
	sbb r9, QWORD PTR [rdi+840]
	sbb r10, QWORD PTR [rdi+848]
	sbb r11, QWORD PTR [rdi+856]
	sbb rax, rax
	mov ecx, eax
	movabs rdx, -4294967295
	and rdx, rax
	add r8, rax
	adc r9, rcx
	adc r10, 0
	adc r11, rdx
	mov QWORD PTR [rdi+608], r8
	mov QWORD PTR [rdi+616], r9
	mov QWORD PTR [rdi+624], r10
	mov QWORD PTR [rdi+632], r11
	mov r8, r8
	mov r9, r9
	mov r10, r10
	mov r11, r11
	sub r8, QWORD PTR [rdi+864]
	sbb r9, QWORD PTR [rdi+872]
	sbb r10, QWORD PTR [rdi+880]
	sbb r11, QWORD PTR [rdi+888]
	sbb rax, rax
	mov ecx, eax
	movabs rdx, -4294967295
	and rdx, rax
	add r8, rax
	adc r9, rcx
	adc r10, 0
	adc r11, rdx
	mov QWORD PTR [rdi+608], r8
	mov QWORD PTR [rdi+616], r9
	mov QWORD PTR [rdi+624], r10
	mov QWORD PTR [rdi+632], r11
	mov r8, r8
	mov r9, r9
	mov r10, r10
	mov r11, r11
	sub r8, QWORD PTR [rdi+864]
	sbb r9, QWORD PTR [rdi+872]
	sbb r10, QWORD PTR [rdi+880]
	sbb r11, QWORD PTR [rdi+888]
	sbb rax, rax
	mov ecx, eax
	movabs rdx, -4294967295
	and rdx, rax
	add r8, rax
	adc r9, rcx
	adc r10, 0
	adc r11, rdx
	mov QWORD PTR [rdi+608], r8
	mov QWORD PTR [rdi+616], r9
	mov QWORD PTR [rdi+624], r10
	mov QWORD PTR [rdi+632], r11
	mov r14d, 864
	mov r15d, 608
	mov r13d, 640
	call {vg_p256_sub_at_adx}
	movabs r15, 4123168604800
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+640], r12
	mov QWORD PTR [rdi+648], r13
	mov QWORD PTR [rdi+656], r14
	mov QWORD PTR [rdi+664], r15
	movabs r15, 3985729651520
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r14
	mov QWORD PTR [rdi+952], r15
	mov r14d, 640
	mov r15d, 928
	mov r13d, 640
	call {vg_p256_sub_at_adx}
	movabs r15, 2886218023808
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r14
	mov QWORD PTR [rdi+696], r15
	jmp 21f
20:
	mov rdx, QWORD PTR [rdi+960]
	or rdx, QWORD PTR [rdi+968]
	or rdx, QWORD PTR [rdi+976]
	or rdx, QWORD PTR [rdi+984]
	test rdx, rdx
	je 22f
	xor eax, eax
	mov QWORD PTR [rdi+608], rax
	mov QWORD PTR [rdi+616], rax
	mov QWORD PTR [rdi+624], rax
	mov QWORD PTR [rdi+632], rax
	mov eax, 1
	mov QWORD PTR [rdi+640], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+648], rax
	mov rax, -1
	mov QWORD PTR [rdi+656], rax
	mov eax, -2
	mov QWORD PTR [rdi+664], rax
	xor eax, eax
	mov QWORD PTR [rdi+672], rax
	mov QWORD PTR [rdi+680], rax
	mov QWORD PTR [rdi+688], rax
	mov QWORD PTR [rdi+696], rax
	jmp 23f
22:
	mov r14, 576
	mov r15, 576
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r8
	mov QWORD PTR [rdi+824], r9
	mov r14, 544
	mov r15, 544
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	mov r14d, 832
	mov r15d, 832
	mov r13d, 832
	call {vg_p256_add_at}
	mov r14, 512
	mov r15, 832
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov r14d, 512
	mov r15d, 800
	mov r13d, 896
	call {vg_p256_sub_at}
	mov r14d, 512
	mov r15d, 800
	mov r13d, 608
	call {vg_p256_add_at}
	mov r14, 896
	mov r15, 608
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	mov r14d, 896
	mov r15d, 896
	mov r13d, 608
	call {vg_p256_add_at}
	mov r14d, 608
	mov r15d, 896
	mov r13d, 896
	call {vg_p256_add_at}
	mov r14d, 864
	mov r15d, 864
	mov r13d, 864
	call {vg_p256_add_at}
	mov r14, 544
	mov r15, 576
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r8
	mov QWORD PTR [rdi+696], r9
	mov r14d, 672
	mov r15d, 672
	mov r13d, 672
	call {vg_p256_add_at}
	mov r14, 896
	mov r15, 896
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r8
	mov QWORD PTR [rdi+632], r9
	mov r14d, 608
	mov r15d, 864
	mov r13d, 608
	call {vg_p256_sub_at}
	mov r14d, 608
	mov r15d, 864
	mov r13d, 608
	call {vg_p256_sub_at}
	mov r14d, 864
	mov r15d, 608
	mov r13d, 640
	call {vg_p256_sub_at}
	mov r14, 896
	mov r15, 640
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+640], r12
	mov QWORD PTR [rdi+648], r13
	mov QWORD PTR [rdi+656], r8
	mov QWORD PTR [rdi+664], r9
	mov r14, 832
	mov r15, 832
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	mov r14d, 832
	mov r15d, 832
	mov r13d, 832
	call {vg_p256_add_at}
	mov r14d, 640
	mov r15d, 832
	mov r13d, 640
	call {vg_p256_sub_at}
23:
21:
	ret
	.p2align 6
