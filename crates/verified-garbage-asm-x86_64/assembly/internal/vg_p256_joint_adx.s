// The functions of `src/internal/vg_p256_joint_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_joint_adx:
	mov r14d, 2752
	mov r15d, 1280
	call {vg_p256_copy}
	mov r14d, 2784
	mov r15d, 1440
	call {vg_p256_copy}
	mov r14d, 2816
	mov r15d, 224
	call {vg_p256_copy}
	mov ebx, 1
	mov r15d, 1280
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r14
	mov QWORD PTR [rdi+824], r15
	mov r15d, 1440
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r14
	mov QWORD PTR [rdi+856], r15
	mov r15d, 832
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+544], r12
	mov QWORD PTR [rdi+552], r13
	mov QWORD PTR [rdi+560], r14
	mov QWORD PTR [rdi+568], r15
	movabs r15, 5497558139712
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+512], r12
	mov QWORD PTR [rdi+520], r13
	mov QWORD PTR [rdi+528], r14
	mov QWORD PTR [rdi+536], r15
	mov r14d, 512
	mov r15d, 512
	mov r13d, 512
	call {vg_p256_add_at}
	mov r14d, 512
	mov r15d, 512
	mov r13d, 512
	call {vg_p256_add_at}
	mov r14d, 800
	mov r15d, 224
	mov r13d, 864
	call {vg_p256_sub_at_adx}
	mov r14d, 864
	mov r15d, 864
	mov r13d, 896
	call {vg_p256_add_at}
	mov r14d, 896
	mov r15d, 864
	mov r13d, 864
	call {vg_p256_add_at}
	mov r15d, 864
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+704], r12
	mov QWORD PTR [rdi+712], r13
	mov QWORD PTR [rdi+720], r14
	mov QWORD PTR [rdi+728], r15
	mov r14d, 704
	mov r15d, 512
	mov r13d, 704
	call {vg_p256_sub_at_adx}
	mov r14d, 704
	mov r15d, 512
	mov r13d, 704
	call {vg_p256_sub_at_adx}
	mov r14d, 512
	mov r15d, 704
	mov r13d, 896
	call {vg_p256_sub_at_adx}
	movabs r15, 3710851744640
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+736], r12
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov QWORD PTR [rdi+760], r15
	mov r14d, 544
	mov r15d, 544
	mov r13d, 544
	call {vg_p256_add_at}
	mov r14d, 544
	mov r15d, 544
	mov r13d, 544
	call {vg_p256_add_at}
	mov r14d, 544
	mov r15d, 544
	mov r13d, 544
	call {vg_p256_add_at}
	mov r14d, 736
	mov r15d, 544
	mov r13d, 736
	call {vg_p256_sub_at_adx}
	mov r14d, 1440
	mov r15d, 1440
	mov r13d, 576
	call {vg_p256_add_at}
20:
	mov r14d, 704
	mov r15d, 512
	mov r13d, 800
	call {vg_p256_sub_at_adx}
	mov r15d, 800
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r14
	mov QWORD PTR [rdi+856], r15
	movabs r15, 2473901163296
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+576], r12
	mov QWORD PTR [rdi+584], r13
	mov QWORD PTR [rdi+592], r14
	mov QWORD PTR [rdi+600], r15
	movabs r15, 3023656977216
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+704], r12
	mov QWORD PTR [rdi+712], r13
	mov QWORD PTR [rdi+720], r14
	mov QWORD PTR [rdi+728], r15
	movabs r15, 2199023256384
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r14
	mov QWORD PTR [rdi+920], r15
	mov r14d, 736
	mov r15d, 544
	mov r13d, 928
	call {vg_p256_sub_at_adx}
	mov r15d, 928
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov r14d, 704
	mov r15d, 896
	mov r13d, 864
	call {vg_p256_sub_at_adx}
	movabs r15, 3161095930720
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+736], r12
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov QWORD PTR [rdi+760], r15
	mov r14d, 960
	mov r15d, 704
	mov r13d, 512
	call {vg_p256_sub_at_adx}
	mov r14d, 512
	mov r15d, 896
	mov r13d, 512
	call {vg_p256_sub_at_adx}
	mov r14d, 704
	mov r15d, 512
	mov r13d, 544
	call {vg_p256_sub_at_adx}
	movabs r15, 3985729651232
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+544], r12
	mov QWORD PTR [rdi+552], r13
	mov QWORD PTR [rdi+560], r14
	mov QWORD PTR [rdi+568], r15
	mov r14d, 544
	mov r15d, 736
	mov r13d, 544
	call {vg_p256_sub_at_adx}
	mov rax, rbx
	mov ecx, 96
	mul rcx
	mov rdx, rdi
	add rdx, 2752
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+512]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+528]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+544]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+560]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+576]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+592]
	movdqu XMMWORD PTR [rdx+80], xmm5
	add rbx, 1
	cmp rbx, 8
	jb 20b
	mov r14d, 3520
	mov r15d, 704
	call {vg_p256_copy}
	mov r14d, 3552
	mov r15d, 736
	call {vg_p256_copy}
	mov r14d, 3584
	mov r15d, 576
	call {vg_p256_copy}
	xor ebx, ebx
21:
	mov rax, rbx
	mov ecx, 96
	mul rcx
	mov rdx, rdi
	add rdx, 2752
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+768], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+784], xmm1
	mov r15d, 768
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+704], r12
	mov QWORD PTR [rdi+712], r13
	mov QWORD PTR [rdi+720], r14
	mov QWORD PTR [rdi+728], r15
	mov rdx, r12
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+768]
	mulx r10, rax, QWORD PTR [rdi+776]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+784]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+792]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, r13
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+768]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+776]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+784]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+792]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, r14
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+768]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+776]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+784]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+792]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, r15
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+768]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+776]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+784]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+792]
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
	mov QWORD PTR [rdi+736], r12
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov QWORD PTR [rdi+760], r15
	mov rax, rbx
	mov ecx, 64
	mul rcx
	mov rdx, rdi
	add rdx, 5920
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+704]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+720]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+736]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+752]
	movdqu XMMWORD PTR [rdx+48], xmm3
	add rbx, 1
	cmp rbx, 8
	jb 21b
	xor eax, eax
	mov QWORD PTR [rdi+512], rax
	mov QWORD PTR [rdi+520], rax
	mov QWORD PTR [rdi+528], rax
	mov QWORD PTR [rdi+536], rax
	mov eax, 1
	mov QWORD PTR [rdi+544], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+552], rax
	mov rax, -1
	mov QWORD PTR [rdi+560], rax
	mov eax, -2
	mov QWORD PTR [rdi+568], rax
	xor eax, eax
	mov QWORD PTR [rdi+576], rax
	mov QWORD PTR [rdi+584], rax
	mov QWORD PTR [rdi+592], rax
	mov QWORD PTR [rdi+600], rax
	mov ebx, 257
22:
	sub rbx, 1
	cmp rbx, 256
	je 23f
	call {vg_p256_double_half_adx}
23:
	movzx r8d, BYTE PTR [rdi+rbx*1+2400]
	test r8, r8
	je 24f
	cmp r8, 128
	jb 25f
	mov eax, 256
	sub rax, r8
	mov r8, rax
	mov rax, r8
	sub rax, 1
	shr rax, 1
	mov ecx, 96
	mul rcx
	mov rdx, rdi
	add rdx, 2752
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+704], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+720], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+736], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+752], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+768], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+784], xmm5
	mov rax, r8
	sub rax, 1
	shl rax, 5
	mov rdx, rdi
	add rdx, 5920
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+5056], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+5072], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+5088], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+5104], xmm3
	mov r14d, 160
	mov r15d, 736
	mov r13d, 736
	call {vg_p256_sub_at_adx}
	jmp 26f
25:
	mov rax, r8
	sub rax, 1
	shr rax, 1
	mov ecx, 96
	mul rcx
	mov rdx, rdi
	add rdx, 2752
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+704], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+720], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+736], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+752], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+768], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+784], xmm5
	mov rax, r8
	sub rax, 1
	shl rax, 5
	mov rdx, rdi
	add rdx, 5920
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+5056], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+5072], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+5088], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+5104], xmm3
26:
	mov rdx, QWORD PTR [rdi+576]
	or rdx, QWORD PTR [rdi+584]
	or rdx, QWORD PTR [rdi+592]
	or rdx, QWORD PTR [rdi+600]
	test rdx, rdx
	je 27f
	mov rdx, QWORD PTR [rdi+768]
	or rdx, QWORD PTR [rdi+776]
	or rdx, QWORD PTR [rdi+784]
	or rdx, QWORD PTR [rdi+792]
	test rdx, rdx
	je 29f
	movabs r15, 2473901163264
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r14
	mov QWORD PTR [rdi+696], r15
	mov r15d, 576
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r14
	mov QWORD PTR [rdi+824], r15
	movabs r15, 2199023260608
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	mov QWORD PTR [rdi+888], r15
	movabs r15, 3023656977184
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r14
	mov QWORD PTR [rdi+920], r15
	movabs r15, 2336462214112
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r14
	mov QWORD PTR [rdi+952], r15
	movabs r15, 3161095930432
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov rdx, r12
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+800]
	mulx r10, rax, QWORD PTR [rdi+808]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+816]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+824]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, r13
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+800]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+808]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+816]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+824]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, r14
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+800]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+808]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+816]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+824]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, r15
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+800]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+808]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+816]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+824]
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
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov r14d, 896
	mov r15d, 864
	mov r13d, 896
	call {vg_p256_sub_at_adx}
	mov r14d, 960
	mov r15d, 928
	mov r13d, 960
	call {vg_p256_sub_at_adx}
	call {vg_p256_jac_add_tail_adx}
	jmp 210f
29:
	mov r14d, 608
	mov r15d, 512
	call {vg_p256_copy}
	mov r14d, 640
	mov r15d, 544
	call {vg_p256_copy}
	mov r14d, 672
	mov r15d, 576
	call {vg_p256_copy}
210:
	jmp 28f
27:
	mov r14d, 608
	mov r15d, 704
	call {vg_p256_copy}
	mov r14d, 640
	mov r15d, 736
	call {vg_p256_copy}
	mov r14d, 672
	mov r15d, 768
	call {vg_p256_copy}
28:
	mov r14d, 512
	mov r15d, 608
	call {vg_p256_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p256_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p256_copy}
24:
	movzx r8d, WORD PTR [rdi+rbx*2+5344]
	test r8, r8
	je 211f
	cmp r8, 256
	jb 212f
	mov eax, 65536
	sub rax, r8
	mov r8, rax
	mov rax, r8
	sub rax, 1
	shl rax, 5
	lea rdx, {VG_P256_GTAB}
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+704], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+720], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+736], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+752], xmm3
	mov eax, 1
	mov QWORD PTR [rdi+768], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+776], rax
	mov rax, -1
	mov QWORD PTR [rdi+784], rax
	mov eax, -2
	mov QWORD PTR [rdi+792], rax
	mov r14d, 160
	mov r15d, 736
	mov r13d, 736
	call {vg_p256_sub_at_adx}
	jmp 213f
212:
	mov rax, r8
	sub rax, 1
	shl rax, 5
	lea rdx, {VG_P256_GTAB}
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+704], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+720], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+736], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+752], xmm3
	mov eax, 1
	mov QWORD PTR [rdi+768], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+776], rax
	mov rax, -1
	mov QWORD PTR [rdi+784], rax
	mov eax, -2
	mov QWORD PTR [rdi+792], rax
213:
	mov rdx, QWORD PTR [rdi+576]
	or rdx, QWORD PTR [rdi+584]
	or rdx, QWORD PTR [rdi+592]
	or rdx, QWORD PTR [rdi+600]
	test rdx, rdx
	je 214f
	mov r14d, 864
	mov r15d, 512
	call {vg_p256_copy}
	mov r14d, 928
	mov r15d, 544
	call {vg_p256_copy}
	mov r14d, 672
	mov r15d, 576
	call {vg_p256_copy}
	mov r15d, 576
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r14
	mov QWORD PTR [rdi+824], r15
	movabs r15, 3023656977184
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r14
	mov QWORD PTR [rdi+920], r15
	movabs r15, 3161095930432
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov rdx, r12
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+800]
	mulx r10, rax, QWORD PTR [rdi+808]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+816]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+824]
	adcx r11, rax
	adcx r12, rsi
	mov rdx, r13
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+800]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+808]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+816]
	adox r11, rax
	adcx r12, rcx
	mulx r13, rax, QWORD PTR [rdi+824]
	adox r12, rax
	adcx r13, rsi
	adox r13, rsi
	mov rdx, r14
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+800]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+808]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+816]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rdi+824]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, r15
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+800]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+808]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+816]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rdi+824]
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
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov r14d, 896
	mov r15d, 864
	mov r13d, 896
	call {vg_p256_sub_at_adx}
	mov r14d, 960
	mov r15d, 928
	mov r13d, 960
	call {vg_p256_sub_at_adx}
	call {vg_p256_jac_add_tail_adx}
	jmp 215f
214:
	mov r14d, 608
	mov r15d, 704
	call {vg_p256_copy}
	mov r14d, 640
	mov r15d, 736
	call {vg_p256_copy}
	mov r14d, 672
	mov r15d, 768
	call {vg_p256_copy}
215:
	mov r14d, 512
	mov r15d, 608
	call {vg_p256_copy}
	mov r14d, 544
	mov r15d, 640
	call {vg_p256_copy}
	mov r14d, 576
	mov r15d, 672
	call {vg_p256_copy}
211:
	test rbx, rbx
	jne 22b
	ret
	.p2align 6
