.intel_syntax noprefix
.text

.p2align 6

q_vg_p521_mul_mod_p_adx:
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
	mov rax, QWORD PTR [rbx]
	mov QWORD PTR [rdi+4024], rax
	mov rax, QWORD PTR [rbx+8]
	mov QWORD PTR [rdi+4032], rax
	mov rax, QWORD PTR [rbx+16]
	mov QWORD PTR [rdi+4040], rax
	mov rax, QWORD PTR [rbx+24]
	mov QWORD PTR [rdi+4048], rax
	mov rax, QWORD PTR [rbx+32]
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rbx+40]
	mov QWORD PTR [rdi+4064], rax
	mov rax, QWORD PTR [rbx+48]
	mov QWORD PTR [rdi+4072], rax
	mov rax, QWORD PTR [rbx+56]
	mov QWORD PTR [rdi+4080], rax
	mov rax, QWORD PTR [rbx+64]
	mov QWORD PTR [rdi+4088], rax
	mov rbx, rcx
	mov rdx, QWORD PTR [rdi+4024]
	xor eax, eax
	mulx r8, rax, QWORD PTR [rbx]
	mov QWORD PTR [rdi+4024], rax
	mulx r9, rax, QWORD PTR [rbx+8]
	adcx r8, rax
	mulx r10, rax, QWORD PTR [rbx+16]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rbx+24]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rbx+32]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rbx+40]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rbx+48]
	adcx r13, rax
	mulx r15, rax, QWORD PTR [rbx+56]
	adcx r14, rax
	mulx rsi, rax, QWORD PTR [rbx+64]
	adcx r15, rax
	adc rsi, 0
	mov rdx, QWORD PTR [rdi+4032]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx]
	adox r8, rax
	adcx r9, rcx
	mov QWORD PTR [rdi+4032], r8
	mov r8d, 0
	mulx rcx, rax, QWORD PTR [rbx+8]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r15, rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox rsi, rax
	adcx r8, rcx
	mov eax, 0
	adox r8, rax
	mov rdx, QWORD PTR [rdi+4040]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx]
	adox r9, rax
	adcx r10, rcx
	mov QWORD PTR [rdi+4040], r9
	mov r9d, 0
	mulx rcx, rax, QWORD PTR [rbx+8]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r15, rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r8, rax
	adcx r9, rcx
	mov eax, 0
	adox r9, rax
	mov rdx, QWORD PTR [rdi+4048]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx]
	adox r10, rax
	adcx r11, rcx
	mov QWORD PTR [rdi+4048], r10
	mov r10d, 0
	mulx rcx, rax, QWORD PTR [rbx+8]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox r15, rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r9, rax
	adcx r10, rcx
	mov eax, 0
	adox r10, rax
	mov rdx, QWORD PTR [rdi+4056]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx]
	adox r11, rax
	adcx r12, rcx
	mov QWORD PTR [rdi+4056], r11
	mov r11d, 0
	mulx rcx, rax, QWORD PTR [rbx+8]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r15, rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r10, rax
	adcx r11, rcx
	mov eax, 0
	adox r11, rax
	mov rdx, QWORD PTR [rdi+4064]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx]
	adox r12, rax
	adcx r13, rcx
	mov QWORD PTR [rdi+4064], r12
	mov r12d, 0
	mulx rcx, rax, QWORD PTR [rbx+8]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r15, rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r11, rax
	adcx r12, rcx
	mov eax, 0
	adox r12, rax
	mov rdx, QWORD PTR [rdi+4072]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx]
	adox r13, rax
	adcx r14, rcx
	mov QWORD PTR [rdi+4072], r13
	mov r13d, 0
	mulx rcx, rax, QWORD PTR [rbx+8]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox r15, rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r12, rax
	adcx r13, rcx
	mov eax, 0
	adox r13, rax
	mov rdx, QWORD PTR [rdi+4080]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx]
	adox r14, rax
	adcx r15, rcx
	mov QWORD PTR [rdi+4080], r14
	mov r14d, 0
	mulx rcx, rax, QWORD PTR [rbx+8]
	adox r15, rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r13, rax
	adcx r14, rcx
	mov eax, 0
	adox r14, rax
	mov rdx, QWORD PTR [rdi+4088]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx]
	adox r15, rax
	adcx rsi, rcx
	mov QWORD PTR [rdi+4088], r15
	mov r15d, 0
	mulx rcx, rax, QWORD PTR [rbx+8]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r14, rax
	adcx r15, rcx
	mov eax, 0
	adox r15, rax
	mov edx, 512
	xor eax, eax
	cmp rax, -1
	mulx rcx, rax, QWORD PTR [rdi+4024]
	adox rax, QWORD PTR [rdi+4088]
	mov QWORD PTR [rdi+4088], rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rdi+4032]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4040]
	adox r8, rax
	adcx r9, rcx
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
	mov eax, 0
	adox r15, rax
	jmp 21f
20:
	xor eax, eax
	mov QWORD PTR [rdi+4024], rax
	mov rdx, QWORD PTR [rbx]
	mulx r9, r8, QWORD PTR [rbx+8]
	mulx r10, rax, QWORD PTR [rbx+16]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rbx+24]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rbx+32]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rbx+40]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rbx+48]
	adcx r13, rax
	mulx r15, rax, QWORD PTR [rbx+56]
	adcx r14, rax
	mulx rsi, rax, QWORD PTR [rbx+64]
	adcx r15, rax
	adc rsi, 0
	mov QWORD PTR [rdi+4032], r8
	xor r8d, r8d
	mov rdx, QWORD PTR [rbx+8]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r15, rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox rsi, rax
	adcx r8, rcx
	mov eax, 0
	adox r8, rax
	mov QWORD PTR [rdi+4040], r9
	xor r9d, r9d
	mov rdx, QWORD PTR [rbx+16]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r15, rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r8, rax
	adcx r9, rcx
	mov eax, 0
	adox r9, rax
	mov QWORD PTR [rdi+4048], r10
	xor r10d, r10d
	mov rdx, QWORD PTR [rbx+24]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox r15, rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r9, rax
	adcx r10, rcx
	mov eax, 0
	adox r10, rax
	mov QWORD PTR [rdi+4056], r11
	xor r11d, r11d
	mov rdx, QWORD PTR [rbx+32]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx+40]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r10, rax
	adcx r11, rcx
	mov eax, 0
	adox r11, rax
	mov QWORD PTR [rdi+4064], r12
	xor r12d, r12d
	mov rdx, QWORD PTR [rbx+40]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx+48]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r11, rax
	adcx r12, rcx
	mov eax, 0
	adox r12, rax
	mov QWORD PTR [rdi+4072], r13
	xor r13d, r13d
	mov rdx, QWORD PTR [rbx+48]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx+56]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r12, rax
	adcx r13, rcx
	mov eax, 0
	adox r13, rax
	mov QWORD PTR [rdi+4080], r14
	xor r14d, r14d
	mov rdx, QWORD PTR [rbx+56]
	xor eax, eax
	mulx rcx, rax, QWORD PTR [rbx+64]
	adox r13, rax
	adcx r14, rcx
	mov eax, 0
	adox r14, rax
	mov QWORD PTR [rdi+4088], r15
	xor r15d, r15d
	xor eax, eax
	mov rdx, QWORD PTR [rbx]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4024]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4024], rdx
	mov rdx, QWORD PTR [rdi+4032]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4032], rdx
	mov rdx, QWORD PTR [rbx+8]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4040]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4040], rdx
	mov rdx, QWORD PTR [rdi+4048]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4048], rdx
	mov rdx, QWORD PTR [rbx+16]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4056]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4056], rdx
	mov rdx, QWORD PTR [rdi+4064]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4064], rdx
	mov rdx, QWORD PTR [rbx+24]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4072]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4072], rdx
	mov rdx, QWORD PTR [rdi+4080]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4080], rdx
	mov rdx, QWORD PTR [rbx+32]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4088]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4088], rdx
	adcx rsi, rsi
	adox rsi, rcx
	mov rdx, QWORD PTR [rbx+40]
	mulx rcx, rax, rdx
	adcx r8, r8
	adox r8, rax
	adcx r9, r9
	adox r9, rcx
	mov rdx, QWORD PTR [rbx+48]
	mulx rcx, rax, rdx
	adcx r10, r10
	adox r10, rax
	adcx r11, r11
	adox r11, rcx
	mov rdx, QWORD PTR [rbx+56]
	mulx rcx, rax, rdx
	adcx r12, r12
	adox r12, rax
	adcx r13, r13
	adox r13, rcx
	mov rdx, QWORD PTR [rbx+64]
	mulx rcx, rax, rdx
	adcx r14, r14
	adox r14, rax
	adcx r15, r15
	adox r15, rcx
	mov edx, 512
	xor eax, eax
	cmp rax, -1
	mulx rcx, rax, QWORD PTR [rdi+4024]
	adox rax, QWORD PTR [rdi+4088]
	mov QWORD PTR [rdi+4088], rax
	adcx rsi, rcx
	mulx rcx, rax, QWORD PTR [rdi+4032]
	adox rsi, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4040]
	adox r8, rax
	adcx r9, rcx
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
	mov eax, 0
	adox r15, rax
21:
	movq rax, xmm5
	add rdi, rax
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rsi, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	movq rax, xmm5
	sub rdi, rax
	movq rbx, xmm0
	movq r12, xmm1
	movq r13, xmm2
	movq r14, xmm3
	movq r15, xmm4
	ret
	.p2align 6


.p2align 6

q_vg_p521_words_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10]
	vpaddq ymm24, ymm7, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10]
	vpaddq ymm23, ymm8, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+32]
	vpaddq ymm22, ymm9, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10]
	vpaddq ymm21, ymm10, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm31, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+64]
	vpandq ymm19, ymm30, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm29, ymm18
	vmovdqu64 ymm17, YMMWORD PTR [r10+64]
	vpandq ymm17, ymm28, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [r10+64]
	vpandq ymm16, ymm27, ymm16
	vmovdqu64 ymm15, YMMWORD PTR [r10+96]
	vpandq ymm15, ymm26, ymm15
	vmovdqu64 ymm14, YMMWORD PTR [r10+64]
	vpandq ymm14, ymm25, ymm14
	vmovdqu64 ymm13, YMMWORD PTR [r10+64]
	vpandq ymm13, ymm24, ymm13
	vmovdqu64 ymm12, YMMWORD PTR [r10+96]
	vpandq ymm12, ymm23, ymm12
	vmovdqu64 ymm11, YMMWORD PTR [r10+64]
	vpandq ymm11, ymm22, ymm11
	vmovdqu64 ymm10, YMMWORD PTR [r10+64]
	vpandq ymm10, ymm21, ymm10
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 47
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 47
	vpsrlq ymm27, ymm27, 47
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 47
	vpsrlq ymm24, ymm24, 47
	vpsrlq ymm23, ymm23, 48
	vpsrlq ymm22, ymm22, 47
	vpsrlq ymm21, ymm21, 47
	vpaddq ymm0, ymm20, ymm21
	vpaddq ymm1, ymm19, ymm31
	vpaddq ymm2, ymm18, ymm30
	vpaddq ymm3, ymm17, ymm29
	vpaddq ymm4, ymm16, ymm28
	vpaddq ymm5, ymm15, ymm27
	vpaddq ymm6, ymm14, ymm26
	vpaddq ymm7, ymm13, ymm25
	vpaddq ymm8, ymm12, ymm24
	vpaddq ymm9, ymm11, ymm23
	vpaddq ymm10, ymm10, ymm22
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vzeroupper
	movq xmm10, rsi
	mov r8, QWORD PTR [rdi+4384]
	mov r9, QWORD PTR [rdi+4448]
	mov r10, r9
	shl r9, 31
	shr r10, 33
	mov r11, QWORD PTR [rdi+4512]
	mov rax, r11
	shl rax, 62
	shr r11, 2
	add r10, rax
	mov r12, QWORD PTR [rdi+4576]
	mov r13, r12
	shl r12, 29
	shr r13, 35
	mov r14, QWORD PTR [rdi+4640]
	mov rax, r14
	shl rax, 59
	shr r14, 5
	add r13, rax
	mov rcx, QWORD PTR [rdi+4704]
	shl rcx, 17
	shr rcx, 17
	mov rbx, rcx
	shl rcx, 26
	shr rbx, 38
	mov QWORD PTR [rdi+1072], r8
	mov QWORD PTR [rdi+1080], r9
	mov QWORD PTR [rdi+1088], r10
	mov QWORD PTR [rdi+1096], r11
	mov QWORD PTR [rdi+1104], r12
	mov QWORD PTR [rdi+1112], r13
	mov QWORD PTR [rdi+1120], r14
	mov QWORD PTR [rdi+1128], rcx
	mov QWORD PTR [rdi+1136], rbx
	mov r8, QWORD PTR [rdi+4416]
	mov r9, r8
	shl r8, 48
	shr r9, 16
	mov rax, QWORD PTR [rdi+4704]
	shr rax, 47
	add r8, rax
	mov r10, QWORD PTR [rdi+4480]
	shl r10, 15
	mov r11, QWORD PTR [rdi+4544]
	mov r12, r11
	shl r11, 45
	shr r12, 19
	mov r13, QWORD PTR [rdi+4608]
	shl r13, 12
	mov r14, QWORD PTR [rdi+4672]
	mov rcx, r14
	shl r14, 43
	shr rcx, 21
	xor ebx, ebx
	mov QWORD PTR [rdi+1992], r8
	mov QWORD PTR [rdi+2000], r9
	mov QWORD PTR [rdi+2008], r10
	mov QWORD PTR [rdi+2016], r11
	mov QWORD PTR [rdi+2024], r12
	mov QWORD PTR [rdi+2032], r13
	mov QWORD PTR [rdi+2040], r14
	mov QWORD PTR [rdi+2048], rcx
	mov QWORD PTR [rdi+2056], rbx
	mov r8, QWORD PTR [rdi+4392]
	mov r9, QWORD PTR [rdi+4456]
	mov r10, r9
	shl r9, 31
	shr r10, 33
	mov r11, QWORD PTR [rdi+4520]
	mov rax, r11
	shl rax, 62
	shr r11, 2
	add r10, rax
	mov r12, QWORD PTR [rdi+4584]
	mov r13, r12
	shl r12, 29
	shr r13, 35
	mov r14, QWORD PTR [rdi+4648]
	mov rax, r14
	shl rax, 59
	shr r14, 5
	add r13, rax
	mov rcx, QWORD PTR [rdi+4712]
	shl rcx, 17
	shr rcx, 17
	mov rbx, rcx
	shl rcx, 26
	shr rbx, 38
	mov QWORD PTR [rdi+1144], r8
	mov QWORD PTR [rdi+1152], r9
	mov QWORD PTR [rdi+1160], r10
	mov QWORD PTR [rdi+1168], r11
	mov QWORD PTR [rdi+1176], r12
	mov QWORD PTR [rdi+1184], r13
	mov QWORD PTR [rdi+1192], r14
	mov QWORD PTR [rdi+1200], rcx
	mov QWORD PTR [rdi+1208], rbx
	mov r8, QWORD PTR [rdi+4424]
	mov r9, r8
	shl r8, 48
	shr r9, 16
	mov rax, QWORD PTR [rdi+4712]
	shr rax, 47
	add r8, rax
	mov r10, QWORD PTR [rdi+4488]
	shl r10, 15
	mov r11, QWORD PTR [rdi+4552]
	mov r12, r11
	shl r11, 45
	shr r12, 19
	mov r13, QWORD PTR [rdi+4616]
	shl r13, 12
	mov r14, QWORD PTR [rdi+4680]
	mov rcx, r14
	shl r14, 43
	shr rcx, 21
	xor ebx, ebx
	mov QWORD PTR [rdi+2064], r8
	mov QWORD PTR [rdi+2072], r9
	mov QWORD PTR [rdi+2080], r10
	mov QWORD PTR [rdi+2088], r11
	mov QWORD PTR [rdi+2096], r12
	mov QWORD PTR [rdi+2104], r13
	mov QWORD PTR [rdi+2112], r14
	mov QWORD PTR [rdi+2120], rcx
	mov QWORD PTR [rdi+2128], rbx
	mov r8, QWORD PTR [rdi+4400]
	mov r9, QWORD PTR [rdi+4464]
	mov r10, r9
	shl r9, 31
	shr r10, 33
	mov r11, QWORD PTR [rdi+4528]
	mov rax, r11
	shl rax, 62
	shr r11, 2
	add r10, rax
	mov r12, QWORD PTR [rdi+4592]
	mov r13, r12
	shl r12, 29
	shr r13, 35
	mov r14, QWORD PTR [rdi+4656]
	mov rax, r14
	shl rax, 59
	shr r14, 5
	add r13, rax
	mov rcx, QWORD PTR [rdi+4720]
	shl rcx, 17
	shr rcx, 17
	mov rbx, rcx
	shl rcx, 26
	shr rbx, 38
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], rcx
	mov QWORD PTR [rdi+1280], rbx
	mov r8, QWORD PTR [rdi+4432]
	mov r9, r8
	shl r8, 48
	shr r9, 16
	mov rax, QWORD PTR [rdi+4720]
	shr rax, 47
	add r8, rax
	mov r10, QWORD PTR [rdi+4496]
	shl r10, 15
	mov r11, QWORD PTR [rdi+4560]
	mov r12, r11
	shl r11, 45
	shr r12, 19
	mov r13, QWORD PTR [rdi+4624]
	shl r13, 12
	mov r14, QWORD PTR [rdi+4688]
	mov rcx, r14
	shl r14, 43
	shr rcx, 21
	xor ebx, ebx
	mov QWORD PTR [rdi+1288], r8
	mov QWORD PTR [rdi+1296], r9
	mov QWORD PTR [rdi+1304], r10
	mov QWORD PTR [rdi+1312], r11
	mov QWORD PTR [rdi+1320], r12
	mov QWORD PTR [rdi+1328], r13
	mov QWORD PTR [rdi+1336], r14
	mov QWORD PTR [rdi+1344], rcx
	mov QWORD PTR [rdi+1352], rbx
	xor eax, eax
	mov QWORD PTR [rdi+2224], rax
	movabs rax, 140737488355328
	mov QWORD PTR [rdi+2232], rax
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	mov QWORD PTR [rdi+2248], rax
	mov QWORD PTR [rdi+2256], rax
	mov QWORD PTR [rdi+2264], rax
	mov QWORD PTR [rdi+2272], rax
	mov QWORD PTR [rdi+2280], rax
	mov QWORD PTR [rdi+2288], rax
	ret
	.p2align 6


.p2align 6

q_vg_p521_carry_r_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm28, YMMWORD PTR [r10+448]
	vmovdqu64 ymm29, YMMWORD PTR [r10+160]
	vpsrlq ymm30, ymm0, 48
	vpandq ymm0, ymm0, ymm28
	vpsrlq ymm31, ymm1, 47
	vpandq ymm1, ymm1, ymm29
	vpaddq ymm1, ymm1, ymm30
	vpsrlq ymm30, ymm2, 48
	vpandq ymm2, ymm2, ymm28
	vpaddq ymm2, ymm2, ymm31
	vpsrlq ymm31, ymm3, 47
	vpandq ymm3, ymm3, ymm29
	vpaddq ymm3, ymm3, ymm30
	vpsrlq ymm30, ymm4, 47
	vpandq ymm4, ymm4, ymm29
	vpaddq ymm4, ymm4, ymm31
	vpsrlq ymm31, ymm5, 48
	vpandq ymm5, ymm5, ymm28
	vpaddq ymm5, ymm5, ymm30
	vpsrlq ymm30, ymm6, 47
	vpandq ymm6, ymm6, ymm29
	vpaddq ymm6, ymm6, ymm31
	vpsrlq ymm31, ymm7, 47
	vpandq ymm7, ymm7, ymm29
	vpaddq ymm7, ymm7, ymm30
	vpsrlq ymm30, ymm8, 48
	vpandq ymm8, ymm8, ymm28
	vpaddq ymm8, ymm8, ymm31
	vpsrlq ymm31, ymm9, 47
	vpandq ymm9, ymm9, ymm29
	vpaddq ymm9, ymm9, ymm30
	vpsrlq ymm30, ymm10, 47
	vpandq ymm10, ymm10, ymm29
	vpaddq ymm10, ymm10, ymm31
	vpaddq ymm0, ymm0, ymm30
	ret
	.p2align 6


.p2align 6

q_vg_p521_mul_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm11, YMMWORD PTR [r9]
	vmovdqu64 ymm12, YMMWORD PTR [r9+32]
	vmovdqu64 ymm13, YMMWORD PTR [r9+64]
	vmovdqu64 ymm14, YMMWORD PTR [r9+96]
	vmovdqu64 ymm15, YMMWORD PTR [r9+128]
	vmovdqu64 ymm16, YMMWORD PTR [r9+160]
	vmovdqu64 ymm17, YMMWORD PTR [r9+192]
	vmovdqu64 ymm18, YMMWORD PTR [r9+224]
	vmovdqu64 ymm19, YMMWORD PTR [r9+256]
	vmovdqu64 ymm20, YMMWORD PTR [r9+288]
	vmovdqu64 ymm21, YMMWORD PTR [r9+320]
	call q_vg_p521_mulk_ifma
	vmovdqu64 YMMWORD PTR [rdx], ymm0
	vmovdqu64 YMMWORD PTR [rdx+32], ymm1
	vmovdqu64 YMMWORD PTR [rdx+64], ymm2
	vmovdqu64 YMMWORD PTR [rdx+96], ymm3
	vmovdqu64 YMMWORD PTR [rdx+128], ymm4
	vmovdqu64 YMMWORD PTR [rdx+160], ymm5
	vmovdqu64 YMMWORD PTR [rdx+192], ymm6
	vmovdqu64 YMMWORD PTR [rdx+224], ymm7
	vmovdqu64 YMMWORD PTR [rdx+256], ymm8
	vmovdqu64 YMMWORD PTR [rdx+288], ymm9
	vmovdqu64 YMMWORD PTR [rdx+320], ymm10
	ret
	.p2align 6


.p2align 6

q_vg_p521_mulk_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm11, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm19, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm16, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpaddq ymm28, ymm13, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+128]
	vpaddq ymm27, ymm21, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+160]
	vpaddq ymm26, ymm18, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+128]
	vpaddq ymm25, ymm15, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+192]
	vpaddq ymm24, ymm12, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+224]
	vpaddq ymm23, ymm20, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+256]
	vpaddq ymm22, ymm17, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10+288]
	vpaddq ymm21, ymm14, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+320]
	vmovdqu64 ymm19, YMMWORD PTR [r10+320]
	vmovdqu64 ymm18, YMMWORD PTR [r10+320]
	vmovdqu64 ymm17, YMMWORD PTR [r10+352]
	vmovdqu64 ymm16, YMMWORD PTR [r10+352]
	vmovdqu64 ymm15, YMMWORD PTR [r10+352]
	vpaddq ymm14, ymm3, ymm3
	vpaddq ymm13, ymm1, ymm1
	vpaddq ymm12, ymm14, ymm13
	vpsubq ymm11, ymm27, ymm21
	vpmadd52luq ymm20, ymm12, ymm11
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm13
	vpxorq ymm13, ymm13, ymm13
	vpmadd52huq ymm13, ymm12, ymm11
	vpmadd52luq ymm19, ymm12, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm12, ymm26
	vpaddq ymm12, ymm9, ymm5
	vmovdqu64 YMMWORD PTR [rdi+4800], ymm3
	vpsubq ymm3, ymm31, ymm28
	vpmadd52luq ymm15, ymm12, ymm3
	vmovdqu64 YMMWORD PTR [rdi+4832], ymm2
	vpxorq ymm2, ymm2, ymm2
	vpmadd52huq ymm2, ymm12, ymm3
	vmovdqu64 YMMWORD PTR [rdi+4864], ymm12
	vpaddq ymm12, ymm6, ymm6
	vmovdqu64 YMMWORD PTR [rdi+4896], ymm6
	vpaddq ymm6, ymm8, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4928], ymm25
	vpsubq ymm25, ymm28, ymm22
	vpmadd52luq ymm19, ymm6, ymm25
	vpmadd52huq ymm21, ymm6, ymm25
	vpmadd52luq ymm18, ymm6, ymm11
	vmovdqu64 YMMWORD PTR [rdi+4960], ymm28
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm6, ymm11
	vpaddq ymm1, ymm1, ymm8
	vpmadd52luq ymm16, ymm1, ymm3
	vmovdqu64 YMMWORD PTR [rdi+4992], ymm6
	vpxorq ymm6, ymm6, ymm6
	vpmadd52huq ymm6, ymm1, ymm3
	vmovdqu64 YMMWORD PTR [rdi+5024], ymm22
	vpsubq ymm22, ymm30, ymm27
	vpmadd52luq ymm15, ymm1, ymm22
	vpmadd52huq ymm2, ymm1, ymm22
	vpaddq ymm9, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+5056], ymm27
	vpaddq ymm27, ymm0, ymm9
	vpmadd52luq ymm20, ymm27, ymm25
	vpmadd52huq ymm13, ymm27, ymm25
	vpmadd52luq ymm19, ymm27, ymm11
	vpmadd52huq ymm21, ymm27, ymm11
	vpmadd52luq ymm18, ymm27, ymm26
	vpmadd52huq ymm28, ymm27, ymm26
	vpaddq ymm27, ymm4, ymm0
	vpmadd52luq ymm17, ymm27, ymm3
	vmovdqu64 YMMWORD PTR [rdi+5088], ymm1
	vpxorq ymm1, ymm1, ymm1
	vpmadd52huq ymm1, ymm27, ymm3
	vpmadd52luq ymm16, ymm27, ymm22
	vpmadd52huq ymm6, ymm27, ymm22
	vpsubq ymm3, ymm29, ymm26
	vpmadd52luq ymm15, ymm27, ymm3
	vpmadd52huq ymm2, ymm27, ymm3
	vpaddq ymm4, ymm4, ymm4
	vmovdqu64 YMMWORD PTR [rdi+5120], ymm27
	vpaddq ymm27, ymm12, ymm4
	vpmadd52luq ymm20, ymm27, ymm26
	vpmadd52huq ymm13, ymm27, ymm26
	vpaddq ymm27, ymm7, ymm14
	vpmadd52luq ymm17, ymm27, ymm22
	vpmadd52huq ymm1, ymm27, ymm22
	vpmadd52luq ymm16, ymm27, ymm3
	vpmadd52huq ymm6, ymm27, ymm3
	vpaddq ymm22, ymm5, ymm14
	vpmadd52luq ymm18, ymm22, ymm25
	vpmadd52huq ymm28, ymm22, ymm25
	vmovdqu64 YMMWORD PTR [rdi+5152], ymm9
	vpaddq ymm9, ymm10, ymm12
	vpmadd52luq ymm17, ymm9, ymm3
	vpmadd52huq ymm1, ymm9, ymm3
	vpsubq ymm3, ymm29, ymm23
	vmovdqu64 YMMWORD PTR [rdi+5184], ymm29
	vpsubq ymm29, ymm3, ymm26
	vmovdqu64 YMMWORD PTR [rdi+5216], ymm26
	vmovdqa64 ymm26, ymm20
	vpmadd52luq ymm26, ymm12, ymm29
	vmovdqu64 YMMWORD PTR [rdi+5248], ymm9
	vmovdqa64 ymm9, ymm13
	vpmadd52huq ymm9, ymm12, ymm29
	vpsubq ymm12, ymm30, ymm24
	vpsubq ymm11, ymm12, ymm11
	vpmadd52luq ymm26, ymm14, ymm11
	vpmadd52huq ymm9, ymm14, ymm11
	vmovdqu64 YMMWORD PTR [rdi+5280], ymm30
	vmovdqa64 ymm30, ymm19
	vpmadd52luq ymm30, ymm14, ymm29
	vmovdqu64 YMMWORD PTR [rdi+5312], ymm27
	vmovdqa64 ymm27, ymm21
	vpmadd52huq ymm27, ymm14, ymm29
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4928]
	vmovdqu64 YMMWORD PTR [rdi+5344], ymm4
	vpsubq ymm4, ymm31, ymm14
	vpsubq ymm25, ymm4, ymm25
	vpmadd52luq ymm26, ymm0, ymm25
	vpmadd52huq ymm9, ymm0, ymm25
	vpmadd52luq ymm30, ymm0, ymm11
	vpmadd52huq ymm27, ymm0, ymm11
	vmovdqu64 YMMWORD PTR [rdi+5376], ymm31
	vmovdqa64 ymm31, ymm18
	vpmadd52luq ymm31, ymm0, ymm29
	vmovdqu64 YMMWORD PTR [rdi+5408], ymm22
	vmovdqa64 ymm22, ymm28
	vpmadd52huq ymm22, ymm0, ymm29
	vpmadd52luq ymm30, ymm8, ymm25
	vpmadd52huq ymm27, ymm8, ymm25
	vpmadd52luq ymm31, ymm8, ymm11
	vpmadd52huq ymm22, ymm8, ymm11
	vpmadd52luq ymm31, ymm5, ymm25
	vpmadd52huq ymm22, ymm5, ymm25
	vpsubq ymm29, ymm17, ymm26
	vpsubq ymm25, ymm1, ymm9
	vpsubq ymm17, ymm16, ymm30
	vpsubq ymm16, ymm6, ymm27
	vpsubq ymm15, ymm15, ymm31
	vpsubq ymm11, ymm2, ymm22
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4896]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4832]
	vpaddq ymm6, ymm6, ymm2
	vpaddq ymm1, ymm6, ymm6
	vpmadd52luq ymm26, ymm1, ymm23
	vpmadd52huq ymm9, ymm1, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4896], ymm25
	vpaddq ymm25, ymm2, ymm0
	vpmadd52luq ymm20, ymm25, ymm4
	vpmadd52huq ymm13, ymm25, ymm4
	vpmadd52luq ymm19, ymm25, ymm12
	vpmadd52huq ymm21, ymm25, ymm12
	vpmadd52luq ymm18, ymm25, ymm3
	vpmadd52huq ymm28, ymm25, ymm3
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4800]
	vpaddq ymm25, ymm25, ymm10
	vmovdqu64 YMMWORD PTR [rdi+4800], ymm29
	vpaddq ymm29, ymm25, ymm25
	vmovdqu64 YMMWORD PTR [rdi+5440], ymm6
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4768]
	vmovdqu64 YMMWORD PTR [rdi+5472], ymm16
	vpsubq ymm16, ymm24, ymm6
	vpmadd52luq ymm26, ymm29, ymm16
	vpmadd52huq ymm9, ymm29, ymm16
	vpmadd52luq ymm30, ymm29, ymm23
	vpmadd52huq ymm27, ymm29, ymm23
	vpaddq ymm10, ymm10, ymm8
	vpmadd52luq ymm19, ymm10, ymm4
	vpmadd52huq ymm21, ymm10, ymm4
	vpmadd52luq ymm18, ymm10, ymm12
	vpmadd52huq ymm28, ymm10, ymm12
	vpaddq ymm10, ymm7, ymm7
	vpaddq ymm10, ymm0, ymm10
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5024]
	vmovdqu64 YMMWORD PTR [rdi+5504], ymm17
	vpsubq ymm17, ymm14, ymm0
	vpmadd52luq ymm26, ymm10, ymm17
	vpmadd52huq ymm9, ymm10, ymm17
	vpmadd52luq ymm30, ymm10, ymm16
	vpmadd52huq ymm27, ymm10, ymm16
	vpmadd52luq ymm31, ymm10, ymm23
	vpmadd52huq ymm22, ymm10, ymm23
	vpmadd52luq ymm20, ymm12, YMMWORD PTR [rdi+5408]
	vpmadd52huq ymm13, ymm12, YMMWORD PTR [rdi+5408]
	vpmadd52luq ymm19, ymm3, YMMWORD PTR [rdi+5408]
	vpmadd52huq ymm21, ymm3, YMMWORD PTR [rdi+5408]
	vmovdqu64 ymm12, YMMWORD PTR [rdi+5344]
	vpaddq ymm12, ymm8, ymm12
	vpmadd52luq ymm30, ymm12, ymm17
	vpmadd52huq ymm27, ymm12, ymm17
	vpmadd52luq ymm31, ymm12, ymm16
	vpmadd52huq ymm22, ymm12, ymm16
	vpaddq ymm16, ymm7, ymm5
	vpmadd52luq ymm18, ymm16, ymm4
	vpmadd52huq ymm28, ymm16, ymm4
	vmovdqu64 ymm16, YMMWORD PTR [rdi+4736]
	vpaddq ymm16, ymm5, ymm16
	vpmadd52luq ymm31, ymm16, ymm17
	vpmadd52huq ymm22, ymm16, ymm17
	vpmadd52luq ymm20, ymm3, YMMWORD PTR [rdi+4992]
	vpmadd52huq ymm13, ymm3, YMMWORD PTR [rdi+4992]
	vmovdqu64 ymm17, YMMWORD PTR [r10+384]
	vmovdqu64 ymm8, YMMWORD PTR [r10+384]
	vpsubq ymm18, ymm18, ymm31
	vpsubq ymm28, ymm28, ymm22
	vmovdqu64 ymm7, YMMWORD PTR [r10+416]
	vpaddq ymm7, ymm18, ymm7
	vmovdqu64 ymm18, YMMWORD PTR [rdi+5312]
	vpaddq ymm5, ymm18, ymm16
	vpmadd52luq ymm7, ymm5, ymm14
	vpmadd52huq ymm28, ymm5, ymm14
	vmovdqu64 ymm4, YMMWORD PTR [rdi+5248]
	vpaddq ymm3, ymm4, ymm12
	vpmadd52luq ymm7, ymm3, ymm24
	vpmadd52huq ymm28, ymm3, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4992], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+5152]
	vpaddq ymm22, ymm2, ymm22
	vpaddq ymm2, ymm22, ymm10
	vpmadd52luq ymm7, ymm2, ymm23
	vpmadd52huq ymm28, ymm2, ymm23
	vpaddq ymm12, ymm12, ymm1
	vmovdqa64 ymm1, ymm30
	vpmadd52luq ymm1, ymm12, ymm0
	vmovdqu64 YMMWORD PTR [rdi+5152], ymm7
	vmovdqa64 ymm7, ymm27
	vpmadd52huq ymm7, ymm12, ymm0
	vmovdqu64 YMMWORD PTR [rdi+4832], ymm28
	vmovdqu64 ymm28, YMMWORD PTR [rdi+4864]
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm31
	vpaddq ymm31, ymm28, ymm28
	vpaddq ymm31, ymm10, ymm31
	vpmadd52luq ymm1, ymm31, ymm6
	vpmadd52huq ymm7, ymm31, ymm6
	vpaddq ymm28, ymm28, ymm18
	vpmadd52luq ymm15, ymm28, YMMWORD PTR [rdi+4960]
	vpmadd52huq ymm11, ymm28, YMMWORD PTR [rdi+4960]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+5088]
	vpaddq ymm10, ymm18, ymm4
	vpmadd52luq ymm15, ymm10, YMMWORD PTR [rdi+5056]
	vpmadd52huq ymm11, ymm10, YMMWORD PTR [rdi+5056]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+5120]
	vpaddq ymm22, ymm4, ymm22
	vpmadd52luq ymm15, ymm22, YMMWORD PTR [rdi+5216]
	vpmadd52huq ymm11, ymm22, YMMWORD PTR [rdi+5216]
	vpsubq ymm30, ymm19, ymm30
	vpsubq ymm27, ymm21, ymm27
	vmovdqu64 YMMWORD PTR [rdi+5248], ymm15
	vmovdqu64 ymm15, YMMWORD PTR [r10+416]
	vpaddq ymm15, ymm30, ymm15
	vpmadd52luq ymm15, ymm3, ymm14
	vpmadd52huq ymm27, ymm3, ymm14
	vpmadd52luq ymm15, ymm2, ymm24
	vpmadd52huq ymm27, ymm2, ymm24
	vpaddq ymm30, ymm16, ymm29
	vpmadd52luq ymm15, ymm30, ymm23
	vpmadd52huq ymm27, ymm30, ymm23
	vmovdqa64 ymm29, ymm26
	vpmadd52luq ymm29, ymm31, ymm0
	vmovdqa64 ymm16, ymm9
	vpmadd52huq ymm16, ymm31, ymm0
	vpaddq ymm31, ymm25, ymm18
	vpaddq ymm25, ymm31, ymm31
	vpmadd52luq ymm29, ymm25, ymm6
	vpmadd52huq ymm16, ymm25, ymm6
	vpsubq ymm25, ymm8, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm21, ymm19, ymm21
	vmovdqu64 ymm19, YMMWORD PTR [rdi+5504]
	vpsubq ymm25, ymm25, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [rdi+5472]
	vpsubq ymm21, ymm21, ymm18
	vpmadd52luq ymm19, ymm10, YMMWORD PTR [rdi+4960]
	vpmadd52huq ymm18, ymm10, YMMWORD PTR [rdi+4960]
	vpmadd52luq ymm19, ymm22, YMMWORD PTR [rdi+5056]
	vpmadd52huq ymm18, ymm22, YMMWORD PTR [rdi+5056]
	vpmadd52luq ymm19, ymm5, YMMWORD PTR [rdi+5216]
	vpmadd52huq ymm18, ymm5, YMMWORD PTR [rdi+5216]
	vpsubq ymm26, ymm20, ymm26
	vpsubq ymm9, ymm13, ymm9
	vmovdqu64 ymm8, YMMWORD PTR [r10+320]
	vpaddq ymm8, ymm26, ymm8
	vpmadd52luq ymm8, ymm2, ymm14
	vpmadd52huq ymm9, ymm2, ymm14
	vpmadd52luq ymm8, ymm30, ymm24
	vpmadd52huq ymm9, ymm30, ymm24
	vpmadd52luq ymm8, ymm12, ymm23
	vpmadd52huq ymm9, ymm12, ymm23
	vpmadd52luq ymm25, ymm31, YMMWORD PTR [rdi+5376]
	vpmadd52huq ymm21, ymm31, YMMWORD PTR [rdi+5376]
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5440]
	vpaddq ymm31, ymm31, ymm4
	vpmadd52luq ymm25, ymm31, YMMWORD PTR [rdi+5280]
	vpmadd52huq ymm21, ymm31, YMMWORD PTR [rdi+5280]
	vpmadd52luq ymm25, ymm28, YMMWORD PTR [rdi+5184]
	vpmadd52huq ymm21, ymm28, YMMWORD PTR [rdi+5184]
	vpsubq ymm26, ymm17, ymm20
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm24, ymm24, ymm13
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4800]
	vpsubq ymm26, ymm26, ymm23
	vmovdqu64 ymm20, YMMWORD PTR [rdi+4896]
	vpsubq ymm24, ymm24, ymm20
	vpmadd52luq ymm23, ymm22, YMMWORD PTR [rdi+4960]
	vpmadd52huq ymm20, ymm22, YMMWORD PTR [rdi+4960]
	vpmadd52luq ymm23, ymm5, YMMWORD PTR [rdi+5056]
	vpmadd52huq ymm20, ymm5, YMMWORD PTR [rdi+5056]
	vpmadd52luq ymm23, ymm3, YMMWORD PTR [rdi+5216]
	vpmadd52huq ymm20, ymm3, YMMWORD PTR [rdi+5216]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4736]
	vpmadd52luq ymm22, ymm30, ymm0
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4992]
	vpmadd52huq ymm17, ymm30, ymm0
	vpmadd52luq ymm22, ymm12, ymm6
	vpmadd52huq ymm17, ymm12, ymm6
	vpmadd52luq ymm26, ymm31, YMMWORD PTR [rdi+5376]
	vpmadd52huq ymm24, ymm31, YMMWORD PTR [rdi+5376]
	vpmadd52luq ymm26, ymm28, YMMWORD PTR [rdi+5280]
	vpmadd52huq ymm24, ymm28, YMMWORD PTR [rdi+5280]
	vpmadd52luq ymm26, ymm10, YMMWORD PTR [rdi+5184]
	vpmadd52huq ymm24, ymm10, YMMWORD PTR [rdi+5184]
	vpsllq ymm31, ymm27, 5
	vpaddq ymm31, ymm29, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [rdi+4832]
	vpsllq ymm30, ymm30, 5
	vpaddq ymm30, ymm1, ymm30
	vpsllq ymm29, ymm20, 5
	vpaddq ymm29, ymm22, ymm29
	vpsllq ymm28, ymm18, 5
	vpaddq ymm28, ymm8, ymm28
	vpsllq ymm27, ymm11, 5
	vpaddq ymm27, ymm15, ymm27
	vpsllq ymm24, ymm24, 5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+5152]
	vpaddq ymm24, ymm22, ymm24
	vpsllq ymm22, ymm21, 5
	vpaddq ymm23, ymm23, ymm22
	vpsllq ymm22, ymm16, 4
	vpaddq ymm22, ymm19, ymm22
	vpsllq ymm21, ymm7, 4
	vmovdqu64 ymm20, YMMWORD PTR [rdi+5248]
	vpaddq ymm21, ymm20, ymm21
	vpsllq ymm20, ymm17, 4
	vpaddq ymm26, ymm26, ymm20
	vpsllq ymm20, ymm9, 4
	vpaddq ymm25, ymm25, ymm20
	vmovdqu64 ymm20, YMMWORD PTR [r10+448]
	vpandq ymm20, ymm31, ymm20
	vpsrlq ymm19, ymm27, 47
	vpaddq ymm0, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+448]
	vpandq ymm20, ymm30, ymm20
	vpsrlq ymm19, ymm24, 47
	vpaddq ymm8, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+448]
	vpandq ymm20, ymm29, ymm20
	vpsrlq ymm19, ymm23, 47
	vpaddq ymm5, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+448]
	vpandq ymm20, ymm28, ymm20
	vpsrlq ymm19, ymm22, 47
	vpaddq ymm2, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+160]
	vpandq ymm20, ymm27, ymm20
	vpsrlq ymm27, ymm21, 47
	vpaddq ymm10, ymm20, ymm27
	vmovdqu64 ymm27, YMMWORD PTR [r10+160]
	vpandq ymm27, ymm24, ymm27
	vpsrlq ymm24, ymm26, 47
	vpaddq ymm7, ymm27, ymm24
	vmovdqu64 ymm27, YMMWORD PTR [r10+160]
	vpandq ymm27, ymm23, ymm27
	vpsrlq ymm24, ymm25, 47
	vpaddq ymm4, ymm27, ymm24
	vmovdqu64 ymm27, YMMWORD PTR [r10+160]
	vpandq ymm27, ymm22, ymm27
	vpsrlq ymm31, ymm31, 48
	vpaddq ymm1, ymm27, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vpandq ymm31, ymm21, ymm31
	vpsrlq ymm30, ymm30, 48
	vpaddq ymm9, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vpandq ymm31, ymm26, ymm31
	vpsrlq ymm30, ymm29, 48
	vpaddq ymm6, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vpandq ymm31, ymm25, ymm31
	vpsrlq ymm30, ymm28, 48
	vpaddq ymm3, ymm31, ymm30
	ret
	.p2align 6


.p2align 6

q_vg_p521_mul_cb_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm11, YMMWORD PTR [r9]
	vmovdqu64 ymm12, YMMWORD PTR [r9+32]
	vmovdqu64 ymm13, YMMWORD PTR [r9+64]
	vmovdqu64 ymm14, YMMWORD PTR [r9+96]
	vmovdqu64 ymm15, YMMWORD PTR [r9+128]
	vmovdqu64 ymm16, YMMWORD PTR [r9+160]
	vmovdqu64 ymm17, YMMWORD PTR [r9+192]
	vmovdqu64 ymm18, YMMWORD PTR [r9+224]
	vmovdqu64 ymm19, YMMWORD PTR [r9+256]
	vmovdqu64 ymm20, YMMWORD PTR [r9+288]
	vmovdqu64 ymm21, YMMWORD PTR [r9+320]
	vmovdqu64 ymm28, YMMWORD PTR [r10+448]
	vmovdqu64 ymm29, YMMWORD PTR [r10+160]
	vpsrlq ymm30, ymm11, 48
	vpandq ymm11, ymm11, ymm28
	vpsrlq ymm31, ymm12, 47
	vpandq ymm12, ymm12, ymm29
	vpaddq ymm12, ymm12, ymm30
	vpsrlq ymm30, ymm13, 48
	vpandq ymm13, ymm13, ymm28
	vpaddq ymm13, ymm13, ymm31
	vpsrlq ymm31, ymm14, 47
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm14, ymm14, ymm30
	vpsrlq ymm30, ymm15, 47
	vpandq ymm15, ymm15, ymm29
	vpaddq ymm15, ymm15, ymm31
	vpsrlq ymm31, ymm16, 48
	vpandq ymm16, ymm16, ymm28
	vpaddq ymm16, ymm16, ymm30
	vpsrlq ymm30, ymm17, 47
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm17, ymm17, ymm31
	vpsrlq ymm31, ymm18, 47
	vpandq ymm18, ymm18, ymm29
	vpaddq ymm18, ymm18, ymm30
	vpsrlq ymm30, ymm19, 48
	vpandq ymm19, ymm19, ymm28
	vpaddq ymm19, ymm19, ymm31
	vpsrlq ymm31, ymm20, 47
	vpandq ymm20, ymm20, ymm29
	vpaddq ymm20, ymm20, ymm30
	vpsrlq ymm30, ymm21, 47
	vpandq ymm21, ymm21, ymm29
	vpaddq ymm21, ymm21, ymm31
	vpaddq ymm11, ymm11, ymm30
	call q_vg_p521_mulk_ifma
	vmovdqu64 YMMWORD PTR [rdx], ymm0
	vmovdqu64 YMMWORD PTR [rdx+32], ymm1
	vmovdqu64 YMMWORD PTR [rdx+64], ymm2
	vmovdqu64 YMMWORD PTR [rdx+96], ymm3
	vmovdqu64 YMMWORD PTR [rdx+128], ymm4
	vmovdqu64 YMMWORD PTR [rdx+160], ymm5
	vmovdqu64 YMMWORD PTR [rdx+192], ymm6
	vmovdqu64 YMMWORD PTR [rdx+224], ymm7
	vmovdqu64 YMMWORD PTR [rdx+256], ymm8
	vmovdqu64 YMMWORD PTR [rdx+288], ymm9
	vmovdqu64 YMMWORD PTR [rdx+320], ymm10
	ret
	.p2align 6


.p2align 6

q_vg_p521_add_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm11, YMMWORD PTR [r9]
	vmovdqu64 ymm12, YMMWORD PTR [r9+32]
	vmovdqu64 ymm13, YMMWORD PTR [r9+64]
	vmovdqu64 ymm14, YMMWORD PTR [r9+96]
	vmovdqu64 ymm15, YMMWORD PTR [r9+128]
	vmovdqu64 ymm16, YMMWORD PTR [r9+160]
	vmovdqu64 ymm17, YMMWORD PTR [r9+192]
	vmovdqu64 ymm18, YMMWORD PTR [r9+224]
	vmovdqu64 ymm19, YMMWORD PTR [r9+256]
	vmovdqu64 ymm20, YMMWORD PTR [r9+288]
	vmovdqu64 ymm21, YMMWORD PTR [r9+320]
	vpaddq ymm11, ymm11, ymm0
	vpaddq ymm12, ymm12, ymm1
	vpaddq ymm13, ymm13, ymm2
	vpaddq ymm14, ymm14, ymm3
	vpaddq ymm15, ymm15, ymm4
	vpaddq ymm16, ymm16, ymm5
	vpaddq ymm17, ymm17, ymm6
	vpaddq ymm18, ymm18, ymm7
	vpaddq ymm19, ymm19, ymm8
	vpaddq ymm20, ymm20, ymm9
	vpaddq ymm21, ymm21, ymm10
	vmovdqu64 YMMWORD PTR [rdx], ymm11
	vmovdqu64 YMMWORD PTR [rdx+32], ymm12
	vmovdqu64 YMMWORD PTR [rdx+64], ymm13
	vmovdqu64 YMMWORD PTR [rdx+96], ymm14
	vmovdqu64 YMMWORD PTR [rdx+128], ymm15
	vmovdqu64 YMMWORD PTR [rdx+160], ymm16
	vmovdqu64 YMMWORD PTR [rdx+192], ymm17
	vmovdqu64 YMMWORD PTR [rdx+224], ymm18
	vmovdqu64 YMMWORD PTR [rdx+256], ymm19
	vmovdqu64 YMMWORD PTR [rdx+288], ymm20
	vmovdqu64 YMMWORD PTR [rdx+320], ymm21
	ret
	.p2align 6


.p2align 6

q_vg_p521_mul_ca_cb_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm11, YMMWORD PTR [r9]
	vmovdqu64 ymm12, YMMWORD PTR [r9+32]
	vmovdqu64 ymm13, YMMWORD PTR [r9+64]
	vmovdqu64 ymm14, YMMWORD PTR [r9+96]
	vmovdqu64 ymm15, YMMWORD PTR [r9+128]
	vmovdqu64 ymm16, YMMWORD PTR [r9+160]
	vmovdqu64 ymm17, YMMWORD PTR [r9+192]
	vmovdqu64 ymm18, YMMWORD PTR [r9+224]
	vmovdqu64 ymm19, YMMWORD PTR [r9+256]
	vmovdqu64 ymm20, YMMWORD PTR [r9+288]
	vmovdqu64 ymm21, YMMWORD PTR [r9+320]
	vmovdqu64 ymm28, YMMWORD PTR [r10+448]
	vmovdqu64 ymm29, YMMWORD PTR [r10+160]
	vpsrlq ymm30, ymm0, 48
	vpandq ymm0, ymm0, ymm28
	vpsrlq ymm31, ymm1, 47
	vpandq ymm1, ymm1, ymm29
	vpaddq ymm1, ymm1, ymm30
	vpsrlq ymm30, ymm2, 48
	vpandq ymm2, ymm2, ymm28
	vpaddq ymm2, ymm2, ymm31
	vpsrlq ymm31, ymm3, 47
	vpandq ymm3, ymm3, ymm29
	vpaddq ymm3, ymm3, ymm30
	vpsrlq ymm30, ymm4, 47
	vpandq ymm4, ymm4, ymm29
	vpaddq ymm4, ymm4, ymm31
	vpsrlq ymm31, ymm5, 48
	vpandq ymm5, ymm5, ymm28
	vpaddq ymm5, ymm5, ymm30
	vpsrlq ymm30, ymm6, 47
	vpandq ymm6, ymm6, ymm29
	vpaddq ymm6, ymm6, ymm31
	vpsrlq ymm31, ymm7, 47
	vpandq ymm7, ymm7, ymm29
	vpaddq ymm7, ymm7, ymm30
	vpsrlq ymm30, ymm8, 48
	vpandq ymm8, ymm8, ymm28
	vpaddq ymm8, ymm8, ymm31
	vpsrlq ymm31, ymm9, 47
	vpandq ymm9, ymm9, ymm29
	vpaddq ymm9, ymm9, ymm30
	vpsrlq ymm30, ymm10, 47
	vpandq ymm10, ymm10, ymm29
	vpaddq ymm10, ymm10, ymm31
	vpaddq ymm0, ymm0, ymm30
	vmovdqu64 ymm28, YMMWORD PTR [r10+448]
	vmovdqu64 ymm29, YMMWORD PTR [r10+160]
	vpsrlq ymm30, ymm11, 48
	vpandq ymm11, ymm11, ymm28
	vpsrlq ymm31, ymm12, 47
	vpandq ymm12, ymm12, ymm29
	vpaddq ymm12, ymm12, ymm30
	vpsrlq ymm30, ymm13, 48
	vpandq ymm13, ymm13, ymm28
	vpaddq ymm13, ymm13, ymm31
	vpsrlq ymm31, ymm14, 47
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm14, ymm14, ymm30
	vpsrlq ymm30, ymm15, 47
	vpandq ymm15, ymm15, ymm29
	vpaddq ymm15, ymm15, ymm31
	vpsrlq ymm31, ymm16, 48
	vpandq ymm16, ymm16, ymm28
	vpaddq ymm16, ymm16, ymm30
	vpsrlq ymm30, ymm17, 47
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm17, ymm17, ymm31
	vpsrlq ymm31, ymm18, 47
	vpandq ymm18, ymm18, ymm29
	vpaddq ymm18, ymm18, ymm30
	vpsrlq ymm30, ymm19, 48
	vpandq ymm19, ymm19, ymm28
	vpaddq ymm19, ymm19, ymm31
	vpsrlq ymm31, ymm20, 47
	vpandq ymm20, ymm20, ymm29
	vpaddq ymm20, ymm20, ymm30
	vpsrlq ymm30, ymm21, 47
	vpandq ymm21, ymm21, ymm29
	vpaddq ymm21, ymm21, ymm31
	vpaddq ymm11, ymm11, ymm30
	call q_vg_p521_mulk_ifma
	vmovdqu64 YMMWORD PTR [rdx], ymm0
	vmovdqu64 YMMWORD PTR [rdx+32], ymm1
	vmovdqu64 YMMWORD PTR [rdx+64], ymm2
	vmovdqu64 YMMWORD PTR [rdx+96], ymm3
	vmovdqu64 YMMWORD PTR [rdx+128], ymm4
	vmovdqu64 YMMWORD PTR [rdx+160], ymm5
	vmovdqu64 YMMWORD PTR [rdx+192], ymm6
	vmovdqu64 YMMWORD PTR [rdx+224], ymm7
	vmovdqu64 YMMWORD PTR [rdx+256], ymm8
	vmovdqu64 YMMWORD PTR [rdx+288], ymm9
	vmovdqu64 YMMWORD PTR [rdx+320], ymm10
	ret
	.p2align 6


.p2align 6

q_vg_p521_dsub_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm11, YMMWORD PTR [r9]
	vmovdqu64 ymm12, YMMWORD PTR [r9+32]
	vmovdqu64 ymm13, YMMWORD PTR [r9+64]
	vmovdqu64 ymm14, YMMWORD PTR [r9+96]
	vmovdqu64 ymm15, YMMWORD PTR [r9+128]
	vmovdqu64 ymm16, YMMWORD PTR [r9+160]
	vmovdqu64 ymm17, YMMWORD PTR [r9+192]
	vmovdqu64 ymm18, YMMWORD PTR [r9+224]
	vmovdqu64 ymm19, YMMWORD PTR [r9+256]
	vmovdqu64 ymm20, YMMWORD PTR [r9+288]
	vmovdqu64 ymm21, YMMWORD PTR [r9+320]
	vpsllq ymm11, ymm11, 1
	vpsubq ymm11, ymm11, ymm0
	vpsllq ymm12, ymm12, 1
	vpsubq ymm12, ymm12, ymm1
	vpsllq ymm13, ymm13, 1
	vpsubq ymm13, ymm13, ymm2
	vpsllq ymm14, ymm14, 1
	vpsubq ymm14, ymm14, ymm3
	vpsllq ymm15, ymm15, 1
	vpsubq ymm15, ymm15, ymm4
	vpsllq ymm16, ymm16, 1
	vpsubq ymm16, ymm16, ymm5
	vpsllq ymm17, ymm17, 1
	vpsubq ymm17, ymm17, ymm6
	vpsllq ymm18, ymm18, 1
	vpsubq ymm18, ymm18, ymm7
	vpsllq ymm19, ymm19, 1
	vpsubq ymm19, ymm19, ymm8
	vpsllq ymm20, ymm20, 1
	vpsubq ymm20, ymm20, ymm9
	vpsllq ymm21, ymm21, 1
	vpsubq ymm21, ymm21, ymm10
	vmovdqu64 YMMWORD PTR [rdx], ymm11
	vmovdqu64 YMMWORD PTR [rdx+32], ymm12
	vmovdqu64 YMMWORD PTR [rdx+64], ymm13
	vmovdqu64 YMMWORD PTR [rdx+96], ymm14
	vmovdqu64 YMMWORD PTR [rdx+128], ymm15
	vmovdqu64 YMMWORD PTR [rdx+160], ymm16
	vmovdqu64 YMMWORD PTR [rdx+192], ymm17
	vmovdqu64 YMMWORD PTR [rdx+224], ymm18
	vmovdqu64 YMMWORD PTR [rdx+256], ymm19
	vmovdqu64 YMMWORD PTR [rdx+288], ymm20
	vmovdqu64 YMMWORD PTR [rdx+320], ymm21
	ret
	.p2align 6


.p2align 6

q_vg_p521_sub2_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm11, YMMWORD PTR [r9]
	vmovdqu64 ymm12, YMMWORD PTR [r9+32]
	vmovdqu64 ymm13, YMMWORD PTR [r9+64]
	vmovdqu64 ymm14, YMMWORD PTR [r9+96]
	vmovdqu64 ymm15, YMMWORD PTR [r9+128]
	vmovdqu64 ymm16, YMMWORD PTR [r9+160]
	vmovdqu64 ymm17, YMMWORD PTR [r9+192]
	vmovdqu64 ymm18, YMMWORD PTR [r9+224]
	vmovdqu64 ymm19, YMMWORD PTR [r9+256]
	vmovdqu64 ymm20, YMMWORD PTR [r9+288]
	vmovdqu64 ymm21, YMMWORD PTR [r9+320]
	vpsubq ymm11, ymm11, ymm0
	vpbroadcastq ymm22, QWORD PTR [rdi+3328]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm11, ymm11, ymm22
	vpsubq ymm12, ymm12, ymm1
	vpbroadcastq ymm22, QWORD PTR [rdi+3360]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm12, ymm12, ymm22
	vpsubq ymm13, ymm13, ymm2
	vpbroadcastq ymm22, QWORD PTR [rdi+3392]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm13, ymm13, ymm22
	vpsubq ymm14, ymm14, ymm3
	vpbroadcastq ymm22, QWORD PTR [rdi+3424]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm14, ymm14, ymm22
	vpsubq ymm15, ymm15, ymm4
	vpbroadcastq ymm22, QWORD PTR [rdi+3456]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm15, ymm15, ymm22
	vpsubq ymm16, ymm16, ymm5
	vpbroadcastq ymm22, QWORD PTR [rdi+3488]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm16, ymm16, ymm22
	vpsubq ymm17, ymm17, ymm6
	vpbroadcastq ymm22, QWORD PTR [rdi+3520]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm17, ymm17, ymm22
	vpsubq ymm18, ymm18, ymm7
	vpbroadcastq ymm22, QWORD PTR [rdi+3552]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm18, ymm18, ymm22
	vpsubq ymm19, ymm19, ymm8
	vpbroadcastq ymm22, QWORD PTR [rdi+3584]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm19, ymm19, ymm22
	vpsubq ymm20, ymm20, ymm9
	vpbroadcastq ymm22, QWORD PTR [rdi+3616]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm20, ymm20, ymm22
	vpsubq ymm21, ymm21, ymm10
	vpbroadcastq ymm22, QWORD PTR [rdi+3648]
	vpsllq ymm22, ymm22, 1
	vpaddq ymm21, ymm21, ymm22
	vmovdqu64 YMMWORD PTR [rdx], ymm11
	vmovdqu64 YMMWORD PTR [rdx+32], ymm12
	vmovdqu64 YMMWORD PTR [rdx+64], ymm13
	vmovdqu64 YMMWORD PTR [rdx+96], ymm14
	vmovdqu64 YMMWORD PTR [rdx+128], ymm15
	vmovdqu64 YMMWORD PTR [rdx+160], ymm16
	vmovdqu64 YMMWORD PTR [rdx+192], ymm17
	vmovdqu64 YMMWORD PTR [rdx+224], ymm18
	vmovdqu64 YMMWORD PTR [rdx+256], ymm19
	vmovdqu64 YMMWORD PTR [rdx+288], ymm20
	vmovdqu64 YMMWORD PTR [rdx+320], ymm21
	ret
	.p2align 6


.p2align 6

q_vg_p521_mul_ca_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm11, YMMWORD PTR [r9]
	vmovdqu64 ymm12, YMMWORD PTR [r9+32]
	vmovdqu64 ymm13, YMMWORD PTR [r9+64]
	vmovdqu64 ymm14, YMMWORD PTR [r9+96]
	vmovdqu64 ymm15, YMMWORD PTR [r9+128]
	vmovdqu64 ymm16, YMMWORD PTR [r9+160]
	vmovdqu64 ymm17, YMMWORD PTR [r9+192]
	vmovdqu64 ymm18, YMMWORD PTR [r9+224]
	vmovdqu64 ymm19, YMMWORD PTR [r9+256]
	vmovdqu64 ymm20, YMMWORD PTR [r9+288]
	vmovdqu64 ymm21, YMMWORD PTR [r9+320]
	vmovdqu64 ymm28, YMMWORD PTR [r10+448]
	vmovdqu64 ymm29, YMMWORD PTR [r10+160]
	vpsrlq ymm30, ymm0, 48
	vpandq ymm0, ymm0, ymm28
	vpsrlq ymm31, ymm1, 47
	vpandq ymm1, ymm1, ymm29
	vpaddq ymm1, ymm1, ymm30
	vpsrlq ymm30, ymm2, 48
	vpandq ymm2, ymm2, ymm28
	vpaddq ymm2, ymm2, ymm31
	vpsrlq ymm31, ymm3, 47
	vpandq ymm3, ymm3, ymm29
	vpaddq ymm3, ymm3, ymm30
	vpsrlq ymm30, ymm4, 47
	vpandq ymm4, ymm4, ymm29
	vpaddq ymm4, ymm4, ymm31
	vpsrlq ymm31, ymm5, 48
	vpandq ymm5, ymm5, ymm28
	vpaddq ymm5, ymm5, ymm30
	vpsrlq ymm30, ymm6, 47
	vpandq ymm6, ymm6, ymm29
	vpaddq ymm6, ymm6, ymm31
	vpsrlq ymm31, ymm7, 47
	vpandq ymm7, ymm7, ymm29
	vpaddq ymm7, ymm7, ymm30
	vpsrlq ymm30, ymm8, 48
	vpandq ymm8, ymm8, ymm28
	vpaddq ymm8, ymm8, ymm31
	vpsrlq ymm31, ymm9, 47
	vpandq ymm9, ymm9, ymm29
	vpaddq ymm9, ymm9, ymm30
	vpsrlq ymm30, ymm10, 47
	vpandq ymm10, ymm10, ymm29
	vpaddq ymm10, ymm10, ymm31
	vpaddq ymm0, ymm0, ymm30
	call q_vg_p521_mulk_ifma
	vmovdqu64 YMMWORD PTR [rdx], ymm0
	vmovdqu64 YMMWORD PTR [rdx+32], ymm1
	vmovdqu64 YMMWORD PTR [rdx+64], ymm2
	vmovdqu64 YMMWORD PTR [rdx+96], ymm3
	vmovdqu64 YMMWORD PTR [rdx+128], ymm4
	vmovdqu64 YMMWORD PTR [rdx+160], ymm5
	vmovdqu64 YMMWORD PTR [rdx+192], ymm6
	vmovdqu64 YMMWORD PTR [rdx+224], ymm7
	vmovdqu64 YMMWORD PTR [rdx+256], ymm8
	vmovdqu64 YMMWORD PTR [rdx+288], ymm9
	vmovdqu64 YMMWORD PTR [rdx+320], ymm10
	ret
	.p2align 6


.p2align 6

q_vg_p521_sub3_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm11, YMMWORD PTR [r9]
	vmovdqu64 ymm12, YMMWORD PTR [r9+32]
	vmovdqu64 ymm13, YMMWORD PTR [r9+64]
	vmovdqu64 ymm14, YMMWORD PTR [r9+96]
	vmovdqu64 ymm15, YMMWORD PTR [r9+128]
	vmovdqu64 ymm16, YMMWORD PTR [r9+160]
	vmovdqu64 ymm17, YMMWORD PTR [r9+192]
	vmovdqu64 ymm18, YMMWORD PTR [r9+224]
	vmovdqu64 ymm19, YMMWORD PTR [r9+256]
	vmovdqu64 ymm20, YMMWORD PTR [r9+288]
	vmovdqu64 ymm21, YMMWORD PTR [r9+320]
	vpsubq ymm11, ymm11, ymm0
	vpbroadcastq ymm22, QWORD PTR [rdi+3328]
	vpaddq ymm11, ymm11, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm11, ymm11, ymm22
	vpsubq ymm12, ymm12, ymm1
	vpbroadcastq ymm22, QWORD PTR [rdi+3360]
	vpaddq ymm12, ymm12, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm12, ymm12, ymm22
	vpsubq ymm13, ymm13, ymm2
	vpbroadcastq ymm22, QWORD PTR [rdi+3392]
	vpaddq ymm13, ymm13, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm13, ymm13, ymm22
	vpsubq ymm14, ymm14, ymm3
	vpbroadcastq ymm22, QWORD PTR [rdi+3424]
	vpaddq ymm14, ymm14, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm14, ymm14, ymm22
	vpsubq ymm15, ymm15, ymm4
	vpbroadcastq ymm22, QWORD PTR [rdi+3456]
	vpaddq ymm15, ymm15, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm15, ymm15, ymm22
	vpsubq ymm16, ymm16, ymm5
	vpbroadcastq ymm22, QWORD PTR [rdi+3488]
	vpaddq ymm16, ymm16, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm16, ymm16, ymm22
	vpsubq ymm17, ymm17, ymm6
	vpbroadcastq ymm22, QWORD PTR [rdi+3520]
	vpaddq ymm17, ymm17, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm17, ymm17, ymm22
	vpsubq ymm18, ymm18, ymm7
	vpbroadcastq ymm22, QWORD PTR [rdi+3552]
	vpaddq ymm18, ymm18, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm18, ymm18, ymm22
	vpsubq ymm19, ymm19, ymm8
	vpbroadcastq ymm22, QWORD PTR [rdi+3584]
	vpaddq ymm19, ymm19, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm19, ymm19, ymm22
	vpsubq ymm20, ymm20, ymm9
	vpbroadcastq ymm22, QWORD PTR [rdi+3616]
	vpaddq ymm20, ymm20, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm20, ymm20, ymm22
	vpsubq ymm21, ymm21, ymm10
	vpbroadcastq ymm22, QWORD PTR [rdi+3648]
	vpaddq ymm21, ymm21, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm21, ymm21, ymm22
	vmovdqu64 YMMWORD PTR [rdx], ymm11
	vmovdqu64 YMMWORD PTR [rdx+32], ymm12
	vmovdqu64 YMMWORD PTR [rdx+64], ymm13
	vmovdqu64 YMMWORD PTR [rdx+96], ymm14
	vmovdqu64 YMMWORD PTR [rdx+128], ymm15
	vmovdqu64 YMMWORD PTR [rdx+160], ymm16
	vmovdqu64 YMMWORD PTR [rdx+192], ymm17
	vmovdqu64 YMMWORD PTR [rdx+224], ymm18
	vmovdqu64 YMMWORD PTR [rdx+256], ymm19
	vmovdqu64 YMMWORD PTR [rdx+288], ymm20
	vmovdqu64 YMMWORD PTR [rdx+320], ymm21
	ret
	.p2align 6


.p2align 6

q_vg_p521_tree_leaf_ifma:
	call q_vg_p521_hcomb_point_ifma
	vmovq QWORD PTR [r15], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+352], xmm0
	vmovq QWORD PTR [r15+32], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+384], xmm1
	vmovq QWORD PTR [r15+64], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+416], xmm2
	vmovq QWORD PTR [r15+96], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+448], xmm3
	vmovq QWORD PTR [r15+128], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+480], xmm4
	vmovq QWORD PTR [r15+160], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+512], xmm5
	vmovq QWORD PTR [r15+192], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+544], xmm6
	vmovq QWORD PTR [r15+224], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+576], xmm7
	vmovq QWORD PTR [r15+256], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+608], xmm8
	vmovq QWORD PTR [r15+288], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+640], xmm9
	vmovq QWORD PTR [r15+320], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+672], xmm10
	add rbx, 1
	call q_vg_p521_hcomb_point_ifma
	vmovq QWORD PTR [r15+8], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+360], xmm0
	vmovq QWORD PTR [r15+40], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+392], xmm1
	vmovq QWORD PTR [r15+72], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+424], xmm2
	vmovq QWORD PTR [r15+104], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+456], xmm3
	vmovq QWORD PTR [r15+136], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+488], xmm4
	vmovq QWORD PTR [r15+168], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+520], xmm5
	vmovq QWORD PTR [r15+200], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+552], xmm6
	vmovq QWORD PTR [r15+232], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+584], xmm7
	vmovq QWORD PTR [r15+264], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+616], xmm8
	vmovq QWORD PTR [r15+296], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+648], xmm9
	vmovq QWORD PTR [r15+328], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+680], xmm10
	add rbx, 1
	call q_vg_p521_hcomb_point_ifma
	vmovq QWORD PTR [r15+16], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+368], xmm0
	vmovq QWORD PTR [r15+48], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+400], xmm1
	vmovq QWORD PTR [r15+80], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+432], xmm2
	vmovq QWORD PTR [r15+112], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+464], xmm3
	vmovq QWORD PTR [r15+144], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+496], xmm4
	vmovq QWORD PTR [r15+176], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+528], xmm5
	vmovq QWORD PTR [r15+208], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+560], xmm6
	vmovq QWORD PTR [r15+240], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+592], xmm7
	vmovq QWORD PTR [r15+272], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+624], xmm8
	vmovq QWORD PTR [r15+304], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+656], xmm9
	vmovq QWORD PTR [r15+336], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+688], xmm10
	add rbx, 1
	call q_vg_p521_hcomb_point_ifma
	vmovq QWORD PTR [r15+24], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+376], xmm0
	vmovq QWORD PTR [r15+56], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+408], xmm1
	vmovq QWORD PTR [r15+88], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+440], xmm2
	vmovq QWORD PTR [r15+120], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+472], xmm3
	vmovq QWORD PTR [r15+152], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+504], xmm4
	vmovq QWORD PTR [r15+184], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+536], xmm5
	vmovq QWORD PTR [r15+216], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+568], xmm6
	vmovq QWORD PTR [r15+248], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+600], xmm7
	vmovq QWORD PTR [r15+280], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+632], xmm8
	vmovq QWORD PTR [r15+312], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+664], xmm9
	vmovq QWORD PTR [r15+344], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+696], xmm10
	add rbx, 1
	ret
	.p2align 6


.p2align 6

q_vg_p521_hcomb_point_ifma:
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	mov rdx, rcx
	add rdx, 1
	and rcx, 44
	add rax, rcx
	mov rcx, rax
	shl rcx, 1
	add rcx, rax
	shl rcx, 2
	add rcx, rdx
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3024]
	and rcx, 7
	shr rax, cl
	and rax, 1365
	mov rdx, rax
	shr rdx, 1
	or rax, rdx
	and rax, 819
	mov rdx, rax
	shr rdx, 2
	or rax, rdx
	and rax, 3855
	mov rdx, rax
	shr rdx, 4
	or rax, rdx
	and rax, 255
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	mov r9, rdx
	and rdx, 31
	and rax, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	and rcx, 44
	add rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, [rip+VG_P521_HCOMB6]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 7232
	mov ecx, 9
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 20b
	mov rdx, rdi
	add rdx, 7232
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+2880], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+2944], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+2960], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 2880
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm26, YMMWORD PTR [r10+176]
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpandq ymm27, ymm27, ymm26
	vpandq ymm28, ymm28, ymm26
	vpbroadcastq ymm0, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpsrlq ymm0, ymm0, 7
	vpandq ymm0, ymm0, ymm28
	vpbroadcastq ymm1, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpsrlq ymm1, ymm1, 7
	vpandq ymm1, ymm1, ymm27
	vpbroadcastq ymm2, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+90]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpsrlq ymm2, ymm2, 6
	vpandq ymm2, ymm2, ymm28
	vpbroadcastq ymm3, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+96]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpsrlq ymm3, ymm3, 6
	vpandq ymm3, ymm3, ymm27
	vpbroadcastq ymm4, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+102]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpsrlq ymm4, ymm4, 5
	vpandq ymm4, ymm4, ymm27
	vpbroadcastq ymm5, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+108]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpsrlq ymm5, ymm5, 4
	vpandq ymm5, ymm5, ymm28
	vpbroadcastq ymm6, QWORD PTR [rdx+42]
	vpbroadcastq ymm17, QWORD PTR [rdx+114]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpsrlq ymm6, ymm6, 4
	vpandq ymm6, ymm6, ymm27
	vpbroadcastq ymm7, QWORD PTR [rdx+48]
	vpbroadcastq ymm17, QWORD PTR [rdx+120]
	vpternlogq ymm7, ymm17, ymm29, 216
	vpsrlq ymm7, ymm7, 3
	vpandq ymm7, ymm7, ymm27
	vpbroadcastq ymm8, QWORD PTR [rdx+54]
	vpbroadcastq ymm17, QWORD PTR [rdx+126]
	vpternlogq ymm8, ymm17, ymm29, 216
	vpsrlq ymm8, ymm8, 2
	vpandq ymm8, ymm8, ymm28
	vpbroadcastq ymm9, QWORD PTR [rdx+60]
	vpbroadcastq ymm17, QWORD PTR [rdx+132]
	vpternlogq ymm9, ymm17, ymm29, 216
	vpsrlq ymm9, ymm9, 2
	vpbroadcastq ymm18, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm18, ymm17, ymm29, 216
	vpsllq ymm18, ymm18, 39
	vpaddq ymm9, ymm9, ymm18
	vpandq ymm9, ymm9, ymm27
	vpbroadcastq ymm10, QWORD PTR [rdx+1]
	vpbroadcastq ymm17, QWORD PTR [rdx+73]
	vpternlogq ymm10, ymm17, ymm29, 216
	vpsrlq ymm10, ymm10, 0
	vpandq ymm10, ymm10, ymm27
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vpxorq ymm8, ymm8, ymm30
	vpsubq ymm8, ymm8, ymm30
	vpxorq ymm9, ymm9, ymm30
	vpsubq ymm9, ymm9, ymm30
	vpxorq ymm10, ymm10, ymm30
	vpsubq ymm10, ymm10, ymm30
	ret
	.p2align 6


.p2align 6

q_vg_p521_add3_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm11, YMMWORD PTR [r9]
	vmovdqu64 ymm12, YMMWORD PTR [r9+32]
	vmovdqu64 ymm13, YMMWORD PTR [r9+64]
	vmovdqu64 ymm14, YMMWORD PTR [r9+96]
	vmovdqu64 ymm15, YMMWORD PTR [r9+128]
	vmovdqu64 ymm16, YMMWORD PTR [r9+160]
	vmovdqu64 ymm17, YMMWORD PTR [r9+192]
	vmovdqu64 ymm18, YMMWORD PTR [r9+224]
	vmovdqu64 ymm19, YMMWORD PTR [r9+256]
	vmovdqu64 ymm20, YMMWORD PTR [r9+288]
	vmovdqu64 ymm21, YMMWORD PTR [r9+320]
	vpaddq ymm11, ymm11, ymm0
	vpbroadcastq ymm22, QWORD PTR [rdi+3328]
	vpaddq ymm11, ymm11, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm11, ymm11, ymm22
	vpaddq ymm12, ymm12, ymm1
	vpbroadcastq ymm22, QWORD PTR [rdi+3360]
	vpaddq ymm12, ymm12, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm12, ymm12, ymm22
	vpaddq ymm13, ymm13, ymm2
	vpbroadcastq ymm22, QWORD PTR [rdi+3392]
	vpaddq ymm13, ymm13, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm13, ymm13, ymm22
	vpaddq ymm14, ymm14, ymm3
	vpbroadcastq ymm22, QWORD PTR [rdi+3424]
	vpaddq ymm14, ymm14, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm14, ymm14, ymm22
	vpaddq ymm15, ymm15, ymm4
	vpbroadcastq ymm22, QWORD PTR [rdi+3456]
	vpaddq ymm15, ymm15, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm15, ymm15, ymm22
	vpaddq ymm16, ymm16, ymm5
	vpbroadcastq ymm22, QWORD PTR [rdi+3488]
	vpaddq ymm16, ymm16, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm16, ymm16, ymm22
	vpaddq ymm17, ymm17, ymm6
	vpbroadcastq ymm22, QWORD PTR [rdi+3520]
	vpaddq ymm17, ymm17, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm17, ymm17, ymm22
	vpaddq ymm18, ymm18, ymm7
	vpbroadcastq ymm22, QWORD PTR [rdi+3552]
	vpaddq ymm18, ymm18, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm18, ymm18, ymm22
	vpaddq ymm19, ymm19, ymm8
	vpbroadcastq ymm22, QWORD PTR [rdi+3584]
	vpaddq ymm19, ymm19, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm19, ymm19, ymm22
	vpaddq ymm20, ymm20, ymm9
	vpbroadcastq ymm22, QWORD PTR [rdi+3616]
	vpaddq ymm20, ymm20, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm20, ymm20, ymm22
	vpaddq ymm21, ymm21, ymm10
	vpbroadcastq ymm22, QWORD PTR [rdi+3648]
	vpaddq ymm21, ymm21, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm21, ymm21, ymm22
	vmovdqu64 YMMWORD PTR [rdx], ymm11
	vmovdqu64 YMMWORD PTR [rdx+32], ymm12
	vmovdqu64 YMMWORD PTR [rdx+64], ymm13
	vmovdqu64 YMMWORD PTR [rdx+96], ymm14
	vmovdqu64 YMMWORD PTR [rdx+128], ymm15
	vmovdqu64 YMMWORD PTR [rdx+160], ymm16
	vmovdqu64 YMMWORD PTR [rdx+192], ymm17
	vmovdqu64 YMMWORD PTR [rdx+224], ymm18
	vmovdqu64 YMMWORD PTR [rdx+256], ymm19
	vmovdqu64 YMMWORD PTR [rdx+288], ymm20
	vmovdqu64 YMMWORD PTR [rdx+320], ymm21
	ret
	.p2align 6


.globl qz_vg_p521_mulk_ifma
.p2align 6
qz_vg_p521_mulk_ifma:
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10]
	vpaddq zmm31, zmm11, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+32]
	vpaddq zmm30, zmm19, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+64]
	vpaddq zmm29, zmm16, zmm29
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+96]
	vpaddq zmm28, zmm13, zmm28
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+128]
	vpaddq zmm27, zmm21, zmm27
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10+160]
	vpaddq zmm26, zmm18, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+128]
	vpaddq zmm25, zmm15, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+192]
	vpaddq zmm24, zmm12, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+224]
	vpaddq zmm23, zmm20, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+256]
	vpaddq zmm22, zmm17, zmm22
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+288]
	vpaddq zmm21, zmm14, zmm21
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+320]
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+320]
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+320]
	vbroadcasti64x4 zmm17, YMMWORD PTR [r10+352]
	vbroadcasti64x4 zmm16, YMMWORD PTR [r10+352]
	vbroadcasti64x4 zmm15, YMMWORD PTR [r10+352]
	vpaddq zmm14, zmm3, zmm3
	vpaddq zmm13, zmm1, zmm1
	vpaddq zmm12, zmm14, zmm13
	vpsubq zmm11, zmm27, zmm21
	vpmadd52luq zmm20, zmm12, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm13
	vpxorq zmm13, zmm13, zmm13
	vpmadd52huq zmm13, zmm12, zmm11
	vpmadd52luq zmm19, zmm12, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm21
	vpxorq zmm21, zmm21, zmm21
	vpmadd52huq zmm21, zmm12, zmm26
	vpaddq zmm12, zmm9, zmm5
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm3
	vpsubq zmm3, zmm31, zmm28
	vpmadd52luq zmm15, zmm12, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm2
	vpxorq zmm2, zmm2, zmm2
	vpmadd52huq zmm2, zmm12, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm12
	vpaddq zmm12, zmm6, zmm6
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm6
	vpaddq zmm6, zmm8, zmm12
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm25
	vpsubq zmm25, zmm28, zmm22
	vpmadd52luq zmm19, zmm6, zmm25
	vpmadd52huq zmm21, zmm6, zmm25
	vpmadd52luq zmm18, zmm6, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm28
	vpxorq zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm6, zmm11
	vpaddq zmm1, zmm1, zmm8
	vpmadd52luq zmm16, zmm1, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm6
	vpxorq zmm6, zmm6, zmm6
	vpmadd52huq zmm6, zmm1, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vpsubq zmm22, zmm30, zmm27
	vpmadd52luq zmm15, zmm1, zmm22
	vpmadd52huq zmm2, zmm1, zmm22
	vpaddq zmm9, zmm9, zmm9
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm27
	vpaddq zmm27, zmm0, zmm9
	vpmadd52luq zmm20, zmm27, zmm25
	vpmadd52huq zmm13, zmm27, zmm25
	vpmadd52luq zmm19, zmm27, zmm11
	vpmadd52huq zmm21, zmm27, zmm11
	vpmadd52luq zmm18, zmm27, zmm26
	vpmadd52huq zmm28, zmm27, zmm26
	vpaddq zmm27, zmm4, zmm0
	vpmadd52luq zmm17, zmm27, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm1
	vpxorq zmm1, zmm1, zmm1
	vpmadd52huq zmm1, zmm27, zmm3
	vpmadd52luq zmm16, zmm27, zmm22
	vpmadd52huq zmm6, zmm27, zmm22
	vpsubq zmm3, zmm29, zmm26
	vpmadd52luq zmm15, zmm27, zmm3
	vpmadd52huq zmm2, zmm27, zmm3
	vpaddq zmm4, zmm4, zmm4
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm27
	vpaddq zmm27, zmm12, zmm4
	vpmadd52luq zmm20, zmm27, zmm26
	vpmadd52huq zmm13, zmm27, zmm26
	vpaddq zmm27, zmm7, zmm14
	vpmadd52luq zmm17, zmm27, zmm22
	vpmadd52huq zmm1, zmm27, zmm22
	vpmadd52luq zmm16, zmm27, zmm3
	vpmadd52huq zmm6, zmm27, zmm3
	vpaddq zmm22, zmm5, zmm14
	vpmadd52luq zmm18, zmm22, zmm25
	vpmadd52huq zmm28, zmm22, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm9
	vpaddq zmm9, zmm10, zmm12
	vpmadd52luq zmm17, zmm9, zmm3
	vpmadd52huq zmm1, zmm9, zmm3
	vpsubq zmm3, zmm29, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm29
	vpsubq zmm29, zmm3, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm26
	vmovdqa64 zmm26, zmm20
	vpmadd52luq zmm26, zmm12, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm9
	vmovdqa64 zmm9, zmm13
	vpmadd52huq zmm9, zmm12, zmm29
	vpsubq zmm12, zmm30, zmm24
	vpsubq zmm11, zmm12, zmm11
	vpmadd52luq zmm26, zmm14, zmm11
	vpmadd52huq zmm9, zmm14, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm30
	vmovdqa64 zmm30, zmm19
	vpmadd52luq zmm30, zmm14, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm27
	vmovdqa64 zmm27, zmm21
	vpmadd52huq zmm27, zmm14, zmm29
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+5120]
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm4
	vpsubq zmm4, zmm31, zmm14
	vpsubq zmm25, zmm4, zmm25
	vpmadd52luq zmm26, zmm0, zmm25
	vpmadd52huq zmm9, zmm0, zmm25
	vpmadd52luq zmm30, zmm0, zmm11
	vpmadd52huq zmm27, zmm0, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm31
	vmovdqa64 zmm31, zmm18
	vpmadd52luq zmm31, zmm0, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm22
	vmovdqa64 zmm22, zmm28
	vpmadd52huq zmm22, zmm0, zmm29
	vpmadd52luq zmm30, zmm8, zmm25
	vpmadd52huq zmm27, zmm8, zmm25
	vpmadd52luq zmm31, zmm8, zmm11
	vpmadd52huq zmm22, zmm8, zmm11
	vpmadd52luq zmm31, zmm5, zmm25
	vpmadd52huq zmm22, zmm5, zmm25
	vpsubq zmm29, zmm17, zmm26
	vpsubq zmm25, zmm1, zmm9
	vpsubq zmm17, zmm16, zmm30
	vpsubq zmm16, zmm6, zmm27
	vpsubq zmm15, zmm15, zmm31
	vpsubq zmm11, zmm2, zmm22
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4928]
	vpaddq zmm6, zmm6, zmm2
	vpaddq zmm1, zmm6, zmm6
	vpmadd52luq zmm26, zmm1, zmm23
	vpmadd52huq zmm9, zmm1, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm25
	vpaddq zmm25, zmm2, zmm0
	vpmadd52luq zmm20, zmm25, zmm4
	vpmadd52huq zmm13, zmm25, zmm4
	vpmadd52luq zmm19, zmm25, zmm12
	vpmadd52huq zmm21, zmm25, zmm12
	vpmadd52luq zmm18, zmm25, zmm3
	vpmadd52huq zmm28, zmm25, zmm3
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+4864]
	vpaddq zmm25, zmm25, zmm10
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm29
	vpaddq zmm29, zmm25, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+6144], zmm6
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4800]
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm16
	vpsubq zmm16, zmm24, zmm6
	vpmadd52luq zmm26, zmm29, zmm16
	vpmadd52huq zmm9, zmm29, zmm16
	vpmadd52luq zmm30, zmm29, zmm23
	vpmadd52huq zmm27, zmm29, zmm23
	vpaddq zmm10, zmm10, zmm8
	vpmadd52luq zmm19, zmm10, zmm4
	vpmadd52huq zmm21, zmm10, zmm4
	vpmadd52luq zmm18, zmm10, zmm12
	vpmadd52huq zmm28, zmm10, zmm12
	vpaddq zmm10, zmm7, zmm7
	vpaddq zmm10, zmm0, zmm10
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+5312]
	vmovdqu64 ZMMWORD PTR [rdi+6272], zmm17
	vpsubq zmm17, zmm14, zmm0
	vpmadd52luq zmm26, zmm10, zmm17
	vpmadd52huq zmm9, zmm10, zmm17
	vpmadd52luq zmm30, zmm10, zmm16
	vpmadd52huq zmm27, zmm10, zmm16
	vpmadd52luq zmm31, zmm10, zmm23
	vpmadd52huq zmm22, zmm10, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+6336], zmm25
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+6080]
	vpmadd52luq zmm20, zmm25, zmm12
	vpmadd52huq zmm13, zmm25, zmm12
	vpmadd52luq zmm19, zmm25, zmm3
	vpmadd52huq zmm21, zmm25, zmm3
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+5952]
	vpaddq zmm25, zmm8, zmm25
	vpmadd52luq zmm30, zmm25, zmm17
	vpmadd52huq zmm27, zmm25, zmm17
	vpmadd52luq zmm31, zmm25, zmm16
	vpmadd52huq zmm22, zmm25, zmm16
	vpaddq zmm16, zmm7, zmm5
	vpmadd52luq zmm18, zmm16, zmm4
	vpmadd52huq zmm28, zmm16, zmm4
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4736]
	vpaddq zmm16, zmm5, zmm16
	vpmadd52luq zmm31, zmm16, zmm17
	vpmadd52huq zmm22, zmm16, zmm17
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5248]
	vpmadd52luq zmm20, zmm17, zmm3
	vpmadd52huq zmm13, zmm17, zmm3
	vbroadcasti64x4 zmm17, YMMWORD PTR [r10+384]
	vbroadcasti64x4 zmm12, YMMWORD PTR [r10+384]
	vpsubq zmm18, zmm18, zmm31
	vpsubq zmm28, zmm28, zmm22
	vbroadcasti64x4 zmm8, YMMWORD PTR [r10+416]
	vpaddq zmm8, zmm18, zmm8
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5888]
	vpaddq zmm7, zmm18, zmm16
	vpmadd52luq zmm8, zmm7, zmm14
	vpmadd52huq zmm28, zmm7, zmm14
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5760]
	vpaddq zmm4, zmm5, zmm25
	vpmadd52luq zmm8, zmm4, zmm24
	vpmadd52huq zmm28, zmm4, zmm24
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+5568]
	vpaddq zmm3, zmm2, zmm3
	vpaddq zmm2, zmm3, zmm10
	vpmadd52luq zmm8, zmm2, zmm23
	vpmadd52huq zmm28, zmm2, zmm23
	vpaddq zmm25, zmm25, zmm1
	vmovdqa64 zmm1, zmm30
	vpmadd52luq zmm1, zmm25, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm8
	vmovdqa64 zmm8, zmm27
	vpmadd52huq zmm8, zmm25, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm28
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+4992]
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vpaddq zmm22, zmm28, zmm28
	vpaddq zmm22, zmm10, zmm22
	vpmadd52luq zmm1, zmm22, zmm6
	vpmadd52huq zmm8, zmm22, zmm6
	vpaddq zmm28, zmm28, zmm18
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5184]
	vpmadd52luq zmm15, zmm28, zmm18
	vpmadd52huq zmm11, zmm28, zmm18
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+5440]
	vpaddq zmm5, zmm10, zmm5
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+5376]
	vpmadd52luq zmm15, zmm5, zmm8
	vpmadd52huq zmm11, zmm5, zmm8
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm1
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+5504]
	vpaddq zmm3, zmm1, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+5696]
	vpmadd52luq zmm15, zmm3, zmm31
	vpmadd52huq zmm11, zmm3, zmm31
	vpsubq zmm30, zmm19, zmm30
	vpsubq zmm27, zmm21, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm15
	vbroadcasti64x4 zmm15, YMMWORD PTR [r10+416]
	vpaddq zmm15, zmm30, zmm15
	vpmadd52luq zmm15, zmm4, zmm14
	vpmadd52huq zmm27, zmm4, zmm14
	vpmadd52luq zmm15, zmm2, zmm24
	vpmadd52huq zmm27, zmm2, zmm24
	vpaddq zmm30, zmm16, zmm29
	vpmadd52luq zmm15, zmm30, zmm23
	vpmadd52huq zmm27, zmm30, zmm23
	vmovdqa64 zmm29, zmm26
	vpmadd52luq zmm29, zmm22, zmm0
	vmovdqa64 zmm16, zmm9
	vpmadd52huq zmm16, zmm22, zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6336]
	vpaddq zmm22, zmm22, zmm10
	vpaddq zmm10, zmm22, zmm22
	vpmadd52luq zmm29, zmm10, zmm6
	vpmadd52huq zmm16, zmm10, zmm6
	vpsubq zmm19, zmm12, zmm19
	vpxorq zmm12, zmm12, zmm12
	vpsubq zmm21, zmm12, zmm21
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+6272]
	vpsubq zmm19, zmm19, zmm12
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+6208]
	vpsubq zmm21, zmm21, zmm10
	vpmadd52luq zmm12, zmm5, zmm18
	vpmadd52huq zmm10, zmm5, zmm18
	vpmadd52luq zmm12, zmm3, zmm8
	vpmadd52huq zmm10, zmm3, zmm8
	vpmadd52luq zmm12, zmm7, zmm31
	vpmadd52huq zmm10, zmm7, zmm31
	vpsubq zmm26, zmm20, zmm26
	vpsubq zmm9, zmm13, zmm9
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm12
	vbroadcasti64x4 zmm12, YMMWORD PTR [r10+320]
	vpaddq zmm12, zmm26, zmm12
	vpmadd52luq zmm12, zmm2, zmm14
	vpmadd52huq zmm9, zmm2, zmm14
	vpmadd52luq zmm12, zmm30, zmm24
	vpmadd52huq zmm9, zmm30, zmm24
	vpmadd52luq zmm12, zmm25, zmm23
	vpmadd52huq zmm9, zmm25, zmm23
	vmovdqu64 zmm26, ZMMWORD PTR [rdi+6016]
	vpmadd52luq zmm19, zmm22, zmm26
	vpmadd52huq zmm21, zmm22, zmm26
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+6144]
	vpaddq zmm24, zmm24, zmm1
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5824]
	vpmadd52luq zmm19, zmm24, zmm23
	vpmadd52huq zmm21, zmm24, zmm23
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vpmadd52luq zmm19, zmm28, zmm22
	vpmadd52huq zmm21, zmm28, zmm22
	vpsubq zmm20, zmm17, zmm20
	vpxorq zmm17, zmm17, zmm17
	vpsubq zmm17, zmm17, zmm13
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+4864]
	vpsubq zmm20, zmm20, zmm14
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+5056]
	vpsubq zmm17, zmm17, zmm13
	vpmadd52luq zmm14, zmm3, zmm18
	vpmadd52huq zmm13, zmm3, zmm18
	vpmadd52luq zmm14, zmm7, zmm8
	vpmadd52huq zmm13, zmm7, zmm8
	vpmadd52luq zmm14, zmm4, zmm31
	vpmadd52huq zmm13, zmm4, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+4992]
	vpmadd52luq zmm31, zmm30, zmm0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5248]
	vpmadd52huq zmm18, zmm30, zmm0
	vpmadd52luq zmm31, zmm25, zmm6
	vpmadd52huq zmm18, zmm25, zmm6
	vpmadd52luq zmm20, zmm24, zmm26
	vpmadd52huq zmm17, zmm24, zmm26
	vpmadd52luq zmm20, zmm28, zmm23
	vpmadd52huq zmm17, zmm28, zmm23
	vpmadd52luq zmm20, zmm5, zmm22
	vpmadd52huq zmm17, zmm5, zmm22
	vpsllq zmm30, zmm27, 5
	vpaddq zmm30, zmm29, zmm30
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+4928]
	vpsllq zmm29, zmm29, 5
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+5888]
	vpaddq zmm29, zmm28, zmm29
	vpsllq zmm28, zmm13, 5
	vpaddq zmm31, zmm31, zmm28
	vpsllq zmm28, zmm10, 5
	vpaddq zmm28, zmm12, zmm28
	vpsllq zmm27, zmm11, 5
	vpaddq zmm27, zmm15, zmm27
	vpsllq zmm26, zmm17, 5
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+5568]
	vpaddq zmm26, zmm25, zmm26
	vpsllq zmm25, zmm21, 5
	vpaddq zmm25, zmm14, zmm25
	vpsllq zmm24, zmm16, 4
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+6208]
	vpaddq zmm24, zmm23, zmm24
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5760]
	vpsllq zmm23, zmm23, 4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpaddq zmm23, zmm22, zmm23
	vpsllq zmm22, zmm18, 4
	vpaddq zmm22, zmm20, zmm22
	vpsllq zmm21, zmm9, 4
	vpaddq zmm21, zmm19, zmm21
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+448]
	vpandq zmm20, zmm30, zmm20
	vpsrlq zmm19, zmm27, 47
	vpaddq zmm0, zmm20, zmm19
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+448]
	vpandq zmm20, zmm29, zmm20
	vpsrlq zmm19, zmm26, 47
	vpaddq zmm8, zmm20, zmm19
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+448]
	vpandq zmm20, zmm31, zmm20
	vpsrlq zmm19, zmm25, 47
	vpaddq zmm5, zmm20, zmm19
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+448]
	vpandq zmm20, zmm28, zmm20
	vpsrlq zmm19, zmm24, 47
	vpaddq zmm2, zmm20, zmm19
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+160]
	vpandq zmm20, zmm27, zmm20
	vpsrlq zmm27, zmm23, 47
	vpaddq zmm10, zmm20, zmm27
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vpandq zmm27, zmm26, zmm27
	vpsrlq zmm26, zmm22, 47
	vpaddq zmm7, zmm27, zmm26
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vpandq zmm27, zmm25, zmm27
	vpsrlq zmm26, zmm21, 47
	vpaddq zmm4, zmm27, zmm26
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vpandq zmm27, zmm24, zmm27
	vpsrlq zmm30, zmm30, 48
	vpaddq zmm1, zmm27, zmm30
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+160]
	vpandq zmm30, zmm23, zmm30
	vpsrlq zmm29, zmm29, 48
	vpaddq zmm9, zmm30, zmm29
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+160]
	vpandq zmm30, zmm22, zmm30
	vpsrlq zmm31, zmm31, 48
	vpaddq zmm6, zmm30, zmm31
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+160]
	vpandq zmm31, zmm21, zmm31
	vpsrlq zmm30, zmm28, 48
	vpaddq zmm3, zmm31, zmm30
	ret


.globl qz_vg_p521_mul_ifma
.p2align 6

qz_vg_p521_mul_ifma:
	vmovdqu64 zmm0, ZMMWORD PTR [r8+0]
	vmovdqu64 zmm1, ZMMWORD PTR [r8+64]
	vmovdqu64 zmm2, ZMMWORD PTR [r8+128]
	vmovdqu64 zmm3, ZMMWORD PTR [r8+192]
	vmovdqu64 zmm4, ZMMWORD PTR [r8+256]
	vmovdqu64 zmm5, ZMMWORD PTR [r8+320]
	vmovdqu64 zmm6, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm7, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm8, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm9, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm10, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm11, ZMMWORD PTR [r9+0]
	vmovdqu64 zmm12, ZMMWORD PTR [r9+64]
	vmovdqu64 zmm13, ZMMWORD PTR [r9+128]
	vmovdqu64 zmm14, ZMMWORD PTR [r9+192]
	vmovdqu64 zmm15, ZMMWORD PTR [r9+256]
	vmovdqu64 zmm16, ZMMWORD PTR [r9+320]
	vmovdqu64 zmm17, ZMMWORD PTR [r9+384]
	vmovdqu64 zmm18, ZMMWORD PTR [r9+448]
	vmovdqu64 zmm19, ZMMWORD PTR [r9+512]
	vmovdqu64 zmm20, ZMMWORD PTR [r9+576]
	vmovdqu64 zmm21, ZMMWORD PTR [r9+640]
	call qz_vg_p521_mulk_ifma
	vmovdqu64 ZMMWORD PTR [rdx+0], zmm0
	vmovdqu64 ZMMWORD PTR [rdx+64], zmm1
	vmovdqu64 ZMMWORD PTR [rdx+128], zmm2
	vmovdqu64 ZMMWORD PTR [rdx+192], zmm3
	vmovdqu64 ZMMWORD PTR [rdx+256], zmm4
	vmovdqu64 ZMMWORD PTR [rdx+320], zmm5
	vmovdqu64 ZMMWORD PTR [rdx+384], zmm6
	vmovdqu64 ZMMWORD PTR [rdx+448], zmm7
	vmovdqu64 ZMMWORD PTR [rdx+512], zmm8
	vmovdqu64 ZMMWORD PTR [rdx+576], zmm9
	vmovdqu64 ZMMWORD PTR [rdx+640], zmm10
	ret
	.p2align 6


.globl qz_vg_p521_mul_cb_ifma
.p2align 6

qz_vg_p521_mul_cb_ifma:
	vmovdqu64 zmm0, ZMMWORD PTR [r8+0]
	vmovdqu64 zmm1, ZMMWORD PTR [r8+64]
	vmovdqu64 zmm2, ZMMWORD PTR [r8+128]
	vmovdqu64 zmm3, ZMMWORD PTR [r8+192]
	vmovdqu64 zmm4, ZMMWORD PTR [r8+256]
	vmovdqu64 zmm5, ZMMWORD PTR [r8+320]
	vmovdqu64 zmm6, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm7, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm8, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm9, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm10, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm11, ZMMWORD PTR [r9+0]
	vmovdqu64 zmm12, ZMMWORD PTR [r9+64]
	vmovdqu64 zmm13, ZMMWORD PTR [r9+128]
	vmovdqu64 zmm14, ZMMWORD PTR [r9+192]
	vmovdqu64 zmm15, ZMMWORD PTR [r9+256]
	vmovdqu64 zmm16, ZMMWORD PTR [r9+320]
	vmovdqu64 zmm17, ZMMWORD PTR [r9+384]
	vmovdqu64 zmm18, ZMMWORD PTR [r9+448]
	vmovdqu64 zmm19, ZMMWORD PTR [r9+512]
	vmovdqu64 zmm20, ZMMWORD PTR [r9+576]
	vmovdqu64 zmm21, ZMMWORD PTR [r9+640]
	vpbroadcastq zmm28, QWORD PTR [r10+448]
	vpbroadcastq zmm29, QWORD PTR [r10+160]
	vpsrlq zmm30, zmm11, 48
	vpandq zmm11, zmm11, zmm28
	vpsrlq zmm31, zmm12, 47
	vpandq zmm12, zmm12, zmm29
	vpaddq zmm12, zmm12, zmm30
	vpsrlq zmm30, zmm13, 48
	vpandq zmm13, zmm13, zmm28
	vpaddq zmm13, zmm13, zmm31
	vpsrlq zmm31, zmm14, 47
	vpandq zmm14, zmm14, zmm29
	vpaddq zmm14, zmm14, zmm30
	vpsrlq zmm30, zmm15, 47
	vpandq zmm15, zmm15, zmm29
	vpaddq zmm15, zmm15, zmm31
	vpsrlq zmm31, zmm16, 48
	vpandq zmm16, zmm16, zmm28
	vpaddq zmm16, zmm16, zmm30
	vpsrlq zmm30, zmm17, 47
	vpandq zmm17, zmm17, zmm29
	vpaddq zmm17, zmm17, zmm31
	vpsrlq zmm31, zmm18, 47
	vpandq zmm18, zmm18, zmm29
	vpaddq zmm18, zmm18, zmm30
	vpsrlq zmm30, zmm19, 48
	vpandq zmm19, zmm19, zmm28
	vpaddq zmm19, zmm19, zmm31
	vpsrlq zmm31, zmm20, 47
	vpandq zmm20, zmm20, zmm29
	vpaddq zmm20, zmm20, zmm30
	vpsrlq zmm30, zmm21, 47
	vpandq zmm21, zmm21, zmm29
	vpaddq zmm21, zmm21, zmm31
	vpaddq zmm11, zmm11, zmm30
	call qz_vg_p521_mulk_ifma
	vmovdqu64 ZMMWORD PTR [rdx+0], zmm0
	vmovdqu64 ZMMWORD PTR [rdx+64], zmm1
	vmovdqu64 ZMMWORD PTR [rdx+128], zmm2
	vmovdqu64 ZMMWORD PTR [rdx+192], zmm3
	vmovdqu64 ZMMWORD PTR [rdx+256], zmm4
	vmovdqu64 ZMMWORD PTR [rdx+320], zmm5
	vmovdqu64 ZMMWORD PTR [rdx+384], zmm6
	vmovdqu64 ZMMWORD PTR [rdx+448], zmm7
	vmovdqu64 ZMMWORD PTR [rdx+512], zmm8
	vmovdqu64 ZMMWORD PTR [rdx+576], zmm9
	vmovdqu64 ZMMWORD PTR [rdx+640], zmm10
	ret
	.p2align 6


.globl qz_vg_p521_mul_ca_cb_ifma
.p2align 6

qz_vg_p521_mul_ca_cb_ifma:
	vmovdqu64 zmm0, ZMMWORD PTR [r8+0]
	vmovdqu64 zmm1, ZMMWORD PTR [r8+64]
	vmovdqu64 zmm2, ZMMWORD PTR [r8+128]
	vmovdqu64 zmm3, ZMMWORD PTR [r8+192]
	vmovdqu64 zmm4, ZMMWORD PTR [r8+256]
	vmovdqu64 zmm5, ZMMWORD PTR [r8+320]
	vmovdqu64 zmm6, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm7, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm8, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm9, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm10, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm11, ZMMWORD PTR [r9+0]
	vmovdqu64 zmm12, ZMMWORD PTR [r9+64]
	vmovdqu64 zmm13, ZMMWORD PTR [r9+128]
	vmovdqu64 zmm14, ZMMWORD PTR [r9+192]
	vmovdqu64 zmm15, ZMMWORD PTR [r9+256]
	vmovdqu64 zmm16, ZMMWORD PTR [r9+320]
	vmovdqu64 zmm17, ZMMWORD PTR [r9+384]
	vmovdqu64 zmm18, ZMMWORD PTR [r9+448]
	vmovdqu64 zmm19, ZMMWORD PTR [r9+512]
	vmovdqu64 zmm20, ZMMWORD PTR [r9+576]
	vmovdqu64 zmm21, ZMMWORD PTR [r9+640]
	vpbroadcastq zmm28, QWORD PTR [r10+448]
	vpbroadcastq zmm29, QWORD PTR [r10+160]
	vpsrlq zmm30, zmm0, 48
	vpandq zmm0, zmm0, zmm28
	vpsrlq zmm31, zmm1, 47
	vpandq zmm1, zmm1, zmm29
	vpaddq zmm1, zmm1, zmm30
	vpsrlq zmm30, zmm2, 48
	vpandq zmm2, zmm2, zmm28
	vpaddq zmm2, zmm2, zmm31
	vpsrlq zmm31, zmm3, 47
	vpandq zmm3, zmm3, zmm29
	vpaddq zmm3, zmm3, zmm30
	vpsrlq zmm30, zmm4, 47
	vpandq zmm4, zmm4, zmm29
	vpaddq zmm4, zmm4, zmm31
	vpsrlq zmm31, zmm5, 48
	vpandq zmm5, zmm5, zmm28
	vpaddq zmm5, zmm5, zmm30
	vpsrlq zmm30, zmm6, 47
	vpandq zmm6, zmm6, zmm29
	vpaddq zmm6, zmm6, zmm31
	vpsrlq zmm31, zmm7, 47
	vpandq zmm7, zmm7, zmm29
	vpaddq zmm7, zmm7, zmm30
	vpsrlq zmm30, zmm8, 48
	vpandq zmm8, zmm8, zmm28
	vpaddq zmm8, zmm8, zmm31
	vpsrlq zmm31, zmm9, 47
	vpandq zmm9, zmm9, zmm29
	vpaddq zmm9, zmm9, zmm30
	vpsrlq zmm30, zmm10, 47
	vpandq zmm10, zmm10, zmm29
	vpaddq zmm10, zmm10, zmm31
	vpaddq zmm0, zmm0, zmm30
	vpbroadcastq zmm28, QWORD PTR [r10+448]
	vpbroadcastq zmm29, QWORD PTR [r10+160]
	vpsrlq zmm30, zmm11, 48
	vpandq zmm11, zmm11, zmm28
	vpsrlq zmm31, zmm12, 47
	vpandq zmm12, zmm12, zmm29
	vpaddq zmm12, zmm12, zmm30
	vpsrlq zmm30, zmm13, 48
	vpandq zmm13, zmm13, zmm28
	vpaddq zmm13, zmm13, zmm31
	vpsrlq zmm31, zmm14, 47
	vpandq zmm14, zmm14, zmm29
	vpaddq zmm14, zmm14, zmm30
	vpsrlq zmm30, zmm15, 47
	vpandq zmm15, zmm15, zmm29
	vpaddq zmm15, zmm15, zmm31
	vpsrlq zmm31, zmm16, 48
	vpandq zmm16, zmm16, zmm28
	vpaddq zmm16, zmm16, zmm30
	vpsrlq zmm30, zmm17, 47
	vpandq zmm17, zmm17, zmm29
	vpaddq zmm17, zmm17, zmm31
	vpsrlq zmm31, zmm18, 47
	vpandq zmm18, zmm18, zmm29
	vpaddq zmm18, zmm18, zmm30
	vpsrlq zmm30, zmm19, 48
	vpandq zmm19, zmm19, zmm28
	vpaddq zmm19, zmm19, zmm31
	vpsrlq zmm31, zmm20, 47
	vpandq zmm20, zmm20, zmm29
	vpaddq zmm20, zmm20, zmm30
	vpsrlq zmm30, zmm21, 47
	vpandq zmm21, zmm21, zmm29
	vpaddq zmm21, zmm21, zmm31
	vpaddq zmm11, zmm11, zmm30
	call qz_vg_p521_mulk_ifma
	vmovdqu64 ZMMWORD PTR [rdx+0], zmm0
	vmovdqu64 ZMMWORD PTR [rdx+64], zmm1
	vmovdqu64 ZMMWORD PTR [rdx+128], zmm2
	vmovdqu64 ZMMWORD PTR [rdx+192], zmm3
	vmovdqu64 ZMMWORD PTR [rdx+256], zmm4
	vmovdqu64 ZMMWORD PTR [rdx+320], zmm5
	vmovdqu64 ZMMWORD PTR [rdx+384], zmm6
	vmovdqu64 ZMMWORD PTR [rdx+448], zmm7
	vmovdqu64 ZMMWORD PTR [rdx+512], zmm8
	vmovdqu64 ZMMWORD PTR [rdx+576], zmm9
	vmovdqu64 ZMMWORD PTR [rdx+640], zmm10
	ret
	.p2align 6


.globl qz_vg_p521_mul_ca_ifma
.p2align 6

qz_vg_p521_mul_ca_ifma:
	vmovdqu64 zmm0, ZMMWORD PTR [r8+0]
	vmovdqu64 zmm1, ZMMWORD PTR [r8+64]
	vmovdqu64 zmm2, ZMMWORD PTR [r8+128]
	vmovdqu64 zmm3, ZMMWORD PTR [r8+192]
	vmovdqu64 zmm4, ZMMWORD PTR [r8+256]
	vmovdqu64 zmm5, ZMMWORD PTR [r8+320]
	vmovdqu64 zmm6, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm7, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm8, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm9, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm10, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm11, ZMMWORD PTR [r9+0]
	vmovdqu64 zmm12, ZMMWORD PTR [r9+64]
	vmovdqu64 zmm13, ZMMWORD PTR [r9+128]
	vmovdqu64 zmm14, ZMMWORD PTR [r9+192]
	vmovdqu64 zmm15, ZMMWORD PTR [r9+256]
	vmovdqu64 zmm16, ZMMWORD PTR [r9+320]
	vmovdqu64 zmm17, ZMMWORD PTR [r9+384]
	vmovdqu64 zmm18, ZMMWORD PTR [r9+448]
	vmovdqu64 zmm19, ZMMWORD PTR [r9+512]
	vmovdqu64 zmm20, ZMMWORD PTR [r9+576]
	vmovdqu64 zmm21, ZMMWORD PTR [r9+640]
	vpbroadcastq zmm28, QWORD PTR [r10+448]
	vpbroadcastq zmm29, QWORD PTR [r10+160]
	vpsrlq zmm30, zmm0, 48
	vpandq zmm0, zmm0, zmm28
	vpsrlq zmm31, zmm1, 47
	vpandq zmm1, zmm1, zmm29
	vpaddq zmm1, zmm1, zmm30
	vpsrlq zmm30, zmm2, 48
	vpandq zmm2, zmm2, zmm28
	vpaddq zmm2, zmm2, zmm31
	vpsrlq zmm31, zmm3, 47
	vpandq zmm3, zmm3, zmm29
	vpaddq zmm3, zmm3, zmm30
	vpsrlq zmm30, zmm4, 47
	vpandq zmm4, zmm4, zmm29
	vpaddq zmm4, zmm4, zmm31
	vpsrlq zmm31, zmm5, 48
	vpandq zmm5, zmm5, zmm28
	vpaddq zmm5, zmm5, zmm30
	vpsrlq zmm30, zmm6, 47
	vpandq zmm6, zmm6, zmm29
	vpaddq zmm6, zmm6, zmm31
	vpsrlq zmm31, zmm7, 47
	vpandq zmm7, zmm7, zmm29
	vpaddq zmm7, zmm7, zmm30
	vpsrlq zmm30, zmm8, 48
	vpandq zmm8, zmm8, zmm28
	vpaddq zmm8, zmm8, zmm31
	vpsrlq zmm31, zmm9, 47
	vpandq zmm9, zmm9, zmm29
	vpaddq zmm9, zmm9, zmm30
	vpsrlq zmm30, zmm10, 47
	vpandq zmm10, zmm10, zmm29
	vpaddq zmm10, zmm10, zmm31
	vpaddq zmm0, zmm0, zmm30
	call qz_vg_p521_mulk_ifma
	vmovdqu64 ZMMWORD PTR [rdx+0], zmm0
	vmovdqu64 ZMMWORD PTR [rdx+64], zmm1
	vmovdqu64 ZMMWORD PTR [rdx+128], zmm2
	vmovdqu64 ZMMWORD PTR [rdx+192], zmm3
	vmovdqu64 ZMMWORD PTR [rdx+256], zmm4
	vmovdqu64 ZMMWORD PTR [rdx+320], zmm5
	vmovdqu64 ZMMWORD PTR [rdx+384], zmm6
	vmovdqu64 ZMMWORD PTR [rdx+448], zmm7
	vmovdqu64 ZMMWORD PTR [rdx+512], zmm8
	vmovdqu64 ZMMWORD PTR [rdx+576], zmm9
	vmovdqu64 ZMMWORD PTR [rdx+640], zmm10
	ret
	.p2align 6


.globl q_lin0
.p2align 6
q_lin0:
vmovdqu64 zmm16, ZMMWORD PTR [r8+0]
vpaddq zmm16, zmm16, QWORD PTR [r10+480]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+0]
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+64]
vpaddq zmm16, zmm16, QWORD PTR [r10+488]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+64]
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+128]
vpaddq zmm16, zmm16, QWORD PTR [r10+496]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+128]
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+192]
vpaddq zmm16, zmm16, QWORD PTR [r10+504]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+192]
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+256]
vpaddq zmm16, zmm16, QWORD PTR [r10+512]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+256]
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+320]
vpaddq zmm16, zmm16, QWORD PTR [r10+520]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+320]
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+384]
vpaddq zmm16, zmm16, QWORD PTR [r10+528]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+384]
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+448]
vpaddq zmm16, zmm16, QWORD PTR [r10+536]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+448]
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+512]
vpaddq zmm16, zmm16, QWORD PTR [r10+544]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+512]
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+576]
vpaddq zmm16, zmm16, QWORD PTR [r10+552]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+576]
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+640]
vpaddq zmm16, zmm16, QWORD PTR [r10+560]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+640]
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin1
.p2align 6
q_lin1:
vpbroadcastq zmm16, QWORD PTR [r10+568]
vmovdqu64 zmm17, [r8+0]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+0], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+576]
vmovdqu64 zmm17, [r8+64]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+64], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+584]
vmovdqu64 zmm17, [r8+128]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+128], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+592]
vmovdqu64 zmm17, [r8+192]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+192], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+600]
vmovdqu64 zmm17, [r8+256]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+256], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+608]
vmovdqu64 zmm17, [r8+320]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+320], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+616]
vmovdqu64 zmm17, [r8+384]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+384], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+624]
vmovdqu64 zmm17, [r8+448]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+448], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+632]
vmovdqu64 zmm17, [r8+512]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+512], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+640]
vmovdqu64 zmm17, [r8+576]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+576], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+648]
vmovdqu64 zmm17, [r8+640]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+640], zmm16
 ret

.globl q_lin2
.p2align 6
q_lin2:
vmovdqu64 zmm16, ZMMWORD PTR [r8+0]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+0]
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+64]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+64]
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+128]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+128]
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+192]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+192]
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+256]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+256]
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+320]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+320]
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+384]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+384]
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+448]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+448]
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+512]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+512]
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+576]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+576]
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+640]
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+640]
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin3
.p2align 6
q_lin3:
vmovdqu64 zmm16, ZMMWORD PTR [r8+0]
vpaddq zmm16, zmm16, QWORD PTR [r10+568]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+0]
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+64]
vpaddq zmm16, zmm16, QWORD PTR [r10+576]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+64]
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+128]
vpaddq zmm16, zmm16, QWORD PTR [r10+584]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+128]
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+192]
vpaddq zmm16, zmm16, QWORD PTR [r10+592]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+192]
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+256]
vpaddq zmm16, zmm16, QWORD PTR [r10+600]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+256]
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+320]
vpaddq zmm16, zmm16, QWORD PTR [r10+608]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+320]
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+384]
vpaddq zmm16, zmm16, QWORD PTR [r10+616]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+384]
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+448]
vpaddq zmm16, zmm16, QWORD PTR [r10+624]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+448]
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+512]
vpaddq zmm16, zmm16, QWORD PTR [r10+632]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+512]
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+576]
vpaddq zmm16, zmm16, QWORD PTR [r10+640]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+576]
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+640]
vpaddq zmm16, zmm16, QWORD PTR [r10+648]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+640]
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin4
.p2align 6
q_lin4:
vmovdqu64 zmm17, ZMMWORD PTR [r8+0]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+0]
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+64]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+64]
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+128]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+128]
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+192]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+192]
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+256]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+256]
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+320]
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+384]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+384]
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+448]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+448]
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+512]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+512]
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+576]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+576]
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+640]
vpsllq zmm16, zmm17, 1
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+640]
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin5
.p2align 6
q_lin5:
vmovdqu64 zmm16, ZMMWORD PTR [r8+0]
vpaddq zmm16, zmm16, QWORD PTR [r10+568]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+0]
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+64]
vpaddq zmm16, zmm16, QWORD PTR [r10+576]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+64]
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+128]
vpaddq zmm16, zmm16, QWORD PTR [r10+584]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+128]
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+192]
vpaddq zmm16, zmm16, QWORD PTR [r10+592]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+192]
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+256]
vpaddq zmm16, zmm16, QWORD PTR [r10+600]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+256]
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+320]
vpaddq zmm16, zmm16, QWORD PTR [r10+608]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+320]
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+384]
vpaddq zmm16, zmm16, QWORD PTR [r10+616]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+384]
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+448]
vpaddq zmm16, zmm16, QWORD PTR [r10+624]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+448]
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+512]
vpaddq zmm16, zmm16, QWORD PTR [r10+632]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+512]
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+576]
vpaddq zmm16, zmm16, QWORD PTR [r10+640]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+576]
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+640]
vpaddq zmm16, zmm16, QWORD PTR [r10+648]{1to8}
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+640]
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin6
.p2align 6
q_lin6:
vmovdqu64 zmm16, ZMMWORD PTR [r8+0]
vpaddq zmm16, zmm16, QWORD PTR [r10+656]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+0]
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+64]
vpaddq zmm16, zmm16, QWORD PTR [r10+664]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+64]
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+128]
vpaddq zmm16, zmm16, QWORD PTR [r10+672]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+128]
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+192]
vpaddq zmm16, zmm16, QWORD PTR [r10+680]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+192]
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+256]
vpaddq zmm16, zmm16, QWORD PTR [r10+688]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+256]
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+320]
vpaddq zmm16, zmm16, QWORD PTR [r10+696]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+320]
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+384]
vpaddq zmm16, zmm16, QWORD PTR [r10+704]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+384]
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+448]
vpaddq zmm16, zmm16, QWORD PTR [r10+712]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+448]
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+512]
vpaddq zmm16, zmm16, QWORD PTR [r10+720]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+512]
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+576]
vpaddq zmm16, zmm16, QWORD PTR [r10+728]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+576]
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+640]
vpaddq zmm16, zmm16, QWORD PTR [r10+736]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+640]
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin7
.p2align 6
q_lin7:
vmovdqu64 zmm16, ZMMWORD PTR [r8+0]
vpaddq zmm16, zmm16, QWORD PTR [r10+744]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+0]
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+64]
vpaddq zmm16, zmm16, QWORD PTR [r10+752]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+64]
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+128]
vpaddq zmm16, zmm16, QWORD PTR [r10+760]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+128]
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+192]
vpaddq zmm16, zmm16, QWORD PTR [r10+768]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+192]
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+256]
vpaddq zmm16, zmm16, QWORD PTR [r10+776]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+256]
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+320]
vpaddq zmm16, zmm16, QWORD PTR [r10+784]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+320]
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+384]
vpaddq zmm16, zmm16, QWORD PTR [r10+792]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+384]
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+448]
vpaddq zmm16, zmm16, QWORD PTR [r10+800]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+448]
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+512]
vpaddq zmm16, zmm16, QWORD PTR [r10+808]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+512]
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+576]
vpaddq zmm16, zmm16, QWORD PTR [r10+816]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+576]
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [r8+640]
vpaddq zmm16, zmm16, QWORD PTR [r10+824]{1to8}
vpsubq zmm16, zmm16, ZMMWORD PTR [r9+640]
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin8
.p2align 6
q_lin8:
vmovdqu64 zmm17, ZMMWORD PTR [r8+0]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+64]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+128]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+192]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+256]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+384]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+448]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+512]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+576]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+640]
vpsllq zmm16, zmm17, 1
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin9
.p2align 6
q_lin9:
vpbroadcastq zmm16, QWORD PTR [r10+832]
vmovdqu64 zmm17, [r8+0]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+0], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+840]
vmovdqu64 zmm17, [r8+64]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+64], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+848]
vmovdqu64 zmm17, [r8+128]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+128], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+856]
vmovdqu64 zmm17, [r8+192]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+192], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+864]
vmovdqu64 zmm17, [r8+256]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+256], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+872]
vmovdqu64 zmm17, [r8+320]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+320], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+880]
vmovdqu64 zmm17, [r8+384]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+384], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+888]
vmovdqu64 zmm17, [r8+448]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+448], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+896]
vmovdqu64 zmm17, [r8+512]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+512], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+904]
vmovdqu64 zmm17, [r8+576]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+576], zmm16
vpbroadcastq zmm16, QWORD PTR [r10+912]
vmovdqu64 zmm17, [r8+640]
vpsllq zmm30, zmm17, 1
vpsubq zmm16, zmm16, zmm30
vmovdqu64 [rdx+640], zmm16
 ret

.globl q_lin10
.p2align 6
q_lin10:
vpermq zmm17, ZMMWORD PTR [r8+0], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vpermq zmm17, ZMMWORD PTR [r8+64], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vpermq zmm17, ZMMWORD PTR [r8+128], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vpermq zmm17, ZMMWORD PTR [r8+192], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vpermq zmm17, ZMMWORD PTR [r8+256], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vpermq zmm17, ZMMWORD PTR [r8+320], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vpermq zmm17, ZMMWORD PTR [r8+384], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vpermq zmm17, ZMMWORD PTR [r8+448], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vpermq zmm17, ZMMWORD PTR [r8+512], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vpermq zmm17, ZMMWORD PTR [r8+576], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vpermq zmm17, ZMMWORD PTR [r8+640], 177
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin11
.p2align 6
q_lin11:
vpermq zmm17, ZMMWORD PTR [r8+0], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vpermq zmm17, ZMMWORD PTR [r8+64], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vpermq zmm17, ZMMWORD PTR [r8+128], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vpermq zmm17, ZMMWORD PTR [r8+192], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vpermq zmm17, ZMMWORD PTR [r8+256], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vpermq zmm17, ZMMWORD PTR [r8+320], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vpermq zmm17, ZMMWORD PTR [r8+384], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vpermq zmm17, ZMMWORD PTR [r8+448], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vpermq zmm17, ZMMWORD PTR [r8+512], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vpermq zmm17, ZMMWORD PTR [r8+576], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vpermq zmm17, ZMMWORD PTR [r8+640], 78
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin12
.p2align 6
q_lin12:
vmovdqu64 zmm17, ZMMWORD PTR [r8+0]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+0], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+64]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+128]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+192]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+256]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+384]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+448]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+512]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+512], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+576]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+576], zmm16
vmovdqu64 zmm17, ZMMWORD PTR [r8+640]
vshufi64x2 zmm17, zmm17, zmm17, 0x4e
vmovdqa64 zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdx+640], zmm16
 ret

.globl q_lin13
.p2align 6
q_lin13:
vmovdqu64 ymm16, YMMWORD PTR [r8+0]
vpaddq ymm16, ymm16, QWORD PTR [r10+568]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+0]
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+32]
vpaddq ymm16, ymm16, QWORD PTR [r10+576]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+32]
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+64]
vpaddq ymm16, ymm16, QWORD PTR [r10+584]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+64]
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+96]
vpaddq ymm16, ymm16, QWORD PTR [r10+592]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+96]
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+128]
vpaddq ymm16, ymm16, QWORD PTR [r10+600]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+128]
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+160]
vpaddq ymm16, ymm16, QWORD PTR [r10+608]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+160]
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+192]
vpaddq ymm16, ymm16, QWORD PTR [r10+616]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+192]
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+224]
vpaddq ymm16, ymm16, QWORD PTR [r10+624]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+224]
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+256]
vpaddq ymm16, ymm16, QWORD PTR [r10+632]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+256]
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+288]
vpaddq ymm16, ymm16, QWORD PTR [r10+640]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+288]
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+320]
vpaddq ymm16, ymm16, QWORD PTR [r10+648]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+320]
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin14
.p2align 6
q_lin14:
vpermq ymm17, YMMWORD PTR [r8+0], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vpermq ymm17, YMMWORD PTR [r8+32], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vpermq ymm17, YMMWORD PTR [r8+64], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vpermq ymm17, YMMWORD PTR [r8+96], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vpermq ymm17, YMMWORD PTR [r8+128], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vpermq ymm17, YMMWORD PTR [r8+160], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vpermq ymm17, YMMWORD PTR [r8+192], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vpermq ymm17, YMMWORD PTR [r8+224], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vpermq ymm17, YMMWORD PTR [r8+256], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vpermq ymm17, YMMWORD PTR [r8+288], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vpermq ymm17, YMMWORD PTR [r8+320], 177
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin15
.p2align 6
q_lin15:
vpermq ymm17, YMMWORD PTR [r8+0], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vpermq ymm17, YMMWORD PTR [r8+32], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vpermq ymm17, YMMWORD PTR [r8+64], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vpermq ymm17, YMMWORD PTR [r8+96], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vpermq ymm17, YMMWORD PTR [r8+128], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vpermq ymm17, YMMWORD PTR [r8+160], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vpermq ymm17, YMMWORD PTR [r8+192], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vpermq ymm17, YMMWORD PTR [r8+224], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vpermq ymm17, YMMWORD PTR [r8+256], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vpermq ymm17, YMMWORD PTR [r8+288], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vpermq ymm17, YMMWORD PTR [r8+320], 78
vmovdqa64 ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin16
.p2align 6
q_lin16:
vmovdqu64 ymm17, YMMWORD PTR [r8+0]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+32]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+64]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+96]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+128]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+160]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+192]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+224]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+256]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+288]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+320]
vpsllq ymm16, ymm17, 1
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin17
.p2align 6
q_lin17:
vmovdqu64 ymm16, YMMWORD PTR [r8+0]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+0]
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+32]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+32]
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+64]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+64]
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+96]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+96]
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+128]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+128]
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+160]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+160]
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+192]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+192]
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+224]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+224]
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+256]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+256]
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+288]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+288]
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+320]
vpaddq ymm16, ymm16, YMMWORD PTR [r9+320]
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin18
.p2align 6
q_lin18:
vmovdqu64 ymm17, YMMWORD PTR [r8+0]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+0]
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+32]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+32]
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+64]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+64]
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+96]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+96]
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+128]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+128]
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+160]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+160]
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+192]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+192]
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+224]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+224]
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+256]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+256]
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+288]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+288]
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+320]
vpsllq ymm16, ymm17, 1
vpsubq ymm16, ymm16, YMMWORD PTR [r9+320]
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin19
.p2align 6
q_lin19:
vmovdqu64 ymm16, YMMWORD PTR [r8+0]
vpaddq ymm16, ymm16, QWORD PTR [r10+744]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+0]
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+32]
vpaddq ymm16, ymm16, QWORD PTR [r10+752]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+32]
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+64]
vpaddq ymm16, ymm16, QWORD PTR [r10+760]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+64]
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+96]
vpaddq ymm16, ymm16, QWORD PTR [r10+768]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+96]
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+128]
vpaddq ymm16, ymm16, QWORD PTR [r10+776]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+128]
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+160]
vpaddq ymm16, ymm16, QWORD PTR [r10+784]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+160]
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+192]
vpaddq ymm16, ymm16, QWORD PTR [r10+792]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+192]
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+224]
vpaddq ymm16, ymm16, QWORD PTR [r10+800]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+224]
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+256]
vpaddq ymm16, ymm16, QWORD PTR [r10+808]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+256]
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+288]
vpaddq ymm16, ymm16, QWORD PTR [r10+816]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+288]
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+320]
vpaddq ymm16, ymm16, QWORD PTR [r10+824]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+320]
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin20
.p2align 6
q_lin20:
vmovdqu64 ymm16, YMMWORD PTR [r8+0]
vpaddq ymm16, ymm16, QWORD PTR [r10+656]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+0]
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+32]
vpaddq ymm16, ymm16, QWORD PTR [r10+664]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+32]
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+64]
vpaddq ymm16, ymm16, QWORD PTR [r10+672]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+64]
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+96]
vpaddq ymm16, ymm16, QWORD PTR [r10+680]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+96]
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+128]
vpaddq ymm16, ymm16, QWORD PTR [r10+688]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+128]
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+160]
vpaddq ymm16, ymm16, QWORD PTR [r10+696]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+160]
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+192]
vpaddq ymm16, ymm16, QWORD PTR [r10+704]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+192]
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+224]
vpaddq ymm16, ymm16, QWORD PTR [r10+712]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+224]
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+256]
vpaddq ymm16, ymm16, QWORD PTR [r10+720]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+256]
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+288]
vpaddq ymm16, ymm16, QWORD PTR [r10+728]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+288]
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+320]
vpaddq ymm16, ymm16, QWORD PTR [r10+736]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+320]
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin21
.p2align 6
q_lin21:
vmovdqu64 ymm16, YMMWORD PTR [r8+0]
vpaddq ymm16, ymm16, QWORD PTR [r10+480]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+0]
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+32]
vpaddq ymm16, ymm16, QWORD PTR [r10+488]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+32]
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+64]
vpaddq ymm16, ymm16, QWORD PTR [r10+496]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+64]
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+96]
vpaddq ymm16, ymm16, QWORD PTR [r10+504]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+96]
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+128]
vpaddq ymm16, ymm16, QWORD PTR [r10+512]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+128]
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+160]
vpaddq ymm16, ymm16, QWORD PTR [r10+520]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+160]
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+192]
vpaddq ymm16, ymm16, QWORD PTR [r10+528]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+192]
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+224]
vpaddq ymm16, ymm16, QWORD PTR [r10+536]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+224]
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+256]
vpaddq ymm16, ymm16, QWORD PTR [r10+544]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+256]
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+288]
vpaddq ymm16, ymm16, QWORD PTR [r10+552]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+288]
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+320]
vpaddq ymm16, ymm16, QWORD PTR [r10+560]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+320]
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin22
.p2align 6
q_lin22:
vmovdqu64 ymm17, YMMWORD PTR [r8+0]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+32]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+64]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+96]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+128]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+160]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+192]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+224]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+256]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+288]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm17, YMMWORD PTR [r8+320]
vpsllq ymm16, ymm17, 1
vpaddq ymm16, ymm16, ymm17
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin23
.p2align 6
q_lin23:
vmovdqu64 ymm16, YMMWORD PTR [r8+0]
vpaddq ymm16, ymm16, QWORD PTR [r10+744]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+0]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+32]
vpaddq ymm16, ymm16, QWORD PTR [r10+752]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+32]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+64]
vpaddq ymm16, ymm16, QWORD PTR [r10+760]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+64]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+96]
vpaddq ymm16, ymm16, QWORD PTR [r10+768]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+96]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+128]
vpaddq ymm16, ymm16, QWORD PTR [r10+776]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+128]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+160]
vpaddq ymm16, ymm16, QWORD PTR [r10+784]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+160]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+192]
vpaddq ymm16, ymm16, QWORD PTR [r10+792]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+224]
vpaddq ymm16, ymm16, QWORD PTR [r10+800]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+224]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+256]
vpaddq ymm16, ymm16, QWORD PTR [r10+808]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+256]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+288]
vpaddq ymm16, ymm16, QWORD PTR [r10+816]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+288]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+320]
vpaddq ymm16, ymm16, QWORD PTR [r10+824]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+320]
vpsubq ymm16, ymm16, ymm17
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin24
.p2align 6
q_lin24:
vmovdqu64 ymm16, YMMWORD PTR [r8+0]
vpaddq ymm16, ymm16, QWORD PTR [r10+656]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+0]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+32]
vpaddq ymm16, ymm16, QWORD PTR [r10+664]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+32]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+64]
vpaddq ymm16, ymm16, QWORD PTR [r10+672]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+64]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+96]
vpaddq ymm16, ymm16, QWORD PTR [r10+680]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+96]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+128]
vpaddq ymm16, ymm16, QWORD PTR [r10+688]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+128]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+160]
vpaddq ymm16, ymm16, QWORD PTR [r10+696]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+160]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+192]
vpaddq ymm16, ymm16, QWORD PTR [r10+704]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+224]
vpaddq ymm16, ymm16, QWORD PTR [r10+712]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+224]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+256]
vpaddq ymm16, ymm16, QWORD PTR [r10+720]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+256]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+288]
vpaddq ymm16, ymm16, QWORD PTR [r10+728]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+288]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+320]
vpaddq ymm16, ymm16, QWORD PTR [r10+736]{1to4}
vmovdqu64 ymm17, YMMWORD PTR [r9+320]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin25
.p2align 6
q_lin25:
vmovdqu64 ymm16, YMMWORD PTR [r8+0]
vpaddq ymm16, ymm16, QWORD PTR [r10+832]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+0]
vmovdqu64 YMMWORD PTR [rdx+0], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+32]
vpaddq ymm16, ymm16, QWORD PTR [r10+840]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+32]
vmovdqu64 YMMWORD PTR [rdx+32], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+64]
vpaddq ymm16, ymm16, QWORD PTR [r10+848]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+64]
vmovdqu64 YMMWORD PTR [rdx+64], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+96]
vpaddq ymm16, ymm16, QWORD PTR [r10+856]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+96]
vmovdqu64 YMMWORD PTR [rdx+96], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+128]
vpaddq ymm16, ymm16, QWORD PTR [r10+864]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+128]
vmovdqu64 YMMWORD PTR [rdx+128], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+160]
vpaddq ymm16, ymm16, QWORD PTR [r10+872]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+160]
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+192]
vpaddq ymm16, ymm16, QWORD PTR [r10+880]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+192]
vmovdqu64 YMMWORD PTR [rdx+192], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+224]
vpaddq ymm16, ymm16, QWORD PTR [r10+888]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+224]
vmovdqu64 YMMWORD PTR [rdx+224], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+256]
vpaddq ymm16, ymm16, QWORD PTR [r10+896]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+256]
vmovdqu64 YMMWORD PTR [rdx+256], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+288]
vpaddq ymm16, ymm16, QWORD PTR [r10+904]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+288]
vmovdqu64 YMMWORD PTR [rdx+288], ymm16
vmovdqu64 ymm16, YMMWORD PTR [r8+320]
vpaddq ymm16, ymm16, QWORD PTR [r10+912]{1to4}
vpsubq ymm16, ymm16, YMMWORD PTR [r9+320]
vmovdqu64 YMMWORD PTR [rdx+320], ymm16
 ret

.globl q_lin26
.p2align 6
q_lin26:
vpbroadcastq ymm16, QWORD PTR [r10+744]
vmovdqu64 ymm17, [r8+0]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+0]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+0], ymm16
vpbroadcastq ymm16, QWORD PTR [r10+752]
vmovdqu64 ymm17, [r8+32]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+32]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+32], ymm16
vpbroadcastq ymm16, QWORD PTR [r10+760]
vmovdqu64 ymm17, [r8+64]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+64]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+64], ymm16
vpbroadcastq ymm16, QWORD PTR [r10+768]
vmovdqu64 ymm17, [r8+96]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+96]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+96], ymm16
vpbroadcastq ymm16, QWORD PTR [r10+776]
vmovdqu64 ymm17, [r8+128]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+128]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+128], ymm16
vpbroadcastq ymm16, QWORD PTR [r10+784]
vmovdqu64 ymm17, [r8+160]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+160]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+160], ymm16
vpbroadcastq ymm16, QWORD PTR [r10+792]
vmovdqu64 ymm17, [r8+192]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+192]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+192], ymm16
vpbroadcastq ymm16, QWORD PTR [r10+800]
vmovdqu64 ymm17, [r8+224]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+224]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+224], ymm16
vpbroadcastq ymm16, QWORD PTR [r10+808]
vmovdqu64 ymm17, [r8+256]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+256]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+256], ymm16
vpbroadcastq ymm16, QWORD PTR [r10+816]
vmovdqu64 ymm17, [r8+288]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+288]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+288], ymm16
vpbroadcastq ymm16, QWORD PTR [r10+824]
vmovdqu64 ymm17, [r8+320]
vpsubq ymm16, ymm16, ymm17
vmovdqu64 ymm17, [r9+320]
vpsllq ymm30, ymm17, 1
vpsubq ymm16, ymm16, ymm30
vmovdqu64 [rdx+320], ymm16
 ret

.globl q_leaf8
.p2align 6
q_leaf8:
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	mov rdx, rcx
	add rdx, 1
	and rcx, 44
	add rax, rcx
	mov rcx, rax
	shl rcx, 1
	add rcx, rax
	shl rcx, 2
	add rcx, rdx
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3024]
	and rcx, 7
	shr rax, cl
	and rax, 1365
	mov rdx, rax
	shr rdx, 1
	or rax, rdx
	and rax, 819
	mov rdx, rax
	shr rdx, 2
	or rax, rdx
	and rax, 3855
	mov rdx, rax
	shr rdx, 4
	or rax, rdx
	and rax, 255
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	mov r9, rdx
	and rdx, 31
	and rax, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	and rcx, 44
	add rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, [rip+VG_P521_HCOMB6]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 7232
	mov ecx, 9
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 20b
	mov rdx, rdi
	add rdx, 7232
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+0], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+64], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+80], zmm0
	mov [r13+1536], r9
add rbx, 1
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	mov rdx, rcx
	add rdx, 1
	and rcx, 44
	add rax, rcx
	mov rcx, rax
	shl rcx, 1
	add rcx, rax
	shl rcx, 2
	add rcx, rdx
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3024]
	and rcx, 7
	shr rax, cl
	and rax, 1365
	mov rdx, rax
	shr rdx, 1
	or rax, rdx
	and rax, 819
	mov rdx, rax
	shr rdx, 2
	or rax, rdx
	and rax, 3855
	mov rdx, rax
	shr rdx, 4
	or rax, rdx
	and rax, 255
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	mov r9, rdx
	and rdx, 31
	and rax, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	and rcx, 44
	add rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, [rip+VG_P521_HCOMB6]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 7232
	mov ecx, 9
21:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 21b
	mov rdx, rdi
	add rdx, 7232
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+192], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+256], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+272], zmm0
	mov [r13+1544], r9
add rbx, 1
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	mov rdx, rcx
	add rdx, 1
	and rcx, 44
	add rax, rcx
	mov rcx, rax
	shl rcx, 1
	add rcx, rax
	shl rcx, 2
	add rcx, rdx
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3024]
	and rcx, 7
	shr rax, cl
	and rax, 1365
	mov rdx, rax
	shr rdx, 1
	or rax, rdx
	and rax, 819
	mov rdx, rax
	shr rdx, 2
	or rax, rdx
	and rax, 3855
	mov rdx, rax
	shr rdx, 4
	or rax, rdx
	and rax, 255
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	mov r9, rdx
	and rdx, 31
	and rax, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	and rcx, 44
	add rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, [rip+VG_P521_HCOMB6]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 7232
	mov ecx, 9
22:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 22b
	mov rdx, rdi
	add rdx, 7232
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+384], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+448], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+464], zmm0
	mov [r13+1552], r9
add rbx, 1
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	mov rdx, rcx
	add rdx, 1
	and rcx, 44
	add rax, rcx
	mov rcx, rax
	shl rcx, 1
	add rcx, rax
	shl rcx, 2
	add rcx, rdx
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3024]
	and rcx, 7
	shr rax, cl
	and rax, 1365
	mov rdx, rax
	shr rdx, 1
	or rax, rdx
	and rax, 819
	mov rdx, rax
	shr rdx, 2
	or rax, rdx
	and rax, 3855
	mov rdx, rax
	shr rdx, 4
	or rax, rdx
	and rax, 255
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	mov r9, rdx
	and rdx, 31
	and rax, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	and rcx, 44
	add rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, [rip+VG_P521_HCOMB6]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 7232
	mov ecx, 9
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	add rdx, 7232
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+576], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+640], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+656], zmm0
	mov [r13+1560], r9
add rbx, 1
add rbx, 40
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	mov rdx, rcx
	add rdx, 1
	and rcx, 44
	add rax, rcx
	mov rcx, rax
	shl rcx, 1
	add rcx, rax
	shl rcx, 2
	add rcx, rdx
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3024]
	and rcx, 7
	shr rax, cl
	and rax, 1365
	mov rdx, rax
	shr rdx, 1
	or rax, rdx
	and rax, 819
	mov rdx, rax
	shr rdx, 2
	or rax, rdx
	and rax, 3855
	mov rdx, rax
	shr rdx, 4
	or rax, rdx
	and rax, 255
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	mov r9, rdx
	and rdx, 31
	and rax, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	and rcx, 44
	add rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, [rip+VG_P521_HCOMB6]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 7232
	mov ecx, 9
24:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 24b
	mov rdx, rdi
	add rdx, 7232
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+768], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+832], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+848], zmm0
	mov [r13+1568], r9
add rbx, 1
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	mov rdx, rcx
	add rdx, 1
	and rcx, 44
	add rax, rcx
	mov rcx, rax
	shl rcx, 1
	add rcx, rax
	shl rcx, 2
	add rcx, rdx
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3024]
	and rcx, 7
	shr rax, cl
	and rax, 1365
	mov rdx, rax
	shr rdx, 1
	or rax, rdx
	and rax, 819
	mov rdx, rax
	shr rdx, 2
	or rax, rdx
	and rax, 3855
	mov rdx, rax
	shr rdx, 4
	or rax, rdx
	and rax, 255
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	mov r9, rdx
	and rdx, 31
	and rax, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	and rcx, 44
	add rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, [rip+VG_P521_HCOMB6]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 7232
	mov ecx, 9
25:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 25b
	mov rdx, rdi
	add rdx, 7232
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+960], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+1024], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+1040], zmm0
	mov [r13+1576], r9
add rbx, 1
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	mov rdx, rcx
	add rdx, 1
	and rcx, 44
	add rax, rcx
	mov rcx, rax
	shl rcx, 1
	add rcx, rax
	shl rcx, 2
	add rcx, rdx
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3024]
	and rcx, 7
	shr rax, cl
	and rax, 1365
	mov rdx, rax
	shr rdx, 1
	or rax, rdx
	and rax, 819
	mov rdx, rax
	shr rdx, 2
	or rax, rdx
	and rax, 3855
	mov rdx, rax
	shr rdx, 4
	or rax, rdx
	and rax, 255
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	mov r9, rdx
	and rdx, 31
	and rax, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	and rcx, 44
	add rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, [rip+VG_P521_HCOMB6]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 7232
	mov ecx, 9
26:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 26b
	mov rdx, rdi
	add rdx, 7232
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+1152], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+1216], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+1232], zmm0
	mov [r13+1584], r9
add rbx, 1
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	mov rdx, rcx
	add rdx, 1
	and rcx, 44
	add rax, rcx
	mov rcx, rax
	shl rcx, 1
	add rcx, rax
	shl rcx, 2
	add rcx, rdx
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3024]
	and rcx, 7
	shr rax, cl
	and rax, 1365
	mov rdx, rax
	shr rdx, 1
	or rax, rdx
	and rax, 819
	mov rdx, rax
	shr rdx, 2
	or rax, rdx
	and rax, 3855
	mov rdx, rax
	shr rdx, 4
	or rax, rdx
	and rax, 255
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	mov r9, rdx
	and rdx, 31
	and rax, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	and rcx, 44
	add rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, [rip+VG_P521_HCOMB6]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 7232
	mov ecx, 9
27:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 27b
	mov rdx, rdi
	add rdx, 7232
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+1344], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+1408], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [r13+1424], zmm0
	mov [r13+1592], r9
add rbx, 1
sub rbx, 44
vpbroadcastq zmm28, [r10+448]
vpbroadcastq zmm27, [r10+160]
vmovdqu64 zmm29, [r13+1536]
mov eax, 2
kmovw k1, eax
mov eax, 4
kmovw k2, eax
mov eax, 8
kmovw k3, eax
mov eax, 16
kmovw k4, eax
mov eax, 32
kmovw k5, eax
mov eax, 64
kmovw k6, eax
mov eax, 128
kmovw k7, eax
vpbroadcastq zmm0, [r13+6]
vpbroadcastq zmm0{k1}, [r13+198]
vpbroadcastq zmm0{k2}, [r13+390]
vpbroadcastq zmm0{k3}, [r13+582]
vpbroadcastq zmm0{k4}, [r13+774]
vpbroadcastq zmm0{k5}, [r13+966]
vpbroadcastq zmm0{k6}, [r13+1158]
vpbroadcastq zmm0{k7}, [r13+1350]
vpsrlq zmm0, zmm0, 7
vpandq zmm0, zmm0, zmm28
vmovdqu64 [r15+0], zmm0
vpbroadcastq zmm0, [r13+12]
vpbroadcastq zmm0{k1}, [r13+204]
vpbroadcastq zmm0{k2}, [r13+396]
vpbroadcastq zmm0{k3}, [r13+588]
vpbroadcastq zmm0{k4}, [r13+780]
vpbroadcastq zmm0{k5}, [r13+972]
vpbroadcastq zmm0{k6}, [r13+1164]
vpbroadcastq zmm0{k7}, [r13+1356]
vpsrlq zmm0, zmm0, 7
vpandq zmm0, zmm0, zmm27
vmovdqu64 [r15+64], zmm0
vpbroadcastq zmm0, [r13+18]
vpbroadcastq zmm0{k1}, [r13+210]
vpbroadcastq zmm0{k2}, [r13+402]
vpbroadcastq zmm0{k3}, [r13+594]
vpbroadcastq zmm0{k4}, [r13+786]
vpbroadcastq zmm0{k5}, [r13+978]
vpbroadcastq zmm0{k6}, [r13+1170]
vpbroadcastq zmm0{k7}, [r13+1362]
vpsrlq zmm0, zmm0, 6
vpandq zmm0, zmm0, zmm28
vmovdqu64 [r15+128], zmm0
vpbroadcastq zmm0, [r13+24]
vpbroadcastq zmm0{k1}, [r13+216]
vpbroadcastq zmm0{k2}, [r13+408]
vpbroadcastq zmm0{k3}, [r13+600]
vpbroadcastq zmm0{k4}, [r13+792]
vpbroadcastq zmm0{k5}, [r13+984]
vpbroadcastq zmm0{k6}, [r13+1176]
vpbroadcastq zmm0{k7}, [r13+1368]
vpsrlq zmm0, zmm0, 6
vpandq zmm0, zmm0, zmm27
vmovdqu64 [r15+192], zmm0
vpbroadcastq zmm0, [r13+30]
vpbroadcastq zmm0{k1}, [r13+222]
vpbroadcastq zmm0{k2}, [r13+414]
vpbroadcastq zmm0{k3}, [r13+606]
vpbroadcastq zmm0{k4}, [r13+798]
vpbroadcastq zmm0{k5}, [r13+990]
vpbroadcastq zmm0{k6}, [r13+1182]
vpbroadcastq zmm0{k7}, [r13+1374]
vpsrlq zmm0, zmm0, 5
vpandq zmm0, zmm0, zmm27
vmovdqu64 [r15+256], zmm0
vpbroadcastq zmm0, [r13+36]
vpbroadcastq zmm0{k1}, [r13+228]
vpbroadcastq zmm0{k2}, [r13+420]
vpbroadcastq zmm0{k3}, [r13+612]
vpbroadcastq zmm0{k4}, [r13+804]
vpbroadcastq zmm0{k5}, [r13+996]
vpbroadcastq zmm0{k6}, [r13+1188]
vpbroadcastq zmm0{k7}, [r13+1380]
vpsrlq zmm0, zmm0, 4
vpandq zmm0, zmm0, zmm28
vmovdqu64 [r15+320], zmm0
vpbroadcastq zmm0, [r13+42]
vpbroadcastq zmm0{k1}, [r13+234]
vpbroadcastq zmm0{k2}, [r13+426]
vpbroadcastq zmm0{k3}, [r13+618]
vpbroadcastq zmm0{k4}, [r13+810]
vpbroadcastq zmm0{k5}, [r13+1002]
vpbroadcastq zmm0{k6}, [r13+1194]
vpbroadcastq zmm0{k7}, [r13+1386]
vpsrlq zmm0, zmm0, 4
vpandq zmm0, zmm0, zmm27
vmovdqu64 [r15+384], zmm0
vpbroadcastq zmm0, [r13+48]
vpbroadcastq zmm0{k1}, [r13+240]
vpbroadcastq zmm0{k2}, [r13+432]
vpbroadcastq zmm0{k3}, [r13+624]
vpbroadcastq zmm0{k4}, [r13+816]
vpbroadcastq zmm0{k5}, [r13+1008]
vpbroadcastq zmm0{k6}, [r13+1200]
vpbroadcastq zmm0{k7}, [r13+1392]
vpsrlq zmm0, zmm0, 3
vpandq zmm0, zmm0, zmm27
vmovdqu64 [r15+448], zmm0
vpbroadcastq zmm0, [r13+54]
vpbroadcastq zmm0{k1}, [r13+246]
vpbroadcastq zmm0{k2}, [r13+438]
vpbroadcastq zmm0{k3}, [r13+630]
vpbroadcastq zmm0{k4}, [r13+822]
vpbroadcastq zmm0{k5}, [r13+1014]
vpbroadcastq zmm0{k6}, [r13+1206]
vpbroadcastq zmm0{k7}, [r13+1398]
vpsrlq zmm0, zmm0, 2
vpandq zmm0, zmm0, zmm28
vmovdqu64 [r15+512], zmm0
vpbroadcastq zmm0, [r13+60]
vpbroadcastq zmm0{k1}, [r13+252]
vpbroadcastq zmm0{k2}, [r13+444]
vpbroadcastq zmm0{k3}, [r13+636]
vpbroadcastq zmm0{k4}, [r13+828]
vpbroadcastq zmm0{k5}, [r13+1020]
vpbroadcastq zmm0{k6}, [r13+1212]
vpbroadcastq zmm0{k7}, [r13+1404]
vpsrlq zmm0, zmm0, 2
vpbroadcastq zmm1, [r13+0]
vpbroadcastq zmm1{k1}, [r13+192]
vpbroadcastq zmm1{k2}, [r13+384]
vpbroadcastq zmm1{k3}, [r13+576]
vpbroadcastq zmm1{k4}, [r13+768]
vpbroadcastq zmm1{k5}, [r13+960]
vpbroadcastq zmm1{k6}, [r13+1152]
vpbroadcastq zmm1{k7}, [r13+1344]
vpsllq zmm1, zmm1, 39
vpaddq zmm0, zmm0, zmm1
vpandq zmm0, zmm0, zmm27
vmovdqu64 [r15+576], zmm0
vpbroadcastq zmm0, [r13+1]
vpbroadcastq zmm0{k1}, [r13+193]
vpbroadcastq zmm0{k2}, [r13+385]
vpbroadcastq zmm0{k3}, [r13+577]
vpbroadcastq zmm0{k4}, [r13+769]
vpbroadcastq zmm0{k5}, [r13+961]
vpbroadcastq zmm0{k6}, [r13+1153]
vpbroadcastq zmm0{k7}, [r13+1345]
vpandq zmm0, zmm0, zmm27
vmovdqu64 [r15+640], zmm0
vpbroadcastq zmm0, [r13+78]
vpbroadcastq zmm0{k1}, [r13+270]
vpbroadcastq zmm0{k2}, [r13+462]
vpbroadcastq zmm0{k3}, [r13+654]
vpbroadcastq zmm0{k4}, [r13+846]
vpbroadcastq zmm0{k5}, [r13+1038]
vpbroadcastq zmm0{k6}, [r13+1230]
vpbroadcastq zmm0{k7}, [r13+1422]
vpsrlq zmm0, zmm0, 7
vpandq zmm0, zmm0, zmm28
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+704], zmm0
vpbroadcastq zmm0, [r13+84]
vpbroadcastq zmm0{k1}, [r13+276]
vpbroadcastq zmm0{k2}, [r13+468]
vpbroadcastq zmm0{k3}, [r13+660]
vpbroadcastq zmm0{k4}, [r13+852]
vpbroadcastq zmm0{k5}, [r13+1044]
vpbroadcastq zmm0{k6}, [r13+1236]
vpbroadcastq zmm0{k7}, [r13+1428]
vpsrlq zmm0, zmm0, 7
vpandq zmm0, zmm0, zmm27
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+768], zmm0
vpbroadcastq zmm0, [r13+90]
vpbroadcastq zmm0{k1}, [r13+282]
vpbroadcastq zmm0{k2}, [r13+474]
vpbroadcastq zmm0{k3}, [r13+666]
vpbroadcastq zmm0{k4}, [r13+858]
vpbroadcastq zmm0{k5}, [r13+1050]
vpbroadcastq zmm0{k6}, [r13+1242]
vpbroadcastq zmm0{k7}, [r13+1434]
vpsrlq zmm0, zmm0, 6
vpandq zmm0, zmm0, zmm28
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+832], zmm0
vpbroadcastq zmm0, [r13+96]
vpbroadcastq zmm0{k1}, [r13+288]
vpbroadcastq zmm0{k2}, [r13+480]
vpbroadcastq zmm0{k3}, [r13+672]
vpbroadcastq zmm0{k4}, [r13+864]
vpbroadcastq zmm0{k5}, [r13+1056]
vpbroadcastq zmm0{k6}, [r13+1248]
vpbroadcastq zmm0{k7}, [r13+1440]
vpsrlq zmm0, zmm0, 6
vpandq zmm0, zmm0, zmm27
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+896], zmm0
vpbroadcastq zmm0, [r13+102]
vpbroadcastq zmm0{k1}, [r13+294]
vpbroadcastq zmm0{k2}, [r13+486]
vpbroadcastq zmm0{k3}, [r13+678]
vpbroadcastq zmm0{k4}, [r13+870]
vpbroadcastq zmm0{k5}, [r13+1062]
vpbroadcastq zmm0{k6}, [r13+1254]
vpbroadcastq zmm0{k7}, [r13+1446]
vpsrlq zmm0, zmm0, 5
vpandq zmm0, zmm0, zmm27
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+960], zmm0
vpbroadcastq zmm0, [r13+108]
vpbroadcastq zmm0{k1}, [r13+300]
vpbroadcastq zmm0{k2}, [r13+492]
vpbroadcastq zmm0{k3}, [r13+684]
vpbroadcastq zmm0{k4}, [r13+876]
vpbroadcastq zmm0{k5}, [r13+1068]
vpbroadcastq zmm0{k6}, [r13+1260]
vpbroadcastq zmm0{k7}, [r13+1452]
vpsrlq zmm0, zmm0, 4
vpandq zmm0, zmm0, zmm28
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+1024], zmm0
vpbroadcastq zmm0, [r13+114]
vpbroadcastq zmm0{k1}, [r13+306]
vpbroadcastq zmm0{k2}, [r13+498]
vpbroadcastq zmm0{k3}, [r13+690]
vpbroadcastq zmm0{k4}, [r13+882]
vpbroadcastq zmm0{k5}, [r13+1074]
vpbroadcastq zmm0{k6}, [r13+1266]
vpbroadcastq zmm0{k7}, [r13+1458]
vpsrlq zmm0, zmm0, 4
vpandq zmm0, zmm0, zmm27
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+1088], zmm0
vpbroadcastq zmm0, [r13+120]
vpbroadcastq zmm0{k1}, [r13+312]
vpbroadcastq zmm0{k2}, [r13+504]
vpbroadcastq zmm0{k3}, [r13+696]
vpbroadcastq zmm0{k4}, [r13+888]
vpbroadcastq zmm0{k5}, [r13+1080]
vpbroadcastq zmm0{k6}, [r13+1272]
vpbroadcastq zmm0{k7}, [r13+1464]
vpsrlq zmm0, zmm0, 3
vpandq zmm0, zmm0, zmm27
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+1152], zmm0
vpbroadcastq zmm0, [r13+126]
vpbroadcastq zmm0{k1}, [r13+318]
vpbroadcastq zmm0{k2}, [r13+510]
vpbroadcastq zmm0{k3}, [r13+702]
vpbroadcastq zmm0{k4}, [r13+894]
vpbroadcastq zmm0{k5}, [r13+1086]
vpbroadcastq zmm0{k6}, [r13+1278]
vpbroadcastq zmm0{k7}, [r13+1470]
vpsrlq zmm0, zmm0, 2
vpandq zmm0, zmm0, zmm28
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+1216], zmm0
vpbroadcastq zmm0, [r13+132]
vpbroadcastq zmm0{k1}, [r13+324]
vpbroadcastq zmm0{k2}, [r13+516]
vpbroadcastq zmm0{k3}, [r13+708]
vpbroadcastq zmm0{k4}, [r13+900]
vpbroadcastq zmm0{k5}, [r13+1092]
vpbroadcastq zmm0{k6}, [r13+1284]
vpbroadcastq zmm0{k7}, [r13+1476]
vpsrlq zmm0, zmm0, 2
vpbroadcastq zmm1, [r13+72]
vpbroadcastq zmm1{k1}, [r13+264]
vpbroadcastq zmm1{k2}, [r13+456]
vpbroadcastq zmm1{k3}, [r13+648]
vpbroadcastq zmm1{k4}, [r13+840]
vpbroadcastq zmm1{k5}, [r13+1032]
vpbroadcastq zmm1{k6}, [r13+1224]
vpbroadcastq zmm1{k7}, [r13+1416]
vpsllq zmm1, zmm1, 39
vpaddq zmm0, zmm0, zmm1
vpandq zmm0, zmm0, zmm27
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+1280], zmm0
vpbroadcastq zmm0, [r13+73]
vpbroadcastq zmm0{k1}, [r13+265]
vpbroadcastq zmm0{k2}, [r13+457]
vpbroadcastq zmm0{k3}, [r13+649]
vpbroadcastq zmm0{k4}, [r13+841]
vpbroadcastq zmm0{k5}, [r13+1033]
vpbroadcastq zmm0{k6}, [r13+1225]
vpbroadcastq zmm0{k7}, [r13+1417]
vpandq zmm0, zmm0, zmm27
vpxorq zmm0, zmm0, zmm29
vpsubq zmm0, zmm0, zmm29
vmovdqu64 [r15+1344], zmm0

 ret

.section .rodata
.p2align 6
q_KT: .quad 3377699720527867,3377699720527867,3377699720527867,3377699720527867,2533274790395903,2533274790395903,2533274790395903,2533274790395903,1407374883553275,1407374883553275,1407374883553275,1407374883553275,844424930131962,844424930131962,844424930131962,844424930131962,703687441776639,703687441776639,703687441776639,703687441776639,140737488355327,140737488355327,140737488355327,140737488355327,844424930131956,844424930131956,844424930131956,844424930131956,140737488355319,140737488355319,140737488355319,140737488355319,140737488355323,140737488355323,140737488355323,140737488355323,140737488355325,140737488355325,140737488355325,140737488355325,555631604026832970,555631604026832970,555631604026832970,555631604026832970,833447406040248468,833447406040248468,833447406040248468,833447406040248468,1111263208053663966,1111263208053663966,1111263208053663966,1111263208053663966,277815802013415498,277815802013415498,277815802013415498,277815802013415498,281474976710655,281474976710655,281474976710655,281474976710655,281474976710655,140737488355327,281474976710655,140737488355327,140737488355327,281474976710655,140737488355327,140737488355327,281474976710655,140737488355327,140737488355327,562949953421310,281474976710654,562949953421310,281474976710654,281474976710654,562949953421310,281474976710654,281474976710654,562949953421310,281474976710654,281474976710654,844424930131965,422212465065981,844424930131965,422212465065981,422212465065981,844424930131965,422212465065981,422212465065981,844424930131965,422212465065981,422212465065981,1125899906842620,562949953421308,1125899906842620,562949953421308,562949953421308,1125899906842620,562949953421308,562949953421308,1125899906842620,562949953421308,562949953421308,1407374883553275,703687441776635,1407374883553275,703687441776635,703687441776635,1407374883553275,703687441776635,703687441776635,1407374883553275,703687441776635,703687441776635,1688849860263930,844424930131962,1688849860263930,844424930131962,844424930131962,1688849860263930,844424930131962,844424930131962,1688849860263930,844424930131962,844424930131962,1970324836974585,985162418487289,1970324836974585,985162418487289,985162418487289,1970324836974585,985162418487289,985162418487289,1970324836974585,985162418487289,985162418487289,2251799813685240,1125899906842616,2251799813685240,1125899906842616,1125899906842616,2251799813685240,1125899906842616,1125899906842616,2251799813685240,1125899906842616,1125899906842616
q_idx: .quad 0,2,4,6,0,2,4,6,1,3,5,7,1,3,5,7
.text

.globl q_mul_base
.p2align 6
q_mul_base:
push rbp
mov rbp, rsp
sub rsp, 25280
and rsp, -64
	mov QWORD PTR [rdi+2152], rbx
	mov QWORD PTR [rdi+2168], r12
	mov QWORD PTR [rdi+2176], r13
	mov QWORD PTR [rdi+2184], r14
	mov QWORD PTR [rdi+2192], r15
	movq rsi, xmm10
	movabs rax, -6753107574710350341
	mov QWORD PTR [rdi+3024], rax
	movabs rax, -2151283406721131480
	mov QWORD PTR [rdi+3032], rax
	movabs rax, 4619003661374926103
	mov QWORD PTR [rdi+3040], rax
	movabs rax, -2937265881934711606
	mov QWORD PTR [rdi+3048], rax
	mov eax, 2
	mov QWORD PTR [rdi+3056], rax
	xor eax, eax
	mov QWORD PTR [rdi+3064], rax
	mov QWORD PTR [rdi+3072], rax
	mov QWORD PTR [rdi+3080], rax
	mov eax, 32512
	mov QWORD PTR [rdi+3088], rax
	xor eax, eax
	mov QWORD PTR [rdi+3096], rax
	mov r8, QWORD PTR [rdi+3024]
	add r8, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+3024], r8
	mov r8, QWORD PTR [rdi+3032]
	adc r8, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+3032], r8
	mov r8, QWORD PTR [rdi+3040]
	adc r8, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+3040], r8
	mov r8, QWORD PTR [rdi+3048]
	adc r8, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+3048], r8
	mov r8, QWORD PTR [rdi+3056]
	adc r8, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+3056], r8
	mov r8, QWORD PTR [rdi+3064]
	adc r8, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+3064], r8
	mov r8, QWORD PTR [rdi+3072]
	adc r8, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+3072], r8
	mov r8, QWORD PTR [rdi+3080]
	adc r8, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+3080], r8
	mov r8, QWORD PTR [rdi+3088]
	adc r8, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+3088], r8
	mov r8, QWORD PTR [rdi+3096]
	adc r8, 0
	mov QWORD PTR [rdi+3096], r8
	mov eax, 1
	mov QWORD PTR [rdi+3104], rax
	xor eax, eax
	mov QWORD PTR [rdi+3112], rax
	mov QWORD PTR [rdi+3120], rax
	mov QWORD PTR [rdi+3128], rax
	mov QWORD PTR [rdi+3136], rax
	mov QWORD PTR [rdi+3144], rax
	mov QWORD PTR [rdi+3152], rax
	mov QWORD PTR [rdi+3160], rax
	mov QWORD PTR [rdi+3168], rax
	mov QWORD PTR [rdi+3176], rax
	mov QWORD PTR [rdi+3184], rax
	movabs rax, 4611686018427355136
	mov QWORD PTR [rdi+2560], rax
	mov QWORD PTR [rdi+2568], rax
	mov QWORD PTR [rdi+2576], rax
	mov QWORD PTR [rdi+2584], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+2592], rax
	mov QWORD PTR [rdi+2600], rax
	mov QWORD PTR [rdi+2608], rax
	mov QWORD PTR [rdi+2616], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+2624], rax
	mov QWORD PTR [rdi+2632], rax
	mov QWORD PTR [rdi+2640], rax
	mov QWORD PTR [rdi+2648], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+2656], rax
	mov QWORD PTR [rdi+2664], rax
	mov QWORD PTR [rdi+2672], rax
	mov QWORD PTR [rdi+2680], rax
	xor eax, eax
	mov QWORD PTR [rdi+2688], rax
	mov QWORD PTR [rdi+2696], rax
	mov rax, -1
	mov QWORD PTR [rdi+2704], rax
	xor eax, eax
	mov QWORD PTR [rdi+2712], rax
	mov QWORD PTR [rdi+2720], rax
	mov QWORD PTR [rdi+2728], rax
	mov rax, -1
	mov QWORD PTR [rdi+2736], rax
	mov QWORD PTR [rdi+2744], rax
	xor eax, eax
	mov QWORD PTR [rdi+2752], rax
	mov QWORD PTR [rdi+2760], rax
	mov QWORD PTR [rdi+2768], rax
	mov QWORD PTR [rdi+2776], rax
	mov QWORD PTR [rdi+2784], rax
	mov QWORD PTR [rdi+2792], rax
	mov QWORD PTR [rdi+2800], rax
	mov QWORD PTR [rdi+2808], rax
	mov QWORD PTR [rdi+2816], rax
	mov QWORD PTR [rdi+2824], rax
	mov r10, rdi
	add r10, 2560
	xor ebx, ebx
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3328], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+3336], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [rdi+3344], rax
	mov eax, 1
	mov QWORD PTR [rdi+3352], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3360], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3368], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3376], rax
	xor eax, eax
	mov QWORD PTR [rdi+3384], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3392], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+3400], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [rdi+3408], rax
	xor eax, eax
	mov QWORD PTR [rdi+3416], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3424], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3432], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3440], rax
	xor eax, eax
	mov QWORD PTR [rdi+3448], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3456], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3464], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3472], rax
	xor eax, eax
	mov QWORD PTR [rdi+3480], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3488], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+3496], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [rdi+3504], rax
	xor eax, eax
	mov QWORD PTR [rdi+3512], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3520], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3528], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3536], rax
	xor eax, eax
	mov QWORD PTR [rdi+3544], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3552], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3560], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3568], rax
	xor eax, eax
	mov QWORD PTR [rdi+3576], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3584], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+3592], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [rdi+3600], rax
	xor eax, eax
	mov QWORD PTR [rdi+3608], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3616], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3624], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3632], rax
	xor eax, eax
	mov QWORD PTR [rdi+3640], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3648], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3656], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3664], rax
	xor eax, eax
	mov QWORD PTR [rdi+3672], rax
	movabs rax, 3377699720527867
	mov QWORD PTR [rdi+24096], rax
	mov QWORD PTR [rdi+24104], rax
	mov QWORD PTR [rdi+24112], rax
	mov QWORD PTR [rdi+24120], rax
	movabs rax, 2533274790395903
	mov QWORD PTR [rdi+24128], rax
	mov QWORD PTR [rdi+24136], rax
	mov QWORD PTR [rdi+24144], rax
	mov QWORD PTR [rdi+24152], rax
	movabs rax, 1407374883553275
	mov QWORD PTR [rdi+24160], rax
	mov QWORD PTR [rdi+24168], rax
	mov QWORD PTR [rdi+24176], rax
	mov QWORD PTR [rdi+24184], rax
	movabs rax, 844424930131962
	mov QWORD PTR [rdi+24192], rax
	mov QWORD PTR [rdi+24200], rax
	mov QWORD PTR [rdi+24208], rax
	mov QWORD PTR [rdi+24216], rax
	movabs rax, 703687441776639
	mov QWORD PTR [rdi+24224], rax
	mov QWORD PTR [rdi+24232], rax
	mov QWORD PTR [rdi+24240], rax
	mov QWORD PTR [rdi+24248], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+24256], rax
	mov QWORD PTR [rdi+24264], rax
	mov QWORD PTR [rdi+24272], rax
	mov QWORD PTR [rdi+24280], rax
	movabs rax, 844424930131956
	mov QWORD PTR [rdi+24288], rax
	mov QWORD PTR [rdi+24296], rax
	mov QWORD PTR [rdi+24304], rax
	mov QWORD PTR [rdi+24312], rax
	movabs rax, 140737488355319
	mov QWORD PTR [rdi+24320], rax
	mov QWORD PTR [rdi+24328], rax
	mov QWORD PTR [rdi+24336], rax
	mov QWORD PTR [rdi+24344], rax
	movabs rax, 140737488355323
	mov QWORD PTR [rdi+24352], rax
	mov QWORD PTR [rdi+24360], rax
	mov QWORD PTR [rdi+24368], rax
	mov QWORD PTR [rdi+24376], rax
	movabs rax, 140737488355325
	mov QWORD PTR [rdi+24384], rax
	mov QWORD PTR [rdi+24392], rax
	mov QWORD PTR [rdi+24400], rax
	mov QWORD PTR [rdi+24408], rax
	movabs rax, 555631604026832970
	mov QWORD PTR [rdi+24416], rax
	mov QWORD PTR [rdi+24424], rax
	mov QWORD PTR [rdi+24432], rax
	mov QWORD PTR [rdi+24440], rax
	movabs rax, 833447406040248468
	mov QWORD PTR [rdi+24448], rax
	mov QWORD PTR [rdi+24456], rax
	mov QWORD PTR [rdi+24464], rax
	mov QWORD PTR [rdi+24472], rax
	movabs rax, 1111263208053663966
	mov QWORD PTR [rdi+24480], rax
	mov QWORD PTR [rdi+24488], rax
	mov QWORD PTR [rdi+24496], rax
	mov QWORD PTR [rdi+24504], rax
	movabs rax, 277815802013415498
	mov QWORD PTR [rdi+24512], rax
	mov QWORD PTR [rdi+24520], rax
	mov QWORD PTR [rdi+24528], rax
	mov QWORD PTR [rdi+24536], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+24544], rax
	mov QWORD PTR [rdi+24552], rax
	mov QWORD PTR [rdi+24560], rax
	mov QWORD PTR [rdi+24568], rax
mov r15, rsp
lea r13, [rsp+23232]
xor ebx, ebx
mov r14d, 11
lea r10, [rip+q_KT]
1: call q_leaf8
add r15, 1408
sub r14, 1
jne 1b
vmovdqu64 zmm28, [rip+q_idx]
vmovdqu64 zmm29, [rip+q_idx+64]
mov eax, 1
kmovw k2, eax
mov eax, 2
kmovw k3, eax
mov eax, 4
kmovw k4, eax
lea r8, [rsp+4224]
lea r9, [rsp+2816]
lea rdx, [rsp+15488]
call q_lin0
lea r8, [rsp+1408]
lea r9, [rsp+0]
lea rdx, [rsp+16192]
call q_lin0
lea r8, [rsp+15488]
lea r9, [rsp+16192]
lea rdx, [rsp+16896]
call qz_vg_p521_mul_ca_ifma
lea r8, [rsp+7040]
lea r9, [rsp+5632]
lea rdx, [rsp+17600]
call q_lin0
lea r8, [rsp+16896]
lea r9, [rsp+17600]
lea rdx, [rsp+18304]
call qz_vg_p521_mul_ifma
lea r8, [rsp+9856]
lea r9, [rsp+8448]
lea rdx, [rsp+19008]
call q_lin0
lea r8, [rsp+18304]
lea r9, [rsp+19008]
lea rdx, [rsp+19712]
call qz_vg_p521_mul_ifma
lea r8, [rsp+12672]
lea r9, [rsp+11264]
lea rdx, [rsp+20416]
call q_lin0
lea r8, [rsp+19712]
lea r9, [rsp+20416]
lea rdx, [rsp+21120]
call qz_vg_p521_mul_ifma
lea r8, [rsp+21120]
lea r9, [rsp+21120]
lea rdx, [rsp+21824]
call qz_vg_p521_mul_ifma
lea r8, [rsp+21824]
lea r9, [rsp+21120]
lea rdx, [rsp+22528]
call qz_vg_p521_mul_ifma
lea r8, [rsp+14080]
lea r9, [rsp+21824]
lea rdx, [rsp+14080]
call qz_vg_p521_mul_ifma
lea r8, [rsp+14784]
lea rdx, [rsp+14784]
call q_lin1
lea r8, [rsp+22528]
lea r9, [rsp+14784]
lea rdx, [rsp+14784]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+11264]
lea r9, [rsp+12672]
lea rdx, [rsp+12672]
call q_lin2
lea r8, [rsp+21824]
lea r9, [rsp+12672]
lea rdx, [rsp+12672]
call qz_vg_p521_mul_ifma
lea r8, [rsp+13376]
lea r9, [rsp+11968]
lea rdx, [rsp+11264]
call q_lin3
lea r8, [rsp+19712]
lea r9, [rsp+11264]
lea rdx, [rsp+11264]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+11264]
lea r9, [rsp+11264]
lea rdx, [rsp+19712]
call qz_vg_p521_mul_ifma
lea r8, [rsp+19712]
lea r9, [rsp+12672]
lea rdx, [rsp+19712]
call q_lin3
lea r8, [rsp+19712]
lea r9, [rsp+12672]
lea rdx, [rsp+12672]
call q_lin4
lea r8, [rsp+11264]
lea r9, [rsp+12672]
lea rdx, [rsp+11264]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+11968]
lea r9, [rsp+13376]
lea rdx, [rsp+13376]
call q_lin5
lea r8, [rsp+22528]
lea r9, [rsp+13376]
lea rdx, [rsp+13376]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+18304]
lea r9, [rsp+20416]
lea rdx, [rsp+18304]
call qz_vg_p521_mul_ifma
lea r8, [rsp+8448]
lea r9, [rsp+9856]
lea rdx, [rsp+9856]
call q_lin2
lea r8, [rsp+21824]
lea r9, [rsp+9856]
lea rdx, [rsp+9856]
call qz_vg_p521_mul_ifma
lea r8, [rsp+10560]
lea r9, [rsp+9152]
lea rdx, [rsp+8448]
call q_lin3
lea r8, [rsp+18304]
lea r9, [rsp+8448]
lea rdx, [rsp+18304]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+18304]
lea r9, [rsp+18304]
lea rdx, [rsp+8448]
call qz_vg_p521_mul_ifma
lea r8, [rsp+8448]
lea r9, [rsp+9856]
lea rdx, [rsp+8448]
call q_lin3
lea r8, [rsp+8448]
lea r9, [rsp+9856]
lea rdx, [rsp+9856]
call q_lin4
lea r8, [rsp+18304]
lea r9, [rsp+9856]
lea rdx, [rsp+9856]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+9152]
lea r9, [rsp+10560]
lea rdx, [rsp+10560]
call q_lin5
lea r8, [rsp+22528]
lea r9, [rsp+10560]
lea rdx, [rsp+10560]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+19008]
lea r9, [rsp+20416]
lea rdx, [rsp+20416]
call qz_vg_p521_mul_ca_ifma
lea r8, [rsp+20416]
lea r9, [rsp+16896]
lea rdx, [rsp+16896]
call qz_vg_p521_mul_ifma
lea r8, [rsp+5632]
lea r9, [rsp+7040]
lea rdx, [rsp+7040]
call q_lin2
lea r8, [rsp+21824]
lea r9, [rsp+7040]
lea rdx, [rsp+7040]
call qz_vg_p521_mul_ifma
lea r8, [rsp+7744]
lea r9, [rsp+6336]
lea rdx, [rsp+5632]
call q_lin3
lea r8, [rsp+16896]
lea r9, [rsp+5632]
lea rdx, [rsp+5632]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+5632]
lea r9, [rsp+5632]
lea rdx, [rsp+16896]
call qz_vg_p521_mul_ifma
lea r8, [rsp+16896]
lea r9, [rsp+7040]
lea rdx, [rsp+16896]
call q_lin3
lea r8, [rsp+16896]
lea r9, [rsp+7040]
lea rdx, [rsp+7040]
call q_lin4
lea r8, [rsp+5632]
lea r9, [rsp+7040]
lea rdx, [rsp+7040]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+6336]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin5
lea r8, [rsp+22528]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+20416]
lea r9, [rsp+17600]
lea rdx, [rsp+20416]
call qz_vg_p521_mul_ifma
lea r8, [rsp+20416]
lea r9, [rsp+16192]
lea rdx, [rsp+16192]
call qz_vg_p521_mul_ifma
lea r8, [rsp+2816]
lea r9, [rsp+4224]
lea rdx, [rsp+4224]
call q_lin2
lea r8, [rsp+21824]
lea r9, [rsp+4224]
lea rdx, [rsp+4224]
call qz_vg_p521_mul_ifma
lea r8, [rsp+4928]
lea r9, [rsp+3520]
lea rdx, [rsp+2816]
call q_lin3
lea r8, [rsp+16192]
lea r9, [rsp+2816]
lea rdx, [rsp+2816]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+2816]
lea r9, [rsp+2816]
lea rdx, [rsp+16192]
call qz_vg_p521_mul_ifma
lea r8, [rsp+16192]
lea r9, [rsp+4224]
lea rdx, [rsp+16192]
call q_lin3
lea r8, [rsp+16192]
lea r9, [rsp+4224]
lea rdx, [rsp+4224]
call q_lin4
lea r8, [rsp+2816]
lea r9, [rsp+4224]
lea rdx, [rsp+2816]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+3520]
lea r9, [rsp+4928]
lea rdx, [rsp+4928]
call q_lin5
lea r8, [rsp+22528]
lea r9, [rsp+4928]
lea rdx, [rsp+4928]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+20416]
lea r9, [rsp+15488]
lea rdx, [rsp+15488]
call qz_vg_p521_mul_ifma
lea r8, [rsp+0]
lea r9, [rsp+1408]
lea rdx, [rsp+1408]
call q_lin2
lea r8, [rsp+21824]
lea r9, [rsp+1408]
lea rdx, [rsp+21824]
call qz_vg_p521_mul_ifma
lea r8, [rsp+2112]
lea r9, [rsp+704]
lea rdx, [rsp+1408]
call q_lin3
lea r8, [rsp+15488]
lea r9, [rsp+1408]
lea rdx, [rsp+15488]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+15488]
lea r9, [rsp+15488]
lea rdx, [rsp+1408]
call qz_vg_p521_mul_ifma
lea r8, [rsp+1408]
lea r9, [rsp+21824]
lea rdx, [rsp+1408]
call q_lin3
lea r8, [rsp+1408]
lea r9, [rsp+21824]
lea rdx, [rsp+21824]
call q_lin4
lea r8, [rsp+15488]
lea r9, [rsp+21824]
lea rdx, [rsp+21824]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+704]
lea r9, [rsp+2112]
lea rdx, [rsp+2112]
call q_lin5
lea r8, [rsp+22528]
lea r9, [rsp+2112]
lea rdx, [rsp+2112]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+8448]
lea r9, [rsp+16896]
lea rdx, [rsp+22528]
call q_lin6
lea r8, [rsp+16192]
lea r9, [rsp+1408]
lea rdx, [rsp+704]
call q_lin6
lea r8, [rsp+22528]
lea r9, [rsp+704]
lea rdx, [rsp+15488]
call qz_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+14080]
lea r9, [rsp+19712]
lea rdx, [rsp+0]
call q_lin7
lea r8, [rsp+15488]
lea r9, [rsp+0]
lea rdx, [rsp+20416]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+20416]
lea rdx, [rsp+3520]
call q_lin8
lea r8, [rsp+3520]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call qz_vg_p521_mul_ca_ifma
lea r8, [rsp+3520]
lea r9, [rsp+20416]
lea rdx, [rsp+4224]
call qz_vg_p521_mul_ifma
lea r8, [rsp+19712]
lea r9, [rsp+14080]
lea rdx, [rsp+14080]
call q_lin2
lea r8, [rsp+3520]
lea r9, [rsp+14080]
lea rdx, [rsp+14080]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+11264]
lea r9, [rsp+13376]
lea rdx, [rsp+13376]
call q_lin2
lea r8, [rsp+14784]
lea r9, [rsp+13376]
lea rdx, [rsp+11264]
call q_lin6
lea r8, [rsp+15488]
lea r9, [rsp+11264]
lea rdx, [rsp+15488]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+15488]
lea r9, [rsp+15488]
lea rdx, [rsp+11264]
call qz_vg_p521_mul_ifma
lea r8, [rsp+11264]
lea r9, [rsp+14080]
lea rdx, [rsp+11264]
call q_lin3
lea r8, [rsp+11264]
lea r9, [rsp+14080]
lea rdx, [rsp+14080]
call q_lin4
lea r8, [rsp+15488]
lea r9, [rsp+14080]
lea rdx, [rsp+14080]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+13376]
lea r9, [rsp+14784]
lea rdx, [rsp+13376]
call q_lin2
lea r8, [rsp+4224]
lea r9, [rsp+13376]
lea rdx, [rsp+13376]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+0]
lea r9, [rsp+704]
lea rdx, [rsp+704]
call qz_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+16896]
lea r9, [rsp+8448]
lea rdx, [rsp+8448]
call q_lin2
lea r8, [rsp+3520]
lea r9, [rsp+8448]
lea rdx, [rsp+8448]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+9856]
lea r9, [rsp+10560]
lea rdx, [rsp+9856]
call q_lin2
lea r8, [rsp+7040]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin2
lea r8, [rsp+9856]
lea r9, [rsp+7744]
lea rdx, [rsp+7040]
call q_lin6
lea r8, [rsp+704]
lea r9, [rsp+7040]
lea rdx, [rsp+7040]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+7040]
lea r9, [rsp+7040]
lea rdx, [rsp+704]
call qz_vg_p521_mul_ifma
lea r8, [rsp+704]
lea r9, [rsp+8448]
lea rdx, [rsp+704]
call q_lin3
lea r8, [rsp+704]
lea r9, [rsp+8448]
lea rdx, [rsp+8448]
call q_lin4
lea r8, [rsp+7040]
lea r9, [rsp+8448]
lea rdx, [rsp+8448]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+7744]
lea r9, [rsp+9856]
lea rdx, [rsp+7744]
call q_lin2
lea r8, [rsp+4224]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+22528]
lea r9, [rsp+0]
lea rdx, [rsp+0]
call qz_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+1408]
lea r9, [rsp+16192]
lea rdx, [rsp+16192]
call q_lin2
lea r8, [rsp+3520]
lea r9, [rsp+16192]
lea rdx, [rsp+3520]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+2816]
lea r9, [rsp+4928]
lea rdx, [rsp+4928]
call q_lin2
lea r8, [rsp+21824]
lea r9, [rsp+2112]
lea rdx, [rsp+2112]
call q_lin2
lea r8, [rsp+4928]
lea r9, [rsp+2112]
lea rdx, [rsp+21824]
call q_lin6
lea r8, [rsp+0]
lea r9, [rsp+21824]
lea rdx, [rsp+21824]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+21824]
lea r9, [rsp+21824]
lea rdx, [rsp+0]
call qz_vg_p521_mul_ifma
lea r8, [rsp+0]
lea r9, [rsp+3520]
lea rdx, [rsp+0]
call q_lin3
lea r8, [rsp+0]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call q_lin4
lea r8, [rsp+21824]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+2112]
lea r9, [rsp+4928]
lea rdx, [rsp+4928]
call q_lin2
lea r8, [rsp+4224]
lea r9, [rsp+4928]
lea rdx, [rsp+4928]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+20416]
lea rdx, [rsp+20416]
call q_lin8
lea r8, [rsp+21120]
lea r9, [rsp+20416]
lea rdx, [rsp+21120]
call qz_vg_p521_mul_ifma
lea r8, [rsp+704]
lea r9, [rsp+0]
lea rdx, [rsp+20416]
call q_lin6
lea r8, [rsp+20416]
lea rdx, [rsp+4224]
call q_lin8
lea r8, [rsp+4224]
lea r9, [rsp+4224]
lea rdx, [rsp+4224]
call qz_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+4224]
lea r9, [rsp+20416]
lea rdx, [rsp+2112]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+4224]
lea r9, [rsp+11264]
lea rdx, [rsp+11264]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+14080]
lea r9, [rsp+13376]
lea rdx, [rsp+13376]
call q_lin2
lea r8, [rsp+13376]
lea rdx, [rsp+13376]
call q_lin9
lea r8, [rsp+2112]
lea r9, [rsp+13376]
lea rdx, [rsp+13376]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+0]
lea r9, [rsp+704]
lea rdx, [rsp+0]
call q_lin2
lea r8, [rsp+4224]
lea r9, [rsp+0]
lea rdx, [rsp+0]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+8448]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin2
lea r8, [rsp+3520]
lea r9, [rsp+4928]
lea rdx, [rsp+4928]
call q_lin2
lea r8, [rsp+7744]
lea r9, [rsp+4928]
lea rdx, [rsp+3520]
call q_lin6
lea r8, [rsp+3520]
lea r9, [rsp+3520]
lea rdx, [rsp+8448]
call qz_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+8448]
lea r9, [rsp+0]
lea rdx, [rsp+8448]
call q_lin3
lea r8, [rsp+8448]
lea r9, [rsp+0]
lea rdx, [rsp+0]
call q_lin4
lea r8, [rsp+3520]
lea r9, [rsp+0]
lea rdx, [rsp+3520]
call qz_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+4928]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin2
lea r8, [rsp+2112]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+20416]
lea rdx, [rsp+20416]
call q_lin8
lea r8, [rsp+21120]
lea r9, [rsp+20416]
lea rdx, [rsp+20416]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+11264]
lea r9, [rsp+8448]
lea rdx, [rsp+21120]
call q_lin7
lea r8, [rsp+21120]
lea rdx, [rsp+2112]
call q_lin8
lea r8, [rsp+2112]
lea r9, [rsp+2112]
lea rdx, [rsp+2112]
call qz_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+2112]
lea r9, [rsp+21120]
lea rdx, [rsp+4928]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+8448]
lea r9, [rsp+11264]
lea rdx, [rsp+11264]
call q_lin2
lea r8, [rsp+2112]
lea r9, [rsp+11264]
lea rdx, [rsp+11264]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+3520]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin2
lea r8, [rsp+13376]
lea r9, [rsp+7744]
lea rdx, [rsp+3520]
call q_lin6
lea r8, [rsp+3520]
lea r9, [rsp+3520]
lea rdx, [rsp+2112]
call qz_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+2112]
lea r9, [rsp+11264]
lea rdx, [rsp+2112]
call q_lin3
lea r8, [rsp+2112]
lea r9, [rsp+11264]
lea rdx, [rsp+11264]
call q_lin4
lea r8, [rsp+3520]
lea r9, [rsp+11264]
lea rdx, [rsp+3520]
call qz_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+7744]
lea r9, [rsp+13376]
lea rdx, [rsp+7744]
call q_lin2
lea r8, [rsp+4928]
lea r9, [rsp+7744]
lea rdx, [rsp+4928]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+21120]
lea rdx, [rsp+21120]
call q_lin8
lea r8, [rsp+20416]
lea r9, [rsp+21120]
lea rdx, [rsp+21120]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+21120]
lea rdx, [rsp+20416]
call q_lin10
lea r8, [rsp+21120]
lea r9, [rsp+20416]
lea rdx, [rsp+20416]
call qz_vg_p521_mul_ifma
lea r8, [rsp+20416]
lea rdx, [rsp+7744]
call q_lin11
lea r8, [rsp+20416]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call qz_vg_p521_mul_ifma
lea r8, [rsp+21120]
lea rdx, [rsp+13376]
call q_lin10
lea r8, [rsp+20416]
lea rdx, [rsp+20416]
call q_lin11
lea r8, [rsp+13376]
lea r9, [rsp+20416]
lea rdx, [rsp+20416]
call qz_vg_p521_mul_ifma
lea r8, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin12
lea r8, [rsp+20416]
lea r9, [rsp+7744]
lea rdx, [rsp+20416]
call qz_vg_p521_mul_ifma
lea r8, [rsp+21120]
lea r9, [rsp+20416]
lea rdx, [rsp+21120]
call qz_vg_p521_mul_ifma
lea r8, [rsp+20416]
lea r9, [rsp+20416]
lea rdx, [rsp+7744]
call qz_vg_p521_mul_ifma
lea r8, [rsp+7744]
lea r9, [rsp+20416]
lea rdx, [rsp+20416]
call qz_vg_p521_mul_ifma
lea r8, [rsp+7744]
lea r9, [rsp+2112]
lea rdx, [rsp+7744]
call qz_vg_p521_mul_cb_ifma
lea r8, [rsp+3520]
lea r9, [rsp+4928]
lea rdx, [rsp+4928]
call q_lin2
lea r8, [rsp+20416]
lea r9, [rsp+4928]
lea rdx, [rsp+4928]
call qz_vg_p521_mul_ifma
vmovdqu64 zmm28, [rip+q_idx]
vmovdqu64 zmm29, [rip+q_idx+64]
vpermq zmm17, zmm29, [rsp+7744]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20416], ymm16
vpermq zmm17, zmm29, [rsp+7808]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20448], ymm16
vpermq zmm17, zmm29, [rsp+7872]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20480], ymm16
vpermq zmm17, zmm29, [rsp+7936]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20512], ymm16
vpermq zmm17, zmm29, [rsp+8000]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20544], ymm16
vpermq zmm17, zmm29, [rsp+8064]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20576], ymm16
vpermq zmm17, zmm29, [rsp+8128]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20608], ymm16
vpermq zmm17, zmm29, [rsp+8192]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20640], ymm16
vpermq zmm17, zmm29, [rsp+8256]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20672], ymm16
vpermq zmm17, zmm29, [rsp+8320]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20704], ymm16
vpermq zmm17, zmm29, [rsp+8384]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20736], ymm16
vpermq zmm17, zmm28, [rsp+7744]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3520], ymm16
vpermq zmm17, zmm28, [rsp+7808]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3552], ymm16
vpermq zmm17, zmm28, [rsp+7872]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3584], ymm16
vpermq zmm17, zmm28, [rsp+7936]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3616], ymm16
vpermq zmm17, zmm28, [rsp+8000]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3648], ymm16
vpermq zmm17, zmm28, [rsp+8064]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3680], ymm16
vpermq zmm17, zmm28, [rsp+8128]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3712], ymm16
vpermq zmm17, zmm28, [rsp+8192]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3744], ymm16
vpermq zmm17, zmm28, [rsp+8256]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3776], ymm16
vpermq zmm17, zmm28, [rsp+8320]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3808], ymm16
vpermq zmm17, zmm28, [rsp+8384]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3840], ymm16
lea r8, [rsp+20416]
lea r9, [rsp+3520]
lea rdx, [rsp+7744]
call q_lin13
lea r8, [rsp+7744]
lea rdx, [rsp+2112]
call q_lin14
lea r8, [rsp+7744]
lea r9, [rsp+2112]
lea rdx, [rsp+2112]
call q_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+2112]
lea rdx, [rsp+2112]
call q_lin15
lea r8, [rsp+7744]
lea rdx, [rsp+13376]
call q_lin14
lea r8, [rsp+2112]
lea r9, [rsp+13376]
lea rdx, [rsp+13376]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+13376]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+7744]
lea rdx, [rsp+2112]
call q_lin16
lea r8, [rsp+2112]
lea r9, [rsp+2112]
lea rdx, [rsp+2112]
call q_vg_p521_mul_ca_ifma
lea r8, [rsp+2112]
lea r9, [rsp+7744]
lea rdx, [rsp+11264]
call q_vg_p521_mul_ifma
lea r8, [rsp+3520]
lea r9, [rsp+20416]
lea rdx, [rsp+3520]
call q_lin17
lea r8, [rsp+2112]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call q_vg_p521_mul_ifma
vmovdqu64 zmm28, [rip+q_idx]
vmovdqu64 zmm29, [rip+q_idx+64]
vpermq zmm17, zmm29, [rsp+4928]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2112], ymm16
vpermq zmm17, zmm29, [rsp+4992]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2144], ymm16
vpermq zmm17, zmm29, [rsp+5056]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2176], ymm16
vpermq zmm17, zmm29, [rsp+5120]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2208], ymm16
vpermq zmm17, zmm29, [rsp+5184]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2240], ymm16
vpermq zmm17, zmm29, [rsp+5248]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2272], ymm16
vpermq zmm17, zmm29, [rsp+5312]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2304], ymm16
vpermq zmm17, zmm29, [rsp+5376]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2336], ymm16
vpermq zmm17, zmm29, [rsp+5440]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2368], ymm16
vpermq zmm17, zmm29, [rsp+5504]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2400], ymm16
vpermq zmm17, zmm29, [rsp+5568]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+2432], ymm16
vpermq zmm17, zmm28, [rsp+4928]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20416], ymm16
vpermq zmm17, zmm28, [rsp+4992]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20448], ymm16
vpermq zmm17, zmm28, [rsp+5056]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20480], ymm16
vpermq zmm17, zmm28, [rsp+5120]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20512], ymm16
vpermq zmm17, zmm28, [rsp+5184]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20544], ymm16
vpermq zmm17, zmm28, [rsp+5248]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20576], ymm16
vpermq zmm17, zmm28, [rsp+5312]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20608], ymm16
vpermq zmm17, zmm28, [rsp+5376]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20640], ymm16
vpermq zmm17, zmm28, [rsp+5440]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20672], ymm16
vpermq zmm17, zmm28, [rsp+5504]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20704], ymm16
vpermq zmm17, zmm28, [rsp+5568]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20736], ymm16
lea r8, [rsp+2112]
lea r9, [rsp+20416]
lea rdx, [rsp+4928]
call q_lin13
lea r8, [rsp+13376]
lea r9, [rsp+4928]
lea rdx, [rsp+13376]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+13376]
lea r9, [rsp+13376]
lea rdx, [rsp+4928]
call q_vg_p521_mul_ifma
lea r8, [rsp+4928]
lea r9, [rsp+3520]
lea rdx, [rsp+4928]
call q_lin13
lea r8, [rsp+4928]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call q_lin18
lea r8, [rsp+13376]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+20416]
lea r9, [rsp+2112]
lea rdx, [rsp+2112]
call q_lin17
lea r8, [rsp+11264]
lea r9, [rsp+2112]
lea rdx, [rsp+2112]
call q_vg_p521_mul_ifma
vpermq ymm17, [rsp+4928], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11264], ymm16
vpermq ymm17, [rsp+4960], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11296], ymm16
vpermq ymm17, [rsp+4992], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11328], ymm16
vpermq ymm17, [rsp+5024], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11360], ymm16
vpermq ymm17, [rsp+5056], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11392], ymm16
vpermq ymm17, [rsp+5088], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11424], ymm16
vpermq ymm17, [rsp+5120], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11456], ymm16
vpermq ymm17, [rsp+5152], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11488], ymm16
vpermq ymm17, [rsp+5184], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11520], ymm16
vpermq ymm17, [rsp+5216], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11552], ymm16
vpermq ymm17, [rsp+5248], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+11584], ymm16
vpermq ymm17, [rsp+4928], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20416], ymm16
vpermq ymm17, [rsp+4960], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20448], ymm16
vpermq ymm17, [rsp+4992], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20480], ymm16
vpermq ymm17, [rsp+5024], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20512], ymm16
vpermq ymm17, [rsp+5056], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20544], ymm16
vpermq ymm17, [rsp+5088], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20576], ymm16
vpermq ymm17, [rsp+5120], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20608], ymm16
vpermq ymm17, [rsp+5152], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20640], ymm16
vpermq ymm17, [rsp+5184], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20672], ymm16
vpermq ymm17, [rsp+5216], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20704], ymm16
vpermq ymm17, [rsp+5248], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+20736], ymm16
lea r8, [rsp+11264]
lea r9, [rsp+20416]
lea rdx, [rsp+4928]
call q_lin19
lea r8, [rsp+4928]
lea rdx, [rsp+13376]
call q_lin14
lea r8, [rsp+4928]
lea r9, [rsp+13376]
lea rdx, [rsp+4928]
call q_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+4928]
lea rdx, [rsp+8448]
call q_lin16
lea r8, [rsp+8448]
lea r9, [rsp+8448]
lea rdx, [rsp+8448]
call q_vg_p521_mul_ca_ifma
lea r8, [rsp+8448]
lea r9, [rsp+4928]
lea rdx, [rsp+0]
call q_vg_p521_mul_ifma
lea r8, [rsp+20416]
lea r9, [rsp+11264]
lea rdx, [rsp+11264]
call q_lin17
lea r8, [rsp+8448]
lea r9, [rsp+11264]
lea rdx, [rsp+11264]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+3520]
lea r9, [rsp+2112]
lea rdx, [rsp+2112]
call q_lin17
vpermq ymm17, [rsp+2112], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3520], ymm16
vpermq ymm17, [rsp+2144], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3552], ymm16
vpermq ymm17, [rsp+2176], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3584], ymm16
vpermq ymm17, [rsp+2208], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3616], ymm16
vpermq ymm17, [rsp+2240], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3648], ymm16
vpermq ymm17, [rsp+2272], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3680], ymm16
vpermq ymm17, [rsp+2304], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3712], ymm16
vpermq ymm17, [rsp+2336], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3744], ymm16
vpermq ymm17, [rsp+2368], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3776], ymm16
vpermq ymm17, [rsp+2400], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3808], ymm16
vpermq ymm17, [rsp+2432], 221
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+3840], ymm16
vpermq ymm17, [rsp+2112], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8448], ymm16
vpermq ymm17, [rsp+2144], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8480], ymm16
vpermq ymm17, [rsp+2176], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8512], ymm16
vpermq ymm17, [rsp+2208], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8544], ymm16
vpermq ymm17, [rsp+2240], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8576], ymm16
vpermq ymm17, [rsp+2272], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8608], ymm16
vpermq ymm17, [rsp+2304], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8640], ymm16
vpermq ymm17, [rsp+2336], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8672], ymm16
vpermq ymm17, [rsp+2368], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8704], ymm16
vpermq ymm17, [rsp+2400], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8736], ymm16
vpermq ymm17, [rsp+2432], 136
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+8768], ymm16
lea r8, [rsp+3520]
lea r9, [rsp+8448]
lea rdx, [rsp+2112]
call q_lin20
lea r8, [rsp+2112]
lea r9, [rsp+13376]
lea rdx, [rsp+13376]
call q_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+13376]
lea r9, [rsp+13376]
lea rdx, [rsp+2112]
call q_vg_p521_mul_ifma
lea r8, [rsp+2112]
lea r9, [rsp+11264]
lea rdx, [rsp+2112]
call q_lin13
lea r8, [rsp+2112]
lea r9, [rsp+11264]
lea rdx, [rsp+11264]
call q_lin18
lea r8, [rsp+13376]
lea r9, [rsp+11264]
lea rdx, [rsp+13376]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+8448]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call q_lin17
lea r8, [rsp+0]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call q_vg_p521_mul_cb_ifma
vmovdqu64 ymm17, [rsp+21120]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+0], ymm16
vmovdqu64 ymm17, [rsp+21184]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+32], ymm16
vmovdqu64 ymm17, [rsp+21248]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+64], ymm16
vmovdqu64 ymm17, [rsp+21312]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+96], ymm16
vmovdqu64 ymm17, [rsp+21376]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+128], ymm16
vmovdqu64 ymm17, [rsp+21440]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+160], ymm16
vmovdqu64 ymm17, [rsp+21504]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+192], ymm16
vmovdqu64 ymm17, [rsp+21568]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+224], ymm16
vmovdqu64 ymm17, [rsp+21632]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+256], ymm16
vmovdqu64 ymm17, [rsp+21696]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+288], ymm16
vmovdqu64 ymm17, [rsp+21760]
vmovdqa64 ymm16, ymm17
vmovdqu64 [rsp+320], ymm16
lea r8, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin16
lea r8, [rsp+0]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_vg_p521_mul_ifma
lea r8, [rsp+4928]
lea rdx, [rsp+4928]
call q_lin16
lea r8, [rsp+7744]
lea r9, [rsp+4928]
lea rdx, [rsp+4928]
call q_vg_p521_mul_ifma
lea r8, [rsp+4928]
lea r9, [rsp+4928]
lea rdx, [rsp+7744]
call q_vg_p521_mul_ifma
lea r8, [rsp+2112]
lea rdx, [rsp+0]
call q_lin14
lea r8, [rsp+0]
lea r9, [rsp+7744]
lea rdx, [rsp+21120]
call q_lin21
lea r8, [rsp+0]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin17
lea r8, [rsp+21120]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+7744]
lea rdx, [rsp+21120]
call q_lin22
lea r8, [rsp+21120]
lea r9, [rsp+21120]
lea rdx, [rsp+21120]
call q_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+13376]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call q_lin17
lea r8, [rsp+3520]
lea rdx, [rsp+13376]
call q_lin14
lea r8, [rsp+13376]
lea r9, [rsp+13376]
lea rdx, [rsp+8448]
call q_vg_p521_mul_ca_ifma
lea r8, [rsp+8448]
lea r9, [rsp+0]
lea rdx, [rsp+0]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+8448]
lea r9, [rsp+8448]
lea rdx, [rsp+8448]
call q_vg_p521_mul_ifma
lea r8, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin22
lea r8, [rsp+21120]
lea r9, [rsp+0]
lea rdx, [rsp+11264]
call q_lin23
lea r8, [rsp+7744]
lea r9, [rsp+11264]
lea rdx, [rsp+11264]
call q_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+4928]
lea r9, [rsp+13376]
lea rdx, [rsp+4928]
call q_vg_p521_mul_ifma
lea r8, [rsp+13376]
lea r9, [rsp+13376]
lea rdx, [rsp+7744]
call q_vg_p521_mul_ca_ifma
lea r8, [rsp+7744]
lea r9, [rsp+13376]
lea rdx, [rsp+13376]
call q_vg_p521_mul_ifma
lea r8, [rsp+7744]
lea r9, [rsp+2112]
lea rdx, [rsp+7744]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+13376]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call q_vg_p521_mul_ifma
lea r8, [rsp+21120]
lea r9, [rsp+0]
lea rdx, [rsp+0]
call q_lin24
lea r8, [rsp+7744]
lea r9, [rsp+0]
lea rdx, [rsp+21120]
call q_lin25
lea r8, [rsp+21120]
lea rdx, [rsp+13376]
call q_lin16
lea r8, [rsp+13376]
lea r9, [rsp+13376]
lea rdx, [rsp+13376]
call q_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+13376]
lea r9, [rsp+21120]
lea rdx, [rsp+2112]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+0]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin17
lea r8, [rsp+13376]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+8448]
lea r9, [rsp+11264]
lea rdx, [rsp+8448]
call q_lin26
lea r8, [rsp+3520]
lea r9, [rsp+8448]
lea rdx, [rsp+11264]
call q_lin19
lea r8, [rsp+11264]
lea r9, [rsp+11264]
lea rdx, [rsp+13376]
call q_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+13376]
lea r9, [rsp+7744]
lea rdx, [rsp+13376]
call q_lin13
lea r8, [rsp+13376]
lea r9, [rsp+7744]
lea rdx, [rsp+7744]
call q_lin18
lea r8, [rsp+11264]
lea r9, [rsp+7744]
lea rdx, [rsp+11264]
call q_vg_p521_mul_ca_cb_ifma
lea r8, [rsp+8448]
lea r9, [rsp+3520]
lea rdx, [rsp+3520]
call q_lin17
lea r8, [rsp+2112]
lea r9, [rsp+3520]
lea rdx, [rsp+2112]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+21120]
lea rdx, [rsp+21120]
call q_lin16
lea r8, [rsp+4928]
lea r9, [rsp+21120]
lea rdx, [rsp+21120]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+21120]
lea r9, [rsp+21120]
lea rdx, [rsp+4928]
call q_vg_p521_mul_ifma
lea r8, [rsp+4928]
lea r9, [rsp+21120]
lea rdx, [rsp+4928]
call q_vg_p521_mul_ifma
lea r8, [rsp+21120]
lea r9, [rsp+13376]
lea rdx, [rsp+21120]
call q_vg_p521_mul_cb_ifma
lea r8, [rsp+11264]
lea r9, [rsp+2112]
lea rdx, [rsp+2112]
call q_lin17
vpermq ymm17, [rsp+21120], 0
vpbroadcastq ymm16, [r10+656]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2112], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+4928], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11264], ymm16
vpermq ymm17, [rsp+21152], 0
vpbroadcastq ymm16, [r10+664]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2144], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+4960], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11296], ymm16
vpermq ymm17, [rsp+21184], 0
vpbroadcastq ymm16, [r10+672]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2176], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+4992], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11328], ymm16
vpermq ymm17, [rsp+21216], 0
vpbroadcastq ymm16, [r10+680]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2208], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+5024], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11360], ymm16
vpermq ymm17, [rsp+21248], 0
vpbroadcastq ymm16, [r10+688]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2240], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+5056], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11392], ymm16
vpermq ymm17, [rsp+21280], 0
vpbroadcastq ymm16, [r10+696]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2272], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+5088], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11424], ymm16
vpermq ymm17, [rsp+21312], 0
vpbroadcastq ymm16, [r10+704]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2304], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+5120], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11456], ymm16
vpermq ymm17, [rsp+21344], 0
vpbroadcastq ymm16, [r10+712]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2336], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+5152], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11488], ymm16
vpermq ymm17, [rsp+21376], 0
vpbroadcastq ymm16, [r10+720]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2368], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+5184], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11520], ymm16
vpermq ymm17, [rsp+21408], 0
vpbroadcastq ymm16, [r10+728]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2400], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+5216], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11552], ymm16
vpermq ymm17, [rsp+21440], 0
vpbroadcastq ymm16, [r10+736]
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k2}, ymm16, ymm17
vpermq ymm17, [rsp+2432], 0
vpsubq ymm16{k3}, ymm16, ymm17
vpermq ymm17, [rsp+5248], 0
vpsllq ymm17, ymm17, 1
vpaddq ymm16{k4}, ymm16, ymm17
vmovdqu64 [rsp+11584], ymm16
lea r8, [rsp+11264]
lea r10,[rip+q_KT]
call q_vg_p521_carry_r_ifma
	mov r10, rdi
	add r10, 2560
	call q_vg_p521_words_ifma
	add rdi, 1072
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rsi, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rsi, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	add rdi, 1144
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rsi, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rsi, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1144
	add rdi, 1216
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	xor eax, eax
	cmp rax, -1
	adc rsi, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rsi, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	mov esi, 1072
	mov edx, 1072
	mov ecx, 2224
	call q_vg_p521_mul_mod_p_adx
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call q_vg_p521_mul_mod_p_adx
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call q_vg_p521_mul_mod_p_adx

mov rsp, rbp
pop rbp
mov rbx, QWORD PTR [rdi+2152]
mov r12, QWORD PTR [rdi+2168]
mov r13, QWORD PTR [rdi+2176]
mov r14, QWORD PTR [rdi+2184]
mov r15, QWORD PTR [rdi+2192]
 ret

.section .note.GNU-stack,"",@progbits
