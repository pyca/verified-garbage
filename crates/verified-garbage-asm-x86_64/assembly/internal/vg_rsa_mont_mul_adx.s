// The functions of `src/internal/vg_rsa_mont_mul_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_mont_mul_adx:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov edx, edx
	mov ecx, ecx
	mov r8d, r8d
	movq xmm8, rbx
	movq xmm10, r12
	movq xmm11, r13
	movq xmm12, r14
	movq xmm13, r15
	movdqu xmm3, XMMWORD PTR [rdi+128]
	movdqu xmm4, XMMWORD PTR [rdi+144]
	movdqu xmm5, XMMWORD PTR [rdi+160]
	movdqu xmm6, XMMWORD PTR [rdi+224]
	movdqu xmm7, XMMWORD PTR [rdi+240]
	movdqu xmm0, XMMWORD PTR [rdi+176]
	movdqu xmm1, XMMWORD PTR [rdi+192]
	movdqu xmm2, XMMWORD PTR [rdi+208]
	mov rax, QWORD PTR [rdi+rdx*8+64]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+rcx*8+64]
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rdi+r8*8+64]
	mov QWORD PTR [rdi+144], rax
	mov rax, QWORD PTR [rdi+48]
	sub rax, 8
	ror rax, 3
	shr rax, 27
	je 20f
	mov rbx, QWORD PTR [rdi+rdx*8+64]
	mov r11, QWORD PTR [rdi+rcx*8+64]
	mov r9, QWORD PTR [rdi+r8*8+64]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor eax, eax
	xor r14d, r14d
22:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 22b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	xor r13d, r13d
23:
	mov rcx, QWORD PTR [r11+r13*8]
	xor r15d, r15d
	xor r14d, r14d
24:
	mov rax, QWORD PTR [r9+r14*8]
	mul rcx
	add rax, QWORD PTR [r8+r14*8]
	adc rdx, 0
	add rax, r15
	adc rdx, 0
	mov QWORD PTR [r8+r14*8], rax
	mov r15, rdx
	add r14, 1
	cmp r14, r12
	jne 24b
	mov rax, QWORD PTR [r8+r12*8]
	add rax, r15
	mov QWORD PTR [r8+r12*8], rax
	mov rax, QWORD PTR [r8+r12*8+8]
	adc rax, 0
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [r8]
	mov rcx, QWORD PTR [rdi+56]
	imul rcx, rax
	mov rax, QWORD PTR [r10]
	mul rcx
	add rax, QWORD PTR [r8]
	adc rdx, 0
	mov r15, rdx
	mov r14d, 1
25:
	mov rax, QWORD PTR [r10+r14*8]
	mul rcx
	add rax, QWORD PTR [r8+r14*8]
	adc rdx, 0
	add rax, r15
	adc rdx, 0
	mov QWORD PTR [r8+r14*8-8], rax
	mov r15, rdx
	add r14, 1
	cmp r14, r12
	jne 25b
	mov rax, QWORD PTR [r8+r12*8]
	add rax, r15
	mov QWORD PTR [r8+r12*8-8], rax
	mov rax, QWORD PTR [r8+r12*8+8]
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	xor eax, eax
	mov QWORD PTR [r8+r12*8+8], rax
	add r13, 1
	cmp r13, r12
	jne 23b
	xor r15d, r15d
	xor r14d, r14d
26:
	add r15, r15
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 26b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	sbb rax, 0
	sbb r15, r15
	xor r14d, r14d
27:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, r15
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 27b
	jmp 21f
20:
	cmp rcx, r8
	je 28f
	mov r9, QWORD PTR [rdi+144]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	add r8, 16
	mov rbx, QWORD PTR [rdi+48]
	xor eax, eax
	mov rcx, rbx
	add rcx, rcx
	xor r14d, r14d
210:
	mov QWORD PTR [r8+r14*8], rax
	mov QWORD PTR [r8+r14*8+8], rax
	mov QWORD PTR [r8+r14*8+16], rax
	mov QWORD PTR [r8+r14*8+24], rax
	mov QWORD PTR [r8+r14*8+32], rax
	mov QWORD PTR [r8+r14*8+40], rax
	mov QWORD PTR [r8+r14*8+48], rax
	mov QWORD PTR [r8+r14*8+56], rax
	add r14, 8
	cmp r14, rcx
	jne 210b
	mov QWORD PTR [r8+r14*8], rax
	mov QWORD PTR [r8+r14*8+8], rax
	xor eax, eax
	mov QWORD PTR [rdi+224], rax
211:
	xor eax, eax
	mov QWORD PTR [rdi+240], rax
	mov QWORD PTR [rdi+232], rax
	mov rax, QWORD PTR [rdi+224]
	shl rax, 3
	mov rcx, QWORD PTR [rdi+136]
	add rcx, rax
	mov rdx, QWORD PTR [rdi+232]
	shl rdx, 3
	mov rbx, QWORD PTR [rdi+144]
	add rbx, rdx
	add rax, rdx
	mov rsi, QWORD PTR [rdi+80]
	add rsi, rax
	add rsi, 16
	mov rax, QWORD PTR [rcx]
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rcx+8]
	mov QWORD PTR [rdi+168], rax
	mov rax, QWORD PTR [rcx+16]
	mov QWORD PTR [rdi+176], rax
	mov rax, QWORD PTR [rcx+24]
	mov QWORD PTR [rdi+184], rax
	mov rax, QWORD PTR [rcx+32]
	mov QWORD PTR [rdi+192], rax
	mov rax, QWORD PTR [rcx+40]
	mov QWORD PTR [rdi+200], rax
	mov rax, QWORD PTR [rcx+48]
	mov QWORD PTR [rdi+208], rax
	mov rax, QWORD PTR [rcx+56]
	mov QWORD PTR [rdi+216], rax
	mov rcx, rbx
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+8]
	mov r10, QWORD PTR [rsi+16]
	mov r11, QWORD PTR [rsi+24]
	mov r12, QWORD PTR [rsi+32]
	mov r13, QWORD PTR [rsi+40]
	mov r14, QWORD PTR [rsi+48]
	mov r15, QWORD PTR [rsi+56]
212:
	mov rdx, QWORD PTR [rdi+160]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi], rbx
	mov rdx, QWORD PTR [rdi+168]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+8], rbx
	mov rdx, QWORD PTR [rdi+176]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+16], rbx
	mov rdx, QWORD PTR [rdi+184]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+24], rbx
	mov rdx, QWORD PTR [rdi+192]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+32], rbx
	mov rdx, QWORD PTR [rdi+200]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+40], rbx
	mov rdx, QWORD PTR [rdi+208]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+48], rbx
	mov rdx, QWORD PTR [rdi+216]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+56], rbx
	mov rdx, QWORD PTR [rdi+240]
	add rsi, 64
	xor eax, eax
	adcx r8, QWORD PTR [rsi]
	adox r8, rdx
	adcx r9, QWORD PTR [rsi+8]
	adox r9, rax
	adcx r10, QWORD PTR [rsi+16]
	adox r10, rax
	adcx r11, QWORD PTR [rsi+24]
	adox r11, rax
	adcx r12, QWORD PTR [rsi+32]
	adox r12, rax
	adcx r13, QWORD PTR [rsi+40]
	adox r13, rax
	adcx r14, QWORD PTR [rsi+48]
	adox r14, rax
	adcx r15, QWORD PTR [rsi+56]
	adox r15, rax
	mov edx, 0
	adcx rax, rdx
	adox rax, rdx
	mov QWORD PTR [rdi+240], rax
	add rcx, 64
	mov rax, QWORD PTR [rdi+232]
	add rax, 8
	mov QWORD PTR [rdi+232], rax
	cmp rax, QWORD PTR [rdi+48]
	jne 212b
	mov QWORD PTR [rsi], r8
	mov QWORD PTR [rsi+8], r9
	mov QWORD PTR [rsi+16], r10
	mov QWORD PTR [rsi+24], r11
	mov QWORD PTR [rsi+32], r12
	mov QWORD PTR [rsi+40], r13
	mov QWORD PTR [rsi+48], r14
	mov QWORD PTR [rsi+56], r15
	mov rax, QWORD PTR [rdi+224]
	add rax, 8
	cmp rax, QWORD PTR [rdi+48]
	je 213f
	mov rbx, QWORD PTR [rdi+240]
	add rsi, 64
	mov rdx, QWORD PTR [rdi+48]
	shl rdx, 4
	add rdx, QWORD PTR [rdi+80]
	add rdx, 16
	xor ecx, ecx
214:
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+8]
	mov r10, QWORD PTR [rsi+16]
	mov r11, QWORD PTR [rsi+24]
	mov r12, QWORD PTR [rsi+32]
	mov r13, QWORD PTR [rsi+40]
	mov r14, QWORD PTR [rsi+48]
	mov r15, QWORD PTR [rsi+56]
	xor eax, eax
	adcx r8, rbx
	adcx r9, rcx
	adcx r10, rcx
	adcx r11, rcx
	adcx r12, rcx
	adcx r13, rcx
	adcx r14, rcx
	adcx r15, rcx
	mov ebx, 0
	adcx rbx, rax
	mov QWORD PTR [rsi], r8
	mov QWORD PTR [rsi+8], r9
	mov QWORD PTR [rsi+16], r10
	mov QWORD PTR [rsi+24], r11
	mov QWORD PTR [rsi+32], r12
	mov QWORD PTR [rsi+40], r13
	mov QWORD PTR [rsi+48], r14
	mov QWORD PTR [rsi+56], r15
	add rsi, 64
	cmp rsi, rdx
	jne 214b
213:
	mov rax, QWORD PTR [rdi+224]
	add rax, 8
	mov QWORD PTR [rdi+224], rax
	cmp rax, QWORD PTR [rdi+48]
	jne 211b
	mov r8, QWORD PTR [rdi+80]
	mov r9, QWORD PTR [rdi+48]
	shl r9, 4
	add r9, r8
	add r9, 16
	xor eax, eax
	mov QWORD PTR [r9], rax
	mov QWORD PTR [r9+8], rax
	jmp 29f
28:
	mov r9, QWORD PTR [rdi+136]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	add r8, 16
	mov rbx, QWORD PTR [rdi+48]
	xor eax, eax
	mov QWORD PTR [rdi+224], rax
215:
	mov rax, QWORD PTR [rdi+224]
	shl rax, 3
	mov rcx, QWORD PTR [rdi+136]
	add rcx, rax
	mov rsi, QWORD PTR [rdi+224]
	shl rsi, 4
	add rsi, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+232], rsi
	xor eax, eax
	mov QWORD PTR [rsi+16], rax
	mov QWORD PTR [rsi+136], rax
	mov rdx, QWORD PTR [rcx]
	xor eax, eax
	mulx rbx, r8, QWORD PTR [rcx+8]
	mulx rax, r9, QWORD PTR [rcx+16]
	adcx r9, rbx
	mulx rbx, r10, QWORD PTR [rcx+24]
	adcx r10, rax
	mulx rax, r11, QWORD PTR [rcx+32]
	adcx r11, rbx
	mulx rbx, r12, QWORD PTR [rcx+40]
	adcx r12, rax
	mulx rax, r13, QWORD PTR [rcx+48]
	adcx r13, rbx
	mulx rbx, r14, QWORD PTR [rcx+56]
	adcx r14, rax
	mov r15d, 0
	adcx r15, rbx
	mov rsi, QWORD PTR [rdi+232]
	mov QWORD PTR [rsi+24], r8
	mov QWORD PTR [rsi+32], r9
	mov rdx, QWORD PTR [rcx+8]
	xor r8d, r8d
	mulx rbx, rsi, QWORD PTR [rcx+16]
	adcx r10, rsi
	mulx rax, rsi, QWORD PTR [rcx+24]
	adcx r11, rsi
	adox r11, rbx
	mulx rbx, rsi, QWORD PTR [rcx+32]
	adcx r12, rsi
	adox r12, rax
	mulx rax, rsi, QWORD PTR [rcx+40]
	adcx r13, rsi
	adox r13, rbx
	mulx rbx, rsi, QWORD PTR [rcx+48]
	adcx r14, rsi
	adox r14, rax
	mulx rax, rsi, QWORD PTR [rcx+56]
	adcx r15, rsi
	adox r15, rbx
	adcx r8, r8
	adox r8, rax
	mov rsi, QWORD PTR [rdi+232]
	mov QWORD PTR [rsi+40], r10
	mov QWORD PTR [rsi+48], r11
	mov rdx, QWORD PTR [rcx+16]
	xor r10d, r10d
	mulx rbx, rsi, QWORD PTR [rcx+24]
	adcx r12, rsi
	mulx rax, rsi, QWORD PTR [rcx+32]
	adcx r13, rsi
	adox r13, rbx
	mulx rbx, rsi, QWORD PTR [rcx+40]
	adcx r14, rsi
	adox r14, rax
	mulx rax, rsi, QWORD PTR [rcx+48]
	adcx r15, rsi
	adox r15, rbx
	mulx rbx, rsi, QWORD PTR [rcx+56]
	adcx r8, rsi
	adox r8, rax
	adcx r10, r10
	adox r10, rbx
	mov rsi, QWORD PTR [rdi+232]
	mov QWORD PTR [rsi+56], r12
	mov QWORD PTR [rsi+64], r13
	mov rdx, QWORD PTR [rcx+24]
	xor r12d, r12d
	mulx rbx, rsi, QWORD PTR [rcx+32]
	adcx r14, rsi
	mulx rax, rsi, QWORD PTR [rcx+40]
	adcx r15, rsi
	adox r15, rbx
	mulx rbx, rsi, QWORD PTR [rcx+48]
	adcx r8, rsi
	adox r8, rax
	mulx rax, rsi, QWORD PTR [rcx+56]
	adcx r10, rsi
	adox r10, rbx
	adcx r12, r12
	adox r12, rax
	mov rsi, QWORD PTR [rdi+232]
	mov QWORD PTR [rsi+72], r14
	mov QWORD PTR [rsi+80], r15
	mov rdx, QWORD PTR [rcx+32]
	xor r14d, r14d
	mulx rbx, rsi, QWORD PTR [rcx+40]
	adcx r8, rsi
	mulx rax, rsi, QWORD PTR [rcx+48]
	adcx r10, rsi
	adox r10, rbx
	mulx rbx, rsi, QWORD PTR [rcx+56]
	adcx r12, rsi
	adox r12, rax
	adcx r14, r14
	adox r14, rbx
	mov rsi, QWORD PTR [rdi+232]
	mov QWORD PTR [rsi+88], r8
	mov QWORD PTR [rsi+96], r10
	mov rdx, QWORD PTR [rcx+40]
	xor r8d, r8d
	mulx rbx, rsi, QWORD PTR [rcx+48]
	adcx r12, rsi
	mulx rax, rsi, QWORD PTR [rcx+56]
	adcx r14, rsi
	adox r14, rbx
	adcx r8, r8
	adox r8, rax
	mov rsi, QWORD PTR [rdi+232]
	mov QWORD PTR [rsi+104], r12
	mov QWORD PTR [rsi+112], r14
	mov rdx, QWORD PTR [rcx+48]
	xor r12d, r12d
	mulx rbx, rsi, QWORD PTR [rcx+56]
	adcx r8, rsi
	adcx r12, r12
	adox r12, rbx
	mov rsi, QWORD PTR [rdi+232]
	mov QWORD PTR [rsi+120], r8
	mov QWORD PTR [rsi+128], r12
	mov rax, QWORD PTR [rdi+224]
	add rax, 8
	mov QWORD PTR [rdi+224], rax
	cmp rax, QWORD PTR [rdi+48]
	jne 215b
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 8
	je 216f
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 16
	je 217f
	xor eax, eax
	mov QWORD PTR [rdi+224], rax
	mov QWORD PTR [rdi+248], rax
219:
	xor eax, eax
	mov QWORD PTR [rdi+240], rax
	mov rax, QWORD PTR [rdi+224]
	add rax, 8
	mov QWORD PTR [rdi+232], rax
	mov rax, QWORD PTR [rdi+224]
	shl rax, 3
	mov rcx, QWORD PTR [rdi+136]
	add rcx, rax
	mov rdx, QWORD PTR [rdi+232]
	shl rdx, 3
	mov rbx, QWORD PTR [rdi+136]
	add rbx, rdx
	add rax, rdx
	mov rsi, QWORD PTR [rdi+80]
	add rsi, rax
	add rsi, 16
	mov rax, QWORD PTR [rcx]
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rcx+8]
	mov QWORD PTR [rdi+168], rax
	mov rax, QWORD PTR [rcx+16]
	mov QWORD PTR [rdi+176], rax
	mov rax, QWORD PTR [rcx+24]
	mov QWORD PTR [rdi+184], rax
	mov rax, QWORD PTR [rcx+32]
	mov QWORD PTR [rdi+192], rax
	mov rax, QWORD PTR [rcx+40]
	mov QWORD PTR [rdi+200], rax
	mov rax, QWORD PTR [rcx+48]
	mov QWORD PTR [rdi+208], rax
	mov rax, QWORD PTR [rcx+56]
	mov QWORD PTR [rdi+216], rax
	mov rcx, rbx
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+8]
	mov r10, QWORD PTR [rsi+16]
	mov r11, QWORD PTR [rsi+24]
	mov r12, QWORD PTR [rsi+32]
	mov r13, QWORD PTR [rsi+40]
	mov r14, QWORD PTR [rsi+48]
	mov r15, QWORD PTR [rsi+56]
	mov rax, QWORD PTR [rdi+232]
	add rax, 8
	cmp rax, QWORD PTR [rdi+48]
	je 220f
221:
	mov rdx, QWORD PTR [rdi+160]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi], rbx
	mov rdx, QWORD PTR [rdi+168]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+8], rbx
	mov rdx, QWORD PTR [rdi+176]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+16], rbx
	mov rdx, QWORD PTR [rdi+184]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+24], rbx
	mov rdx, QWORD PTR [rdi+192]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+32], rbx
	mov rdx, QWORD PTR [rdi+200]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+40], rbx
	mov rdx, QWORD PTR [rdi+208]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+48], rbx
	mov rdx, QWORD PTR [rdi+216]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+56], rbx
	mov rdx, QWORD PTR [rdi+240]
	add rsi, 64
	xor eax, eax
	adcx r8, QWORD PTR [rsi]
	adox r8, rdx
	adcx r9, QWORD PTR [rsi+8]
	adox r9, rax
	adcx r10, QWORD PTR [rsi+16]
	adox r10, rax
	adcx r11, QWORD PTR [rsi+24]
	adox r11, rax
	adcx r12, QWORD PTR [rsi+32]
	adox r12, rax
	adcx r13, QWORD PTR [rsi+40]
	adox r13, rax
	adcx r14, QWORD PTR [rsi+48]
	adox r14, rax
	adcx r15, QWORD PTR [rsi+56]
	adox r15, rax
	mov edx, 0
	adcx rax, rdx
	adox rax, rdx
	mov QWORD PTR [rdi+240], rax
	add rcx, 64
	mov rax, QWORD PTR [rdi+232]
	add rax, 8
	mov QWORD PTR [rdi+232], rax
	add rax, 8
	cmp rax, QWORD PTR [rdi+48]
	jne 221b
220:
	mov rax, QWORD PTR [rdi+248]
	add rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+240], rax
	mov rdx, QWORD PTR [rdi+160]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi], rbx
	mov rdx, QWORD PTR [rdi+168]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+8], rbx
	mov rdx, QWORD PTR [rdi+176]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+16], rbx
	mov rdx, QWORD PTR [rdi+184]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+24], rbx
	mov rdx, QWORD PTR [rdi+192]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+32], rbx
	mov rdx, QWORD PTR [rdi+200]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+40], rbx
	mov rdx, QWORD PTR [rdi+208]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+48], rbx
	mov rdx, QWORD PTR [rdi+216]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+56], rbx
	mov rdx, QWORD PTR [rdi+240]
	add rsi, 64
	xor eax, eax
	adcx r8, QWORD PTR [rsi]
	adox r8, rdx
	adcx r9, QWORD PTR [rsi+8]
	adox r9, rax
	adcx r10, QWORD PTR [rsi+16]
	adox r10, rax
	adcx r11, QWORD PTR [rsi+24]
	adox r11, rax
	adcx r12, QWORD PTR [rsi+32]
	adox r12, rax
	adcx r13, QWORD PTR [rsi+40]
	adox r13, rax
	adcx r14, QWORD PTR [rsi+48]
	adox r14, rax
	adcx r15, QWORD PTR [rsi+56]
	adox r15, rax
	mov edx, 0
	adcx rax, rdx
	adox rax, rdx
	mov QWORD PTR [rdi+240], rax
	add rcx, 64
	mov rax, QWORD PTR [rdi+232]
	add rax, 8
	mov QWORD PTR [rdi+232], rax
	cmp rax, QWORD PTR [rdi+48]
	mov QWORD PTR [rsi], r8
	mov QWORD PTR [rsi+8], r9
	mov QWORD PTR [rsi+16], r10
	mov QWORD PTR [rsi+24], r11
	mov QWORD PTR [rsi+32], r12
	mov QWORD PTR [rsi+40], r13
	mov QWORD PTR [rsi+48], r14
	mov QWORD PTR [rsi+56], r15
	mov rax, QWORD PTR [rdi+224]
	add rax, 16
	cmp rax, QWORD PTR [rdi+48]
	je 222f
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+248], rax
	jmp 223f
222:
	mov rax, QWORD PTR [rdi+224]
	add rax, 8
	cmp rax, QWORD PTR [rdi+48]
	je 224f
	mov rbx, QWORD PTR [rdi+240]
	add rsi, 64
	mov rdx, QWORD PTR [rdi+48]
	shl rdx, 4
	add rdx, QWORD PTR [rdi+80]
	add rdx, 16
	xor ecx, ecx
225:
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+8]
	mov r10, QWORD PTR [rsi+16]
	mov r11, QWORD PTR [rsi+24]
	mov r12, QWORD PTR [rsi+32]
	mov r13, QWORD PTR [rsi+40]
	mov r14, QWORD PTR [rsi+48]
	mov r15, QWORD PTR [rsi+56]
	xor eax, eax
	adcx r8, rbx
	adcx r9, rcx
	adcx r10, rcx
	adcx r11, rcx
	adcx r12, rcx
	adcx r13, rcx
	adcx r14, rcx
	adcx r15, rcx
	mov ebx, 0
	adcx rbx, rax
	mov QWORD PTR [rsi], r8
	mov QWORD PTR [rsi+8], r9
	mov QWORD PTR [rsi+16], r10
	mov QWORD PTR [rsi+24], r11
	mov QWORD PTR [rsi+32], r12
	mov QWORD PTR [rsi+40], r13
	mov QWORD PTR [rsi+48], r14
	mov QWORD PTR [rsi+56], r15
	add rsi, 64
	cmp rsi, rdx
	jne 225b
224:
223:
	mov rax, QWORD PTR [rdi+224]
	add rax, 8
	mov QWORD PTR [rdi+224], rax
	add rax, 8
	cmp rax, QWORD PTR [rdi+48]
	jne 219b
	jmp 218f
217:
	xor eax, eax
	mov QWORD PTR [rdi+224], rax
226:
	xor eax, eax
	mov QWORD PTR [rdi+240], rax
	mov rax, QWORD PTR [rdi+224]
	add rax, 8
	mov QWORD PTR [rdi+232], rax
	mov rax, QWORD PTR [rdi+224]
	shl rax, 3
	mov rcx, QWORD PTR [rdi+136]
	add rcx, rax
	mov rdx, QWORD PTR [rdi+232]
	shl rdx, 3
	mov rbx, QWORD PTR [rdi+136]
	add rbx, rdx
	add rax, rdx
	mov rsi, QWORD PTR [rdi+80]
	add rsi, rax
	add rsi, 16
	mov rax, QWORD PTR [rcx]
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rcx+8]
	mov QWORD PTR [rdi+168], rax
	mov rax, QWORD PTR [rcx+16]
	mov QWORD PTR [rdi+176], rax
	mov rax, QWORD PTR [rcx+24]
	mov QWORD PTR [rdi+184], rax
	mov rax, QWORD PTR [rcx+32]
	mov QWORD PTR [rdi+192], rax
	mov rax, QWORD PTR [rcx+40]
	mov QWORD PTR [rdi+200], rax
	mov rax, QWORD PTR [rcx+48]
	mov QWORD PTR [rdi+208], rax
	mov rax, QWORD PTR [rcx+56]
	mov QWORD PTR [rdi+216], rax
	mov rcx, rbx
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+8]
	mov r10, QWORD PTR [rsi+16]
	mov r11, QWORD PTR [rsi+24]
	mov r12, QWORD PTR [rsi+32]
	mov r13, QWORD PTR [rsi+40]
	mov r14, QWORD PTR [rsi+48]
	mov r15, QWORD PTR [rsi+56]
227:
	mov rdx, QWORD PTR [rdi+160]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi], rbx
	mov rdx, QWORD PTR [rdi+168]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+8], rbx
	mov rdx, QWORD PTR [rdi+176]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+16], rbx
	mov rdx, QWORD PTR [rdi+184]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+24], rbx
	mov rdx, QWORD PTR [rdi+192]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+32], rbx
	mov rdx, QWORD PTR [rdi+200]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+40], rbx
	mov rdx, QWORD PTR [rdi+208]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+48], rbx
	mov rdx, QWORD PTR [rdi+216]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+56], rbx
	mov rdx, QWORD PTR [rdi+240]
	add rsi, 64
	xor eax, eax
	adcx r8, QWORD PTR [rsi]
	adox r8, rdx
	adcx r9, QWORD PTR [rsi+8]
	adox r9, rax
	adcx r10, QWORD PTR [rsi+16]
	adox r10, rax
	adcx r11, QWORD PTR [rsi+24]
	adox r11, rax
	adcx r12, QWORD PTR [rsi+32]
	adox r12, rax
	adcx r13, QWORD PTR [rsi+40]
	adox r13, rax
	adcx r14, QWORD PTR [rsi+48]
	adox r14, rax
	adcx r15, QWORD PTR [rsi+56]
	adox r15, rax
	mov edx, 0
	adcx rax, rdx
	adox rax, rdx
	mov QWORD PTR [rdi+240], rax
	add rcx, 64
	mov rax, QWORD PTR [rdi+232]
	add rax, 8
	mov QWORD PTR [rdi+232], rax
	cmp rax, QWORD PTR [rdi+48]
	jne 227b
	mov QWORD PTR [rsi], r8
	mov QWORD PTR [rsi+8], r9
	mov QWORD PTR [rsi+16], r10
	mov QWORD PTR [rsi+24], r11
	mov QWORD PTR [rsi+32], r12
	mov QWORD PTR [rsi+40], r13
	mov QWORD PTR [rsi+48], r14
	mov QWORD PTR [rsi+56], r15
	mov rax, QWORD PTR [rdi+224]
	add rax, 8
	cmp rax, QWORD PTR [rdi+48]
	je 228f
	mov rbx, QWORD PTR [rdi+240]
	add rsi, 64
	mov rdx, QWORD PTR [rdi+48]
	shl rdx, 4
	add rdx, QWORD PTR [rdi+80]
	add rdx, 16
	xor ecx, ecx
229:
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+8]
	mov r10, QWORD PTR [rsi+16]
	mov r11, QWORD PTR [rsi+24]
	mov r12, QWORD PTR [rsi+32]
	mov r13, QWORD PTR [rsi+40]
	mov r14, QWORD PTR [rsi+48]
	mov r15, QWORD PTR [rsi+56]
	xor eax, eax
	adcx r8, rbx
	adcx r9, rcx
	adcx r10, rcx
	adcx r11, rcx
	adcx r12, rcx
	adcx r13, rcx
	adcx r14, rcx
	adcx r15, rcx
	mov ebx, 0
	adcx rbx, rax
	mov QWORD PTR [rsi], r8
	mov QWORD PTR [rsi+8], r9
	mov QWORD PTR [rsi+16], r10
	mov QWORD PTR [rsi+24], r11
	mov QWORD PTR [rsi+32], r12
	mov QWORD PTR [rsi+40], r13
	mov QWORD PTR [rsi+48], r14
	mov QWORD PTR [rsi+56], r15
	add rsi, 64
	cmp rsi, rdx
	jne 229b
228:
	mov rax, QWORD PTR [rdi+224]
	add rax, 8
	mov QWORD PTR [rdi+224], rax
	add rax, 8
	cmp rax, QWORD PTR [rdi+48]
	jne 226b
218:
216:
	mov r8, QWORD PTR [rdi+80]
	mov r9, QWORD PTR [rdi+48]
	shl r9, 4
	add r9, r8
	add r9, 16
	xor eax, eax
	mov QWORD PTR [r9], rax
	mov QWORD PTR [r9+8], rax
	mov r9, QWORD PTR [rdi+136]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	add r8, 16
	mov rbx, QWORD PTR [rdi+48]
	mov r10, rbx
	add r10, r10
	xor r15d, r15d
	xor r14d, r14d
230:
	mov rdx, QWORD PTR [r9+r14*4]
	mov r11, QWORD PTR [r8+r14*8]
	mov r12, QWORD PTR [r8+r14*8+8]
	mulx rax, rcx, rdx
	add rcx, r15
	adc rax, 0
	xor esi, esi
	adcx r11, r11
	adox r11, rcx
	adcx r12, r12
	adox r12, rax
	mov QWORD PTR [r8+r14*8], r11
	mov QWORD PTR [r8+r14*8+8], r12
	mov rdx, QWORD PTR [r9+r14*4+8]
	mov r11, QWORD PTR [r8+r14*8+16]
	mov r12, QWORD PTR [r8+r14*8+24]
	mulx rax, rcx, rdx
	adcx r11, r11
	adox r11, rcx
	adcx r12, r12
	adox r12, rax
	mov QWORD PTR [r8+r14*8+16], r11
	mov QWORD PTR [r8+r14*8+24], r12
	mov rdx, QWORD PTR [r9+r14*4+16]
	mov r11, QWORD PTR [r8+r14*8+32]
	mov r12, QWORD PTR [r8+r14*8+40]
	mulx rax, rcx, rdx
	adcx r11, r11
	adox r11, rcx
	adcx r12, r12
	adox r12, rax
	mov QWORD PTR [r8+r14*8+32], r11
	mov QWORD PTR [r8+r14*8+40], r12
	mov rdx, QWORD PTR [r9+r14*4+24]
	mov r11, QWORD PTR [r8+r14*8+48]
	mov r12, QWORD PTR [r8+r14*8+56]
	mulx rax, rcx, rdx
	adcx r11, r11
	adox r11, rcx
	adcx r12, r12
	adox r12, rax
	mov QWORD PTR [r8+r14*8+48], r11
	mov QWORD PTR [r8+r14*8+56], r12
	mov rdx, QWORD PTR [r9+r14*4+32]
	mov r11, QWORD PTR [r8+r14*8+64]
	mov r12, QWORD PTR [r8+r14*8+72]
	mulx rax, rcx, rdx
	adcx r11, r11
	adox r11, rcx
	adcx r12, r12
	adox r12, rax
	mov QWORD PTR [r8+r14*8+64], r11
	mov QWORD PTR [r8+r14*8+72], r12
	mov rdx, QWORD PTR [r9+r14*4+40]
	mov r11, QWORD PTR [r8+r14*8+80]
	mov r12, QWORD PTR [r8+r14*8+88]
	mulx rax, rcx, rdx
	adcx r11, r11
	adox r11, rcx
	adcx r12, r12
	adox r12, rax
	mov QWORD PTR [r8+r14*8+80], r11
	mov QWORD PTR [r8+r14*8+88], r12
	mov rdx, QWORD PTR [r9+r14*4+48]
	mov r11, QWORD PTR [r8+r14*8+96]
	mov r12, QWORD PTR [r8+r14*8+104]
	mulx rax, rcx, rdx
	adcx r11, r11
	adox r11, rcx
	adcx r12, r12
	adox r12, rax
	mov QWORD PTR [r8+r14*8+96], r11
	mov QWORD PTR [r8+r14*8+104], r12
	mov rdx, QWORD PTR [r9+r14*4+56]
	mov r11, QWORD PTR [r8+r14*8+112]
	mov r12, QWORD PTR [r8+r14*8+120]
	mulx rax, rcx, rdx
	adcx r11, r11
	adox r11, rcx
	adcx r12, r12
	adox r12, rax
	mov QWORD PTR [r8+r14*8+112], r11
	mov QWORD PTR [r8+r14*8+120], r12
	mov r15d, 0
	adcx r15, rsi
	adox r15, rsi
	add r14, 16
	cmp r14, r10
	jne 230b
29:
	mov rcx, QWORD PTR [rdi+80]
	add rcx, 16
	mov QWORD PTR [rdi+224], rcx
	xor eax, eax
	mov QWORD PTR [rdi+232], rax
231:
	mov rsi, QWORD PTR [rdi+224]
	mov rcx, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+8]
	mov r10, QWORD PTR [rsi+16]
	mov r11, QWORD PTR [rsi+24]
	mov r12, QWORD PTR [rsi+32]
	mov r13, QWORD PTR [rsi+40]
	mov r14, QWORD PTR [rsi+48]
	mov r15, QWORD PTR [rsi+56]
	mov rdx, r8
	mulx rax, rdx, QWORD PTR [rdi+56]
	mov QWORD PTR [rdi+160], rdx
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov rdx, r8
	mulx rax, rdx, QWORD PTR [rdi+56]
	mov QWORD PTR [rdi+168], rdx
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov rdx, r8
	mulx rax, rdx, QWORD PTR [rdi+56]
	mov QWORD PTR [rdi+176], rdx
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov rdx, r8
	mulx rax, rdx, QWORD PTR [rdi+56]
	mov QWORD PTR [rdi+184], rdx
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov rdx, r8
	mulx rax, rdx, QWORD PTR [rdi+56]
	mov QWORD PTR [rdi+192], rdx
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov rdx, r8
	mulx rax, rdx, QWORD PTR [rdi+56]
	mov QWORD PTR [rdi+200], rdx
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov rdx, r8
	mulx rax, rdx, QWORD PTR [rdi+56]
	mov QWORD PTR [rdi+208], rdx
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov rdx, r8
	mulx rax, rdx, QWORD PTR [rdi+56]
	mov QWORD PTR [rdi+216], rdx
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	xor eax, eax
	mov QWORD PTR [rdi+152], rax
	add rcx, 64
	add rsi, 64
	mov rax, QWORD PTR [rdi+48]
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, QWORD PTR [rdi+64]
	cmp rcx, rax
	jne 232f
	jmp 233f
232:
234:
	mov rdx, QWORD PTR [rdi+152]
	add rdx, -1
	adcx r8, QWORD PTR [rsi]
	adcx r9, QWORD PTR [rsi+8]
	adcx r10, QWORD PTR [rsi+16]
	adcx r11, QWORD PTR [rsi+24]
	adcx r12, QWORD PTR [rsi+32]
	adcx r13, QWORD PTR [rsi+40]
	adcx r14, QWORD PTR [rsi+48]
	adcx r15, QWORD PTR [rsi+56]
	mov eax, 0
	adcx rax, rax
	mov QWORD PTR [rdi+152], rax
	mov rdx, QWORD PTR [rdi+160]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi], rbx
	mov rdx, QWORD PTR [rdi+168]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+8], rbx
	mov rdx, QWORD PTR [rdi+176]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+16], rbx
	mov rdx, QWORD PTR [rdi+184]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+24], rbx
	mov rdx, QWORD PTR [rdi+192]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+32], rbx
	mov rdx, QWORD PTR [rdi+200]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+40], rbx
	mov rdx, QWORD PTR [rdi+208]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+48], rbx
	mov rdx, QWORD PTR [rdi+216]
	mov rbx, r8
	xor eax, eax
	mulx r8, rax, QWORD PTR [rcx]
	adcx rbx, rax
	adox r8, r9
	mulx r9, rax, QWORD PTR [rcx+8]
	adcx r8, rax
	adox r9, r10
	mulx r10, rax, QWORD PTR [rcx+16]
	adcx r9, rax
	adox r10, r11
	mulx r11, rax, QWORD PTR [rcx+24]
	adcx r10, rax
	adox r11, r12
	mulx r12, rax, QWORD PTR [rcx+32]
	adcx r11, rax
	adox r12, r13
	mulx r13, rax, QWORD PTR [rcx+40]
	adcx r12, rax
	adox r13, r14
	mulx r14, rax, QWORD PTR [rcx+48]
	adcx r13, rax
	adox r14, r15
	mulx r15, rax, QWORD PTR [rcx+56]
	adcx r14, rax
	mov eax, 0
	adox r15, rax
	adcx r15, rax
	mov QWORD PTR [rsi+56], rbx
	add rcx, 64
	add rsi, 64
	mov rax, QWORD PTR [rdi+48]
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, QWORD PTR [rdi+64]
	cmp rcx, rax
	jne 234b
233:
	mov rdx, QWORD PTR [rdi+152]
	add rdx, -1
	mov eax, 0
	mov rdx, QWORD PTR [rdi+232]
	adcx r8, QWORD PTR [rsi]
	adox r8, rdx
	adcx r9, QWORD PTR [rsi+8]
	adox r9, rax
	adcx r10, QWORD PTR [rsi+16]
	adox r10, rax
	adcx r11, QWORD PTR [rsi+24]
	adox r11, rax
	adcx r12, QWORD PTR [rsi+32]
	adox r12, rax
	adcx r13, QWORD PTR [rsi+40]
	adox r13, rax
	adcx r14, QWORD PTR [rsi+48]
	adox r14, rax
	adcx r15, QWORD PTR [rsi+56]
	adox r15, rax
	mov edx, 0
	adcx rax, rdx
	adox rax, rdx
	mov QWORD PTR [rsi], r8
	mov QWORD PTR [rsi+8], r9
	mov QWORD PTR [rsi+16], r10
	mov QWORD PTR [rsi+24], r11
	mov QWORD PTR [rsi+32], r12
	mov QWORD PTR [rsi+40], r13
	mov QWORD PTR [rsi+48], r14
	mov QWORD PTR [rsi+56], r15
	mov QWORD PTR [rdi+232], rax
	mov rax, QWORD PTR [rdi+224]
	add rax, 64
	mov QWORD PTR [rdi+224], rax
	cmp rax, QWORD PTR [rdi+88]
	jne 231b
	mov r8, QWORD PTR [rdi+224]
	mov r10, QWORD PTR [rdi+232]
	mov rsi, QWORD PTR [rdi+48]
	mov QWORD PTR [r8+rsi*8], r10
	xor eax, eax
	mov QWORD PTR [r8+rsi*8+8], rax
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	mov rsi, QWORD PTR [rdi+80]
	mov rbx, QWORD PTR [rdi+128]
	xor r15d, r15d
	xor r14d, r14d
235:
	add r15, r15
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	mov rax, QWORD PTR [r8+r14*8+8]
	sbb rax, QWORD PTR [r10+r14*8+8]
	mov QWORD PTR [rsi+r14*8+8], rax
	mov rax, QWORD PTR [r8+r14*8+16]
	sbb rax, QWORD PTR [r10+r14*8+16]
	mov QWORD PTR [rsi+r14*8+16], rax
	mov rax, QWORD PTR [r8+r14*8+24]
	sbb rax, QWORD PTR [r10+r14*8+24]
	mov QWORD PTR [rsi+r14*8+24], rax
	mov rax, QWORD PTR [r8+r14*8+32]
	sbb rax, QWORD PTR [r10+r14*8+32]
	mov QWORD PTR [rsi+r14*8+32], rax
	mov rax, QWORD PTR [r8+r14*8+40]
	sbb rax, QWORD PTR [r10+r14*8+40]
	mov QWORD PTR [rsi+r14*8+40], rax
	mov rax, QWORD PTR [r8+r14*8+48]
	sbb rax, QWORD PTR [r10+r14*8+48]
	mov QWORD PTR [rsi+r14*8+48], rax
	mov rax, QWORD PTR [r8+r14*8+56]
	sbb rax, QWORD PTR [r10+r14*8+56]
	mov QWORD PTR [rsi+r14*8+56], rax
	sbb r15, r15
	add r14, 8
	cmp r14, r12
	jne 235b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	sbb rax, 0
	sbb r15, r15
	xor r14d, r14d
236:
	add r15, r15
	mov rax, QWORD PTR [rsi+r14*8]
	cmovb rax, QWORD PTR [r8+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	mov rax, QWORD PTR [rsi+r14*8+8]
	cmovb rax, QWORD PTR [r8+r14*8+8]
	mov QWORD PTR [rbx+r14*8+8], rax
	mov rax, QWORD PTR [rsi+r14*8+16]
	cmovb rax, QWORD PTR [r8+r14*8+16]
	mov QWORD PTR [rbx+r14*8+16], rax
	mov rax, QWORD PTR [rsi+r14*8+24]
	cmovb rax, QWORD PTR [r8+r14*8+24]
	mov QWORD PTR [rbx+r14*8+24], rax
	mov rax, QWORD PTR [rsi+r14*8+32]
	cmovb rax, QWORD PTR [r8+r14*8+32]
	mov QWORD PTR [rbx+r14*8+32], rax
	mov rax, QWORD PTR [rsi+r14*8+40]
	cmovb rax, QWORD PTR [r8+r14*8+40]
	mov QWORD PTR [rbx+r14*8+40], rax
	mov rax, QWORD PTR [rsi+r14*8+48]
	cmovb rax, QWORD PTR [r8+r14*8+48]
	mov QWORD PTR [rbx+r14*8+48], rax
	mov rax, QWORD PTR [rsi+r14*8+56]
	cmovb rax, QWORD PTR [r8+r14*8+56]
	mov QWORD PTR [rbx+r14*8+56], rax
	sbb r15, r15
	add r14, 8
	cmp r14, r12
	jne 236b
21:
	movq rbx, xmm8
	movq r12, xmm10
	movq r13, xmm11
	movq r14, xmm12
	movq r15, xmm13
	movdqu XMMWORD PTR [rdi+128], xmm3
	movdqu XMMWORD PTR [rdi+144], xmm4
	movdqu XMMWORD PTR [rdi+160], xmm5
	movdqu XMMWORD PTR [rdi+224], xmm6
	movdqu XMMWORD PTR [rdi+240], xmm7
	movdqu XMMWORD PTR [rdi+176], xmm0
	movdqu XMMWORD PTR [rdi+192], xmm1
	movdqu XMMWORD PTR [rdi+208], xmm2
	ret
	.cfi_endproc
	.p2align 6
