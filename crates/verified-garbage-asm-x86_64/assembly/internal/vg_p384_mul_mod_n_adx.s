// The functions of `src/internal/vg_p384_mul_mod_n_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_mod_n_adx:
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
	mov rax, QWORD PTR [rdi+4000]
	movq xmm7, rax
	mov rax, QWORD PTR [rdi+4008]
	movq xmm8, rax
	mov rax, QWORD PTR [rdi+4016]
	movq xmm9, rax
	mov rax, QWORD PTR [rdi+4024]
	movq xmm13, rax
	mov rax, QWORD PTR [rdi+4032]
	movq xmm11, rax
	mov rax, QWORD PTR [rdi+4040]
	movq xmm12, rax
	movabs rax, -1374695839762142861
	mov QWORD PTR [rdi+4000], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rdi+4008], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rdi+4016], rax
	mov rax, -1
	mov QWORD PTR [rdi+4024], rax
	mov QWORD PTR [rdi+4032], rax
	mov QWORD PTR [rdi+4040], rax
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
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rdx, QWORD PTR [rbx]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r13, rax
	adcx r14, rcx
	adox r14, rsi
	adcx r15, rsi
	adox r15, rsi
	movabs rdx, 7986114184663260229
	imul rdx, r8
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4000]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+4008]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+4016]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+4024]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4032]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4040]
	adox r13, rax
	adcx r14, rcx
	adox r14, rsi
	adcx r15, rsi
	adox r15, rsi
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
	movabs rdx, 7986114184663260229
	imul rdx, r9
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4000]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+4008]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+4016]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4024]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4032]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4040]
	adox r14, rax
	adcx r15, rcx
	adox r15, rsi
	adcx r8, rsi
	adox r8, rsi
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
	movabs rdx, 7986114184663260229
	imul rdx, r10
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4000]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+4008]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4016]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4024]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4032]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4040]
	adox r15, rax
	adcx r8, rcx
	adox r8, rsi
	adcx r9, rsi
	adox r9, rsi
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
	movabs rdx, 7986114184663260229
	imul rdx, r11
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4000]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4008]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4016]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4024]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4032]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4040]
	adox r8, rax
	adcx r9, rcx
	adox r9, rsi
	adcx r10, rsi
	adox r10, rsi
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
	movabs rdx, 7986114184663260229
	imul rdx, r12
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4000]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4008]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4016]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4024]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4032]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+4040]
	adox r9, rax
	adcx r10, rcx
	adox r10, rsi
	adcx r11, rsi
	adox r11, rsi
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
	movabs rdx, 7986114184663260229
	imul rdx, r13
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4000]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4008]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4016]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4024]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+4032]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+4040]
	adox r10, rax
	adcx r11, rcx
	adox r11, rsi
	adcx r12, rsi
	adox r12, rsi
	mov QWORD PTR [rdi+4048], r14
	mov QWORD PTR [rdi+4056], r15
	mov QWORD PTR [rdi+4064], r8
	mov QWORD PTR [rdi+4072], r9
	mov QWORD PTR [rdi+4080], r10
	mov QWORD PTR [rdi+4088], r11
	sub r14, QWORD PTR [rdi+4000]
	sbb r15, QWORD PTR [rdi+4008]
	sbb r8, QWORD PTR [rdi+4016]
	sbb r9, QWORD PTR [rdi+4024]
	sbb r10, QWORD PTR [rdi+4032]
	sbb r11, QWORD PTR [rdi+4040]
	sbb r12, 0
	cmovb r14, QWORD PTR [rdi+4048]
	cmovb r15, QWORD PTR [rdi+4056]
	cmovb r8, QWORD PTR [rdi+4064]
	cmovb r9, QWORD PTR [rdi+4072]
	cmovb r10, QWORD PTR [rdi+4080]
	cmovb r11, QWORD PTR [rdi+4088]
	movq rbx, xmm5
	add rbx, rdi
	mov QWORD PTR [rbx], r14
	mov QWORD PTR [rbx+8], r15
	mov QWORD PTR [rbx+16], r8
	mov QWORD PTR [rbx+24], r9
	mov QWORD PTR [rbx+32], r10
	mov QWORD PTR [rbx+40], r11
	movq rax, xmm7
	mov QWORD PTR [rdi+4000], rax
	movq rax, xmm8
	mov QWORD PTR [rdi+4008], rax
	movq rax, xmm9
	mov QWORD PTR [rdi+4016], rax
	movq rax, xmm13
	mov QWORD PTR [rdi+4024], rax
	movq rax, xmm11
	mov QWORD PTR [rdi+4032], rax
	movq rax, xmm12
	mov QWORD PTR [rdi+4040], rax
	movq rbx, xmm0
	movq r12, xmm1
	movq r13, xmm2
	movq r14, xmm3
	movq r15, xmm4
	ret
	.cfi_endproc
	.p2align 6
