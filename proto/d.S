.intel_syntax noprefix
.text
.globl d_vg_ecdh_p384_ifma
.p2align 6
d_vg_ecdh_p384_ifma:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call d_vg_p384_setup
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+1552]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2224], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2225], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2226], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2227], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2228], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2229], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2230], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2231], dl
	add rbx, 1
	cmp rbx, 48
	jne 20b
	call d_vg_p384_peer
	call d_vg_p384_check_point_adx
	call d_vg_p384_comb6_ifma
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	movabs rax, -4503599626846208
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 4503599627894783
	mov QWORD PTR [rdi+1512], rax
	movabs rax, -4503599627370496
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 4503599627894783
	mov QWORD PTR [rdi+1528], rax
	mov eax, 524288
	mov QWORD PTR [rdi+1536], rax
	xor eax, eax
	mov QWORD PTR [rdi+1544], rax
	call d_vg_inv6_ifma
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call d_vg_p384_mul_mod_p_adx
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call d_vg_p384_mul_mod_p_adx
	mov rdx, QWORD PTR [rdi+1600]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1608]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1616]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1624]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1632]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1640]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2176]
	mov rax, QWORD PTR [rdi+1744]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+1752]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1760]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1768]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1776]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 32
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 32
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	kxorw k2, k2, k2
	kxorw k3, k3, k3
	kxorw k4, k4, k4
	kxorw k5, k5, k5
	kxorw k6, k6, k6
	kxorw k7, k7, k7
	add rsp, 8
	pop rbp
	ret
	.p2align 6


.globl d_vg_p384_mul_mod_p_adx
.p2align 6

d_vg_p384_mul_mod_p_adx:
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
	.p2align 6

.globl d_vg_inv6_ifma
.p2align 6

d_vg_inv6_ifma:
	add rdi, 2792
	mov QWORD PTR [rdi+1024], rbx
	mov QWORD PTR [rdi+1032], r12
	mov QWORD PTR [rdi+1040], r13
	mov QWORD PTR [rdi+1048], r15
	movabs r15, 4503599627370495
	movabs rax, 2251799813685248
	mov QWORD PTR [rdi+136], rax
	movabs rax, 1152921504606846976
	mov QWORD PTR [rdi], rax
	movabs rax, 4503599627370495
	vmovq xmm26, rax
	vpbroadcastq ymm26, xmm26
	movabs rax, 2251799813685248
	vmovq xmm27, rax
	vpbroadcastq ymm27, xmm27
	mov rax, QWORD PTR [rdi+1256]
	and rax, r15
	vmovq xmm28, rax
	vpbroadcastq ymm28, xmm28
	vpxorq ymm25, ymm25, ymm25
	mov QWORD PTR [rdi+672], 0
	mov QWORD PTR [rdi+680], 0
	mov QWORD PTR [rdi+688], -1
	mov QWORD PTR [rdi+696], -1
	vmovdqu64 ymm29, YMMWORD PTR [rdi+672]
	mov rax, QWORD PTR [rdi-1912]
	and rax, r15
	mov QWORD PTR [rdi+320], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+328], rax
	mov QWORD PTR [rdi+336], rax
	mov QWORD PTR [rdi+344], rax
	mov rax, QWORD PTR [rdi-1912]
	mov rdx, QWORD PTR [rdi-1904]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+352], rdx
	mov rax, QWORD PTR [rdi+352]
	mov QWORD PTR [rdi+360], rax
	mov QWORD PTR [rdi+368], rax
	mov QWORD PTR [rdi+376], rax
	mov rax, QWORD PTR [rdi-1904]
	mov rdx, QWORD PTR [rdi-1896]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+384], rdx
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [rdi+392], rax
	mov QWORD PTR [rdi+400], rax
	mov QWORD PTR [rdi+408], rax
	mov rax, QWORD PTR [rdi-1896]
	mov rdx, QWORD PTR [rdi-1888]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+416], rdx
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [rdi+424], rax
	mov QWORD PTR [rdi+432], rax
	mov QWORD PTR [rdi+440], rax
	mov rax, QWORD PTR [rdi-1888]
	mov rdx, QWORD PTR [rdi-1880]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+448], rdx
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [rdi+456], rax
	mov QWORD PTR [rdi+464], rax
	mov QWORD PTR [rdi+472], rax
	mov rax, QWORD PTR [rdi-1880]
	mov rdx, QWORD PTR [rdi-1872]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+480], rdx
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [rdi+488], rax
	mov QWORD PTR [rdi+496], rax
	mov QWORD PTR [rdi+504], rax
	mov rax, QWORD PTR [rdi-1880]
	mov rdx, QWORD PTR [rdi-1872]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+512], rdx
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [rdi+520], rax
	mov QWORD PTR [rdi+528], rax
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi-1872]
	shr rax, 44
	and rax, r15
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+544]
	mov QWORD PTR [rdi+552], rax
	mov QWORD PTR [rdi+560], rax
	mov QWORD PTR [rdi+568], rax
	mov rax, QWORD PTR [rdi-1912]
	and rax, r15
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi-1912]
	mov rdx, QWORD PTR [rdi-1904]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+704], rdx
	mov rax, QWORD PTR [rdi-1904]
	mov rdx, QWORD PTR [rdi-1896]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+736], rdx
	mov rax, QWORD PTR [rdi-1896]
	mov rdx, QWORD PTR [rdi-1888]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+768], rdx
	mov rax, QWORD PTR [rdi-1888]
	mov rdx, QWORD PTR [rdi-1880]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+800], rdx
	mov rax, QWORD PTR [rdi-1880]
	mov rdx, QWORD PTR [rdi-1872]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+832], rdx
	mov rax, QWORD PTR [rdi-1880]
	mov rdx, QWORD PTR [rdi-1872]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+864], rdx
	mov rax, QWORD PTR [rdi-1872]
	shr rax, 44
	and rax, r15
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi-1864]
	and rax, r15
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi-1864]
	mov rdx, QWORD PTR [rdi-1856]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+712], rdx
	mov rax, QWORD PTR [rdi-1856]
	mov rdx, QWORD PTR [rdi-1848]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+744], rdx
	mov rax, QWORD PTR [rdi-1848]
	mov rdx, QWORD PTR [rdi-1840]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+776], rdx
	mov rax, QWORD PTR [rdi-1840]
	mov rdx, QWORD PTR [rdi-1832]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+808], rdx
	mov rax, QWORD PTR [rdi-1832]
	mov rdx, QWORD PTR [rdi-1824]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+840], rdx
	mov rax, QWORD PTR [rdi-1832]
	mov rdx, QWORD PTR [rdi-1824]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+872], rdx
	mov rax, QWORD PTR [rdi-1824]
	shr rax, 44
	and rax, r15
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi-1288]
	and rax, r15
	mov QWORD PTR [rdi+696], rax
	mov rax, QWORD PTR [rdi-1288]
	mov rdx, QWORD PTR [rdi-1280]
	shld rdx, rax, 12
	and rdx, r15
	mov QWORD PTR [rdi+728], rdx
	mov rax, QWORD PTR [rdi-1280]
	mov rdx, QWORD PTR [rdi-1272]
	shld rdx, rax, 24
	and rdx, r15
	mov QWORD PTR [rdi+760], rdx
	mov rax, QWORD PTR [rdi-1272]
	mov rdx, QWORD PTR [rdi-1264]
	shld rdx, rax, 36
	and rdx, r15
	mov QWORD PTR [rdi+792], rdx
	mov rax, QWORD PTR [rdi-1264]
	mov rdx, QWORD PTR [rdi-1256]
	shld rdx, rax, 48
	and rdx, r15
	mov QWORD PTR [rdi+824], rdx
	mov rax, QWORD PTR [rdi-1256]
	mov rdx, QWORD PTR [rdi-1248]
	shld rdx, rax, 60
	and rdx, r15
	mov QWORD PTR [rdi+856], rdx
	mov rax, QWORD PTR [rdi-1256]
	mov rdx, QWORD PTR [rdi-1248]
	shld rdx, rax, 8
	and rdx, r15
	mov QWORD PTR [rdi+888], rdx
	mov rax, QWORD PTR [rdi-1248]
	shr rax, 44
	and rax, r15
	mov QWORD PTR [rdi+920], rax
	mov QWORD PTR [rdi+688], 0
	mov QWORD PTR [rdi+720], 0
	mov QWORD PTR [rdi+752], 0
	mov QWORD PTR [rdi+784], 0
	mov QWORD PTR [rdi+816], 0
	mov QWORD PTR [rdi+848], 0
	mov QWORD PTR [rdi+880], 0
	mov QWORD PTR [rdi+912], 0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+672]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+704]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+736]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+768]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+800]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+832]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+864]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm27
	movabs rax, -4503599627370496
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+192], 0
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+200], 0
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+208], 0
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+216], 0
	mov eax, 15
	kmovw k1, eax
	mov eax, 0
	kmovw k2, eax
	mov r9, QWORD PTR [rdi-1912]
	neg r9
	mov r12, r9
	and r12d, 67108863
	mov rax, r9
	shr rax, 26
	mov QWORD PTR [rdi+32], rax
	shl r9, 38
	shr r9, 32
	mov rbx, QWORD PTR [rdi-1864]
	neg rbx
	mov eax, ebx
	and eax, 67108863
	mov QWORD PTR [rdi+24], rax
	mov rax, rbx
	shr rax, 26
	mov QWORD PTR [rdi+40], rax
	shl rbx, 38
	shr rbx, 31
	or rbx, QWORD PTR [rdi]
	xor r11d, r11d
	xor r10d, r10d
	mov eax, 18
	kmovw k3, eax
20:
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, r11
	sar rdx, 63
	lea rsi, QWORD PTR [r11+1]
	mov r8, r11
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	lea r13, QWORD PTR [r12+r12*2]
	xor r13, 2
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov r11, rcx
	sar r11, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, r11
	cmovb rdx, r8
	xor rbx, rax
	sub r11, rbx
	vmovdqu64 ymm17, YMMWORD PTR [rdi+160]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+192]
	vpaddq ymm19, ymm17, ymm18
	vpsraq ymm19, ymm19, 1
	vpsubq ymm19, ymm19, ymm27
	vpandq ymm17, ymm17, ymm26
	vpandq ymm18, ymm18, ymm26
	vpermq ymm23, ymm0, 177
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm17, ymm0
	vpmadd52luq ymm22, ymm18, ymm23
	vpandq ymm21, ymm22, ymm26
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm21, ymm28
	vpandq ymm20, ymm20, ymm29
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+320]
	vpsrlq ymm21, ymm22, 52
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm0
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm0
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+320]
	vpermq ymm24, ymm2, 177
	vpmadd52luq ymm22, ymm17, ymm2
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+352]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm0, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+224], ymm0
	mov r14, r12
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rcx, r9
	test r11, 128
	cmove rcx, r10
	mov rsi, r11
	sar rsi, 1
	mov rbx, rdx
	sar rbx, 63
	lea rax, QWORD PTR [rdx+1]
	mov r8, rdx
	neg r8
	cmp rbx, rcx
	cmovb r9, rsi
	cmovb rax, r8
	xor rcx, rbx
	sub rsi, rcx
	mov r14, r12
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov r11, r9
	test rsi, 128
	cmove r11, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, r11
	cmovb r9, rdx
	cmovb rbx, r8
	xor r11, rcx
	sub rdx, r11
	mov r14, r12
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov r11, rbx
	sar r11, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp r11, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, r11
	sub rax, rsi
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm2
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm2
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+352]
	vpermq ymm23, ymm3, 177
	vpmadd52luq ymm22, ymm17, ymm3
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+384]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm2, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+256], ymm2
	mov QWORD PTR [rdi+48], r13
	mov rdx, r9
	test rax, 128
	cmove rdx, r10
	mov rbx, rax
	sar rbx, 1
	mov rsi, rcx
	sar rsi, 63
	lea r11, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb r11, r8
	xor rdx, rsi
	sub rbx, rdx
	mov r14, QWORD PTR [rdi+24]
	imul r14, r13
	mov r15, QWORD PTR [rdi+32]
	imul r14, r15
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, r11
	sar rdx, 63
	lea rsi, QWORD PTR [r11+1]
	mov r8, r11
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov r15, QWORD PTR [rdi+40]
	sub r15, r14
	and r15d, 33554431
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov r11, rcx
	sar r11, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, r11
	cmovb rdx, r8
	xor rbx, rax
	sub r11, rbx
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm3
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm3
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+384]
	vpermq ymm24, ymm4, 177
	vpmadd52luq ymm22, ymm17, ymm4
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+416]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm3, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+288], ymm3
	shl r15, 6
	mov QWORD PTR [rdi+56], r15
	add r15, r15
	mov QWORD PTR [rdi+64], r15
	mov rcx, r9
	test r11, 128
	cmove rcx, r10
	mov rsi, r11
	sar rsi, 1
	mov rbx, rdx
	sar rbx, 63
	lea rax, QWORD PTR [rdx+1]
	mov r8, rdx
	neg r8
	cmp rbx, rcx
	cmovb r9, rsi
	cmovb rax, r8
	xor rcx, rbx
	sub rsi, rcx
	mov r11, r9
	test rsi, 128
	cmove r11, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, r11
	cmovb r9, rdx
	cmovb rbx, r8
	xor r11, rcx
	sub rdx, r11
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov r11, rbx
	sar r11, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp r11, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, r11
	sub rax, rsi
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm4
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm4
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+416]
	vpermq ymm23, ymm5, 177
	vpmadd52luq ymm22, ymm17, ymm5
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+448]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm4, ymm22, ymm26
	mov rdx, r9
	test rax, 128
	cmove rdx, r10
	mov rbx, rax
	sar rbx, 1
	mov rsi, rcx
	sar rsi, 63
	lea r11, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb r11, r8
	xor rdx, rsi
	sub rbx, rdx
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, r11
	sar rdx, 63
	lea rsi, QWORD PTR [r11+1]
	mov r8, r11
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov r11, rcx
	sar r11, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, r11
	cmovb rdx, r8
	xor rbx, rax
	sub r11, rbx
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm5
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm5
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+448]
	vpermq ymm24, ymm6, 177
	vpmadd52luq ymm22, ymm17, ymm6
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+480]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm5, ymm22, ymm26
	mov rcx, r9
	test r11, 128
	cmove rcx, r10
	mov rsi, r11
	sar rsi, 1
	mov rbx, rdx
	sar rbx, 63
	lea rax, QWORD PTR [rdx+1]
	mov r8, rdx
	neg r8
	cmp rbx, rcx
	cmovb r9, rsi
	cmovb rax, r8
	xor rcx, rbx
	sub rsi, rcx
	mov r11, r9
	test rsi, 128
	cmove r11, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, r11
	cmovb r9, rdx
	cmovb rbx, r8
	xor r11, rcx
	sub rdx, r11
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov r11, rbx
	sar r11, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp r11, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, r11
	sub rax, rsi
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm6
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm6
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+480]
	vpermq ymm23, ymm7, 177
	vpmadd52luq ymm22, ymm17, ymm7
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+512]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm6, ymm22, ymm26
	mov rdx, r9
	test rax, 128
	cmove rdx, r10
	mov rbx, rax
	sar rbx, 1
	mov rsi, rcx
	sar rsi, 63
	lea r11, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb r11, r8
	xor rdx, rsi
	sub rbx, rdx
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, r11
	sar rdx, 63
	lea rsi, QWORD PTR [r11+1]
	mov r8, r11
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov r11, rcx
	sar r11, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, r11
	cmovb rdx, r8
	xor rbx, rax
	sub r11, rbx
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm7
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm7
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+512]
	vpermq ymm24, ymm8, 177
	vpmadd52luq ymm22, ymm17, ymm8
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+544]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm7, ymm22, ymm26
	mov rcx, r9
	test r11, 128
	cmove rcx, r10
	mov rsi, r11
	sar rsi, 1
	mov rbx, rdx
	sar rbx, 63
	lea rax, QWORD PTR [rdx+1]
	mov r8, rdx
	neg r8
	cmp rbx, rcx
	cmovb r9, rsi
	cmovb rax, r8
	xor rcx, rbx
	sub rsi, rcx
	mov r11, r9
	test rsi, 128
	cmove r11, r10
	mov rdx, rsi
	sar rdx, 1
	mov rcx, rax
	sar rcx, 63
	lea rbx, QWORD PTR [rax+1]
	mov r8, rax
	neg r8
	cmp rcx, r11
	cmovb r9, rdx
	cmovb rbx, r8
	xor r11, rcx
	sub rdx, r11
	mov rsi, r9
	test rdx, 128
	cmove rsi, r10
	mov rax, rdx
	sar rax, 1
	mov r11, rbx
	sar r11, 63
	lea rcx, QWORD PTR [rbx+1]
	mov r8, rbx
	neg r8
	cmp r11, rsi
	cmovb r9, rax
	cmovb rcx, r8
	xor rsi, r11
	sub rax, rsi
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm8
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm8
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+544]
	vpsubq ymm22, ymm22, ymm19
	vpaddq ymm8, ymm22, ymm21
	mov rdx, r9
	test rax, 128
	cmove rdx, r10
	mov rbx, rax
	sar rbx, 1
	mov rsi, rcx
	sar rsi, 63
	lea r11, QWORD PTR [rcx+1]
	mov r8, rcx
	neg r8
	cmp rsi, rdx
	cmovb r9, rbx
	cmovb r11, r8
	xor rdx, rsi
	sub rbx, rdx
	mov rax, r9
	test rbx, 128
	cmove rax, r10
	mov rcx, rbx
	sar rcx, 1
	mov rdx, r11
	sar rdx, 63
	lea rsi, QWORD PTR [r11+1]
	mov r8, r11
	neg r8
	cmp rdx, rax
	cmovb r9, rcx
	cmovb rsi, r8
	xor rax, rdx
	sub rcx, rax
	mov rbx, r9
	test rcx, 128
	cmove rbx, r10
	mov r11, rcx
	sar r11, 1
	mov rax, rsi
	sar rax, 63
	lea rdx, QWORD PTR [rsi+1]
	mov r8, rsi
	neg r8
	cmp rax, rbx
	cmovb r9, r11
	cmovb rdx, r8
	xor rbx, rax
	sub r11, rbx
	call d_vg_inv_ifma_pass
	kmovw eax, k3
	sub rax, 1
	kmovw k3, eax
	jne 20b
	vmovdqu64 ymm17, YMMWORD PTR [rdi+160]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+192]
	vpaddq ymm19, ymm17, ymm18
	vpsraq ymm19, ymm19, 1
	vpsubq ymm19, ymm19, ymm27
	vpandq ymm17, ymm17, ymm26
	vpandq ymm18, ymm18, ymm26
	vpermq ymm23, ymm0, 177
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm17, ymm0
	vpmadd52luq ymm22, ymm18, ymm23
	vpandq ymm21, ymm22, ymm26
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm21, ymm28
	vpandq ymm20, ymm20, ymm29
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+320]
	vpsrlq ymm21, ymm22, 52
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm0
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm0
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+320]
	vpermq ymm24, ymm2, 177
	vpmadd52luq ymm22, ymm17, ymm2
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+352]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm0, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+224], ymm0
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm2
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm2
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+352]
	vpermq ymm23, ymm3, 177
	vpmadd52luq ymm22, ymm17, ymm3
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+384]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm2, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+256], ymm2
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm3
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm3
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+384]
	vpermq ymm24, ymm4, 177
	vpmadd52luq ymm22, ymm17, ymm4
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+416]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm3, ymm22, ymm26
	vmovdqu64 YMMWORD PTR [rdi+288], ymm3
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm4
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm4
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+416]
	vpermq ymm23, ymm5, 177
	vpmadd52luq ymm22, ymm17, ymm5
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+448]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm4, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm5
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm5
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+448]
	vpermq ymm24, ymm6, 177
	vpmadd52luq ymm22, ymm17, ymm6
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+480]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm5, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm6
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm6
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+480]
	vpermq ymm23, ymm7, 177
	vpmadd52luq ymm22, ymm17, ymm7
	vpmadd52luq ymm22, ymm18, ymm23
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+512]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm6, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm7
	vpsubq ymm22 {k2}, ymm22, ymm23
	vpmadd52huq ymm22, ymm17, ymm7
	vpmadd52huq ymm22, ymm18, ymm23
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+512]
	vpermq ymm24, ymm8, 177
	vpmadd52luq ymm22, ymm17, ymm8
	vpmadd52luq ymm22, ymm18, ymm24
	vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+544]
	vpaddq ymm22, ymm22, ymm21
	vpsraq ymm21, ymm22, 52
	vpandq ymm7, ymm22, ymm26
	vpxorq ymm22, ymm22, ymm22
	vpsubq ymm22 {k1}, ymm25, ymm8
	vpsubq ymm22 {k2}, ymm22, ymm24
	vpmadd52huq ymm22, ymm17, ymm8
	vpmadd52huq ymm22, ymm18, ymm24
	vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+544]
	vpsubq ymm22, ymm22, ymm19
	vpaddq ymm8, ymm22, ymm21
	vmovdqu64 YMMWORD PTR [rdi+672], ymm0
	vmovdqu64 YMMWORD PTR [rdi+704], ymm2
	vmovdqu64 YMMWORD PTR [rdi+736], ymm3
	vmovdqu64 YMMWORD PTR [rdi+768], ymm4
	vmovdqu64 YMMWORD PTR [rdi+800], ymm5
	vmovdqu64 YMMWORD PTR [rdi+832], ymm6
	vmovdqu64 YMMWORD PTR [rdi+864], ymm7
	vmovdqu64 YMMWORD PTR [rdi+896], ymm8
	mov r8, QWORD PTR [rdi+720]
	mov r9, r8
	shl r8, 52
	or r8, QWORD PTR [rdi+688]
	shr r9, 12
	mov rax, QWORD PTR [rdi+752]
	mov r10, rax
	shl rax, 40
	or r9, rax
	shr r10, 24
	mov rax, QWORD PTR [rdi+784]
	mov r11, rax
	shl rax, 28
	or r10, rax
	shr r11, 36
	mov rax, QWORD PTR [rdi+816]
	mov r12, rax
	shl rax, 16
	or r11, rax
	shr r12, 48
	mov rax, QWORD PTR [rdi+848]
	shl rax, 4
	or r12, rax
	mov rax, QWORD PTR [rdi+880]
	mov r13, rax
	shl rax, 56
	or r12, rax
	shr r13, 8
	mov r14, QWORD PTR [rdi+912]
	sub r14, QWORD PTR [rdi+136]
	mov rax, r14
	shl rax, 44
	or r13, rax
	sar r14, 20
	mov rcx, QWORD PTR [rdi+672]
	shr ecx, 1
	and ecx, 1
	mov rdx, rcx
	neg rdx
	xor r8, rdx
	xor r9, rdx
	xor r10, rdx
	xor r11, rdx
	xor r12, rdx
	xor r13, rdx
	xor r14, rdx
	add r8, rcx
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov r15, QWORD PTR [rdi-1872]
	mov rsi, QWORD PTR [rdi-1880]
	shld r15, rsi, 5
	mov rdx, QWORD PTR [rdi-1888]
	shld rsi, rdx, 5
	mov rcx, QWORD PTR [rdi-1896]
	shld rdx, rcx, 5
	mov rbx, QWORD PTR [rdi-1904]
	shld rcx, rbx, 5
	mov rax, QWORD PTR [rdi-1912]
	shld rbx, rax, 5
	shl rax, 5
	add r8, rax
	adc r9, rbx
	adc r10, rcx
	adc r11, rdx
	adc r12, rsi
	adc r13, r15
	adc r14, 0
	mov r15, QWORD PTR [rdi-1872]
	shr r15, 59
	add r14, r15
	mov rdx, QWORD PTR [rdi+1256]
	imul rdx, r8
	and edx, 524287
	xor r15d, r15d
	mulx rcx, rax, QWORD PTR [rdi-1912]
	adcx r8, rax
	adox r9, rcx
	mulx rcx, rax, QWORD PTR [rdi-1904]
	adcx r9, rax
	adox r10, rcx
	mulx rcx, rax, QWORD PTR [rdi-1896]
	adcx r10, rax
	adox r11, rcx
	mulx rcx, rax, QWORD PTR [rdi-1888]
	adcx r11, rax
	adox r12, rcx
	mulx rcx, rax, QWORD PTR [rdi-1880]
	adcx r12, rax
	adox r13, rcx
	mulx rcx, rax, QWORD PTR [rdi-1872]
	adcx r13, rax
	adox r14, rcx
	mov eax, 0
	adcx r14, rax
	adox r15, rax
	adcx r15, rax
	shld r15, r14, 45
	shld r14, r13, 45
	shld r13, r12, 45
	shld r12, r11, 45
	shld r11, r10, 45
	shld r10, r9, 45
	shld r9, r8, 45
	mov rax, r9
	mov rbx, r10
	mov rcx, r11
	mov rdx, r12
	mov rsi, r13
	mov r8, r14
	sub rax, QWORD PTR [rdi-1912]
	sbb rbx, QWORD PTR [rdi-1904]
	sbb rcx, QWORD PTR [rdi-1896]
	sbb rdx, QWORD PTR [rdi-1888]
	sbb rsi, QWORD PTR [rdi-1880]
	sbb r8, QWORD PTR [rdi-1872]
	sbb r15, 0
	cmovb rax, r9
	mov QWORD PTR [rdi-1336], rax
	cmovb rbx, r10
	mov QWORD PTR [rdi-1328], rbx
	cmovb rcx, r11
	mov QWORD PTR [rdi-1320], rcx
	cmovb rdx, r12
	mov QWORD PTR [rdi-1312], rdx
	cmovb rsi, r13
	mov QWORD PTR [rdi-1304], rsi
	cmovb r8, r14
	mov QWORD PTR [rdi-1296], r8
	mov rbx, QWORD PTR [rdi+1024]
	mov r12, QWORD PTR [rdi+1032]
	mov r13, QWORD PTR [rdi+1040]
	mov r15, QWORD PTR [rdi+1048]
	sub rdi, 2792
	mov eax, 0
	kmovw k1, eax
	kmovw k2, eax
	vzeroupper
	ret
	.p2align 6

.globl d_vg_inv_ifma_pass
.p2align 6

d_vg_inv_ifma_pass:
	movabs r12, 4294967296
	lea r13, QWORD PTR [r9+r12*1]
	sar r13, 33
	lea r14, QWORD PTR [r11+r12*2]
	sar r14, 34
	mov QWORD PTR [rdi+120], r9
	mov QWORD PTR [rdi+128], r11
	mov r15, r13
	mov r12, QWORD PTR [rdi+56]
	imul r15, r12
	add r15, r9
	and r15d, 2147483584
	mov r12, r14
	mov rcx, QWORD PTR [rdi+64]
	imul r12, rcx
	add r12, r11
	and r12d, -128
	mov r9, r15
	mov rcx, r12
	or rcx, QWORD PTR [rdi]
	shr r15, 6
	shr r12, 7
	mov QWORD PTR [rdi+72], r12
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	lea r12, QWORD PTR [r13+r13*1]
	neg r12
	mov QWORD PTR [rdi+104], r12
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	lea r12, QWORD PTR [r14+r14*1]
	neg r12
	mov QWORD PTR [rdi+112], r12
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	mov r12, QWORD PTR [rdi+24]
	imul r13, r12
	mov r12, QWORD PTR [rdi+120]
	and r12, -64
	shl r12, 20
	sub r12, r13
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r13, QWORD PTR [rdi+48]
	imul r12, r13
	shl r12, 32
	sar r12, 32
	add r12, r12
	neg r12
	mov QWORD PTR [rdi+88], r12
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	mov r12, QWORD PTR [rdi+24]
	imul r14, r12
	mov r12, QWORD PTR [rdi+128]
	and r12, -128
	shl r12, 19
	sub r12, r14
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov r13, QWORD PTR [rdi+48]
	imul r12, r13
	shl r12, 32
	sar r12, 32
	add r12, r12
	neg r12
	mov QWORD PTR [rdi+96], r12
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	lea r13, QWORD PTR [r15+r15*2]
	xor r13, 2
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r14, r15
	imul r14, r13
	neg r14
	add r14, 2
	imul r13, r14
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	mov QWORD PTR [rdi+80], r13
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	mov rcx, r9
	test rbx, 128
	cmove rcx, r10
	mov rdx, rbx
	sar rdx, 1
	mov rsi, r8
	sar rsi, 63
	lea rax, QWORD PTR [r8+1]
	mov r11, r8
	neg r11
	cmp rsi, rcx
	cmovb r9, rdx
	cmovb rax, r11
	xor rcx, rsi
	sub rdx, rcx
	mov rbx, r9
	test rdx, 128
	cmove rbx, r10
	mov r8, rdx
	sar r8, 1
	mov rcx, rax
	sar rcx, 63
	lea rsi, QWORD PTR [rax+1]
	mov r11, rax
	neg r11
	cmp rcx, rbx
	cmovb r9, r8
	cmovb rsi, r11
	xor rbx, rcx
	sub r8, rbx
	mov rdx, r9
	test r8, 128
	cmove rdx, r10
	mov rax, r8
	sar rax, 1
	mov rbx, rsi
	sar rbx, 63
	lea rcx, QWORD PTR [rsi+1]
	mov r11, rsi
	neg r11
	cmp rbx, rdx
	cmovb r9, rax
	cmovb rcx, r11
	xor rdx, rbx
	sub rax, rdx
	mov r8, r9
	test rax, 128
	cmove r8, r10
	mov rsi, rax
	sar rsi, 1
	mov rdx, rcx
	sar rdx, 63
	lea rbx, QWORD PTR [rcx+1]
	mov r11, rcx
	neg r11
	cmp rdx, r8
	cmovb r9, rsi
	cmovb rbx, r11
	xor r8, rdx
	sub rsi, r8
	mov rax, r9
	test rsi, 128
	cmove rax, r10
	mov rcx, rsi
	sar rcx, 1
	mov r8, rbx
	sar r8, 63
	lea rdx, QWORD PTR [rbx+1]
	mov r11, rbx
	neg r11
	cmp r8, rax
	cmovb r9, rcx
	cmovb rdx, r11
	xor rax, r8
	sub rcx, rax
	mov rsi, r9
	test rcx, 128
	cmove rsi, r10
	mov rbx, rcx
	sar rbx, 1
	mov rax, rdx
	sar rax, 63
	lea r8, QWORD PTR [rdx+1]
	mov r11, rdx
	neg r11
	cmp rax, rsi
	cmovb r9, rbx
	cmovb r8, r11
	xor rsi, rax
	sub rbx, rsi
	mov QWORD PTR [rdi+16], r8
	movabs r12, 8589934592
	lea r13, QWORD PTR [r9+r12*1]
	sar r13, 34
	lea r14, QWORD PTR [rbx+r12*2]
	sar r14, 35
	mov r15, r13
	mov r10, QWORD PTR [rdi+72]
	imul r15, r10
	and r9, -64
	shl r9, 19
	sub r9, r15
	mov r10, QWORD PTR [rdi+80]
	imul r9, r10
	shl r9, 32
	sar r9, 32
	mov r15, r14
	mov r10, QWORD PTR [rdi+72]
	imul r15, r10
	and rbx, -128
	shl rbx, 18
	sub rbx, r15
	mov r10, QWORD PTR [rdi+80]
	imul rbx, r10
	shl rbx, 32
	sar rbx, 32
	mov r12, r9
	mov r10, QWORD PTR [rdi+88]
	imul r12, r10
	mov r11, r13
	mov r10, QWORD PTR [rdi+96]
	imul r11, r10
	add r12, r11
	mov r15, r9
	mov r10, QWORD PTR [rdi+104]
	imul r15, r10
	mov r11, r13
	mov r10, QWORD PTR [rdi+112]
	imul r11, r10
	add r15, r11
	mov rcx, rbx
	mov r10, QWORD PTR [rdi+88]
	imul rcx, r10
	mov r11, r14
	mov r10, QWORD PTR [rdi+96]
	imul r11, r10
	add rcx, r11
	mov rsi, rbx
	mov r10, QWORD PTR [rdi+104]
	imul rsi, r10
	mov r11, r14
	mov r10, QWORD PTR [rdi+112]
	imul r11, r10
	add rsi, r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], rsi
	mov QWORD PTR [rdi+176], r12
	mov QWORD PTR [rdi+184], rsi
	mov QWORD PTR [rdi+192], r15
	mov QWORD PTR [rdi+200], rcx
	mov QWORD PTR [rdi+208], r15
	mov QWORD PTR [rdi+216], rcx
	mov rax, r12
	shr rax, 63
	lea rax, QWORD PTR [rax+rax*4]
	mov rdx, rsi
	shr rdx, 63
	lea rdx, QWORD PTR [rdx+rdx*4]
	add rdx, rdx
	add rax, rdx
	kmovw k1, eax
	mov rax, r15
	shr rax, 63
	lea rax, QWORD PTR [rax+rax*4]
	mov rdx, rcx
	shr rdx, 63
	lea rdx, QWORD PTR [rdx+rdx*4]
	add rdx, rdx
	add rax, rdx
	kmovw k2, eax
	mov rax, QWORD PTR [rdi+224]
	mul r12
	mov r9, rax
	mov r13, rdx
	mov r11, r12
	sar r11, 63
	and r11, QWORD PTR [rdi+224]
	sub r13, r11
	mov rax, QWORD PTR [rdi+232]
	mul r15
	add r9, rax
	adc r13, rdx
	mov r11, r15
	sar r11, 63
	and r11, QWORD PTR [rdi+232]
	sub r13, r11
	shld r13, r9, 12
	mov r11, QWORD PTR [rdi+256]
	imul r11, r12
	add r13, r11
	mov r11, QWORD PTR [rdi+264]
	imul r11, r15
	add r13, r11
	mov r11, QWORD PTR [rdi+288]
	imul r11, r12
	mov r14, QWORD PTR [rdi+296]
	imul r14, r15
	add r11, r14
	shl r11, 52
	add r13, r11
	mov r10, r13
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	mov r9, rax
	mov r13, rdx
	mov r11, rcx
	sar r11, 63
	and r11, QWORD PTR [rdi+224]
	sub r13, r11
	mov rax, QWORD PTR [rdi+232]
	mul rsi
	add r9, rax
	adc r13, rdx
	mov r11, rsi
	sar r11, 63
	and r11, QWORD PTR [rdi+232]
	sub r13, r11
	shld r13, r9, 12
	mov r11, QWORD PTR [rdi+256]
	imul r11, rcx
	add r13, r11
	mov r11, QWORD PTR [rdi+264]
	imul r11, rsi
	add r13, r11
	mov r11, QWORD PTR [rdi+288]
	imul r11, rcx
	mov r14, QWORD PTR [rdi+296]
	imul r14, rsi
	add r11, r14
	shl r11, 52
	add r13, r11
	mov rbx, r13
	mov r9, r10
	shl r9, 38
	shr r9, 32
	mov r12, r10
	and r12d, 67108863
	shr r10, 26
	mov QWORD PTR [rdi+32], r10
	mov eax, ebx
	and eax, 67108863
	mov QWORD PTR [rdi+24], rax
	mov rax, rbx
	shr rax, 26
	mov QWORD PTR [rdi+40], rax
	shl rbx, 38
	shr rbx, 31
	or rbx, QWORD PTR [rdi]
	mov r11, QWORD PTR [rdi+16]
	xor r10d, r10d
	ret
	.p2align 6

.globl d_vg_p384_comb6_ifma
.p2align 6

d_vg_p384_comb6_ifma:
	movabs rax, -1374695839762142861
	mov QWORD PTR [rdi+3472], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rdi+3480], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rdi+3488], rax
	mov rax, -1
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov r8, QWORD PTR [rdi+3472]
	sub r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3472], r8
	mov r8, QWORD PTR [rdi+3480]
	sbb r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3480], r8
	mov r8, QWORD PTR [rdi+3488]
	sbb r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3488], r8
	mov r8, QWORD PTR [rdi+3496]
	sbb r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3496], r8
	mov r8, QWORD PTR [rdi+3504]
	sbb r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3504], r8
	mov r8, QWORD PTR [rdi+3512]
	sbb r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3512], r8
	mov rcx, QWORD PTR [rdi+1552]
	and rcx, 1
	sub rcx, 1
	mov rax, QWORD PTR [rdi+1552]
	mov rdx, QWORD PTR [rdi+3472]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1552], rax
	mov rax, QWORD PTR [rdi+1560]
	mov rdx, QWORD PTR [rdi+3480]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1560], rax
	mov rax, QWORD PTR [rdi+1568]
	mov rdx, QWORD PTR [rdi+3488]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1568], rax
	mov rax, QWORD PTR [rdi+1576]
	mov rdx, QWORD PTR [rdi+3496]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+1584]
	mov rdx, QWORD PTR [rdi+3504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+1592]
	mov rdx, QWORD PTR [rdi+3512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1592], rax
	mov rax, -1
	mov QWORD PTR [rdi+3472], rax
	mov rax, -3
	mov QWORD PTR [rdi+3480], rax
	mov rax, -1
	mov QWORD PTR [rdi+3488], rax
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov eax, 64
	mov QWORD PTR [rdi+3520], rax
	mov r8, QWORD PTR [rdi+3472]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3472], r8
	mov r8, QWORD PTR [rdi+3480]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3480], r8
	mov r8, QWORD PTR [rdi+3488]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3488], r8
	mov r8, QWORD PTR [rdi+3496]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3496], r8
	mov r8, QWORD PTR [rdi+3504]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3504], r8
	mov r8, QWORD PTR [rdi+3512]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, 0
	mov QWORD PTR [rdi+3520], r8
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+3472]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3568], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3569], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3570], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3571], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3572], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3573], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3574], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3575], dl
	add rbx, 1
	cmp rbx, 56
	jne 20b
	movq rsi, xmm10
	xor ebx, ebx
21:
	movzx r8d, BYTE PTR [rdi+rbx*1+3889]
	movzx eax, BYTE PTR [rdi+rbx*1+3569]
	xor rax, r8
	movzx ecx, BYTE PTR [rdi+rbx*1+3633]
	xor rcx, r8
	lea rax, QWORD PTR [rax+rcx*2]
	movzx ecx, BYTE PTR [rdi+rbx*1+3697]
	xor rcx, r8
	lea rdx, QWORD PTR [rcx+rcx*2]
	xor rax, rdx
	lea rax, QWORD PTR [rax+rcx*4]
	movzx ecx, BYTE PTR [rdi+rbx*1+3761]
	xor rcx, r8
	lea rax, QWORD PTR [rax+rcx*8]
	movzx ecx, BYTE PTR [rdi+rbx*1+3825]
	xor rcx, r8
	shl rcx, 4
	add rax, rcx
	shl r8, 5
	or rax, r8
	mov BYTE PTR [rdi+rbx*1+1408], al
	add rbx, 1
	cmp rbx, 64
	jne 21b
	lea r10, [rip+VG_P384_ECDH_IFMA]
	movabs rax, 2251834173423608
	mov QWORD PTR [rdi+640], rax
	mov QWORD PTR [rdi+648], rax
	mov QWORD PTR [rdi+656], rax
	mov QWORD PTR [rdi+664], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+672], rax
	mov QWORD PTR [rdi+680], rax
	mov QWORD PTR [rdi+688], rax
	mov QWORD PTR [rdi+696], rax
	movabs rax, 2251765453946864
	mov QWORD PTR [rdi+704], rax
	mov QWORD PTR [rdi+712], rax
	mov QWORD PTR [rdi+720], rax
	mov QWORD PTR [rdi+728], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+736], rax
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], rax
	mov QWORD PTR [rdi+760], rax
	mov QWORD PTR [rdi+768], rax
	mov QWORD PTR [rdi+776], rax
	mov QWORD PTR [rdi+784], rax
	mov QWORD PTR [rdi+792], rax
	mov QWORD PTR [rdi+800], rax
	mov QWORD PTR [rdi+808], rax
	mov QWORD PTR [rdi+816], rax
	mov QWORD PTR [rdi+824], rax
	mov QWORD PTR [rdi+832], rax
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], rax
	mov QWORD PTR [rdi+856], rax
	mov QWORD PTR [rdi+864], rax
	mov QWORD PTR [rdi+872], rax
	mov QWORD PTR [rdi+880], rax
	mov QWORD PTR [rdi+888], rax
	xor eax, eax
	mov QWORD PTR [rdi+896], rax
	mov QWORD PTR [rdi+904], rax
	mov QWORD PTR [rdi+912], rax
	mov QWORD PTR [rdi+920], rax
	mov QWORD PTR [rdi+928], rax
	mov QWORD PTR [rdi+936], rax
	mov QWORD PTR [rdi+944], rax
	mov QWORD PTR [rdi+952], rax
	mov QWORD PTR [rdi+960], rax
	mov QWORD PTR [rdi+968], rax
	mov QWORD PTR [rdi+976], rax
	mov QWORD PTR [rdi+984], rax
	mov QWORD PTR [rdi+992], rax
	mov QWORD PTR [rdi+1000], rax
	mov QWORD PTR [rdi+1008], rax
	mov QWORD PTR [rdi+1016], rax
	mov QWORD PTR [rdi+1024], rax
	mov QWORD PTR [rdi+1032], rax
	mov QWORD PTR [rdi+1040], rax
	mov QWORD PTR [rdi+1048], rax
	mov QWORD PTR [rdi+1056], rax
	mov QWORD PTR [rdi+1064], rax
	mov QWORD PTR [rdi+1072], rax
	mov QWORD PTR [rdi+1080], rax
	mov QWORD PTR [rdi+1088], rax
	mov QWORD PTR [rdi+1096], rax
	mov QWORD PTR [rdi+1104], rax
	mov QWORD PTR [rdi+1112], rax
	mov QWORD PTR [rdi+1120], rax
	mov QWORD PTR [rdi+1128], rax
	mov QWORD PTR [rdi+1136], rax
	mov QWORD PTR [rdi+1144], rax
	mov QWORD PTR [rdi+1152], rax
	mov QWORD PTR [rdi+1160], rax
	movabs rax, 281341832724486
	mov QWORD PTR [rdi+1168], rax
	mov eax, 1
	mov QWORD PTR [rdi+1176], rax
	xor eax, eax
	mov QWORD PTR [rdi+1184], rax
	mov QWORD PTR [rdi+1192], rax
	movabs rax, 281474974154751
	mov QWORD PTR [rdi+1200], rax
	xor eax, eax
	mov QWORD PTR [rdi+1208], rax
	mov QWORD PTR [rdi+1216], rax
	mov QWORD PTR [rdi+1224], rax
	movabs rax, 281466386776043
	mov QWORD PTR [rdi+1232], rax
	xor eax, eax
	mov QWORD PTR [rdi+1240], rax
	mov QWORD PTR [rdi+1248], rax
	mov QWORD PTR [rdi+1256], rax
	movabs rax, 281474976448511
	mov QWORD PTR [rdi+1264], rax
	xor eax, eax
	mov QWORD PTR [rdi+1272], rax
	mov QWORD PTR [rdi+1280], rax
	mov QWORD PTR [rdi+1288], rax
	movabs rax, 281462091808762
	mov QWORD PTR [rdi+1296], rax
	xor eax, eax
	mov QWORD PTR [rdi+1304], rax
	mov QWORD PTR [rdi+1312], rax
	mov QWORD PTR [rdi+1320], rax
	mov eax, 196607
	mov QWORD PTR [rdi+1328], rax
	xor eax, eax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov QWORD PTR [rdi+1352], rax
	movabs rax, 85899345932
	mov QWORD PTR [rdi+1360], rax
	xor eax, eax
	mov QWORD PTR [rdi+1368], rax
	mov QWORD PTR [rdi+1376], rax
	mov QWORD PTR [rdi+1384], rax
	mov eax, 1310720
	mov QWORD PTR [rdi+1392], rax
	xor eax, eax
	mov QWORD PTR [rdi+1400], rax
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+1888]
	mov rcx, QWORD PTR [rdi+1896]
	mov rdx, QWORD PTR [rdi+1904]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+1152], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+1184], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+1216], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+1248], rdx
	mov rax, QWORD PTR [rdi+1912]
	mov rcx, QWORD PTR [rdi+1920]
	mov rdx, QWORD PTR [rdi+1928]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+1280], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+1312], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+1344], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+1376], rdx
	mov rax, QWORD PTR [rdi+2128]
	mov rcx, QWORD PTR [rdi+2136]
	mov rdx, QWORD PTR [rdi+2144]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+1160], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+1192], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+1224], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+1256], rdx
	mov rax, QWORD PTR [rdi+2152]
	mov rcx, QWORD PTR [rdi+2160]
	mov rdx, QWORD PTR [rdi+2168]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+1288], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+1320], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+1352], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+1384], rdx
	mov eax, 1
	kmovw k2, eax
	mov eax, 2
	kmovw k3, eax
	mov eax, 4
	kmovw k4, eax
	mov eax, 8
	kmovw k5, eax
	mov eax, 3
	kmovw k6, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
	vpxorq ymm0, ymm0, ymm0
	vpaddq ymm0 {k6}, ymm0, ymm16
	vpxorq ymm8, ymm8, ymm8
	vpaddq ymm8 {k6}, ymm8, QWORD PTR [rdi+1168]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
	vpxorq ymm1, ymm1, ymm1
	vpaddq ymm1 {k6}, ymm1, ymm16
	vpxorq ymm9, ymm9, ymm9
	vpaddq ymm9 {k6}, ymm9, QWORD PTR [rdi+1200]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
	vpxorq ymm2, ymm2, ymm2
	vpaddq ymm2 {k6}, ymm2, ymm16
	vpxorq ymm10, ymm10, ymm10
	vpaddq ymm10 {k6}, ymm10, QWORD PTR [rdi+1232]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
	vpxorq ymm3, ymm3, ymm3
	vpaddq ymm3 {k6}, ymm3, ymm16
	vpxorq ymm11, ymm11, ymm11
	vpaddq ymm11 {k6}, ymm11, QWORD PTR [rdi+1264]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
	vpxorq ymm4, ymm4, ymm4
	vpaddq ymm4 {k6}, ymm4, ymm16
	vpxorq ymm12, ymm12, ymm12
	vpaddq ymm12 {k6}, ymm12, QWORD PTR [rdi+1296]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
	vpxorq ymm5, ymm5, ymm5
	vpaddq ymm5 {k6}, ymm5, ymm16
	vpxorq ymm13, ymm13, ymm13
	vpaddq ymm13 {k6}, ymm13, QWORD PTR [rdi+1328]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
	vpxorq ymm6, ymm6, ymm6
	vpaddq ymm6 {k6}, ymm6, ymm16
	vpxorq ymm14, ymm14, ymm14
	vpaddq ymm14 {k6}, ymm14, QWORD PTR [rdi+1360]{1to4}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
	vpxorq ymm7, ymm7, ymm7
	vpaddq ymm7 {k6}, ymm7, ymm16
	vpxorq ymm15, ymm15, ymm15
	vpaddq ymm15 {k6}, ymm15, QWORD PTR [rdi+1392]{1to4}
	call d_vg_p384_mulni_ifma
	mov eax, 3
	kmovw k6, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm0, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm8 {k2}, ymm8, ymm30
	vpermq ymm30, ymm0, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm8 {k3}, ymm8, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm8 {k3}, ymm8, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm0
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm0, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm0, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1176]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm19
	vmovdqa64 ymm0, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm1, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm9 {k2}, ymm9, ymm30
	vpermq ymm30, ymm1, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm9 {k3}, ymm9, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm9 {k3}, ymm9, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm1
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm1, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm1, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1208]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm19
	vmovdqa64 ymm1, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm2, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm10 {k2}, ymm10, ymm30
	vpermq ymm30, ymm2, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm10 {k3}, ymm10, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm10 {k3}, ymm10, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm2
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm2, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm2, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1240]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm19
	vmovdqa64 ymm2, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm3, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm11 {k2}, ymm11, ymm30
	vpermq ymm30, ymm3, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm11 {k3}, ymm11, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm11 {k3}, ymm11, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm3
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm3, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm3, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1272]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm19
	vmovdqa64 ymm3, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm4, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm12 {k2}, ymm12, ymm30
	vpermq ymm30, ymm4, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm12 {k3}, ymm12, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm12 {k3}, ymm12, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm4
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm4, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm4, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1304]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm19
	vmovdqa64 ymm4, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm5, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm13 {k2}, ymm13, ymm30
	vpermq ymm30, ymm5, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm13 {k3}, ymm13, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm13 {k3}, ymm13, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm5
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm5, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm5, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1336]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm19
	vmovdqa64 ymm5, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm6, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm14 {k2}, ymm14, ymm30
	vpermq ymm30, ymm6, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm14 {k3}, ymm14, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm14 {k3}, ymm14, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm6
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm6, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm6, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1368]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm19
	vmovdqa64 ymm6, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm7, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm15 {k2}, ymm15, ymm30
	vpermq ymm30, ymm7, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm15 {k3}, ymm15, ymm30
	vpermq ymm30, ymm16, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm15 {k3}, ymm15, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, ymm7
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm7, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm7, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [rdi+1400]{1to4}
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm19
	vmovdqa64 ymm7, ymm20
	call d_vg_p384_mulni_ifma
	mov eax, 7
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1664]
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm0, 196
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm0, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm0, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm18
	vmovdqa64 ymm0, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1696]
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm1, 196
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm1, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm1, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm18
	vmovdqa64 ymm1, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1728]
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm2, 196
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm2, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm2, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm18
	vmovdqa64 ymm2, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1760]
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm3, 196
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm3, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm3, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm18
	vmovdqa64 ymm3, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1792]
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm4, 196
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm4, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm4, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm18
	vmovdqa64 ymm4, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1824]
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm5, 196
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm5, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm5, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm18
	vmovdqa64 ymm5, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1856]
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm6, 196
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm6, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm6, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm18
	vmovdqa64 ymm6, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1888]
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm7, 196
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k3}, ymm18, ymm16
	vpermq ymm30, ymm7, 212
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm7, 196
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm18
	vmovdqa64 ymm7, ymm19
	call d_vg_p384_mulni_ifma
	mov eax, 3
	kmovw k6, eax
	mov eax, 9
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm0, 224
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpaddq ymm8 {k6}, ymm8, ymm17
	vpermq ymm30, ymm0, 229
	vpsubq ymm8 {k6}, ymm8, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm0, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm0, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1680]{1to4}
	vpermq ymm30, ymm0, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm0
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm19
	vmovdqa64 ymm0, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm1, 224
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpaddq ymm9 {k6}, ymm9, ymm17
	vpermq ymm30, ymm1, 229
	vpsubq ymm9 {k6}, ymm9, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm1, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm1, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1712]{1to4}
	vpermq ymm30, ymm1, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm1
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm19
	vmovdqa64 ymm1, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm2, 224
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpaddq ymm10 {k6}, ymm10, ymm17
	vpermq ymm30, ymm2, 229
	vpsubq ymm10 {k6}, ymm10, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm2, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm2, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1744]{1to4}
	vpermq ymm30, ymm2, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm2
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm19
	vmovdqa64 ymm2, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm3, 224
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpaddq ymm11 {k6}, ymm11, ymm17
	vpermq ymm30, ymm3, 229
	vpsubq ymm11 {k6}, ymm11, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm3, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm3, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1776]{1to4}
	vpermq ymm30, ymm3, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm3
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm19
	vmovdqa64 ymm3, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm4, 224
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpaddq ymm12 {k6}, ymm12, ymm17
	vpermq ymm30, ymm4, 229
	vpsubq ymm12 {k6}, ymm12, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm4, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm4, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1808]{1to4}
	vpermq ymm30, ymm4, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm4
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm19
	vmovdqa64 ymm4, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm5, 224
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpaddq ymm13 {k6}, ymm13, ymm17
	vpermq ymm30, ymm5, 229
	vpsubq ymm13 {k6}, ymm13, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm5, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm5, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1840]{1to4}
	vpermq ymm30, ymm5, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm5
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm19
	vmovdqa64 ymm5, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm6, 224
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpaddq ymm14 {k6}, ymm14, ymm17
	vpermq ymm30, ymm6, 229
	vpsubq ymm14 {k6}, ymm14, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm6, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm6, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1872]{1to4}
	vpermq ymm30, ymm6, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm6
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm19
	vmovdqa64 ymm6, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm7, 224
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpaddq ymm15 {k6}, ymm15, ymm17
	vpermq ymm30, ymm7, 229
	vpsubq ymm15 {k6}, ymm15, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm7, 164
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm17
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpermq ymm30, ymm7, 229
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [rdi+1904]{1to4}
	vpermq ymm30, ymm7, 224
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpsubq ymm20 {k3}, ymm20, ymm7
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm19
	vmovdqa64 ymm7, ymm20
	call d_vg_p384_mulni_ifma
	mov eax, 6
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpaddq ymm8 {k2}, ymm8, ymm16
	vpaddq ymm8 {k5}, ymm8, ymm16
	vpermq ymm30, ymm0, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpaddq ymm8 {k6}, ymm8, ymm17
	vpsubq ymm8 {k6}, ymm8, QWORD PTR [rdi+1688]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm0, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm0, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1688]{1to4}
	vmovdqa64 ymm0, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpaddq ymm9 {k2}, ymm9, ymm16
	vpaddq ymm9 {k5}, ymm9, ymm16
	vpermq ymm30, ymm1, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpaddq ymm9 {k6}, ymm9, ymm17
	vpsubq ymm9 {k6}, ymm9, QWORD PTR [rdi+1720]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm1, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm1, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1720]{1to4}
	vmovdqa64 ymm1, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpaddq ymm10 {k2}, ymm10, ymm16
	vpaddq ymm10 {k5}, ymm10, ymm16
	vpermq ymm30, ymm2, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpaddq ymm10 {k6}, ymm10, ymm17
	vpsubq ymm10 {k6}, ymm10, QWORD PTR [rdi+1752]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm2, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm2, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1752]{1to4}
	vmovdqa64 ymm2, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpaddq ymm11 {k2}, ymm11, ymm16
	vpaddq ymm11 {k5}, ymm11, ymm16
	vpermq ymm30, ymm3, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpaddq ymm11 {k6}, ymm11, ymm17
	vpsubq ymm11 {k6}, ymm11, QWORD PTR [rdi+1784]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm3, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm3, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1784]{1to4}
	vmovdqa64 ymm3, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpaddq ymm12 {k2}, ymm12, ymm16
	vpaddq ymm12 {k5}, ymm12, ymm16
	vpermq ymm30, ymm4, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpaddq ymm12 {k6}, ymm12, ymm17
	vpsubq ymm12 {k6}, ymm12, QWORD PTR [rdi+1816]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm4, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm4, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1816]{1to4}
	vmovdqa64 ymm4, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpaddq ymm13 {k2}, ymm13, ymm16
	vpaddq ymm13 {k5}, ymm13, ymm16
	vpermq ymm30, ymm5, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpaddq ymm13 {k6}, ymm13, ymm17
	vpsubq ymm13 {k6}, ymm13, QWORD PTR [rdi+1848]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm5, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm5, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1848]{1to4}
	vmovdqa64 ymm5, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpaddq ymm14 {k2}, ymm14, ymm16
	vpaddq ymm14 {k5}, ymm14, ymm16
	vpermq ymm30, ymm6, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpaddq ymm14 {k6}, ymm14, ymm17
	vpsubq ymm14 {k6}, ymm14, QWORD PTR [rdi+1880]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm6, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm6, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1880]{1to4}
	vmovdqa64 ymm6, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpaddq ymm15 {k2}, ymm15, ymm16
	vpaddq ymm15 {k5}, ymm15, ymm16
	vpermq ymm30, ymm7, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpaddq ymm15 {k6}, ymm15, ymm17
	vpsubq ymm15 {k6}, ymm15, QWORD PTR [rdi+1912]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm7, 229
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm7, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, ymm17
	vpsubq ymm19 {k7}, ymm19, QWORD PTR [rdi+1912]{1to4}
	vmovdqa64 ymm7, ymm19
	call d_vg_p384_mulni_ifma
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	call d_vg_p384_plane_dbl_ifma
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	mov ebx, 63
22:
	call d_vg_p384_plane_dbl_ifma
	sub rbx, 1
	test rbx, rbx
	jne 22b
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	mov ebx, 64
23:
	call d_vg_p384_plane_dbl_ifma
	sub rbx, 1
	test rbx, rbx
	jne 23b
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	mov ebx, 64
24:
	call d_vg_p384_plane_dbl_ifma
	sub rbx, 1
	test rbx, rbx
	jne 24b
	vmovdqu64 YMMWORD PTR [rdi+3296], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm7
	mov ebx, 64
25:
	call d_vg_p384_plane_dbl_ifma
	sub rbx, 1
	test rbx, rbx
	jne 25b
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	mov ebx, 64
26:
	call d_vg_p384_plane_dbl_ifma
	sub rbx, 1
	test rbx, rbx
	jne 26b
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm7
	movabs rax, 562958543355902
	mov QWORD PTR [rdi+896], rax
	movabs rax, 2251834173423608
	mov QWORD PTR [rdi+904], rax
	movabs rax, 3940709803491314
	mov QWORD PTR [rdi+912], rax
	movabs rax, 93825171193856
	mov QWORD PTR [rdi+920], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+928], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+936], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+944], rax
	movabs rax, 269746852681045
	mov QWORD PTR [rdi+952], rax
	movabs rax, 562941363486716
	mov QWORD PTR [rdi+960], rax
	movabs rax, 2251765453946864
	mov QWORD PTR [rdi+968], rax
	movabs rax, 3940589544407012
	mov QWORD PTR [rdi+976], rax
	movabs rax, 187649805516799
	mov QWORD PTR [rdi+984], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+992], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+1000], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+1008], rax
	movabs rax, 187649984473770
	mov QWORD PTR [rdi+1016], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+1040], rax
	movabs rax, 187649984473770
	mov QWORD PTR [rdi+1048], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+1056], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+1064], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+1072], rax
	movabs rax, 187649984473770
	mov QWORD PTR [rdi+1080], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+1088], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+1096], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+1104], rax
	movabs rax, 187649984473770
	mov QWORD PTR [rdi+1112], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+1120], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+1128], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+1136], rax
	movabs rax, 11728124029610
	mov QWORD PTR [rdi+1144], rax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
27:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3296]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, ymm16
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+2752]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+3008]{1to4}
	vpaddq ymm20 {k5}, ymm20, QWORD PTR [r11+3296]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+2248]{1to4}
	vpaddq ymm21 {k3}, ymm21, ymm17
	vpaddq ymm21 {k4}, ymm21, QWORD PTR [r11+3016]{1to4}
	vpaddq ymm21 {k5}, ymm21, QWORD PTR [r11+3304]{1to4}
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [r11+2256]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [r11+2768]{1to4}
	vpaddq ymm22 {k4}, ymm22, ymm18
	vpaddq ymm22 {k5}, ymm22, QWORD PTR [r11+3312]{1to4}
	vpxorq ymm23, ymm23, ymm23
	vpaddq ymm23 {k2}, ymm23, QWORD PTR [r11+2264]{1to4}
	vpaddq ymm23 {k3}, ymm23, QWORD PTR [r11+2776]{1to4}
	vpaddq ymm23 {k4}, ymm23, QWORD PTR [r11+3032]{1to4}
	vpaddq ymm23 {k5}, ymm23, ymm19
	vmovdqu64 YMMWORD PTR [r11+640], ymm20
	vmovdqu64 YMMWORD PTR [r11+1152], ymm21
	vmovdqu64 YMMWORD PTR [r11+1664], ymm22
	vmovdqu64 YMMWORD PTR [r11+1920], ymm23
	add r11, 32
	sub rcx, 1
	jne 27b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
28:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
	vpaddq ymm18, ymm16, ymm17
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpsllq ymm30, ymm16, 1
	vpaddq ymm20, ymm20, ymm30
	vpsllq ymm30, ymm17, 1
	vpaddq ymm20, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+4064], ymm18
	vmovdqu64 YMMWORD PTR [r11+4320], ymm19
	vmovdqu64 YMMWORD PTR [r11+4576], ymm20
	add r11, 32
	sub rcx, 1
	jne 28b
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+1920]
	lea rdx, QWORD PTR [rdi+4320]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+4064]
	lea rdx, QWORD PTR [rdi+4064]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+640]
	lea r9, QWORD PTR [rdi+1664]
	lea rdx, QWORD PTR [rdi+1664]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+640]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+640]
	lea rdx, QWORD PTR [rdi+4320]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
29:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4064]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
	vmovdqa64 ymm18, ymm16
	vpsllq ymm30, ymm17, 2
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+5088], ymm18
	add r11, 32
	sub rcx, 1
	jne 29b
	lea r8, QWORD PTR [rdi+5088]
	lea rdx, QWORD PTR [rdi+5344]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+4576]
	lea r9, QWORD PTR [rdi+4320]
	lea rdx, QWORD PTR [rdi+4576]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
210:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 85
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm17, 2
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+5600], ymm19
	add r11, 32
	sub rcx, 1
	jne 210b
	lea r8, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+5856]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+5856]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_ifma
	mov eax, 12
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
211:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3552]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3808]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2496]
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k2}, ymm19, ymm16
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [r11+3808]{1to4}
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [r11+2496]{1to4}
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+3560]{1to4}
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+2504]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+3568]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [r11+3824]{1to4}
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+2512]{1to4}
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [r11+3576]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [r11+3832]{1to4}
	vpaddq ymm22 {k6}, ymm22, QWORD PTR [r11+2520]{1to4}
	vmovdqu64 YMMWORD PTR [r11+6112], ymm19
	vmovdqu64 YMMWORD PTR [r11+6368], ymm20
	vmovdqu64 YMMWORD PTR [r11+6624], ymm21
	vmovdqu64 YMMWORD PTR [r11+6880], ymm22
	add r11, 32
	sub rcx, 1
	jne 211b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
212:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6880]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6624]
	vpaddq ymm18, ymm16, ymm17
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpsllq ymm30, ymm16, 1
	vpaddq ymm20, ymm20, ymm30
	vpsllq ymm30, ymm17, 1
	vpaddq ymm20, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+7136], ymm18
	vmovdqu64 YMMWORD PTR [r11+7392], ymm19
	vmovdqu64 YMMWORD PTR [r11+7648], ymm20
	add r11, 32
	sub rcx, 1
	jne 212b
	lea r8, QWORD PTR [rdi+7392]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+7392]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+7136]
	lea rdx, QWORD PTR [rdi+7136]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+6624]
	lea rdx, QWORD PTR [rdi+6624]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+6368]
	lea rdx, QWORD PTR [rdi+7904]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+6368]
	lea rdx, QWORD PTR [rdi+7904]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+7904]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+7392]
	lea r9, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+7392]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
213:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6624]
	vmovdqa64 ymm18, ymm16
	vpsllq ymm30, ymm17, 2
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+2240], ymm18
	add r11, 32
	sub rcx, 1
	jne 213b
	lea r8, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+2752]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+7648]
	lea r9, QWORD PTR [rdi+7392]
	lea rdx, QWORD PTR [rdi+7648]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
214:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7648]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 85
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm17, 2
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+3008], ymm19
	add r11, 32
	sub rcx, 1
	jne 214b
	lea r8, QWORD PTR [rdi+7904]
	lea rdx, QWORD PTR [rdi+3296]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+7904]
	lea rdx, QWORD PTR [rdi+7904]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+5600]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+1920]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
215:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1920]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+1152], ymm17
	add r11, 32
	sub rcx, 1
	jne 215b
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+640]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
216:
	vmovdqu64 ymm16, YMMWORD PTR [r11+640]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+1664], ymm17
	add r11, 32
	sub rcx, 1
	jne 216b
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+1664]
	lea rdx, QWORD PTR [rdi+1152]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+1920]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+3008]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+5600]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+5600]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+4064]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
217:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+4576], ymm17
	add r11, 32
	sub rcx, 1
	jne 217b
	lea r8, QWORD PTR [rdi+4064]
	lea r9, QWORD PTR [rdi+4576]
	lea rdx, QWORD PTR [rdi+4576]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+5856]
	lea r9, QWORD PTR [rdi+4064]
	lea rdx, QWORD PTR [rdi+5856]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+5088]
	lea r9, QWORD PTR [rdi+5856]
	lea rdx, QWORD PTR [rdi+5088]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
218:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5088]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+5344], ymm17
	add r11, 32
	sub rcx, 1
	jne 218b
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+4576]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+4320]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
219:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4320]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+2496], ymm17
	add r11, 32
	sub rcx, 1
	jne 219b
	lea r8, QWORD PTR [rdi+5600]
	lea rdx, QWORD PTR [rdi+3552]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
220:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5600]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+3808], ymm17
	add r11, 32
	sub rcx, 1
	jne 220b
	lea r8, QWORD PTR [rdi+3552]
	lea r9, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+3808]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+3552]
	lea rdx, QWORD PTR [rdi+3296]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+2240]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
221:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+6880], ymm17
	add r11, 32
	sub rcx, 1
	jne 221b
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+7904]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+7392]
	lea r9, QWORD PTR [rdi+7904]
	lea rdx, QWORD PTR [rdi+7392]
	call d_vg_p384_mulmm_ifma
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
222:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7392]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6880]
	vmovdqu64 ymm18, YMMWORD PTR [r11+5344]
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm19, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+6888]{1to4}
	vpaddq ymm20 {k7}, ymm20, QWORD PTR [r11+5360]{1to4}
	vmovdqu64 YMMWORD PTR [r11+6368], ymm19
	vmovdqu64 YMMWORD PTR [r11+6112], ymm20
	add r11, 32
	sub rcx, 1
	jne 222b
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
223:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6368]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm18, YMMWORD PTR [r11+6880]
	vmovdqu64 ymm19, YMMWORD PTR [r11+5344]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+6376]{1to4}
	vpaddq ymm20 {k7}, ymm20, QWORD PTR [r11+2512]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+6880]{1to4}
	vpaddq ymm21 {k7}, ymm21, QWORD PTR [r11+5352]{1to4}
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k6}, ymm22, QWORD PTR [r11+6368]{1to4}
	vpaddq ymm22 {k7}, ymm22, QWORD PTR [r11+2504]{1to4}
	vpxorq ymm23, ymm23, ymm23
	vpaddq ymm23 {k2}, ymm23, QWORD PTR [r11+5368]{1to4}
	vpaddq ymm23 {k3}, ymm23, QWORD PTR [r11+5344]{1to4}
	vpaddq ymm23 {k4}, ymm23, QWORD PTR [r11+6896]{1to4}
	vpaddq ymm23 {k5}, ymm23, QWORD PTR [r11+6896]{1to4}
	vmovdqu64 YMMWORD PTR [r11+6624], ymm20
	vmovdqu64 YMMWORD PTR [r11+7136], ymm21
	vmovdqu64 YMMWORD PTR [r11+7648], ymm22
	vmovdqu64 YMMWORD PTR [r11+2752], ymm23
	add r11, 32
	sub rcx, 1
	jne 223b
	mov eax, 3
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
224:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6368]
	vmovdqu64 ymm18, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6112]
	vmovdqu64 ymm20, YMMWORD PTR [r11+896]
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 227
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k7}, ymm21, QWORD PTR [r11+6384]{1to4}
	vmovdqa64 ymm22, ymm18
	vpermq ymm30, ymm20, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm19
	vmovdqu64 YMMWORD PTR [r11+640], ymm21
	vmovdqu64 YMMWORD PTR [r11+1664], ymm22
	add r11, 32
	sub rcx, 1
	jne 224b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
225:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1664]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+1152], ymm17
	add r11, 32
	sub rcx, 1
	jne 225b
	lea r8, QWORD PTR [rdi+1664]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+3008]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
226:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+4064], ymm17
	add r11, 32
	sub rcx, 1
	jne 226b
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+4064]
	lea rdx, QWORD PTR [rdi+1152]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+1664]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+1664]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+1664]
	lea rdx, QWORD PTR [rdi+5856]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+5856]
	lea r9, QWORD PTR [rdi+1664]
	lea rdx, QWORD PTR [rdi+5088]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+5856]
	lea r9, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+6112]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+5856]
	lea r9, QWORD PTR [rdi+7136]
	lea rdx, QWORD PTR [rdi+7136]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+5088]
	lea r9, QWORD PTR [rdi+6624]
	lea rdx, QWORD PTR [rdi+4576]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
227:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7648]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6624]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 85
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+4832], ymm19
	add r11, 32
	sub rcx, 1
	jne 227b
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+4320]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
228:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4320]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6112]
	vmovdqu64 ymm18, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm17
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm17, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+5600], ymm20
	vmovdqu64 YMMWORD PTR [r11+3552], ymm21
	add r11, 32
	sub rcx, 1
	jne 228b
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+3552]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
229:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4832]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqu64 ymm19, YMMWORD PTR [r11+7648]
	vmovdqu64 ymm20, YMMWORD PTR [r11+6624]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vpermq ymm22, ymm18, 170
	vpsubq ymm22, ymm22, ymm19
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+3296], ymm21
	vmovdqu64 YMMWORD PTR [r11+2240], ymm22
	add r11, 32
	sub rcx, 1
	jne 229b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+2240]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+3808]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
230:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3808]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6112]
	vmovdqu64 ymm18, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm17
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm17, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+7904], ymm20
	vmovdqu64 YMMWORD PTR [r11+7392], ymm21
	add r11, 32
	sub rcx, 1
	jne 230b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+7392]
	lea rdx, QWORD PTR [rdi+2240]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
231:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+5344], ymm19
	add r11, 32
	sub rcx, 1
	jne 231b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+5856]
	lea rdx, QWORD PTR [rdi+2752]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+640]
	lea r9, QWORD PTR [rdi+5088]
	lea rdx, QWORD PTR [rdi+640]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+1664]
	lea rdx, QWORD PTR [rdi+1920]
	call d_vg_p384_mulmm_ifma
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
232:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5600]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7904]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3296]
	vmovdqu64 ymm19, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm21, YMMWORD PTR [r11+640]
	vpxorq ymm22, ymm22, ymm22
	vpermq ymm30, ymm16, 212
	vpaddq ymm22 {k6}, ymm22, ymm30
	vpermq ymm30, ymm17, 96
	vpaddq ymm22 {k7}, ymm22, ymm30
	vpxorq ymm23, ymm23, ymm23
	vpermq ymm30, ymm18, 212
	vpaddq ymm23 {k6}, ymm23, ymm30
	vpermq ymm30, ymm19, 96
	vpaddq ymm23 {k7}, ymm23, ymm30
	vpermq ymm24, ymm20, 80
	vpermq ymm25, ymm21, 80
	vmovdqu64 YMMWORD PTR [r11+6880], ymm22
	vmovdqu64 YMMWORD PTR [r11+2496], ymm23
	vmovdqu64 YMMWORD PTR [r11+6368], ymm24
	vmovdqu64 YMMWORD PTR [r11+3008], ymm25
	add r11, 32
	sub rcx, 1
	jne 232b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
233:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+640]
	vmovdqu64 ymm18, YMMWORD PTR [r11+6368]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6880]
	vmovdqu64 ymm20, YMMWORD PTR [r11+896]
	vpermq ymm21, ymm16, 170
	vpermq ymm22, ymm17, 170
	vmovdqa64 ymm23, ymm18
	vpermq ymm30, ymm20, 85
	vpaddq ymm23, ymm23, ymm30
	vpsubq ymm23, ymm23, ymm19
	vmovdqu64 YMMWORD PTR [r11+4064], ymm21
	vmovdqu64 YMMWORD PTR [r11+4320], ymm22
	vmovdqu64 YMMWORD PTR [r11+3552], ymm23
	add r11, 32
	sub rcx, 1
	jne 233b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
234:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3552]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+4832], ymm17
	add r11, 32
	sub rcx, 1
	jne 234b
	lea r8, QWORD PTR [rdi+3552]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+6624]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
235:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6624]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+7648], ymm17
	add r11, 32
	sub rcx, 1
	jne 235b
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3552]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+3552]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3552]
	lea rdx, QWORD PTR [rdi+1152]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+3552]
	lea rdx, QWORD PTR [rdi+6112]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+6880]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+6368]
	lea rdx, QWORD PTR [rdi+6368]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+7136]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
236:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+3808], ymm19
	add r11, 32
	sub rcx, 1
	jne 236b
	lea r8, QWORD PTR [rdi+3808]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+3808]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+7392]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
237:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7392]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6880]
	vmovdqu64 ymm18, YMMWORD PTR [r11+6368]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm17
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm17, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+4576], ymm20
	vmovdqu64 YMMWORD PTR [r11+2240], ymm21
	add r11, 32
	sub rcx, 1
	jne 237b
	lea r8, QWORD PTR [rdi+3808]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+3808]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
238:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3808]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2496]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vpermq ymm22, ymm18, 85
	vpsubq ymm22, ymm22, ymm19
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+5856], ymm21
	vmovdqu64 YMMWORD PTR [r11+5088], ymm22
	add r11, 32
	sub rcx, 1
	jne 238b
	lea r8, QWORD PTR [rdi+5088]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+5088]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+5088]
	lea rdx, QWORD PTR [rdi+1664]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
239:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6880]
	vmovdqu64 ymm18, YMMWORD PTR [r11+6368]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm17
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm17, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+5600], ymm20
	vmovdqu64 YMMWORD PTR [r11+7904], ymm21
	add r11, 32
	sub rcx, 1
	jne 239b
	lea r8, QWORD PTR [rdi+5088]
	lea r9, QWORD PTR [rdi+7904]
	lea rdx, QWORD PTR [rdi+5088]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
240:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5088]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+3296], ymm19
	add r11, 32
	sub rcx, 1
	jne 240b
	lea r8, QWORD PTR [rdi+4064]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+4064]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+4320]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+3552]
	lea rdx, QWORD PTR [rdi+1920]
	call d_vg_p384_mulmm_ifma
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
241:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5600]
	vmovdqu64 ymm18, YMMWORD PTR [r11+5856]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3296]
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm16, 212
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpermq ymm30, ymm17, 96
	vpaddq ymm20 {k7}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm18, 212
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpermq ymm30, ymm19, 96
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpxorq ymm22, ymm22, ymm22
	vpermq ymm30, ymm16, 246
	vpaddq ymm22 {k6}, ymm22, ymm30
	vpermq ymm30, ymm17, 232
	vpaddq ymm22 {k7}, ymm22, ymm30
	vpxorq ymm23, ymm23, ymm23
	vpermq ymm30, ymm18, 246
	vpaddq ymm23 {k6}, ymm23, ymm30
	vpermq ymm30, ymm19, 232
	vpaddq ymm23 {k7}, ymm23, ymm30
	vmovdqu64 YMMWORD PTR [r11+5344], ymm20
	vmovdqu64 YMMWORD PTR [r11+2752], ymm21
	vmovdqu64 YMMWORD PTR [r11+640], ymm22
	vmovdqu64 YMMWORD PTR [r11+6624], ymm23
	add r11, 32
	sub rcx, 1
	jne 241b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
242:
	vmovdqu64 ymm16, YMMWORD PTR [r11+640]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 85
	vpaddq ymm19, ymm19, ymm30
	vpermq ymm30, ymm17, 0
	vpsubq ymm19, ymm19, ymm30
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm18, 85
	vpaddq ymm20, ymm20, ymm30
	vpermq ymm30, ymm17, 85
	vpsubq ymm20, ymm20, ymm30
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 85
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm17, 170
	vpsubq ymm21, ymm21, ymm30
	vmovdqa64 ymm22, ymm16
	vpermq ymm30, ymm18, 85
	vpaddq ymm22, ymm22, ymm30
	vpermq ymm30, ymm17, 255
	vpsubq ymm22, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+7648], ymm19
	vmovdqu64 YMMWORD PTR [r11+7392], ymm20
	vmovdqu64 YMMWORD PTR [r11+2240], ymm21
	vmovdqu64 YMMWORD PTR [r11+3808], ymm22
	add r11, 32
	sub rcx, 1
	jne 242b
	lea r8, QWORD PTR [rdi+7648]
	lea r9, QWORD PTR [rdi+7392]
	lea rdx, QWORD PTR [rdi+2496]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+3008]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
243:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4832]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+6880], ymm17
	add r11, 32
	sub rcx, 1
	jne 243b
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+6368]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
244:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6368]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+1664], ymm17
	add r11, 32
	sub rcx, 1
	jne 244b
	lea r8, QWORD PTR [rdi+6880]
	lea r9, QWORD PTR [rdi+1664]
	lea rdx, QWORD PTR [rdi+6880]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+3008]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+2496]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+7392]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+7392]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+7648]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+7648]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3808]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+3808]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+2240]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+7904]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+7136]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+1920]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+640]
	lea rdx, QWORD PTR [rdi+640]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+5344]
	lea rdx, QWORD PTR [rdi+5344]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+4064]
	lea r9, QWORD PTR [rdi+7904]
	lea rdx, QWORD PTR [rdi+4064]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+7136]
	lea rdx, QWORD PTR [rdi+4320]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+7136]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+7136]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
245:
	vmovdqu64 ymm16, YMMWORD PTR [r11+896]
	vpermq ymm17, ymm16, 255
	vmovdqu64 YMMWORD PTR [r11+5088], ymm17
	add r11, 32
	sub rcx, 1
	jne 245b
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+5088]
	lea rdx, QWORD PTR [rdi+1920]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+1920]
	lea rdx, QWORD PTR [rdi+1152]
	call d_vg_p384_sqrmm_ifma
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+1920]
	lea rdx, QWORD PTR [rdi+1152]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
246:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6624]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpermq ymm30, ymm17, 0
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+6112], ymm19
	add r11, 32
	sub rcx, 1
	jne 246b
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+7392]
	lea rdx, QWORD PTR [rdi+6112]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+3552]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
247:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3552]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpermq ymm30, ymm17, 0
	vpsubq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm17, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+4576], ymm20
	vmovdqu64 YMMWORD PTR [r11+5600], ymm21
	add r11, 32
	sub rcx, 1
	jne 247b
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+5600]
	lea rdx, QWORD PTR [rdi+6112]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
248:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6112]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6624]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2752]
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm16, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm17, 0
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21, ymm21, ymm30
	vpermq ymm22, ymm18, 85
	vpsubq ymm22, ymm22, ymm19
	vpermq ymm30, ymm20, 0
	vpsubq ymm22, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+5856], ymm21
	vmovdqu64 YMMWORD PTR [r11+3296], ymm22
	add r11, 32
	sub rcx, 1
	jne 248b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+7392]
	lea rdx, QWORD PTR [rdi+3296]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+6368]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
249:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6368]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpermq ymm30, ymm17, 0
	vpsubq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm17, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+1664], ymm20
	vmovdqu64 YMMWORD PTR [r11+6880], ymm21
	add r11, 32
	sub rcx, 1
	jne 249b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+3296]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
250:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3296]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6624]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2752]
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm16, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm17, 0
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21, ymm21, ymm30
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpermq ymm30, ymm20, 85
	vpsubq ymm22, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+3008], ymm21
	vmovdqu64 YMMWORD PTR [r11+2496], ymm22
	add r11, 32
	sub rcx, 1
	jne 250b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+2496]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
251:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4832]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpermq ymm30, ymm17, 85
	vpsubq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm17, 85
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+7904], ymm20
	vmovdqu64 YMMWORD PTR [r11+5088], ymm21
	add r11, 32
	sub rcx, 1
	jne 251b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+5088]
	lea rdx, QWORD PTR [rdi+2496]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
252:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6624]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2752]
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm16, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm17, 85
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21, ymm21, ymm30
	vpermq ymm22, ymm18, 85
	vpsubq ymm22, ymm22, ymm19
	vpermq ymm30, ymm20, 85
	vpsubq ymm22, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+3552], ymm21
	vmovdqu64 YMMWORD PTR [r11+5600], ymm22
	add r11, 32
	sub rcx, 1
	jne 252b
	lea r8, QWORD PTR [rdi+5600]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+5600]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+5600]
	lea rdx, QWORD PTR [rdi+6112]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
253:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6112]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpermq ymm30, ymm17, 85
	vpsubq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm17, 85
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+7392], ymm20
	vmovdqu64 YMMWORD PTR [r11+6368], ymm21
	add r11, 32
	sub rcx, 1
	jne 253b
	lea r8, QWORD PTR [rdi+5600]
	lea r9, QWORD PTR [rdi+6368]
	lea rdx, QWORD PTR [rdi+5600]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
254:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5600]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6624]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2752]
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm16, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm17, 85
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21, ymm21, ymm30
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpermq ymm30, ymm20, 170
	vpsubq ymm22, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+6880], ymm21
	vmovdqu64 YMMWORD PTR [r11+3296], ymm22
	add r11, 32
	sub rcx, 1
	jne 254b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+3296]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
255:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4832]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpermq ymm30, ymm17, 170
	vpsubq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm17, 170
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+5088], ymm20
	vmovdqu64 YMMWORD PTR [r11+2496], ymm21
	add r11, 32
	sub rcx, 1
	jne 255b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+3296]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
256:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3296]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6624]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2752]
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm16, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm17, 170
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21, ymm21, ymm30
	vpermq ymm22, ymm18, 85
	vpsubq ymm22, ymm22, ymm19
	vpermq ymm30, ymm20, 170
	vpsubq ymm22, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+7648], ymm21
	vmovdqu64 YMMWORD PTR [r11+6112], ymm22
	add r11, 32
	sub rcx, 1
	jne 256b
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+6112]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+6368]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
257:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6368]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpermq ymm30, ymm17, 170
	vpsubq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm17, 170
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+5600], ymm20
	vmovdqu64 YMMWORD PTR [r11+4832], ymm21
	add r11, 32
	sub rcx, 1
	jne 257b
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+6112]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
258:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6112]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6624]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2752]
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm16, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm17, 170
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21, ymm21, ymm30
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpermq ymm30, ymm20, 255
	vpsubq ymm22, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+2496], ymm21
	vmovdqu64 YMMWORD PTR [r11+3296], ymm22
	add r11, 32
	sub rcx, 1
	jne 258b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+3296]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+3808]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
259:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3808]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpermq ymm30, ymm17, 255
	vpsubq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm17, 255
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+6368], ymm20
	vmovdqu64 YMMWORD PTR [r11+4832], ymm21
	add r11, 32
	sub rcx, 1
	jne 259b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+3296]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
260:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3296]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6624]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2752]
	vpxorq ymm21, ymm21, ymm21
	vpsllq ymm30, ymm16, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm17, 255
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21, ymm21, ymm30
	vpermq ymm22, ymm18, 85
	vpsubq ymm22, ymm22, ymm19
	vpermq ymm30, ymm20, 255
	vpsubq ymm22, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+6112], ymm21
	vmovdqu64 YMMWORD PTR [r11+3808], ymm22
	add r11, 32
	sub rcx, 1
	jne 260b
	lea r8, QWORD PTR [rdi+3808]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+3808]
	call d_vg_p384_mulmm_ifma
	lea r8, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_sqrmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
261:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4832]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpermq ymm30, ymm17, 255
	vpsubq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm17, 255
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpaddq ymm21, ymm21, ymm18
	vpermq ymm30, ymm19, 0
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+3296], ymm20
	vmovdqu64 YMMWORD PTR [r11+2752], ymm21
	add r11, 32
	sub rcx, 1
	jne 261b
	lea r8, QWORD PTR [rdi+3808]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+3808]
	call d_vg_p384_mulmm_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
262:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3808]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19, ymm19, ymm30
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpermq ymm30, ymm17, 255
	vpsllq ymm30, ymm30, 1
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+6624], ymm19
	add r11, 32
	sub rcx, 1
	jne 262b
	movabs rax, 562958543355902
	mov QWORD PTR [rdi+896], rax
	movabs rax, 2251834173423608
	mov QWORD PTR [rdi+904], rax
	movabs rax, 3940709803491314
	mov QWORD PTR [rdi+912], rax
	mov eax, 1
	mov QWORD PTR [rdi+920], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+928], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+936], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+944], rax
	xor eax, eax
	mov QWORD PTR [rdi+952], rax
	movabs rax, 562941363486716
	mov QWORD PTR [rdi+960], rax
	movabs rax, 2251765453946864
	mov QWORD PTR [rdi+968], rax
	movabs rax, 3940589544407012
	mov QWORD PTR [rdi+976], rax
	xor eax, eax
	mov QWORD PTR [rdi+984], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+992], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+1000], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+1008], rax
	xor eax, eax
	mov QWORD PTR [rdi+1016], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+1040], rax
	xor eax, eax
	mov QWORD PTR [rdi+1048], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+1056], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+1064], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+1072], rax
	xor eax, eax
	mov QWORD PTR [rdi+1080], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+1088], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+1096], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+1104], rax
	xor eax, eax
	mov QWORD PTR [rdi+1112], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+1120], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+1128], rax
	movabs rax, 3940649673949170
	mov QWORD PTR [rdi+1136], rax
	xor eax, eax
	mov QWORD PTR [rdi+1144], rax
	mov ecx, 63
	movzx eax, BYTE PTR [rdi+rcx*1+1408]
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	and rdx, 15
	kmovw k7, edx
	and rax, 31
	mov rcx, rax
	mov eax, 1
	shl rax, cl
	mov rcx, rax
	vmovq xmm20, rcx
	vpbroadcastq ymm20, xmm20
	vpxorq ymm19, ymm19, ymm19
	lea r9, QWORD PTR [r10+1632]
	vmovdqu64 ymm21, YMMWORD PTR [r9]
	vpandq ymm21, ymm21, ymm20
	vpsubq ymm21, ymm19, ymm21
	vpsraq ymm21, ymm21, 63
	vmovdqu64 ymm22, YMMWORD PTR [r9+32]
	vpandq ymm22, ymm22, ymm20
	vpsubq ymm22, ymm19, ymm22
	vpsraq ymm22, ymm22, 63
	vmovdqu64 ymm23, YMMWORD PTR [r9+64]
	vpandq ymm23, ymm23, ymm20
	vpsubq ymm23, ymm19, ymm23
	vpsraq ymm23, ymm23, 63
	vmovdqu64 ymm24, YMMWORD PTR [r9+96]
	vpandq ymm24, ymm24, ymm20
	vpsubq ymm24, ymm19, ymm24
	vpsraq ymm24, ymm24, 63
	vmovdqu64 ymm25, YMMWORD PTR [r9+128]
	vpandq ymm25, ymm25, ymm20
	vpsubq ymm25, ymm19, ymm25
	vpsraq ymm25, ymm25, 63
	vmovdqu64 ymm26, YMMWORD PTR [r9+160]
	vpandq ymm26, ymm26, ymm20
	vpsubq ymm26, ymm19, ymm26
	vpsraq ymm26, ymm26, 63
	vmovdqu64 ymm27, YMMWORD PTR [r9+192]
	vpandq ymm27, ymm27, ymm20
	vpsubq ymm27, ymm19, ymm27
	vpsraq ymm27, ymm27, 63
	vmovdqu64 ymm28, YMMWORD PTR [r9+224]
	vpandq ymm28, ymm28, ymm20
	vpsubq ymm28, ymm19, ymm28
	vpsraq ymm28, ymm28, 63
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
263:
	vpxorq ymm16, ymm16, ymm16
	vpxorq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [r11+4576]
	vpternlogq ymm16, ymm21, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+5856]
	vpternlogq ymm17, ymm21, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+1664]
	vpternlogq ymm16, ymm22, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+3008]
	vpternlogq ymm17, ymm22, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+7904]
	vpternlogq ymm16, ymm23, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+3552]
	vpternlogq ymm17, ymm23, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+7392]
	vpternlogq ymm16, ymm24, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+6880]
	vpternlogq ymm17, ymm24, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+5088]
	vpternlogq ymm16, ymm25, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+7648]
	vpternlogq ymm17, ymm25, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+5600]
	vpternlogq ymm16, ymm26, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+2496]
	vpternlogq ymm17, ymm26, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+6368]
	vpternlogq ymm16, ymm27, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+6112]
	vpternlogq ymm17, ymm27, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+3296]
	vpternlogq ymm16, ymm28, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+6624]
	vpternlogq ymm17, ymm28, ymm18, 248
	vpermq ymm18, ymm16, 78
	vporq ymm16, ymm16, ymm18
	vpermq ymm18, ymm16, 177
	vporq ymm16, ymm16, ymm18
	vpermq ymm18, ymm17, 78
	vporq ymm17, ymm17, ymm18
	vpermq ymm18, ymm17, 177
	vporq ymm17, ymm17, ymm18
	vpbroadcastq ymm18, QWORD PTR [r11+904]
	vpsubq ymm17 {k7}, ymm18, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [r11+2240]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm19 {k4}, ymm16, ymm18
	vpaddq ymm19 {k5}, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r11+2240], ymm19
	add r11, 32
	sub rcx, 1
	jne 263b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
264:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm17, YMMWORD PTR [r11+896]
	vpermq ymm18, ymm16, 238
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k5}, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+5344], ymm18
	vmovdqu64 YMMWORD PTR [r11+640], ymm19
	add r11, 32
	sub rcx, 1
	jne 264b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
265:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4320]
	vmovdqu64 ymm17, YMMWORD PTR [r11+896]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k2}, ymm18, ymm16
	vpaddq ymm18 {k3}, ymm18, QWORD PTR [r11+920]{1to4}
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [r11+4064]{1to4}
	vpaddq ymm18 {k5}, ymm18, QWORD PTR [r11+5344]{1to4}
	vpermq ymm19, ymm18, 85
	vmovdqu64 YMMWORD PTR [r11+4832], ymm18
	vmovdqu64 YMMWORD PTR [r11+2752], ymm19
	add r11, 32
	sub rcx, 1
	jne 265b
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_ifma
	mov ebx, 64
266:
	lea rcx, QWORD PTR [rbx-2]
	and rcx, 63
	movzx eax, BYTE PTR [rdi+rcx*1+1408]
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	and rdx, 15
	kmovw k7, edx
	and rax, 31
	mov rcx, rax
	mov eax, 1
	shl rax, cl
	mov rcx, rax
	vmovq xmm20, rcx
	vpbroadcastq ymm20, xmm20
	vpxorq ymm19, ymm19, ymm19
	lea r9, QWORD PTR [r10+1632]
	vmovdqu64 ymm21, YMMWORD PTR [r9]
	vpandq ymm21, ymm21, ymm20
	vpsubq ymm21, ymm19, ymm21
	vpsraq ymm21, ymm21, 63
	vmovdqu64 ymm22, YMMWORD PTR [r9+32]
	vpandq ymm22, ymm22, ymm20
	vpsubq ymm22, ymm19, ymm22
	vpsraq ymm22, ymm22, 63
	vmovdqu64 ymm23, YMMWORD PTR [r9+64]
	vpandq ymm23, ymm23, ymm20
	vpsubq ymm23, ymm19, ymm23
	vpsraq ymm23, ymm23, 63
	vmovdqu64 ymm24, YMMWORD PTR [r9+96]
	vpandq ymm24, ymm24, ymm20
	vpsubq ymm24, ymm19, ymm24
	vpsraq ymm24, ymm24, 63
	vmovdqu64 ymm25, YMMWORD PTR [r9+128]
	vpandq ymm25, ymm25, ymm20
	vpsubq ymm25, ymm19, ymm25
	vpsraq ymm25, ymm25, 63
	vmovdqu64 ymm26, YMMWORD PTR [r9+160]
	vpandq ymm26, ymm26, ymm20
	vpsubq ymm26, ymm19, ymm26
	vpsraq ymm26, ymm26, 63
	vmovdqu64 ymm27, YMMWORD PTR [r9+192]
	vpandq ymm27, ymm27, ymm20
	vpsubq ymm27, ymm19, ymm27
	vpsraq ymm27, ymm27, 63
	vmovdqu64 ymm28, YMMWORD PTR [r9+224]
	vpandq ymm28, ymm28, ymm20
	vpsubq ymm28, ymm19, ymm28
	vpsraq ymm28, ymm28, 63
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
267:
	vpxorq ymm16, ymm16, ymm16
	vpxorq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [r11+4576]
	vpternlogq ymm16, ymm21, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+5856]
	vpternlogq ymm17, ymm21, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+1664]
	vpternlogq ymm16, ymm22, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+3008]
	vpternlogq ymm17, ymm22, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+7904]
	vpternlogq ymm16, ymm23, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+3552]
	vpternlogq ymm17, ymm23, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+7392]
	vpternlogq ymm16, ymm24, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+6880]
	vpternlogq ymm17, ymm24, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+5088]
	vpternlogq ymm16, ymm25, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+7648]
	vpternlogq ymm17, ymm25, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+5600]
	vpternlogq ymm16, ymm26, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+2496]
	vpternlogq ymm17, ymm26, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+6368]
	vpternlogq ymm16, ymm27, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+6112]
	vpternlogq ymm17, ymm27, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+3296]
	vpternlogq ymm16, ymm28, ymm18, 248
	vmovdqu64 ymm18, YMMWORD PTR [r11+6624]
	vpternlogq ymm17, ymm28, ymm18, 248
	vpermq ymm18, ymm16, 78
	vporq ymm16, ymm16, ymm18
	vpermq ymm18, ymm16, 177
	vporq ymm16, ymm16, ymm18
	vpermq ymm18, ymm17, 78
	vporq ymm17, ymm17, ymm18
	vpermq ymm18, ymm17, 177
	vporq ymm17, ymm17, ymm18
	vpbroadcastq ymm18, QWORD PTR [r11+904]
	vpsubq ymm17 {k7}, ymm18, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [r11+5344]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm19 {k4}, ymm16, ymm18
	vpaddq ymm19 {k5}, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r11+5344], ymm19
	add r11, 32
	sub rcx, 1
	jne 267b
	mov eax, 7
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
268:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4832]
	vmovdqu64 ymm17, YMMWORD PTR [r11+640]
	vmovdqu64 ymm18, YMMWORD PTR [r11+5344]
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k2}, ymm19, QWORD PTR [r11+4856]{1to4}
	vpaddq ymm19 {k2}, ymm19, QWORD PTR [r11+904]{1to4}
	vpaddq ymm19 {k3}, ymm19, ymm18
	vpaddq ymm19 {k4}, ymm19, QWORD PTR [r11+648]{1to4}
	vpsubq ymm19 {k2}, ymm19, QWORD PTR [r11+4848]{1to4}
	vpsllq ymm30, ymm17, 2
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm16, 215
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+904]{1to4}
	vpsubq ymm20 {k2}, ymm20, QWORD PTR [r11+4848]{1to4}
	vpsllq ymm30, ymm17, 2
	vpsubq ymm20 {k2}, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+7136], ymm19
	vmovdqu64 YMMWORD PTR [r11+3808], ymm20
	add r11, 32
	sub rcx, 1
	jne 268b
	lea r8, QWORD PTR [rdi+7136]
	lea r9, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+3808]
	call d_vg_p384_mulmm_zmm
	mov eax, 3
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
269:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3808]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4832]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm16, 225
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+3824]{1to4}
	vpsllq ymm30, ymm18, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+4856]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+904]{1to4}
	vpsllq ymm30, ymm17, 1
	vpsubq ymm20 {k2}, ymm20, ymm30
	vpsubq ymm20 {k4}, ymm20, ymm17
	vpermq ymm30, ymm19, 196
	vpsllq ymm30, ymm30, 2
	vpsubq ymm20 {k4}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+3816]{1to4}
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+3824]{1to4}
	vpsllq ymm30, ymm18, 1
	vpaddq ymm21 {k2}, ymm21, ymm30
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [r11+4856]{1to4}
	vpermq ymm30, ymm17, 200
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpermq ymm30, ymm19, 224
	vpsllq ymm30, ymm30, 3
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, QWORD PTR [r11+896]{1to4}
	vpsllq ymm30, ymm17, 1
	vpsubq ymm21 {k2}, ymm21, ymm30
	vpsubq ymm21 {k4}, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+7136], ymm20
	vmovdqu64 YMMWORD PTR [r11+2240], ymm21
	add r11, 32
	sub rcx, 1
	jne 269b
	lea r8, QWORD PTR [rdi+7136]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+2240]
	call d_vg_p384_mulmm_zmm
	mov eax, 3
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
270:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4832]
	vmovdqu64 ymm17, YMMWORD PTR [r11+896]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2240]
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k2}, ymm19, QWORD PTR [r11+3816]{1to4}
	vpaddq ymm19 {k2}, ymm19, QWORD PTR [r11+3824]{1to4}
	vpsllq ymm30, ymm17, 1
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm18, 224
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k3}, ymm19, ymm17
	vpsllq ymm30, ymm16, 1
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm18, 2
	vpsubq ymm19 {k3}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+2240]{1to4}
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+904]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+3808]{1to4}
	vpermq ymm30, ymm18, 229
	vpsllq ymm30, ymm30, 2
	vpsubq ymm20 {k6}, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+7136], ymm19
	vmovdqu64 YMMWORD PTR [r11+4064], ymm20
	add r11, 32
	sub rcx, 1
	jne 270b
	lea r8, QWORD PTR [rdi+7136]
	lea r9, QWORD PTR [rdi+4064]
	lea rdx, QWORD PTR [rdi+4064]
	call d_vg_p384_mulmm_zmm
	mov eax, 11
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
271:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4832]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4064]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+2256]{1to4}
	vpermq ymm30, ymm17, 224
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+896]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+4072]{1to4}
	vpaddq ymm20 {k5}, ymm20, ymm19
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [r11+3824]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm18, 96
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpermq ymm30, ymm18, 230
	vpsllq ymm30, ymm30, 2
	vpaddq ymm21 {k2}, ymm21, ymm30
	vpermq ymm30, ymm18, 232
	vpsllq ymm30, ymm30, 3
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, QWORD PTR [r11+2240]{1to4}
	vpaddq ymm21 {k4}, ymm21, QWORD PTR [r11+904]{1to4}
	vpermq ymm30, ymm16, 212
	vpsllq ymm30, ymm30, 2
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+7136], ymm20
	vmovdqu64 YMMWORD PTR [r11+640], ymm21
	add r11, 32
	sub rcx, 1
	jne 271b
	lea r8, QWORD PTR [rdi+7136]
	lea r9, QWORD PTR [rdi+640]
	lea rdx, QWORD PTR [rdi+640]
	call d_vg_p384_mulmm_zmm
	mov eax, 12
	kmovw k6, eax
	mov eax, 14
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
272:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4064]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4832]
	vmovdqu64 ymm18, YMMWORD PTR [r11+5344]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, ymm16
	vpermq ymm30, ymm16, 230
	vpsllq ymm30, ymm30, 2
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpermq ymm30, ymm18, 132
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm19, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k2}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+4072]{1to4}
	vpermq ymm30, ymm19, 248
	vpaddq ymm21 {k7}, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+7136], ymm20
	vmovdqu64 YMMWORD PTR [r11+4832], ymm21
	add r11, 32
	sub rcx, 1
	jne 272b
	lea r8, QWORD PTR [rdi+7136]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+4832]
	call d_vg_p384_mulmm_zmm
	mov eax, 13
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
273:
	vmovdqu64 ymm16, YMMWORD PTR [r11+640]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5344]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpaddq ymm18 {k3}, ymm18, ymm17
	vpermq ymm19, ymm17, 238
	vmovdqu64 YMMWORD PTR [r11+640], ymm18
	vmovdqu64 YMMWORD PTR [r11+5344], ymm19
	add r11, 32
	sub rcx, 1
	jne 273b
	sub rbx, 1
	jne 266b
	mov eax, 7
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
274:
	vmovdqu64 ymm16, YMMWORD PTR [r11+640]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4832]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k2}, ymm18, QWORD PTR [r11+648]{1to4}
	vpermq ymm30, ymm17, 232
	vpsllq ymm30, ymm30, 1
	vpaddq ymm18 {k3}, ymm18, ymm30
	vpermq ymm30, ymm16, 224
	vpsllq ymm30, ymm30, 3
	vpaddq ymm18 {k3}, ymm18, ymm30
	vpermq ymm30, ymm16, 244
	vpsllq ymm30, ymm30, 1
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [r11+4840]{1to4}
	vmovdqu64 YMMWORD PTR [r11+4320], ymm18
	vmovdqu64 YMMWORD PTR [r11+2752], ymm19
	add r11, 32
	sub rcx, 1
	jne 274b
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+4320]
	call d_vg_p384_mulmm_zmm
	mov eax, 6
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
275:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4832]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4320]
	vmovdqu64 ymm18, YMMWORD PTR [r11+896]
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm18
	vpaddq ymm19 {k6}, ymm19, ymm17
	vpsubq ymm19 {k2}, ymm19, ymm17
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+664]{1to4}
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+1920]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+1152]{1to4}
	vmovdqu64 YMMWORD PTR [r11+4576], ymm19
	vmovdqu64 YMMWORD PTR [r11+5856], ymm20
	add r11, 32
	sub rcx, 1
	jne 275b
	lea r8, QWORD PTR [rdi+4576]
	lea r9, QWORD PTR [rdi+5856]
	lea rdx, QWORD PTR [rdi+4576]
	call d_vg_p384_mulmm_zmm
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
276:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4576]
	vmovdqu64 YMMWORD PTR [r11+3008], ymm16
	add r11, 32
	sub rcx, 1
	jne 276b
	vzeroupper
	movq xmm10, rsi
	mov rax, QWORD PTR [rdi+3048]
	mov rcx, QWORD PTR [rdi+3112]
	mov rdx, QWORD PTR [rdi+3176]
	mov r14, QWORD PTR [rdi+3240]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], rdx
	mov QWORD PTR [rdi+776], r11
	mov r8, QWORD PTR [rdi+3016]
	mov r9, QWORD PTR [rdi+3080]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3144]
	mov r12, QWORD PTR [rdi+3208]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+736]
	adc r9, QWORD PTR [rdi+744]
	adc r10, QWORD PTR [rdi+752]
	adc r11, QWORD PTR [rdi+760]
	adc r12, QWORD PTR [rdi+768]
	adc r13, QWORD PTR [rdi+776]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov rax, QWORD PTR [rdi+3040]
	mov rcx, QWORD PTR [rdi+3104]
	mov rdx, QWORD PTR [rdi+3168]
	mov r14, QWORD PTR [rdi+3232]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], rax
	mov QWORD PTR [rdi+800], r9
	mov QWORD PTR [rdi+808], r10
	mov QWORD PTR [rdi+816], rdx
	mov QWORD PTR [rdi+824], r11
	mov r8, QWORD PTR [rdi+3008]
	mov r9, QWORD PTR [rdi+3072]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3136]
	mov r12, QWORD PTR [rdi+3200]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	mov rax, QWORD PTR [rdi+3056]
	mov rcx, QWORD PTR [rdi+3120]
	mov rdx, QWORD PTR [rdi+3184]
	mov r14, QWORD PTR [rdi+3248]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov QWORD PTR [rdi+864], rdx
	mov QWORD PTR [rdi+872], r11
	mov r8, QWORD PTR [rdi+3024]
	mov r9, QWORD PTR [rdi+3088]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3152]
	mov r12, QWORD PTR [rdi+3216]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+832]
	adc r9, QWORD PTR [rdi+840]
	adc r10, QWORD PTR [rdi+848]
	adc r11, QWORD PTR [rdi+856]
	adc r12, QWORD PTR [rdi+864]
	adc r13, QWORD PTR [rdi+872]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+784]
	sbb r9, QWORD PTR [rdi+792]
	sbb r10, QWORD PTR [rdi+800]
	sbb r11, QWORD PTR [rdi+808]
	sbb r12, QWORD PTR [rdi+816]
	sbb r13, QWORD PTR [rdi+824]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1504], r8
	mov QWORD PTR [rdi+1512], r9
	mov QWORD PTR [rdi+1520], r10
	mov QWORD PTR [rdi+1528], r11
	mov QWORD PTR [rdi+1536], r12
	mov QWORD PTR [rdi+1544], r13
	movzx ecx, BYTE PTR [rdi+2224]
	sub rcx, 1
	mov rax, QWORD PTR [rdi+784]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+792]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+800]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+808]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+816]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+824]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	ret
	.p2align 6

.globl d_vg_p384_mulmm_zmm
.p2align 6

d_vg_p384_mulmm_zmm:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r9]
	vmovdqu64 ymm9, YMMWORD PTR [r9+32]
	vmovdqu64 ymm10, YMMWORD PTR [r9+64]
	vmovdqu64 ymm11, YMMWORD PTR [r9+96]
	vmovdqu64 ymm12, YMMWORD PTR [r9+128]
	vmovdqu64 ymm13, YMMWORD PTR [r9+160]
	vmovdqu64 ymm14, YMMWORD PTR [r9+192]
	vmovdqu64 ymm15, YMMWORD PTR [r9+224]
	call d_vg_p384_mulni_zmm
	vmovdqu64 YMMWORD PTR [rdx], ymm0
	vmovdqu64 YMMWORD PTR [rdx+32], ymm1
	vmovdqu64 YMMWORD PTR [rdx+64], ymm2
	vmovdqu64 YMMWORD PTR [rdx+96], ymm3
	vmovdqu64 YMMWORD PTR [rdx+128], ymm4
	vmovdqu64 YMMWORD PTR [rdx+160], ymm5
	vmovdqu64 YMMWORD PTR [rdx+192], ymm6
	vmovdqu64 YMMWORD PTR [rdx+224], ymm7
	ret
	.p2align 6

.globl d_vg_p384_mulni_zmm
.p2align 6
d_vg_p384_mulni_zmm:
	vinserti64x4 zmm0, zmm0, ymm0, 1
	vinserti64x4 zmm1, zmm1, ymm1, 1
	vinserti64x4 zmm2, zmm2, ymm2, 1
	vinserti64x4 zmm3, zmm3, ymm3, 1
	vinserti64x4 zmm4, zmm4, ymm4, 1
	vinserti64x4 zmm5, zmm5, ymm5, 1
	vinserti64x4 zmm6, zmm6, ymm6, 1
	vinserti64x4 zmm7, zmm7, ymm7, 1
	vinserti64x4 zmm8, zmm8, ymm12, 1
	vinserti64x4 zmm9, zmm9, ymm13, 1
	vinserti64x4 zmm10, zmm10, ymm14, 1
	vinserti64x4 zmm11, zmm11, ymm15, 1
	vmovdqa64 zmm20, ZMMWORD PTR [rip+d_SPSEED+0]
	vpmadd52huq zmm20, zmm0, zmm8
	vmovdqa64 zmm21, ZMMWORD PTR [rip+d_SPSEED+64]
	vpmadd52huq zmm21, zmm1, zmm8
	vpmadd52huq zmm21, zmm0, zmm9
	vmovdqa64 zmm22, ZMMWORD PTR [rip+d_SPSEED+128]
	vpmadd52huq zmm22, zmm2, zmm8
	vpmadd52huq zmm22, zmm1, zmm9
	vpmadd52huq zmm22, zmm0, zmm10
	vmovdqa64 zmm23, ZMMWORD PTR [rip+d_SPSEED+192]
	vpmadd52huq zmm23, zmm3, zmm8
	vpmadd52huq zmm23, zmm2, zmm9
	vpmadd52huq zmm23, zmm1, zmm10
	vpmadd52huq zmm23, zmm0, zmm11
	vmovdqa64 zmm24, ZMMWORD PTR [rip+d_SPSEED+256]
	vpmadd52huq zmm24, zmm4, zmm8
	vpmadd52huq zmm24, zmm3, zmm9
	vpmadd52huq zmm24, zmm2, zmm10
	vpmadd52huq zmm24, zmm1, zmm11
	vmovdqa64 zmm25, ZMMWORD PTR [rip+d_SPSEED+320]
	vpmadd52huq zmm25, zmm5, zmm8
	vpmadd52huq zmm25, zmm4, zmm9
	vpmadd52huq zmm25, zmm3, zmm10
	vpmadd52huq zmm25, zmm2, zmm11
	vmovdqa64 zmm26, ZMMWORD PTR [rip+d_SPSEED+384]
	vpmadd52huq zmm26, zmm6, zmm8
	vpmadd52huq zmm26, zmm5, zmm9
	vpmadd52huq zmm26, zmm4, zmm10
	vpmadd52huq zmm26, zmm3, zmm11
	vmovdqa64 zmm27, ZMMWORD PTR [rip+d_SPSEED+448]
	vpmadd52huq zmm27, zmm7, zmm8
	vpmadd52huq zmm27, zmm6, zmm9
	vpmadd52huq zmm27, zmm5, zmm10
	vpmadd52huq zmm27, zmm4, zmm11
	vmovdqa64 zmm28, ZMMWORD PTR [rip+d_SPSEED+512]
	vpmadd52huq zmm28, zmm7, zmm9
	vpmadd52huq zmm28, zmm6, zmm10
	vpmadd52huq zmm28, zmm5, zmm11
	vmovdqa64 zmm29, ZMMWORD PTR [rip+d_SPSEED+576]
	vpmadd52huq zmm29, zmm7, zmm10
	vpmadd52huq zmm29, zmm6, zmm11
	vmovdqa64 zmm30, ZMMWORD PTR [rip+d_SPSEED+640]
	vpmadd52huq zmm30, zmm7, zmm11
	vmovdqa64 zmm16, ZMMWORD PTR [rip+d_SPSEED+704]
	vpmadd52luq zmm16, zmm0, zmm8
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq zmm17, zmm1, zmm8
	vpmadd52luq zmm17, zmm0, zmm9
	vpsllq zmm20, zmm20, 4
	vpaddq zmm20, zmm20, zmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq zmm17, zmm2, zmm8
	vpmadd52luq zmm17, zmm1, zmm9
	vpmadd52luq zmm17, zmm0, zmm10
	vpsllq zmm21, zmm21, 4
	vpaddq zmm21, zmm21, zmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq zmm17, zmm3, zmm8
	vpmadd52luq zmm17, zmm2, zmm9
	vpmadd52luq zmm17, zmm1, zmm10
	vpmadd52luq zmm17, zmm0, zmm11
	vpsllq zmm22, zmm22, 4
	vpaddq zmm22, zmm22, zmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq zmm17, zmm4, zmm8
	vpmadd52luq zmm17, zmm3, zmm9
	vpmadd52luq zmm17, zmm2, zmm10
	vpmadd52luq zmm17, zmm1, zmm11
	vpsllq zmm23, zmm23, 4
	vpaddq zmm23, zmm23, zmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq zmm17, zmm5, zmm8
	vpmadd52luq zmm17, zmm4, zmm9
	vpmadd52luq zmm17, zmm3, zmm10
	vpmadd52luq zmm17, zmm2, zmm11
	vpsllq zmm24, zmm24, 4
	vpaddq zmm24, zmm24, zmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq zmm17, zmm6, zmm8
	vpmadd52luq zmm17, zmm5, zmm9
	vpmadd52luq zmm17, zmm4, zmm10
	vpmadd52luq zmm17, zmm3, zmm11
	vpsllq zmm25, zmm25, 4
	vpaddq zmm25, zmm25, zmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq zmm17, zmm7, zmm8
	vpmadd52luq zmm17, zmm6, zmm9
	vpmadd52luq zmm17, zmm5, zmm10
	vpmadd52luq zmm17, zmm4, zmm11
	vpsllq zmm26, zmm26, 4
	vpaddq zmm26, zmm26, zmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq zmm17, zmm7, zmm9
	vpmadd52luq zmm17, zmm6, zmm10
	vpmadd52luq zmm17, zmm5, zmm11
	vpsllq zmm27, zmm27, 4
	vpaddq zmm27, zmm27, zmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq zmm17, zmm7, zmm10
	vpmadd52luq zmm17, zmm6, zmm11
	vpsllq zmm28, zmm28, 4
	vpaddq zmm28, zmm28, zmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq zmm17, zmm7, zmm11
	vpsllq zmm29, zmm29, 4
	vpaddq zmm29, zmm29, zmm17
	vpsllq zmm30, zmm30, 4
	vextracti64x4 ymm8, zmm16, 1
	vextracti64x4 ymm9, zmm20, 1
	vextracti64x4 ymm10, zmm21, 1
	vextracti64x4 ymm11, zmm22, 1
	vextracti64x4 ymm12, zmm23, 1
	vextracti64x4 ymm13, zmm24, 1
	vextracti64x4 ymm14, zmm25, 1
	vextracti64x4 ymm15, zmm26, 1
	vextracti64x4 ymm17, zmm27, 1
	vextracti64x4 ymm18, zmm28, 1
	vextracti64x4 ymm19, zmm29, 1
	vextracti64x4 ymm31, zmm30, 1
	vpaddq ymm23, ymm23, ymm8
	vpaddq ymm24, ymm24, ymm9
	vpaddq ymm25, ymm25, ymm10
	vpaddq ymm26, ymm26, ymm11
	vpaddq ymm27, ymm27, ymm12
	vpaddq ymm28, ymm28, ymm13
	vpaddq ymm29, ymm29, ymm14
	vpaddq ymm30, ymm30, ymm15
	vmovdqu64 YMMWORD PTR [rdi+3264], ymm16
	vpmadd52luq ymm27, ymm19, YMMWORD PTR [r10+1024]
	vpaddq ymm27, ymm27, ymm19
	vpmadd52luq ymm28, ymm31, YMMWORD PTR [r10+1024]
	vpaddq ymm28, ymm28, ymm31
	vpsraq ymm16, ymm19, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm28, ymm28, ymm16
	vpsraq ymm16, ymm31, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm29, ymm29, ymm16
	vpaddq ymm26, ymm26, ymm31
	vpaddq ymm26, ymm26, ymm18
	vpsraq ymm16, ymm26, 32
	vpsubq ymm31, ymm18, ymm31
	vpaddq ymm31, ymm16, ymm31
	vpsrlq ymm16, ymm31, 16
	vpaddq ymm27, ymm27, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3264]
	vpaddq ymm16, ymm16, ymm27
	vpsraq ymm15, ymm16, 32
	vpsubq ymm15, ymm15, ymm27
	vpaddq ymm20, ymm20, ymm28
	vpsraq ymm14, ymm20, 32
	vpsubq ymm14, ymm14, ymm28
	vpaddq ymm21, ymm21, ymm29
	vpaddq ymm21, ymm21, ymm27
	vpsraq ymm13, ymm21, 32
	vpsubq ymm27, ymm27, ymm29
	vpaddq ymm27, ymm13, ymm27
	vpaddq ymm22, ymm22, ymm30
	vpaddq ymm22, ymm22, ymm28
	vpsraq ymm13, ymm22, 32
	vpsubq ymm28, ymm28, ymm30
	vpaddq ymm28, ymm13, ymm28
	vpaddq ymm23, ymm23, ymm17
	vpaddq ymm23, ymm23, ymm29
	vpsraq ymm13, ymm23, 32
	vpsubq ymm29, ymm29, ymm17
	vpaddq ymm29, ymm13, ymm29
	vpaddq ymm24, ymm24, ymm18
	vpaddq ymm24, ymm24, ymm30
	vpsraq ymm13, ymm24, 32
	vpsubq ymm30, ymm30, ymm18
	vpaddq ymm30, ymm13, ymm30
	vpaddq ymm25, ymm25, ymm19
	vpaddq ymm25, ymm25, ymm17
	vpsraq ymm18, ymm25, 32
	vpsubq ymm17, ymm17, ymm19
	vpaddq ymm17, ymm18, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [r10+1056]
	vpandq ymm18, ymm16, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+1088]
	vpshufb ymm19, ymm15, ymm19
	vpaddq ymm0, ymm18, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+1056]
	vpandq ymm18, ymm20, ymm18
	vmovdqu64 ymm20, YMMWORD PTR [r10+1088]
	vpshufb ymm20, ymm14, ymm20
	vpaddq ymm20, ymm18, ymm20
	vpsrlq ymm18, ymm15, 16
	vpaddq ymm1, ymm20, ymm18
	vmovdqu64 ymm20, YMMWORD PTR [r10+1056]
	vpandq ymm20, ymm21, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+1088]
	vpshufb ymm21, ymm27, ymm21
	vpaddq ymm20, ymm20, ymm21
	vpsrlq ymm21, ymm14, 16
	vpaddq ymm2, ymm20, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+1056]
	vpandq ymm20, ymm22, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+1088]
	vpshufb ymm21, ymm28, ymm21
	vpaddq ymm20, ymm20, ymm21
	vpsrlq ymm21, ymm27, 16
	vpaddq ymm3, ymm20, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+1056]
	vpandq ymm20, ymm23, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+1088]
	vpshufb ymm21, ymm29, ymm21
	vpaddq ymm20, ymm20, ymm21
	vpsrlq ymm21, ymm28, 16
	vpaddq ymm4, ymm20, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+1056]
	vpandq ymm20, ymm24, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+1088]
	vpshufb ymm21, ymm30, ymm21
	vpaddq ymm20, ymm20, ymm21
	vpsrlq ymm21, ymm29, 16
	vpaddq ymm5, ymm20, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+1056]
	vpandq ymm20, ymm25, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+1088]
	vpshufb ymm21, ymm17, ymm21
	vpaddq ymm20, ymm20, ymm21
	vpsrlq ymm21, ymm30, 16
	vpaddq ymm6, ymm20, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+1056]
	vpandq ymm20, ymm26, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+1088]
	vpshufb ymm21, ymm31, ymm21
	vpaddq ymm20, ymm20, ymm21
	vpsrlq ymm21, ymm17, 16
	vpaddq ymm7, ymm20, ymm21
	ret
.pushsection .rodata
.p2align 6
d_SPSEED:
.quad 21474770420889,21474770420889,21474770420889,21474770420889,0,0,0,0,15045402493565,15045402493565,15045402493565,15045402493565,0,0,0,0,13086696144269,13086696144269,13086696144269,13086696144269,0,0,0,0,21805481853209,21805481853209,21805481853209,21805481853209,0,0,0,0,22011640283685,22011640283685,22011640283685,22011640283685,0,0,0,0,30532855398847,30532855398847,30532855398847,30532855398847,0,0,0,0,13198367392419,13198367392419,13198367392419,13198367392419,0,0,0,0,56589733177851924,56589733177851924,56589733177851924,56589733177851924,18351873743699050537,18351873743699050537,18351873743699050537,18351873743699050537,42236030053515280,42236030053515280,42236030053515280,42236030053515280,18371013969100931104,18371013969100931104,18371013969100931104,18371013969100931104,18370738189521453088,18370738189521453088,18370738189521453088,18370738189521453088,18342580671421087744,18342580671421087744,18342580671421087744,18342580671421087744,18385092115982975002,18385092115982975002,18385092115982975002,18385092115982975002,18366505971427049472,18366505971427049472,18366505971427049472,18366505971427049472,32567663272289,32567663272289,32567663272289,32567663272289,0,0,0,0
.popsection

.globl d_vg_p384_mulmm_ifma
.p2align 6

d_vg_p384_mulmm_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r9]
	vmovdqu64 ymm9, YMMWORD PTR [r9+32]
	vmovdqu64 ymm10, YMMWORD PTR [r9+64]
	vmovdqu64 ymm11, YMMWORD PTR [r9+96]
	vmovdqu64 ymm12, YMMWORD PTR [r9+128]
	vmovdqu64 ymm13, YMMWORD PTR [r9+160]
	vmovdqu64 ymm14, YMMWORD PTR [r9+192]
	vmovdqu64 ymm15, YMMWORD PTR [r9+224]
	call d_vg_p384_mulni_ifma
	vmovdqu64 YMMWORD PTR [rdx], ymm0
	vmovdqu64 YMMWORD PTR [rdx+32], ymm1
	vmovdqu64 YMMWORD PTR [rdx+64], ymm2
	vmovdqu64 YMMWORD PTR [rdx+96], ymm3
	vmovdqu64 YMMWORD PTR [rdx+128], ymm4
	vmovdqu64 YMMWORD PTR [rdx+160], ymm5
	vmovdqu64 YMMWORD PTR [rdx+192], ymm6
	vmovdqu64 YMMWORD PTR [rdx+224], ymm7
	ret
	.p2align 6

.globl d_vg_p384_mulni_ifma
.p2align 6

d_vg_p384_mulni_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpmadd52huq ymm31, ymm0, ymm8
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpmadd52huq ymm30, ymm1, ymm8
	vpmadd52huq ymm30, ymm0, ymm9
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpmadd52huq ymm29, ymm2, ymm8
	vpmadd52huq ymm29, ymm1, ymm9
	vpmadd52huq ymm29, ymm0, ymm10
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpmadd52huq ymm28, ymm3, ymm8
	vpmadd52huq ymm28, ymm2, ymm9
	vpmadd52huq ymm28, ymm1, ymm10
	vpmadd52huq ymm28, ymm0, ymm11
	vmovdqu64 ymm27, YMMWORD PTR [r10+128]
	vpmadd52huq ymm27, ymm4, ymm8
	vpmadd52huq ymm27, ymm3, ymm9
	vpmadd52huq ymm27, ymm2, ymm10
	vpmadd52huq ymm27, ymm1, ymm11
	vpmadd52huq ymm27, ymm0, ymm12
	vmovdqu64 ymm26, YMMWORD PTR [r10+160]
	vpmadd52huq ymm26, ymm5, ymm8
	vpmadd52huq ymm26, ymm4, ymm9
	vpmadd52huq ymm26, ymm3, ymm10
	vpmadd52huq ymm26, ymm2, ymm11
	vpmadd52huq ymm26, ymm1, ymm12
	vpmadd52huq ymm26, ymm0, ymm13
	vmovdqu64 ymm25, YMMWORD PTR [r10+192]
	vpmadd52huq ymm25, ymm6, ymm8
	vpmadd52huq ymm25, ymm5, ymm9
	vpmadd52huq ymm25, ymm4, ymm10
	vpmadd52huq ymm25, ymm3, ymm11
	vpmadd52huq ymm25, ymm2, ymm12
	vpmadd52huq ymm25, ymm1, ymm13
	vpmadd52huq ymm25, ymm0, ymm14
	vmovdqu64 ymm24, YMMWORD PTR [r10+224]
	vpmadd52huq ymm24, ymm7, ymm8
	vpmadd52huq ymm24, ymm6, ymm9
	vpmadd52huq ymm24, ymm5, ymm10
	vpmadd52huq ymm24, ymm4, ymm11
	vpmadd52huq ymm24, ymm3, ymm12
	vpmadd52huq ymm24, ymm2, ymm13
	vpmadd52huq ymm24, ymm1, ymm14
	vpmadd52huq ymm24, ymm0, ymm15
	vmovdqu64 ymm23, YMMWORD PTR [r10+256]
	vpmadd52huq ymm23, ymm7, ymm9
	vpmadd52huq ymm23, ymm6, ymm10
	vpmadd52huq ymm23, ymm5, ymm11
	vpmadd52huq ymm23, ymm4, ymm12
	vpmadd52huq ymm23, ymm3, ymm13
	vpmadd52huq ymm23, ymm2, ymm14
	vpmadd52huq ymm23, ymm1, ymm15
	vpxorq ymm22, ymm22, ymm22
	vpmadd52huq ymm22, ymm7, ymm10
	vpmadd52huq ymm22, ymm6, ymm11
	vpmadd52huq ymm22, ymm5, ymm12
	vpmadd52huq ymm22, ymm4, ymm13
	vpmadd52huq ymm22, ymm3, ymm14
	vpmadd52huq ymm22, ymm2, ymm15
	vmovdqu64 ymm21, YMMWORD PTR [r10+288]
	vpsubq ymm22, ymm22, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm7, ymm11
	vpmadd52huq ymm21, ymm6, ymm12
	vpmadd52huq ymm21, ymm5, ymm13
	vpmadd52huq ymm21, ymm4, ymm14
	vpmadd52huq ymm21, ymm3, ymm15
	vmovdqu64 ymm20, YMMWORD PTR [r10+320]
	vpsubq ymm21, ymm21, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm7, ymm12
	vpmadd52huq ymm20, ymm6, ymm13
	vpmadd52huq ymm20, ymm5, ymm14
	vpmadd52huq ymm20, ymm4, ymm15
	vmovdqu64 ymm19, YMMWORD PTR [r10+352]
	vpsubq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm7, ymm13
	vpmadd52huq ymm19, ymm6, ymm14
	vpmadd52huq ymm19, ymm5, ymm15
	vmovdqu64 ymm18, YMMWORD PTR [r10+384]
	vpsubq ymm19, ymm19, ymm18
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm7, ymm14
	vpmadd52huq ymm18, ymm6, ymm15
	vmovdqu64 ymm17, YMMWORD PTR [r10+416]
	vpsubq ymm18, ymm18, ymm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm7, ymm15
	vmovdqu64 ymm16, YMMWORD PTR [r10+448]
	vpsubq ymm17, ymm17, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [r10+960]
	vpmadd52luq ymm16, ymm0, ymm8
	vmovdqu64 YMMWORD PTR [rdi+3264], ymm16
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm1, ymm8
	vpmadd52luq ymm16, ymm0, ymm9
	vpsllq ymm31, ymm31, 4
	vpaddq ymm31, ymm16, ymm31
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm2, ymm8
	vpmadd52luq ymm16, ymm1, ymm9
	vpmadd52luq ymm16, ymm0, ymm10
	vpsllq ymm30, ymm30, 4
	vpaddq ymm30, ymm16, ymm30
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm3, ymm8
	vpmadd52luq ymm16, ymm2, ymm9
	vpmadd52luq ymm16, ymm1, ymm10
	vpmadd52luq ymm16, ymm0, ymm11
	vpsllq ymm29, ymm29, 4
	vpaddq ymm29, ymm16, ymm29
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm4, ymm8
	vpmadd52luq ymm16, ymm3, ymm9
	vpmadd52luq ymm16, ymm2, ymm10
	vpmadd52luq ymm16, ymm1, ymm11
	vpmadd52luq ymm16, ymm0, ymm12
	vpsllq ymm28, ymm28, 4
	vpaddq ymm28, ymm16, ymm28
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm5, ymm8
	vpmadd52luq ymm16, ymm4, ymm9
	vpmadd52luq ymm16, ymm3, ymm10
	vpmadd52luq ymm16, ymm2, ymm11
	vpmadd52luq ymm16, ymm1, ymm12
	vpmadd52luq ymm16, ymm0, ymm13
	vpsllq ymm27, ymm27, 4
	vpaddq ymm27, ymm16, ymm27
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm6, ymm8
	vpmadd52luq ymm16, ymm5, ymm9
	vpmadd52luq ymm16, ymm4, ymm10
	vpmadd52luq ymm16, ymm3, ymm11
	vpmadd52luq ymm16, ymm2, ymm12
	vpmadd52luq ymm16, ymm1, ymm13
	vpmadd52luq ymm16, ymm0, ymm14
	vpsllq ymm26, ymm26, 4
	vpaddq ymm26, ymm16, ymm26
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm8
	vpmadd52luq ymm16, ymm6, ymm9
	vpmadd52luq ymm16, ymm5, ymm10
	vpmadd52luq ymm16, ymm4, ymm11
	vpmadd52luq ymm16, ymm3, ymm12
	vpmadd52luq ymm16, ymm2, ymm13
	vpmadd52luq ymm16, ymm1, ymm14
	vpmadd52luq ymm16, ymm0, ymm15
	vpsllq ymm25, ymm25, 4
	vpaddq ymm25, ymm16, ymm25
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm9
	vpmadd52luq ymm16, ymm6, ymm10
	vpmadd52luq ymm16, ymm5, ymm11
	vpmadd52luq ymm16, ymm4, ymm12
	vpmadd52luq ymm16, ymm3, ymm13
	vpmadd52luq ymm16, ymm2, ymm14
	vpmadd52luq ymm16, ymm1, ymm15
	vpsllq ymm24, ymm24, 4
	vpaddq ymm24, ymm16, ymm24
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm10
	vpmadd52luq ymm16, ymm6, ymm11
	vpmadd52luq ymm16, ymm5, ymm12
	vpmadd52luq ymm16, ymm4, ymm13
	vpmadd52luq ymm16, ymm3, ymm14
	vpmadd52luq ymm16, ymm2, ymm15
	vpsllq ymm23, ymm23, 4
	vpaddq ymm23, ymm16, ymm23
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm11
	vpmadd52luq ymm16, ymm6, ymm12
	vpmadd52luq ymm16, ymm5, ymm13
	vpmadd52luq ymm16, ymm4, ymm14
	vpmadd52luq ymm16, ymm3, ymm15
	vpsllq ymm22, ymm22, 4
	vpaddq ymm22, ymm16, ymm22
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm12
	vpmadd52luq ymm16, ymm6, ymm13
	vpmadd52luq ymm16, ymm5, ymm14
	vpmadd52luq ymm16, ymm4, ymm15
	vpsllq ymm21, ymm21, 4
	vpaddq ymm21, ymm16, ymm21
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm13
	vpmadd52luq ymm16, ymm6, ymm14
	vpmadd52luq ymm16, ymm5, ymm15
	vpsllq ymm20, ymm20, 4
	vpaddq ymm20, ymm16, ymm20
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm14
	vpmadd52luq ymm16, ymm6, ymm15
	vpsllq ymm19, ymm19, 4
	vpaddq ymm19, ymm16, ymm19
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm15
	vpsllq ymm18, ymm18, 4
	vpaddq ymm18, ymm16, ymm18
	vpsllq ymm17, ymm17, 4
	vpmadd52luq ymm24, ymm18, YMMWORD PTR [r10+1024]
	vpaddq ymm24, ymm24, ymm18
	vpmadd52luq ymm23, ymm17, YMMWORD PTR [r10+1024]
	vpaddq ymm23, ymm23, ymm17
	vpsraq ymm16, ymm18, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm23, ymm23, ymm16
	vpsraq ymm16, ymm17, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm22, ymm22, ymm16
	vpaddq ymm25, ymm25, ymm17
	vpaddq ymm25, ymm25, ymm19
	vpsraq ymm16, ymm25, 32
	vpsubq ymm17, ymm19, ymm17
	vpaddq ymm17, ymm16, ymm17
	vpsrlq ymm16, ymm17, 16
	vpaddq ymm24, ymm24, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3264]
	vpaddq ymm16, ymm16, ymm24
	vpsraq ymm15, ymm16, 32
	vpsubq ymm15, ymm15, ymm24
	vpaddq ymm31, ymm31, ymm23
	vpsraq ymm14, ymm31, 32
	vpsubq ymm14, ymm14, ymm23
	vpaddq ymm30, ymm30, ymm22
	vpaddq ymm30, ymm30, ymm24
	vpsraq ymm13, ymm30, 32
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm13, ymm24
	vpaddq ymm29, ymm29, ymm21
	vpaddq ymm29, ymm29, ymm23
	vpsraq ymm13, ymm29, 32
	vpsubq ymm23, ymm23, ymm21
	vpaddq ymm23, ymm13, ymm23
	vpaddq ymm28, ymm28, ymm20
	vpaddq ymm28, ymm28, ymm22
	vpsraq ymm13, ymm28, 32
	vpsubq ymm22, ymm22, ymm20
	vpaddq ymm22, ymm13, ymm22
	vpaddq ymm27, ymm27, ymm19
	vpaddq ymm27, ymm27, ymm21
	vpsraq ymm13, ymm27, 32
	vpsubq ymm21, ymm21, ymm19
	vpaddq ymm21, ymm13, ymm21
	vpaddq ymm26, ymm26, ymm18
	vpaddq ymm26, ymm26, ymm20
	vpsraq ymm19, ymm26, 32
	vpsubq ymm20, ymm20, ymm18
	vpaddq ymm20, ymm19, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
	vpandq ymm19, ymm16, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+1088]
	vpshufb ymm18, ymm15, ymm18
	vpaddq ymm0, ymm19, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
	vpandq ymm19, ymm31, ymm19
	vmovdqu64 ymm31, YMMWORD PTR [r10+1088]
	vpshufb ymm31, ymm14, ymm31
	vpaddq ymm31, ymm19, ymm31
	vpsrlq ymm19, ymm15, 16
	vpaddq ymm1, ymm31, ymm19
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm30, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm24, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm14, 16
	vpaddq ymm2, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm29, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm23, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm24, 16
	vpaddq ymm3, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm28, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm22, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm23, 16
	vpaddq ymm4, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm27, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm21, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm22, 16
	vpaddq ymm5, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm26, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm20, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm21, 16
	vpaddq ymm6, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm25, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm17, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm20, 16
	vpaddq ymm7, ymm31, ymm30
	ret
	.p2align 6

.globl d_vg_p384_sqrmm_ifma
.p2align 6

d_vg_p384_sqrmm_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	call d_vg_p384_sqrni_ifma
	vmovdqu64 YMMWORD PTR [rdx], ymm0
	vmovdqu64 YMMWORD PTR [rdx+32], ymm1
	vmovdqu64 YMMWORD PTR [rdx+64], ymm2
	vmovdqu64 YMMWORD PTR [rdx+96], ymm3
	vmovdqu64 YMMWORD PTR [rdx+128], ymm4
	vmovdqu64 YMMWORD PTR [rdx+160], ymm5
	vmovdqu64 YMMWORD PTR [rdx+192], ymm6
	vmovdqu64 YMMWORD PTR [rdx+224], ymm7
	ret
	.p2align 6

.globl d_vg_p384_sqrni_ifma
.p2align 6

d_vg_p384_sqrni_ifma:
	vpaddq ymm31, ymm0, ymm0
	vpaddq ymm30, ymm1, ymm1
	vpaddq ymm29, ymm2, ymm2
	vpaddq ymm28, ymm3, ymm3
	vpaddq ymm27, ymm4, ymm4
	vpaddq ymm26, ymm5, ymm5
	vpaddq ymm25, ymm6, ymm6
	vmovdqu64 ymm24, YMMWORD PTR [r10+480]
	vpmadd52huq ymm24, ymm0, ymm0
	vmovdqu64 ymm23, YMMWORD PTR [r10+512]
	vpmadd52huq ymm23, ymm31, ymm1
	vmovdqu64 ymm22, YMMWORD PTR [r10+544]
	vpmadd52huq ymm22, ymm1, ymm1
	vpmadd52huq ymm22, ymm31, ymm2
	vmovdqu64 ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm21, ymm30, ymm2
	vpmadd52huq ymm21, ymm31, ymm3
	vmovdqu64 ymm20, YMMWORD PTR [r10+608]
	vpmadd52huq ymm20, ymm2, ymm2
	vpmadd52huq ymm20, ymm30, ymm3
	vpmadd52huq ymm20, ymm31, ymm4
	vmovdqu64 ymm19, YMMWORD PTR [r10+640]
	vpmadd52huq ymm19, ymm29, ymm3
	vpmadd52huq ymm19, ymm30, ymm4
	vpmadd52huq ymm19, ymm31, ymm5
	vmovdqu64 ymm18, YMMWORD PTR [r10+672]
	vpmadd52huq ymm18, ymm3, ymm3
	vpmadd52huq ymm18, ymm29, ymm4
	vpmadd52huq ymm18, ymm30, ymm5
	vpmadd52huq ymm18, ymm31, ymm6
	vmovdqu64 ymm17, YMMWORD PTR [r10+704]
	vpmadd52huq ymm17, ymm28, ymm4
	vpmadd52huq ymm17, ymm29, ymm5
	vpmadd52huq ymm17, ymm30, ymm6
	vpmadd52huq ymm17, ymm31, ymm7
	vmovdqu64 ymm16, YMMWORD PTR [r10+736]
	vpmadd52huq ymm16, ymm4, ymm4
	vpmadd52huq ymm16, ymm28, ymm5
	vpmadd52huq ymm16, ymm29, ymm6
	vpmadd52huq ymm16, ymm30, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm27, ymm5
	vpmadd52huq ymm15, ymm28, ymm6
	vpmadd52huq ymm15, ymm29, ymm7
	vmovdqu64 ymm14, YMMWORD PTR [r10+768]
	vpsubq ymm15, ymm15, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm5, ymm5
	vpmadd52huq ymm14, ymm27, ymm6
	vpmadd52huq ymm14, ymm28, ymm7
	vmovdqu64 ymm13, YMMWORD PTR [r10+800]
	vpsubq ymm14, ymm14, ymm13
	vpxorq ymm13, ymm13, ymm13
	vpmadd52huq ymm13, ymm26, ymm6
	vpmadd52huq ymm13, ymm27, ymm7
	vmovdqu64 ymm12, YMMWORD PTR [r10+832]
	vpsubq ymm13, ymm13, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm12, ymm6, ymm6
	vpmadd52huq ymm12, ymm26, ymm7
	vmovdqu64 ymm11, YMMWORD PTR [r10+864]
	vpsubq ymm12, ymm12, ymm11
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm25, ymm7
	vmovdqu64 ymm10, YMMWORD PTR [r10+896]
	vpsubq ymm11, ymm11, ymm10
	vpxorq ymm10, ymm10, ymm10
	vpmadd52huq ymm10, ymm7, ymm7
	vmovdqu64 ymm9, YMMWORD PTR [r10+928]
	vpsubq ymm10, ymm10, ymm9
	vmovdqu64 ymm9, YMMWORD PTR [r10+992]
	vpmadd52luq ymm9, ymm0, ymm0
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm31, ymm1
	vpsllq ymm24, ymm24, 4
	vpaddq ymm24, ymm8, ymm24
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm1, ymm1
	vpmadd52luq ymm8, ymm31, ymm2
	vpsllq ymm23, ymm23, 4
	vpaddq ymm23, ymm8, ymm23
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm30, ymm2
	vpmadd52luq ymm8, ymm31, ymm3
	vpsllq ymm22, ymm22, 4
	vpaddq ymm22, ymm8, ymm22
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm2, ymm2
	vpmadd52luq ymm8, ymm30, ymm3
	vpmadd52luq ymm8, ymm31, ymm4
	vpsllq ymm21, ymm21, 4
	vpaddq ymm21, ymm8, ymm21
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm29, ymm3
	vpmadd52luq ymm8, ymm30, ymm4
	vpmadd52luq ymm8, ymm31, ymm5
	vpsllq ymm20, ymm20, 4
	vpaddq ymm20, ymm8, ymm20
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm3, ymm3
	vpmadd52luq ymm8, ymm29, ymm4
	vpmadd52luq ymm8, ymm30, ymm5
	vpmadd52luq ymm8, ymm31, ymm6
	vpsllq ymm19, ymm19, 4
	vpaddq ymm19, ymm8, ymm19
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm28, ymm4
	vpmadd52luq ymm8, ymm29, ymm5
	vpmadd52luq ymm8, ymm30, ymm6
	vpmadd52luq ymm8, ymm31, ymm7
	vpsllq ymm31, ymm18, 4
	vpaddq ymm31, ymm8, ymm31
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm4, ymm4
	vpmadd52luq ymm18, ymm28, ymm5
	vpmadd52luq ymm18, ymm29, ymm6
	vpmadd52luq ymm18, ymm30, ymm7
	vpsllq ymm30, ymm17, 4
	vpaddq ymm30, ymm18, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm27, ymm5
	vpmadd52luq ymm18, ymm28, ymm6
	vpmadd52luq ymm18, ymm29, ymm7
	vpsllq ymm29, ymm16, 4
	vpaddq ymm29, ymm18, ymm29
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm5, ymm5
	vpmadd52luq ymm18, ymm27, ymm6
	vpmadd52luq ymm18, ymm28, ymm7
	vpsllq ymm28, ymm15, 4
	vpaddq ymm28, ymm18, ymm28
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm26, ymm6
	vpmadd52luq ymm18, ymm27, ymm7
	vpsllq ymm27, ymm14, 4
	vpaddq ymm27, ymm18, ymm27
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm6, ymm6
	vpmadd52luq ymm18, ymm26, ymm7
	vpsllq ymm26, ymm13, 4
	vpaddq ymm26, ymm18, ymm26
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm25, ymm7
	vpsllq ymm25, ymm12, 4
	vpaddq ymm25, ymm18, ymm25
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm7, ymm7
	vpsllq ymm17, ymm11, 4
	vpaddq ymm18, ymm18, ymm17
	vpsllq ymm17, ymm10, 4
	vpmadd52luq ymm30, ymm18, YMMWORD PTR [r10+1024]
	vpaddq ymm30, ymm30, ymm18
	vpmadd52luq ymm29, ymm17, YMMWORD PTR [r10+1024]
	vpaddq ymm29, ymm29, ymm17
	vpsraq ymm16, ymm18, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm29, ymm29, ymm16
	vpsraq ymm16, ymm17, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm28, ymm28, ymm16
	vpaddq ymm31, ymm31, ymm17
	vpaddq ymm31, ymm31, ymm25
	vpsraq ymm16, ymm31, 32
	vpsubq ymm17, ymm25, ymm17
	vpaddq ymm17, ymm16, ymm17
	vpsrlq ymm16, ymm17, 16
	vpaddq ymm30, ymm30, ymm16
	vpaddq ymm16, ymm9, ymm30
	vpsraq ymm15, ymm16, 32
	vpsubq ymm15, ymm15, ymm30
	vpaddq ymm24, ymm24, ymm29
	vpsraq ymm14, ymm24, 32
	vpsubq ymm14, ymm14, ymm29
	vpaddq ymm23, ymm23, ymm28
	vpaddq ymm23, ymm23, ymm30
	vpsraq ymm13, ymm23, 32
	vpsubq ymm30, ymm30, ymm28
	vpaddq ymm30, ymm13, ymm30
	vpaddq ymm22, ymm22, ymm27
	vpaddq ymm22, ymm22, ymm29
	vpsraq ymm13, ymm22, 32
	vpsubq ymm29, ymm29, ymm27
	vpaddq ymm29, ymm13, ymm29
	vpaddq ymm21, ymm21, ymm26
	vpaddq ymm21, ymm21, ymm28
	vpsraq ymm13, ymm21, 32
	vpsubq ymm28, ymm28, ymm26
	vpaddq ymm28, ymm13, ymm28
	vpaddq ymm20, ymm20, ymm25
	vpaddq ymm20, ymm20, ymm27
	vpsraq ymm13, ymm20, 32
	vpsubq ymm27, ymm27, ymm25
	vpaddq ymm27, ymm13, ymm27
	vpaddq ymm25, ymm19, ymm18
	vpaddq ymm25, ymm25, ymm26
	vpsraq ymm19, ymm25, 32
	vpsubq ymm26, ymm26, ymm18
	vpaddq ymm26, ymm19, ymm26
	vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
	vpandq ymm19, ymm16, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+1088]
	vpshufb ymm18, ymm15, ymm18
	vpaddq ymm0, ymm19, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
	vpandq ymm19, ymm24, ymm19
	vmovdqu64 ymm24, YMMWORD PTR [r10+1088]
	vpshufb ymm24, ymm14, ymm24
	vpaddq ymm24, ymm19, ymm24
	vpsrlq ymm19, ymm15, 16
	vpaddq ymm1, ymm24, ymm19
	vmovdqu64 ymm24, YMMWORD PTR [r10+1056]
	vpandq ymm24, ymm23, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+1088]
	vpshufb ymm23, ymm30, ymm23
	vpaddq ymm24, ymm24, ymm23
	vpsrlq ymm23, ymm14, 16
	vpaddq ymm2, ymm24, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [r10+1056]
	vpandq ymm24, ymm22, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+1088]
	vpshufb ymm23, ymm29, ymm23
	vpaddq ymm24, ymm24, ymm23
	vpsrlq ymm30, ymm30, 16
	vpaddq ymm3, ymm24, ymm30
	vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
	vpandq ymm30, ymm21, ymm30
	vmovdqu64 ymm24, YMMWORD PTR [r10+1088]
	vpshufb ymm24, ymm28, ymm24
	vpaddq ymm30, ymm30, ymm24
	vpsrlq ymm29, ymm29, 16
	vpaddq ymm4, ymm30, ymm29
	vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
	vpandq ymm30, ymm20, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+1088]
	vpshufb ymm29, ymm27, ymm29
	vpaddq ymm30, ymm30, ymm29
	vpsrlq ymm29, ymm28, 16
	vpaddq ymm5, ymm30, ymm29
	vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
	vpandq ymm30, ymm25, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+1088]
	vpshufb ymm29, ymm26, ymm29
	vpaddq ymm30, ymm30, ymm29
	vpsrlq ymm29, ymm27, 16
	vpaddq ymm6, ymm30, ymm29
	vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
	vpandq ymm30, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1088]
	vpshufb ymm31, ymm17, ymm31
	vpaddq ymm31, ymm30, ymm31
	vpsrlq ymm30, ymm26, 16
	vpaddq ymm7, ymm31, ymm30
	ret
	.p2align 6

.globl d_vg_p384_plane_dbl_ifma
.p2align 6

d_vg_p384_plane_dbl_ifma:
	mov eax, 5
	kmovw k6, eax
	vmovdqu64 YMMWORD PTR [rdi+896], ymm0
	vpermq ymm16, ymm0, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+896]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+912]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+640]
	vpaddq ymm0, ymm16, ymm19
	vpermq ymm8, ymm0, 224
	vmovdqu64 YMMWORD PTR [rdi+928], ymm1
	vpermq ymm16, ymm1, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+928]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+944]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+672]
	vpaddq ymm1, ymm16, ymm19
	vpermq ymm9, ymm1, 224
	vmovdqu64 YMMWORD PTR [rdi+960], ymm2
	vpermq ymm16, ymm2, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+960]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+976]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+704]
	vpaddq ymm2, ymm16, ymm19
	vpermq ymm10, ymm2, 224
	vmovdqu64 YMMWORD PTR [rdi+992], ymm3
	vpermq ymm16, ymm3, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+992]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+1008]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+736]
	vpaddq ymm3, ymm16, ymm19
	vpermq ymm11, ymm3, 224
	vmovdqu64 YMMWORD PTR [rdi+1024], ymm4
	vpermq ymm16, ymm4, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+1024]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+1040]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+768]
	vpaddq ymm4, ymm16, ymm19
	vpermq ymm12, ymm4, 224
	vmovdqu64 YMMWORD PTR [rdi+1056], ymm5
	vpermq ymm16, ymm5, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+1056]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+1072]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+800]
	vpaddq ymm5, ymm16, ymm19
	vpermq ymm13, ymm5, 224
	vmovdqu64 YMMWORD PTR [rdi+1088], ymm6
	vpermq ymm16, ymm6, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+1088]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+1104]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+832]
	vpaddq ymm6, ymm16, ymm19
	vpermq ymm14, ymm6, 224
	vmovdqu64 YMMWORD PTR [rdi+1120], ymm7
	vpermq ymm16, ymm7, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+1120]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+1136]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+864]
	vpaddq ymm7, ymm16, ymm19
	vpermq ymm15, ymm7, 224
	call d_vg_p384_mulni_zmm
	vmovdqu64 ymm28, YMMWORD PTR [r10+1280]
	vmovdqu64 ymm29, YMMWORD PTR [r10+1152]
	vmovdqu64 ymm30, YMMWORD PTR [r10+1248]
	vmovdqu64 ymm31, YMMWORD PTR [r10+1184]
	vpermq ymm16, ymm0, 85
	vpermq ymm17, ymm0, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
	vpaddq ymm8, ymm17, ymm18
	vpternlogq ymm0, ymm8, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+896]
	vpternlogq ymm0, ymm19, ymm31, 216
	vpternlogq ymm8, ymm16, ymm29, 216
	vpermq ymm16, ymm1, 85
	vpermq ymm17, ymm1, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
	vpaddq ymm9, ymm17, ymm18
	vpternlogq ymm1, ymm9, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+928]
	vpternlogq ymm1, ymm19, ymm31, 216
	vpternlogq ymm9, ymm16, ymm29, 216
	vpermq ymm16, ymm2, 85
	vpermq ymm17, ymm2, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
	vpaddq ymm10, ymm17, ymm18
	vpternlogq ymm2, ymm10, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+960]
	vpternlogq ymm2, ymm19, ymm31, 216
	vpternlogq ymm10, ymm16, ymm29, 216
	vpermq ymm16, ymm3, 85
	vpermq ymm17, ymm3, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
	vpaddq ymm11, ymm17, ymm18
	vpternlogq ymm3, ymm11, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+992]
	vpternlogq ymm3, ymm19, ymm31, 216
	vpternlogq ymm11, ymm16, ymm29, 216
	vpermq ymm16, ymm4, 85
	vpermq ymm17, ymm4, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
	vpaddq ymm12, ymm17, ymm18
	vpternlogq ymm4, ymm12, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1024]
	vpternlogq ymm4, ymm19, ymm31, 216
	vpternlogq ymm12, ymm16, ymm29, 216
	vpermq ymm16, ymm5, 85
	vpermq ymm17, ymm5, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
	vpaddq ymm13, ymm17, ymm18
	vpternlogq ymm5, ymm13, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1056]
	vpternlogq ymm5, ymm19, ymm31, 216
	vpternlogq ymm13, ymm16, ymm29, 216
	vpermq ymm16, ymm6, 85
	vpermq ymm17, ymm6, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
	vpaddq ymm14, ymm17, ymm18
	vpternlogq ymm6, ymm14, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1088]
	vpternlogq ymm6, ymm19, ymm31, 216
	vpternlogq ymm14, ymm16, ymm29, 216
	vpermq ymm16, ymm7, 85
	vpermq ymm17, ymm7, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
	vpaddq ymm15, ymm17, ymm18
	vpternlogq ymm7, ymm15, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1120]
	vpternlogq ymm7, ymm19, ymm31, 216
	vpternlogq ymm15, ymm16, ymm29, 216
	call d_vg_p384_mulni_zmm
	ret
	.p2align 6

.globl d_vg_p384_check_point_adx
.p2align 6

d_vg_p384_check_point_adx:
	mov rdx, QWORD PTR [rdi+1648]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1656]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1664]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1672]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+1680]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1688]
	sbb rdx, QWORD PTR [rdi+104]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+1792]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1800]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1808]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1816]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+1824]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1832]
	sbb rdx, QWORD PTR [rdi+104]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov esi, 1696
	mov edx, 1648
	mov ecx, 1936
	call d_vg_p384_mul_mod_p_adx
	mov esi, 1744
	mov edx, 1792
	mov ecx, 1936
	call d_vg_p384_mul_mod_p_adx
	mov esi, 1840
	mov edx, 1744
	mov ecx, 1744
	call d_vg_p384_mul_mod_p_adx
	mov esi, 2032
	mov edx, 1696
	mov ecx, 1696
	call d_vg_p384_mul_mod_p_adx
	mov esi, 2080
	mov edx, 2032
	mov ecx, 1696
	call d_vg_p384_mul_mod_p_adx
	mov esi, 2032
	mov edx, 352
	mov ecx, 1696
	call d_vg_p384_mul_mod_p_adx
	mov r8, QWORD PTR [rdi+2080]
	mov r9, QWORD PTR [rdi+2088]
	mov r10, QWORD PTR [rdi+2096]
	mov r11, QWORD PTR [rdi+2104]
	mov r12, QWORD PTR [rdi+2112]
	mov r13, QWORD PTR [rdi+2120]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+2032]
	adc r9, QWORD PTR [rdi+2040]
	adc r10, QWORD PTR [rdi+2048]
	adc r11, QWORD PTR [rdi+2056]
	adc r12, QWORD PTR [rdi+2064]
	adc r13, QWORD PTR [rdi+2072]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1888], r8
	mov QWORD PTR [rdi+1896], r9
	mov QWORD PTR [rdi+1904], r10
	mov QWORD PTR [rdi+1912], r11
	mov QWORD PTR [rdi+1920], r12
	mov QWORD PTR [rdi+1928], r13
	mov r8, QWORD PTR [rdi+1888]
	mov r9, QWORD PTR [rdi+1896]
	mov r10, QWORD PTR [rdi+1904]
	mov r11, QWORD PTR [rdi+1912]
	mov r12, QWORD PTR [rdi+1920]
	mov r13, QWORD PTR [rdi+1928]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1984]
	adc r9, QWORD PTR [rdi+1992]
	adc r10, QWORD PTR [rdi+2000]
	adc r11, QWORD PTR [rdi+2008]
	adc r12, QWORD PTR [rdi+2016]
	adc r13, QWORD PTR [rdi+2024]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+2080], r8
	mov QWORD PTR [rdi+2088], r9
	mov QWORD PTR [rdi+2096], r10
	mov QWORD PTR [rdi+2104], r11
	mov QWORD PTR [rdi+2112], r12
	mov QWORD PTR [rdi+2120], r13
	mov r8, QWORD PTR [rdi+1840]
	mov r9, QWORD PTR [rdi+1848]
	mov r10, QWORD PTR [rdi+1856]
	mov r11, QWORD PTR [rdi+1864]
	mov r12, QWORD PTR [rdi+1872]
	mov r13, QWORD PTR [rdi+1880]
	sub r8, QWORD PTR [rdi+2080]
	sbb r9, QWORD PTR [rdi+2088]
	sbb r10, QWORD PTR [rdi+2096]
	sbb r11, QWORD PTR [rdi+2104]
	sbb r12, QWORD PTR [rdi+2112]
	sbb r13, QWORD PTR [rdi+2120]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+2032], r8
	mov QWORD PTR [rdi+2040], r9
	mov QWORD PTR [rdi+2048], r10
	mov QWORD PTR [rdi+2056], r11
	mov QWORD PTR [rdi+2064], r12
	mov QWORD PTR [rdi+2072], r13
	mov rdx, QWORD PTR [rdi+2032]
	or rdx, QWORD PTR [rdi+2040]
	or rdx, QWORD PTR [rdi+2048]
	or rdx, QWORD PTR [rdi+2056]
	or rdx, QWORD PTR [rdi+2064]
	or rdx, QWORD PTR [rdi+2072]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rcx, QWORD PTR [rdi+2176]
	mov rax, QWORD PTR [rdi+448]
	mov rdx, QWORD PTR [rdi+1696]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1888], rax
	mov rax, QWORD PTR [rdi+456]
	mov rdx, QWORD PTR [rdi+1704]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1896], rax
	mov rax, QWORD PTR [rdi+464]
	mov rdx, QWORD PTR [rdi+1712]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1904], rax
	mov rax, QWORD PTR [rdi+472]
	mov rdx, QWORD PTR [rdi+1720]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1912], rax
	mov rax, QWORD PTR [rdi+480]
	mov rdx, QWORD PTR [rdi+1728]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1920], rax
	mov rax, QWORD PTR [rdi+488]
	mov rdx, QWORD PTR [rdi+1736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1928], rax
	mov rax, QWORD PTR [rdi+496]
	mov rdx, QWORD PTR [rdi+1744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2128], rax
	mov rax, QWORD PTR [rdi+504]
	mov rdx, QWORD PTR [rdi+1752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2136], rax
	mov rax, QWORD PTR [rdi+512]
	mov rdx, QWORD PTR [rdi+1760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2144], rax
	mov rax, QWORD PTR [rdi+520]
	mov rdx, QWORD PTR [rdi+1768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2152], rax
	mov rax, QWORD PTR [rdi+528]
	mov rdx, QWORD PTR [rdi+1776]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2160], rax
	mov rax, QWORD PTR [rdi+536]
	mov rdx, QWORD PTR [rdi+1784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2168], rax
	ret
	.p2align 6

.globl d_vg_p384_peer
.p2align 6

d_vg_p384_peer:
	movabs rax, -8589934591
	mov QWORD PTR [rdi+1936], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+1944], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+1952], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+1960], rax
	mov eax, 1
	mov QWORD PTR [rdi+1968], rax
	xor eax, eax
	mov QWORD PTR [rdi+1976], rax
	movabs rax, 581395848458481100
	mov QWORD PTR [rdi+1984], rax
	movabs rax, -636786727019859220
	mov QWORD PTR [rdi+1992], rax
	movabs rax, 8643006485390950958
	mov QWORD PTR [rdi+2000], rax
	movabs rax, -2074105615313827102
	mov QWORD PTR [rdi+2008], rax
	movabs rax, -5320121202432139116
	mov QWORD PTR [rdi+2016], rax
	movabs rax, -3672666480684580871
	mov QWORD PTR [rdi+2024], rax
	mov rdx, r9
	add rdx, 49
	mov rax, QWORD PTR [rdx+40]
	bswap rax
	mov QWORD PTR [rdi+1792], rax
	mov rax, QWORD PTR [rdx+32]
	bswap rax
	mov QWORD PTR [rdi+1800], rax
	mov rax, QWORD PTR [rdx+24]
	bswap rax
	mov QWORD PTR [rdi+1808], rax
	mov rax, QWORD PTR [rdx+16]
	bswap rax
	mov QWORD PTR [rdi+1816], rax
	mov rax, QWORD PTR [rdx+8]
	bswap rax
	mov QWORD PTR [rdi+1824], rax
	mov rax, QWORD PTR [rdx]
	bswap rax
	mov QWORD PTR [rdi+1832], rax
	movzx edx, BYTE PTR [r9]
	xor rdx, 4
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	ret
	.p2align 6

.globl d_vg_p384_setup
.p2align 6

d_vg_p384_setup:
	mov QWORD PTR [r8], rbx
	mov QWORD PTR [r8+16], r12
	mov QWORD PTR [r8+24], r13
	mov QWORD PTR [r8+32], r14
	mov QWORD PTR [r8+40], r15
	mov r14, rdi
	mov rdi, r8
	mov rax, QWORD PTR [rcx+40]
	bswap rax
	mov QWORD PTR [rdi+1552], rax
	mov rax, QWORD PTR [rcx+32]
	bswap rax
	mov QWORD PTR [rdi+1560], rax
	mov rax, QWORD PTR [rcx+24]
	bswap rax
	mov QWORD PTR [rdi+1568], rax
	mov rax, QWORD PTR [rcx+16]
	bswap rax
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rcx+8]
	bswap rax
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rcx]
	bswap rax
	mov QWORD PTR [rdi+1592], rax
	mov rax, QWORD PTR [rsi+40]
	bswap rax
	mov QWORD PTR [rdi+1600], rax
	mov rax, QWORD PTR [rsi+32]
	bswap rax
	mov QWORD PTR [rdi+1608], rax
	mov rax, QWORD PTR [rsi+24]
	bswap rax
	mov QWORD PTR [rdi+1616], rax
	mov rax, QWORD PTR [rsi+16]
	bswap rax
	mov QWORD PTR [rdi+1624], rax
	mov rax, QWORD PTR [rsi+8]
	bswap rax
	mov QWORD PTR [rdi+1632], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov QWORD PTR [rdi+1640], rax
	mov rax, QWORD PTR [rdx+40]
	bswap rax
	mov QWORD PTR [rdi+1648], rax
	mov rax, QWORD PTR [rdx+32]
	bswap rax
	mov QWORD PTR [rdi+1656], rax
	mov rax, QWORD PTR [rdx+24]
	bswap rax
	mov QWORD PTR [rdi+1664], rax
	mov rax, QWORD PTR [rdx+16]
	bswap rax
	mov QWORD PTR [rdi+1672], rax
	mov rax, QWORD PTR [rdx+8]
	bswap rax
	mov QWORD PTR [rdi+1680], rax
	mov rax, QWORD PTR [rdx]
	bswap rax
	mov QWORD PTR [rdi+1688], rax
	mov eax, -1
	mov QWORD PTR [rdi+64], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+72], rax
	mov rax, -2
	mov QWORD PTR [rdi+80], rax
	mov rax, -1
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	movabs rax, -1374695839762142861
	mov QWORD PTR [rdi+112], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rdi+120], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rdi+128], rax
	mov rax, -1
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	xor eax, eax
	mov QWORD PTR [rdi+208], rax
	mov QWORD PTR [rdi+216], rax
	mov QWORD PTR [rdi+224], rax
	mov QWORD PTR [rdi+232], rax
	mov QWORD PTR [rdi+240], rax
	mov QWORD PTR [rdi+248], rax
	mov eax, 1
	mov QWORD PTR [rdi+256], rax
	xor eax, eax
	mov QWORD PTR [rdi+264], rax
	mov QWORD PTR [rdi+272], rax
	mov QWORD PTR [rdi+280], rax
	mov QWORD PTR [rdi+288], rax
	mov QWORD PTR [rdi+296], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+304], rax
	mov eax, -1
	mov QWORD PTR [rdi+312], rax
	mov eax, 1
	mov QWORD PTR [rdi+320], rax
	xor eax, eax
	mov QWORD PTR [rdi+328], rax
	mov QWORD PTR [rdi+336], rax
	mov QWORD PTR [rdi+344], rax
	movabs rax, 17179869180
	mov QWORD PTR [rdi+352], rax
	movabs rax, -17179869184
	mov QWORD PTR [rdi+360], rax
	mov rax, -5
	mov QWORD PTR [rdi+368], rax
	mov rax, -1
	mov QWORD PTR [rdi+376], rax
	mov QWORD PTR [rdi+384], rax
	mov QWORD PTR [rdi+392], rax
	movabs rax, 1744187536785508710
	mov QWORD PTR [rdi+400], rax
	movabs rax, -1910360172469643068
	mov QWORD PTR [rdi+408], rax
	movabs rax, 7482275382463301262
	mov QWORD PTR [rdi+416], rax
	movabs rax, -6222316845941481305
	mov QWORD PTR [rdi+424], rax
	movabs rax, 2486380466413134270
	mov QWORD PTR [rdi+432], rax
	movabs rax, 7428744631655809005
	mov QWORD PTR [rdi+440], rax
	movabs rax, 4454189113653900584
	mov QWORD PTR [rdi+448], rax
	movabs rax, 2369870743683386936
	mov QWORD PTR [rdi+456], rax
	movabs rax, -8674993926805172882
	mov QWORD PTR [rdi+464], rax
	movabs rax, 7229551204834152191
	mov QWORD PTR [rdi+472], rax
	movabs rax, -9137813387582972373
	mov QWORD PTR [rdi+480], rax
	movabs rax, 5564951339003155731
	mov QWORD PTR [rdi+488], rax
	movabs rax, 2523209505731486974
	mov QWORD PTR [rdi+496], rax
	movabs rax, -6791524172683761236
	mov QWORD PTR [rdi+504], rax
	movabs rax, -8381788974133039024
	mov QWORD PTR [rdi+512], rax
	movabs rax, -4124362564652695591
	mov QWORD PTR [rdi+520], rax
	movabs rax, -2485984631113275328
	mov QWORD PTR [rdi+528], rax
	movabs rax, 3132442392059561449
	mov QWORD PTR [rdi+536], rax
	movabs rax, 3256554584917936553
	mov QWORD PTR [rdi+544], rax
	movabs rax, -54744796168018919
	mov QWORD PTR [rdi+552], rax
	movabs rax, -4882385527837808313
	mov QWORD PTR [rdi+560], rax
	movabs rax, -3166794598585787195
	mov QWORD PTR [rdi+568], rax
	movabs rax, 4589268600508278933
	mov QWORD PTR [rdi+576], rax
	movabs rax, 902107514168524577
	mov QWORD PTR [rdi+584], rax
	movabs rax, 1374695839762142861
	mov QWORD PTR [rdi+592], rax
	movabs rax, -6348401684107011963
	mov QWORD PTR [rdi+600], rax
	movabs rax, 4079331616924160544
	mov QWORD PTR [rdi+608], rax
	xor eax, eax
	mov QWORD PTR [rdi+616], rax
	mov QWORD PTR [rdi+624], rax
	mov QWORD PTR [rdi+632], rax
	xor eax, eax
	mov QWORD PTR [rdi+736], rax
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], rax
	mov QWORD PTR [rdi+760], rax
	mov QWORD PTR [rdi+768], rax
	mov QWORD PTR [rdi+776], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+784], rax
	mov eax, -1
	mov QWORD PTR [rdi+792], rax
	mov eax, 1
	mov QWORD PTR [rdi+800], rax
	xor eax, eax
	mov QWORD PTR [rdi+808], rax
	mov QWORD PTR [rdi+816], rax
	mov QWORD PTR [rdi+824], rax
	xor eax, eax
	mov QWORD PTR [rdi+832], rax
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], rax
	mov QWORD PTR [rdi+856], rax
	mov QWORD PTR [rdi+864], rax
	mov QWORD PTR [rdi+872], rax
	mov rax, -1
	mov QWORD PTR [rdi+2176], rax
	movq xmm10, r14
	ret
	.p2align 6

