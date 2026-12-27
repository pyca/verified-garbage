.intel_syntax noprefix
.text
.globl m_vg_p521_mul_base_ifma
.p2align 6

m_vg_p521_mul_base_ifma:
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
	call m_vg_p521_hcomb_point_ifma
	vmovdqu64 YMMWORD PTR [rdi+5440], ymm0
	vmovdqu64 YMMWORD PTR [rdi+5504], ymm1
	vmovdqu64 YMMWORD PTR [rdi+5568], ymm2
	vmovdqu64 YMMWORD PTR [rdi+5632], ymm3
	vmovdqu64 YMMWORD PTR [rdi+5696], ymm4
	vmovdqu64 YMMWORD PTR [rdi+5760], ymm5
	vmovdqu64 YMMWORD PTR [rdi+5824], ymm6
	vmovdqu64 YMMWORD PTR [rdi+5888], ymm7
	vmovdqu64 YMMWORD PTR [rdi+5952], ymm8
	vmovdqu64 YMMWORD PTR [rdi+6016], ymm9
	vmovdqu64 YMMWORD PTR [rdi+6080], ymm10
	mov r13, r12
	add rbx, 44
	call m_vg_p521_hcomb_point_ifma
	vmovdqu64 YMMWORD PTR [rdi+5472], ymm0
	vmovdqu64 YMMWORD PTR [rdi+5536], ymm1
	vmovdqu64 YMMWORD PTR [rdi+5600], ymm2
	vmovdqu64 YMMWORD PTR [rdi+5664], ymm3
	vmovdqu64 YMMWORD PTR [rdi+5728], ymm4
	vmovdqu64 YMMWORD PTR [rdi+5792], ymm5
	vmovdqu64 YMMWORD PTR [rdi+5856], ymm6
	vmovdqu64 YMMWORD PTR [rdi+5920], ymm7
	vmovdqu64 YMMWORD PTR [rdi+5984], ymm8
	vmovdqu64 YMMWORD PTR [rdi+6048], ymm9
	vmovdqu64 YMMWORD PTR [rdi+6112], ymm10
	sub rbx, 44
	add rbx, 1
	call m_vg_p521_hcomb_point_ifma
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 44
	call m_vg_p521_hcomb_point_ifma
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 44
	call m_vg_p521_hcomb_start_ifma
20:
	mov QWORD PTR [r10+240], r13
	mov QWORD PTR [r10+248], r13
	mov QWORD PTR [r10+256], r13
	mov QWORD PTR [r10+264], r13
	mov QWORD PTR [r10+272], r12
	mov QWORD PTR [r10+280], r12
	mov QWORD PTR [r10+288], r12
	mov QWORD PTR [r10+296], r12
	add rbx, 1
	cmp rbx, 44
	je 21f
	call m_vg_p521_hcomb_point_ifma
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm10
	mov r13, r12
	add rbx, 44
	call m_vg_p521_hcomb_point_ifma
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm9
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	sub rbx, 44
21:
	call m_vg_p521_hcomb_madd1_ifma
	call m_vg_p521_mul8_ifma
	call m_vg_p521_hcomb_madd2_ifma
	call m_vg_p521_mul8_ifma
	call m_vg_p521_hcomb_madd3_ifma
	call m_vg_p521_mul8_ifma
	call m_vg_p521_hcomb_madd4_ifma
	cmp rbx, 44
	jne 20b
	call m_vg_p521_hcomb_hsum0_ifma
	call m_vg_p521_hcomb_dw0_ifma
	call m_vg_p521_mul4_ifma
	call m_vg_p521_hcomb_dw1_ifma
	call m_vg_p521_mul4_ifma
	call m_vg_p521_hcomb_dw2_ifma
	call m_vg_p521_mul4_ifma
	call m_vg_p521_hcomb_dw3_ifma
	call m_vg_p521_mul4_ifma
	call m_vg_p521_hcomb_dw4_ifma
	call m_vg_p521_hcomb_sum0_ifma
	call m_vg_p521_mul4_ifma
	call m_vg_p521_hcomb_sum1_ifma
	call m_vg_p521_mul4_ifma
	call m_vg_p521_hcomb_sum2_ifma
	call m_vg_p521_mul4_ifma
	call m_vg_p521_hcomb_sum3_ifma
	call m_vg_p521_mul4_ifma
	call m_vg_p521_hcomb_sum4_ifma
	call m_vg_p521_mul4_ifma
	call m_vg_p521_words_ifma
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
	call m_vg_p521_mul_mod_p_adx
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call m_vg_p521_mul_mod_p_adx
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call m_vg_p521_mul_mod_p_adx
	mov rbx, QWORD PTR [rdi+2152]
	mov r12, QWORD PTR [rdi+2168]
	mov r13, QWORD PTR [rdi+2176]
	mov r14, QWORD PTR [rdi+2184]
	mov r15, QWORD PTR [rdi+2192]
	ret
	.p2align 6

.globl m_vg_p521_mul_mod_p_adx
.p2align 6

m_vg_p521_mul_mod_p_adx:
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

.globl m_vg_p521_words_ifma
.p2align 6

m_vg_p521_words_ifma:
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

.globl m_vg_p521_mul4_ifma
.p2align 6

m_vg_p521_mul4_ifma:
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
	vmovdqu64 ymm9, YMMWORD PTR [r10]
	vpaddq ymm9, ymm10, ymm9
	vmovdqu64 ymm10, YMMWORD PTR [r10+96]
	vpandq ymm10, ymm31, ymm10
	vmovdqu64 ymm8, YMMWORD PTR [r10+64]
	vpandq ymm8, ymm30, ymm8
	vmovdqu64 ymm7, YMMWORD PTR [r10+96]
	vpandq ymm7, ymm29, ymm7
	vmovdqu64 ymm6, YMMWORD PTR [r10+64]
	vpandq ymm6, ymm28, ymm6
	vmovdqu64 ymm5, YMMWORD PTR [r10+64]
	vpandq ymm5, ymm27, ymm5
	vmovdqu64 ymm4, YMMWORD PTR [r10+96]
	vpandq ymm4, ymm26, ymm4
	vmovdqu64 ymm3, YMMWORD PTR [r10+64]
	vpandq ymm3, ymm25, ymm3
	vmovdqu64 ymm2, YMMWORD PTR [r10+64]
	vpandq ymm2, ymm24, ymm2
	vmovdqu64 ymm1, YMMWORD PTR [r10+96]
	vpandq ymm1, ymm23, ymm1
	vmovdqu64 ymm0, YMMWORD PTR [r10+64]
	vpandq ymm0, ymm22, ymm0
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm21
	vmovdqu64 ymm21, YMMWORD PTR [r10+64]
	vpandq ymm21, ymm9, ymm21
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
	vpsrlq ymm9, ymm9, 47
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm31, ymm8, ymm31
	vpaddq ymm30, ymm7, ymm30
	vpaddq ymm29, ymm6, ymm29
	vpaddq ymm28, ymm5, ymm28
	vpaddq ymm5, ymm4, ymm27
	vpaddq ymm6, ymm3, ymm26
	vpaddq ymm7, ymm2, ymm25
	vpaddq ymm8, ymm1, ymm24
	vpaddq ymm9, ymm0, ymm23
	vpaddq ymm27, ymm21, ymm22
	vmovdqu64 ymm26, YMMWORD PTR [r10]
	vpaddq ymm26, ymm11, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm12, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10]
	vpaddq ymm24, ymm13, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+32]
	vpaddq ymm23, ymm14, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10]
	vpaddq ymm22, ymm15, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10]
	vpaddq ymm21, ymm16, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [r10+32]
	vpaddq ymm16, ymm17, ymm16
	vmovdqu64 ymm17, YMMWORD PTR [r10]
	vpaddq ymm17, ymm18, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [r10]
	vpaddq ymm18, ymm19, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+32]
	vpaddq ymm19, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+4736]
	vmovdqu64 ymm15, YMMWORD PTR [r10]
	vpaddq ymm15, ymm20, ymm15
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm26, ymm20
	vmovdqu64 ymm14, YMMWORD PTR [r10+64]
	vpandq ymm14, ymm25, ymm14
	vmovdqu64 ymm13, YMMWORD PTR [r10+96]
	vpandq ymm13, ymm24, ymm13
	vmovdqu64 ymm12, YMMWORD PTR [r10+64]
	vpandq ymm12, ymm23, ymm12
	vmovdqu64 ymm11, YMMWORD PTR [r10+64]
	vpandq ymm11, ymm22, ymm11
	vmovdqu64 ymm4, YMMWORD PTR [r10+96]
	vpandq ymm4, ymm21, ymm4
	vmovdqu64 ymm3, YMMWORD PTR [r10+64]
	vpandq ymm3, ymm16, ymm3
	vmovdqu64 ymm2, YMMWORD PTR [r10+64]
	vpandq ymm2, ymm17, ymm2
	vmovdqu64 ymm1, YMMWORD PTR [r10+96]
	vpandq ymm1, ymm18, ymm1
	vmovdqu64 ymm0, YMMWORD PTR [r10+64]
	vpandq ymm0, ymm19, ymm0
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm27
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vpandq ymm27, ymm15, ymm27
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 47
	vpsrlq ymm24, ymm24, 48
	vpsrlq ymm23, ymm23, 47
	vpsrlq ymm22, ymm22, 47
	vpsrlq ymm21, ymm21, 48
	vpsrlq ymm16, ymm16, 47
	vpsrlq ymm17, ymm17, 47
	vpsrlq ymm18, ymm18, 48
	vpsrlq ymm19, ymm19, 47
	vpsrlq ymm15, ymm15, 47
	vpaddq ymm20, ymm20, ymm15
	vpaddq ymm26, ymm14, ymm26
	vpaddq ymm13, ymm13, ymm25
	vpaddq ymm14, ymm12, ymm24
	vpaddq ymm15, ymm11, ymm23
	vpaddq ymm25, ymm4, ymm22
	vpaddq ymm24, ymm3, ymm21
	vpaddq ymm23, ymm2, ymm16
	vpaddq ymm22, ymm1, ymm17
	vpaddq ymm21, ymm0, ymm18
	vpaddq ymm27, ymm27, ymm19
	vmovdqu64 ymm19, YMMWORD PTR [rdi+4768]
	vmovdqa64 ymm0, ymm10
	vmovdqa64 ymm1, ymm31
	vmovdqa64 ymm2, ymm30
	vmovdqa64 ymm3, ymm29
	vmovdqa64 ymm4, ymm28
	vmovdqa64 ymm10, ymm19
	vmovdqa64 ymm11, ymm20
	vmovdqa64 ymm12, ymm26
	vmovdqa64 ymm16, ymm25
	vmovdqa64 ymm17, ymm24
	vmovdqa64 ymm18, ymm23
	vmovdqa64 ymm19, ymm22
	vmovdqa64 ymm20, ymm21
	vmovdqa64 ymm21, ymm27
	vpxorq ymm31, ymm31, ymm31
	vpmadd52luq ymm31, ymm0, ymm11
	vpxorq ymm30, ymm30, ymm30
	vpmadd52huq ymm30, ymm0, ymm11
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm0, ymm12
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm0, ymm12
	vpxorq ymm27, ymm27, ymm27
	vpmadd52luq ymm27, ymm0, ymm13
	vpxorq ymm26, ymm26, ymm26
	vpmadd52huq ymm26, ymm0, ymm13
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm0, ymm14
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm14
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm0, ymm15
	vpxorq ymm22, ymm22, ymm22
	vpmadd52huq ymm22, ymm0, ymm15
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm10
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm0, ymm16
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52huq ymm9, ymm0, ymm16
	vmovdqu64 YMMWORD PTR [rdi+4800], ymm0
	vpaddq ymm0, ymm1, ymm1
	vpmadd52luq ymm31, ymm0, ymm21
	vpmadd52huq ymm30, ymm0, ymm21
	vpmadd52luq ymm29, ymm1, ymm11
	vpmadd52huq ymm28, ymm1, ymm11
	vpmadd52luq ymm27, ymm0, ymm12
	vpmadd52huq ymm26, ymm0, ymm12
	vpmadd52luq ymm25, ymm1, ymm13
	vpmadd52huq ymm24, ymm1, ymm13
	vpmadd52luq ymm23, ymm0, ymm14
	vpmadd52huq ymm22, ymm0, ymm14
	vpmadd52luq ymm10, ymm0, ymm15
	vpmadd52huq ymm9, ymm0, ymm15
	vpaddq ymm0, ymm2, ymm2
	vpmadd52luq ymm31, ymm0, ymm20
	vpmadd52huq ymm30, ymm0, ymm20
	vpmadd52luq ymm29, ymm2, ymm21
	vpmadd52huq ymm28, ymm2, ymm21
	vpmadd52luq ymm27, ymm2, ymm11
	vpmadd52huq ymm26, ymm2, ymm11
	vpmadd52luq ymm25, ymm2, ymm12
	vpmadd52huq ymm24, ymm2, ymm12
	vpmadd52luq ymm23, ymm2, ymm13
	vpmadd52huq ymm22, ymm2, ymm13
	vpmadd52luq ymm10, ymm0, ymm14
	vpmadd52huq ymm9, ymm0, ymm14
	vpaddq ymm0, ymm3, ymm3
	vpmadd52luq ymm31, ymm0, ymm19
	vpmadd52huq ymm30, ymm0, ymm19
	vpmadd52luq ymm29, ymm0, ymm20
	vpmadd52huq ymm28, ymm0, ymm20
	vpmadd52luq ymm27, ymm0, ymm21
	vpmadd52huq ymm26, ymm0, ymm21
	vpmadd52luq ymm25, ymm3, ymm11
	vpmadd52huq ymm24, ymm3, ymm11
	vpmadd52luq ymm23, ymm0, ymm12
	vpmadd52huq ymm22, ymm0, ymm12
	vpmadd52luq ymm10, ymm0, ymm13
	vpmadd52huq ymm9, ymm0, ymm13
	vpaddq ymm0, ymm4, ymm4
	vpmadd52luq ymm31, ymm0, ymm18
	vpmadd52huq ymm30, ymm0, ymm18
	vpmadd52luq ymm29, ymm4, ymm19
	vpmadd52huq ymm28, ymm4, ymm19
	vpmadd52luq ymm27, ymm0, ymm20
	vpmadd52huq ymm26, ymm0, ymm20
	vpmadd52luq ymm25, ymm4, ymm21
	vpmadd52huq ymm24, ymm4, ymm21
	vpmadd52luq ymm23, ymm4, ymm11
	vpmadd52huq ymm22, ymm4, ymm11
	vpmadd52luq ymm10, ymm0, ymm12
	vpmadd52huq ymm9, ymm0, ymm12
	vpaddq ymm0, ymm5, ymm5
	vpmadd52luq ymm31, ymm0, ymm17
	vpmadd52huq ymm30, ymm0, ymm17
	vpmadd52luq ymm29, ymm5, ymm18
	vpmadd52huq ymm28, ymm5, ymm18
	vpmadd52luq ymm27, ymm5, ymm19
	vpmadd52huq ymm26, ymm5, ymm19
	vpmadd52luq ymm25, ymm5, ymm20
	vpmadd52huq ymm24, ymm5, ymm20
	vpmadd52luq ymm23, ymm5, ymm21
	vpmadd52huq ymm22, ymm5, ymm21
	vpmadd52luq ymm10, ymm5, ymm11
	vpmadd52huq ymm9, ymm5, ymm11
	vpaddq ymm0, ymm6, ymm6
	vpmadd52luq ymm31, ymm0, ymm16
	vpmadd52huq ymm30, ymm0, ymm16
	vpmadd52luq ymm29, ymm0, ymm17
	vpmadd52huq ymm28, ymm0, ymm17
	vpmadd52luq ymm27, ymm0, ymm18
	vpmadd52huq ymm26, ymm0, ymm18
	vpmadd52luq ymm25, ymm6, ymm19
	vpmadd52huq ymm24, ymm6, ymm19
	vpmadd52luq ymm23, ymm0, ymm20
	vpmadd52huq ymm22, ymm0, ymm20
	vpmadd52luq ymm10, ymm0, ymm21
	vpmadd52huq ymm9, ymm0, ymm21
	vpaddq ymm0, ymm7, ymm7
	vpmadd52luq ymm31, ymm0, ymm15
	vpmadd52huq ymm30, ymm0, ymm15
	vpmadd52luq ymm29, ymm7, ymm16
	vpmadd52huq ymm28, ymm7, ymm16
	vpmadd52luq ymm27, ymm0, ymm17
	vpmadd52huq ymm26, ymm0, ymm17
	vpmadd52luq ymm25, ymm7, ymm18
	vpmadd52huq ymm24, ymm7, ymm18
	vpmadd52luq ymm23, ymm7, ymm19
	vpmadd52huq ymm22, ymm7, ymm19
	vpmadd52luq ymm10, ymm0, ymm20
	vpmadd52huq ymm9, ymm0, ymm20
	vpaddq ymm0, ymm8, ymm8
	vpmadd52luq ymm31, ymm0, ymm14
	vpmadd52huq ymm30, ymm0, ymm14
	vpmadd52luq ymm29, ymm8, ymm15
	vpmadd52huq ymm28, ymm8, ymm15
	vpmadd52luq ymm27, ymm8, ymm16
	vpmadd52huq ymm26, ymm8, ymm16
	vpmadd52luq ymm25, ymm8, ymm17
	vpmadd52huq ymm24, ymm8, ymm17
	vpmadd52luq ymm23, ymm8, ymm18
	vpmadd52huq ymm22, ymm8, ymm18
	vpmadd52luq ymm10, ymm8, ymm19
	vpmadd52huq ymm9, ymm8, ymm19
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4768]
	vmovdqu64 YMMWORD PTR [rdi+4832], ymm8
	vpaddq ymm8, ymm0, ymm0
	vpmadd52luq ymm31, ymm8, ymm13
	vpmadd52huq ymm30, ymm8, ymm13
	vpmadd52luq ymm29, ymm8, ymm14
	vpmadd52huq ymm28, ymm8, ymm14
	vpmadd52luq ymm27, ymm8, ymm15
	vpmadd52huq ymm26, ymm8, ymm15
	vpmadd52luq ymm25, ymm0, ymm16
	vpmadd52huq ymm24, ymm0, ymm16
	vpmadd52luq ymm23, ymm8, ymm17
	vpmadd52huq ymm22, ymm8, ymm17
	vpmadd52luq ymm10, ymm8, ymm18
	vpmadd52huq ymm9, ymm8, ymm18
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4736]
	vpaddq ymm0, ymm8, ymm8
	vpmadd52luq ymm31, ymm0, ymm12
	vpmadd52huq ymm30, ymm0, ymm12
	vpmadd52luq ymm29, ymm8, ymm13
	vpmadd52huq ymm28, ymm8, ymm13
	vpmadd52luq ymm27, ymm0, ymm14
	vpmadd52huq ymm26, ymm0, ymm14
	vpmadd52luq ymm25, ymm8, ymm15
	vpmadd52huq ymm24, ymm8, ymm15
	vpmadd52luq ymm23, ymm8, ymm16
	vpmadd52huq ymm22, ymm8, ymm16
	vpmadd52luq ymm10, ymm0, ymm17
	vpmadd52huq ymm9, ymm0, ymm17
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4800]
	vmovdqu64 YMMWORD PTR [rdi+4864], ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm0, ymm17
	vmovdqu64 YMMWORD PTR [rdi+4896], ymm10
	vpxorq ymm10, ymm10, ymm10
	vpmadd52huq ymm10, ymm0, ymm17
	vmovdqu64 YMMWORD PTR [rdi+4928], ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm0, ymm18
	vmovdqu64 YMMWORD PTR [rdi+4960], ymm23
	vpxorq ymm23, ymm23, ymm23
	vpmadd52huq ymm23, ymm0, ymm18
	vmovdqu64 YMMWORD PTR [rdi+4992], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm0, ymm19
	vmovdqu64 YMMWORD PTR [rdi+5024], ymm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52huq ymm25, ymm0, ymm19
	vmovdqu64 YMMWORD PTR [rdi+5056], ymm26
	vpxorq ymm26, ymm26, ymm26
	vpmadd52luq ymm26, ymm0, ymm20
	vmovdqu64 YMMWORD PTR [rdi+5088], ymm27
	vpxorq ymm27, ymm27, ymm27
	vpmadd52huq ymm27, ymm0, ymm20
	vmovdqu64 YMMWORD PTR [rdi+5120], ymm28
	vpxorq ymm28, ymm28, ymm28
	vpmadd52luq ymm28, ymm0, ymm21
	vmovdqu64 YMMWORD PTR [rdi+5152], ymm29
	vpxorq ymm29, ymm29, ymm29
	vpmadd52huq ymm29, ymm0, ymm21
	vpaddq ymm0, ymm1, ymm1
	vpmadd52luq ymm9, ymm1, ymm16
	vpmadd52huq ymm10, ymm1, ymm16
	vpmadd52luq ymm22, ymm0, ymm17
	vpmadd52huq ymm23, ymm0, ymm17
	vpmadd52luq ymm24, ymm0, ymm18
	vpmadd52huq ymm25, ymm0, ymm18
	vpmadd52luq ymm26, ymm1, ymm19
	vpmadd52huq ymm27, ymm1, ymm19
	vpmadd52luq ymm28, ymm0, ymm20
	vpmadd52huq ymm29, ymm0, ymm20
	vpaddq ymm1, ymm2, ymm2
	vpmadd52luq ymm9, ymm2, ymm15
	vpmadd52huq ymm10, ymm2, ymm15
	vpmadd52luq ymm22, ymm2, ymm16
	vpmadd52huq ymm23, ymm2, ymm16
	vpmadd52luq ymm24, ymm1, ymm17
	vpmadd52huq ymm25, ymm1, ymm17
	vpmadd52luq ymm26, ymm2, ymm18
	vpmadd52huq ymm27, ymm2, ymm18
	vpmadd52luq ymm28, ymm2, ymm19
	vpmadd52huq ymm29, ymm2, ymm19
	vpaddq ymm3, ymm3, ymm3
	vpmadd52luq ymm9, ymm3, ymm14
	vpmadd52huq ymm10, ymm3, ymm14
	vpmadd52luq ymm22, ymm3, ymm15
	vpmadd52huq ymm23, ymm3, ymm15
	vpmadd52luq ymm24, ymm3, ymm16
	vpmadd52huq ymm25, ymm3, ymm16
	vpmadd52luq ymm26, ymm3, ymm17
	vpmadd52huq ymm27, ymm3, ymm17
	vpmadd52luq ymm28, ymm3, ymm18
	vpmadd52huq ymm29, ymm3, ymm18
	vpaddq ymm3, ymm4, ymm4
	vpmadd52luq ymm9, ymm4, ymm13
	vpmadd52huq ymm10, ymm4, ymm13
	vpmadd52luq ymm22, ymm3, ymm14
	vpmadd52huq ymm23, ymm3, ymm14
	vpmadd52luq ymm24, ymm3, ymm15
	vpmadd52huq ymm25, ymm3, ymm15
	vpmadd52luq ymm26, ymm4, ymm16
	vpmadd52huq ymm27, ymm4, ymm16
	vpmadd52luq ymm28, ymm3, ymm17
	vpmadd52huq ymm29, ymm3, ymm17
	vpaddq ymm17, ymm5, ymm5
	vpmadd52luq ymm9, ymm5, ymm12
	vpmadd52huq ymm10, ymm5, ymm12
	vpmadd52luq ymm22, ymm5, ymm13
	vpmadd52huq ymm23, ymm5, ymm13
	vpmadd52luq ymm24, ymm17, ymm14
	vpmadd52huq ymm25, ymm17, ymm14
	vpmadd52luq ymm26, ymm5, ymm15
	vpmadd52huq ymm27, ymm5, ymm15
	vpmadd52luq ymm28, ymm5, ymm16
	vpmadd52huq ymm29, ymm5, ymm16
	vpaddq ymm17, ymm6, ymm6
	vpmadd52luq ymm9, ymm6, ymm11
	vpmadd52huq ymm10, ymm6, ymm11
	vpmadd52luq ymm22, ymm17, ymm12
	vpmadd52huq ymm23, ymm17, ymm12
	vpmadd52luq ymm24, ymm17, ymm13
	vpmadd52huq ymm25, ymm17, ymm13
	vpmadd52luq ymm26, ymm17, ymm14
	vpmadd52huq ymm27, ymm17, ymm14
	vpmadd52luq ymm28, ymm17, ymm15
	vpmadd52huq ymm29, ymm17, ymm15
	vpaddq ymm17, ymm7, ymm7
	vpmadd52luq ymm9, ymm7, ymm21
	vpmadd52huq ymm10, ymm7, ymm21
	vpmadd52luq ymm22, ymm7, ymm11
	vpmadd52huq ymm23, ymm7, ymm11
	vpmadd52luq ymm24, ymm17, ymm12
	vpmadd52huq ymm25, ymm17, ymm12
	vpmadd52luq ymm26, ymm7, ymm13
	vpmadd52huq ymm27, ymm7, ymm13
	vpmadd52luq ymm28, ymm17, ymm14
	vpmadd52huq ymm29, ymm17, ymm14
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4832]
	vpmadd52luq ymm9, ymm17, ymm20
	vpmadd52huq ymm10, ymm17, ymm20
	vpmadd52luq ymm22, ymm17, ymm21
	vpmadd52huq ymm23, ymm17, ymm21
	vpmadd52luq ymm24, ymm17, ymm11
	vpmadd52huq ymm25, ymm17, ymm11
	vpmadd52luq ymm26, ymm17, ymm12
	vpmadd52huq ymm27, ymm17, ymm12
	vpmadd52luq ymm28, ymm17, ymm13
	vpmadd52huq ymm29, ymm17, ymm13
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4768]
	vpaddq ymm16, ymm17, ymm17
	vpmadd52luq ymm9, ymm17, ymm19
	vpmadd52huq ymm10, ymm17, ymm19
	vpmadd52luq ymm22, ymm16, ymm20
	vpmadd52huq ymm23, ymm16, ymm20
	vpmadd52luq ymm24, ymm16, ymm21
	vpmadd52huq ymm25, ymm16, ymm21
	vpmadd52luq ymm26, ymm17, ymm11
	vpmadd52huq ymm27, ymm17, ymm11
	vpmadd52luq ymm28, ymm16, ymm12
	vpmadd52huq ymm29, ymm16, ymm12
	vpaddq ymm17, ymm8, ymm8
	vpmadd52luq ymm9, ymm8, ymm18
	vpmadd52huq ymm10, ymm8, ymm18
	vpmadd52luq ymm22, ymm8, ymm19
	vpmadd52huq ymm23, ymm8, ymm19
	vpmadd52luq ymm24, ymm17, ymm20
	vpmadd52huq ymm25, ymm17, ymm20
	vpmadd52luq ymm26, ymm8, ymm21
	vpmadd52huq ymm27, ymm8, ymm21
	vpmadd52luq ymm28, ymm8, ymm11
	vpmadd52huq ymm29, ymm8, ymm11
	vpsllq ymm29, ymm29, 5
	vpaddq ymm0, ymm31, ymm29
	vpsllq ymm31, ymm30, 4
	vmovdqu64 ymm30, YMMWORD PTR [rdi+5152]
	vpaddq ymm1, ymm30, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5120]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm30, YMMWORD PTR [rdi+5088]
	vpaddq ymm2, ymm30, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5056]
	vpsllq ymm31, ymm31, 4
	vmovdqu64 ymm30, YMMWORD PTR [rdi+5024]
	vpaddq ymm3, ymm30, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4992]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm30, YMMWORD PTR [rdi+4960]
	vpaddq ymm4, ymm30, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4928]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm30, YMMWORD PTR [rdi+4896]
	vpaddq ymm5, ymm30, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4864]
	vpsllq ymm31, ymm31, 4
	vpaddq ymm6, ymm9, ymm31
	vpsllq ymm31, ymm10, 5
	vpaddq ymm7, ymm22, ymm31
	vpsllq ymm31, ymm23, 5
	vpaddq ymm8, ymm24, ymm31
	vpsllq ymm31, ymm25, 4
	vpaddq ymm9, ymm26, ymm31
	vpsllq ymm31, ymm27, 5
	vpaddq ymm10, ymm28, ymm31
	ret
	.p2align 6

.globl m_vg_p521_hcomb_sum4_ifma
.p2align 6

m_vg_p521_hcomb_sum4_ifma:
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vpermq ymm22, ymm0, 0
	vpsubq ymm22, ymm22, ymm0
	vpermq ymm11, ymm0, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpermq ymm0, ymm23, 255
	vpternlogq ymm11, ymm0, ymm30, 216
	vpternlogq ymm0, ymm23, ymm29, 216
	vpternlogq ymm0, ymm22, ymm30, 216
	vpermq ymm22, ymm1, 0
	vpsubq ymm22, ymm22, ymm1
	vpermq ymm12, ymm1, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpermq ymm1, ymm23, 255
	vpternlogq ymm12, ymm1, ymm30, 216
	vpternlogq ymm1, ymm23, ymm29, 216
	vpternlogq ymm1, ymm22, ymm30, 216
	vpermq ymm22, ymm2, 0
	vpsubq ymm22, ymm22, ymm2
	vpermq ymm13, ymm2, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpermq ymm2, ymm23, 255
	vpternlogq ymm13, ymm2, ymm30, 216
	vpternlogq ymm2, ymm23, ymm29, 216
	vpternlogq ymm2, ymm22, ymm30, 216
	vpermq ymm22, ymm3, 0
	vpsubq ymm22, ymm22, ymm3
	vpermq ymm14, ymm3, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpermq ymm3, ymm23, 255
	vpternlogq ymm14, ymm3, ymm30, 216
	vpternlogq ymm3, ymm23, ymm29, 216
	vpternlogq ymm3, ymm22, ymm30, 216
	vpermq ymm22, ymm4, 0
	vpsubq ymm22, ymm22, ymm4
	vpermq ymm15, ymm4, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpermq ymm4, ymm23, 255
	vpternlogq ymm15, ymm4, ymm30, 216
	vpternlogq ymm4, ymm23, ymm29, 216
	vpternlogq ymm4, ymm22, ymm30, 216
	vpermq ymm22, ymm5, 0
	vpsubq ymm22, ymm22, ymm5
	vpermq ymm16, ymm5, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpermq ymm5, ymm23, 255
	vpternlogq ymm16, ymm5, ymm30, 216
	vpternlogq ymm5, ymm23, ymm29, 216
	vpternlogq ymm5, ymm22, ymm30, 216
	vpermq ymm22, ymm6, 0
	vpsubq ymm22, ymm22, ymm6
	vpermq ymm17, ymm6, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpermq ymm6, ymm23, 255
	vpternlogq ymm17, ymm6, ymm30, 216
	vpternlogq ymm6, ymm23, ymm29, 216
	vpternlogq ymm6, ymm22, ymm30, 216
	vpermq ymm22, ymm7, 0
	vpsubq ymm22, ymm22, ymm7
	vpermq ymm18, ymm7, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpermq ymm7, ymm23, 255
	vpternlogq ymm18, ymm7, ymm30, 216
	vpternlogq ymm7, ymm23, ymm29, 216
	vpternlogq ymm7, ymm22, ymm30, 216
	vpermq ymm22, ymm8, 0
	vpsubq ymm22, ymm22, ymm8
	vpermq ymm19, ymm8, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpermq ymm8, ymm23, 255
	vpternlogq ymm19, ymm8, ymm30, 216
	vpternlogq ymm8, ymm23, ymm29, 216
	vpternlogq ymm8, ymm22, ymm30, 216
	vpermq ymm22, ymm9, 0
	vpsubq ymm22, ymm22, ymm9
	vpermq ymm20, ymm9, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpermq ymm9, ymm23, 255
	vpternlogq ymm20, ymm9, ymm30, 216
	vpternlogq ymm9, ymm23, ymm29, 216
	vpternlogq ymm9, ymm22, ymm30, 216
	vpermq ymm22, ymm10, 0
	vpsubq ymm22, ymm22, ymm10
	vpermq ymm21, ymm10, 170
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpermq ymm10, ymm23, 255
	vpternlogq ymm21, ymm10, ymm30, 216
	vpternlogq ymm10, ymm23, ymm29, 216
	vpternlogq ymm10, ymm22, ymm30, 216
	ret
	.p2align 6

.globl m_vg_p521_hcomb_sum3_ifma
.p2align 6

m_vg_p521_hcomb_sum3_ifma:
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpermq ymm22, ymm0, 85
	vpermq ymm23, ymm0, 170
	vpermq ymm11, ymm0, 0
	vpsubq ymm22, ymm22, ymm11
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm11, ymm23, ymm29, 216
	vpternlogq ymm0, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vpternlogq ymm0, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3680]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm0, ymm23, ymm31, 216
	vpermq ymm22, ymm1, 85
	vpermq ymm23, ymm1, 170
	vpermq ymm12, ymm1, 0
	vpsubq ymm22, ymm22, ymm12
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm12, ymm23, ymm29, 216
	vpternlogq ymm1, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vpternlogq ymm1, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3712]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm1, ymm23, ymm31, 216
	vpermq ymm22, ymm2, 85
	vpermq ymm23, ymm2, 170
	vpermq ymm13, ymm2, 0
	vpsubq ymm22, ymm22, ymm13
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm13, ymm23, ymm29, 216
	vpternlogq ymm2, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vpternlogq ymm2, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3744]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm2, ymm23, ymm31, 216
	vpermq ymm22, ymm3, 85
	vpermq ymm23, ymm3, 170
	vpermq ymm14, ymm3, 0
	vpsubq ymm22, ymm22, ymm14
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm14, ymm23, ymm29, 216
	vpternlogq ymm3, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vpternlogq ymm3, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3776]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm3, ymm23, ymm31, 216
	vpermq ymm22, ymm4, 85
	vpermq ymm23, ymm4, 170
	vpermq ymm15, ymm4, 0
	vpsubq ymm22, ymm22, ymm15
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm15, ymm23, ymm29, 216
	vpternlogq ymm4, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vpternlogq ymm4, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3808]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm4, ymm23, ymm31, 216
	vpermq ymm22, ymm5, 85
	vpermq ymm23, ymm5, 170
	vpermq ymm16, ymm5, 0
	vpsubq ymm22, ymm22, ymm16
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm16, ymm23, ymm29, 216
	vpternlogq ymm5, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vpternlogq ymm5, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3840]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm5, ymm23, ymm31, 216
	vpermq ymm22, ymm6, 85
	vpermq ymm23, ymm6, 170
	vpermq ymm17, ymm6, 0
	vpsubq ymm22, ymm22, ymm17
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm17, ymm23, ymm29, 216
	vpternlogq ymm6, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vpternlogq ymm6, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3872]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm6, ymm23, ymm31, 216
	vpermq ymm22, ymm7, 85
	vpermq ymm23, ymm7, 170
	vpermq ymm18, ymm7, 0
	vpsubq ymm22, ymm22, ymm18
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm18, ymm23, ymm29, 216
	vpternlogq ymm7, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vpternlogq ymm7, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3904]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm7, ymm23, ymm31, 216
	vpermq ymm22, ymm8, 85
	vpermq ymm23, ymm8, 170
	vpermq ymm19, ymm8, 0
	vpsubq ymm22, ymm22, ymm19
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm19, ymm23, ymm29, 216
	vpternlogq ymm8, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vpternlogq ymm8, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3936]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm8, ymm23, ymm31, 216
	vpermq ymm22, ymm9, 85
	vpermq ymm23, ymm9, 170
	vpermq ymm20, ymm9, 0
	vpsubq ymm22, ymm22, ymm20
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm20, ymm23, ymm29, 216
	vpternlogq ymm9, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vpermq ymm9, ymm9, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vpternlogq ymm9, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3968]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm9, ymm23, ymm31, 216
	vpermq ymm22, ymm10, 85
	vpermq ymm23, ymm10, 170
	vpermq ymm21, ymm10, 0
	vpsubq ymm22, ymm22, ymm21
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm22, ymm22, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm21, ymm23, ymm29, 216
	vpternlogq ymm10, ymm22, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 85
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vpternlogq ymm10, ymm22, ymm30, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4000]
	vpermq ymm23, ymm23, 255
	vpternlogq ymm10, ymm23, ymm31, 216
	ret
	.p2align 6

.globl m_vg_p521_hcomb_sum2_ifma
.p2align 6

m_vg_p521_hcomb_sum2_ifma:
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm22, ymm0, 0
	vpternlogq ymm22, ymm11, ymm30, 216
	vmovdqa64 ymm11, ymm22
	vpermq ymm0, ymm0, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3328]
	vpternlogq ymm0, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4384]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm0, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm22, ymm1, 0
	vpternlogq ymm22, ymm12, ymm30, 216
	vmovdqa64 ymm12, ymm22
	vpermq ymm1, ymm1, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3360]
	vpternlogq ymm1, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4416]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm1, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm22, ymm2, 0
	vpternlogq ymm22, ymm13, ymm30, 216
	vmovdqa64 ymm13, ymm22
	vpermq ymm2, ymm2, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3392]
	vpternlogq ymm2, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4448]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm2, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm22, ymm3, 0
	vpternlogq ymm22, ymm14, ymm30, 216
	vmovdqa64 ymm14, ymm22
	vpermq ymm3, ymm3, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3424]
	vpternlogq ymm3, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4480]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm3, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm22, ymm4, 0
	vpternlogq ymm22, ymm15, ymm30, 216
	vmovdqa64 ymm15, ymm22
	vpermq ymm4, ymm4, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3456]
	vpternlogq ymm4, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4512]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm4, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm22, ymm5, 0
	vpternlogq ymm22, ymm16, ymm30, 216
	vmovdqa64 ymm16, ymm22
	vpermq ymm5, ymm5, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3488]
	vpternlogq ymm5, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4544]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm5, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm22, ymm6, 0
	vpternlogq ymm22, ymm17, ymm30, 216
	vmovdqa64 ymm17, ymm22
	vpermq ymm6, ymm6, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3520]
	vpternlogq ymm6, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4576]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm6, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm22, ymm7, 0
	vpternlogq ymm22, ymm18, ymm30, 216
	vmovdqa64 ymm18, ymm22
	vpermq ymm7, ymm7, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3552]
	vpternlogq ymm7, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4608]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm7, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm22, ymm8, 0
	vpternlogq ymm22, ymm19, ymm30, 216
	vmovdqa64 ymm19, ymm22
	vpermq ymm8, ymm8, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3584]
	vpternlogq ymm8, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4640]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm8, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm22, ymm9, 0
	vpternlogq ymm22, ymm20, ymm30, 216
	vmovdqa64 ymm20, ymm22
	vpermq ymm9, ymm9, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3616]
	vpternlogq ymm9, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4672]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm9, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vpermq ymm22, ymm10, 0
	vpternlogq ymm22, ymm21, ymm30, 216
	vmovdqa64 ymm21, ymm22
	vpermq ymm10, ymm10, 149
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3648]
	vpternlogq ymm10, ymm22, ymm29, 216
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4704]
	vpermq ymm23, ymm23, 0
	vpternlogq ymm10, ymm23, ymm31, 216
	ret
	.p2align 6

.globl m_vg_p521_hcomb_sum1_ifma
.p2align 6

m_vg_p521_hcomb_sum1_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpermq ymm22, ymm0, 238
	vpsubq ymm0, ymm22, ymm0
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm11, ymm0
	vpternlogq ymm11, ymm23, ymm31, 216
	vpternlogq ymm0, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpermq ymm22, ymm1, 238
	vpsubq ymm1, ymm22, ymm1
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm12, ymm1
	vpternlogq ymm12, ymm23, ymm31, 216
	vpternlogq ymm1, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpermq ymm22, ymm2, 238
	vpsubq ymm2, ymm22, ymm2
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm13, ymm2
	vpternlogq ymm13, ymm23, ymm31, 216
	vpternlogq ymm2, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpermq ymm22, ymm3, 238
	vpsubq ymm3, ymm22, ymm3
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm14, ymm3
	vpternlogq ymm14, ymm23, ymm31, 216
	vpternlogq ymm3, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpermq ymm22, ymm4, 238
	vpsubq ymm4, ymm22, ymm4
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm15, ymm4
	vpternlogq ymm15, ymm23, ymm31, 216
	vpternlogq ymm4, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpermq ymm22, ymm5, 238
	vpsubq ymm5, ymm22, ymm5
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm16, ymm5
	vpternlogq ymm16, ymm23, ymm31, 216
	vpternlogq ymm5, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpermq ymm22, ymm6, 238
	vpsubq ymm6, ymm22, ymm6
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm17, ymm6
	vpternlogq ymm17, ymm23, ymm31, 216
	vpternlogq ymm6, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpermq ymm22, ymm7, 238
	vpsubq ymm7, ymm22, ymm7
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm18, ymm7
	vpternlogq ymm18, ymm23, ymm31, 216
	vpternlogq ymm7, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpermq ymm22, ymm8, 238
	vpsubq ymm8, ymm22, ymm8
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm19, ymm8
	vpternlogq ymm19, ymm23, ymm31, 216
	vpternlogq ymm8, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpermq ymm22, ymm9, 238
	vpsubq ymm9, ymm22, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm20, ymm9
	vpternlogq ymm20, ymm23, ymm31, 216
	vpternlogq ymm9, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vpermq ymm22, ymm10, 238
	vpsubq ymm10, ymm22, ymm10
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm21, ymm10
	vpternlogq ymm21, ymm23, ymm31, 216
	vpternlogq ymm10, ymm22, ymm31, 216
	ret
	.p2align 6

.globl m_vg_p521_hcomb_sum0_ifma
.p2align 6

m_vg_p521_hcomb_sum0_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpermq ymm11, ymm22, 68
	vpermq ymm23, ymm0, 68
	vpternlogq ymm11, ymm23, ymm31, 216
	vpermq ymm0, ymm0, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm0, ymm22, ymm31, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpermq ymm12, ymm22, 68
	vpermq ymm23, ymm1, 68
	vpternlogq ymm12, ymm23, ymm31, 216
	vpermq ymm1, ymm1, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm1, ymm22, ymm31, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpermq ymm13, ymm22, 68
	vpermq ymm23, ymm2, 68
	vpternlogq ymm13, ymm23, ymm31, 216
	vpermq ymm2, ymm2, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm2, ymm22, ymm31, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpermq ymm14, ymm22, 68
	vpermq ymm23, ymm3, 68
	vpternlogq ymm14, ymm23, ymm31, 216
	vpermq ymm3, ymm3, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm3, ymm22, ymm31, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpermq ymm15, ymm22, 68
	vpermq ymm23, ymm4, 68
	vpternlogq ymm15, ymm23, ymm31, 216
	vpermq ymm4, ymm4, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm4, ymm22, ymm31, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpermq ymm16, ymm22, 68
	vpermq ymm23, ymm5, 68
	vpternlogq ymm16, ymm23, ymm31, 216
	vpermq ymm5, ymm5, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm5, ymm22, ymm31, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpermq ymm17, ymm22, 68
	vpermq ymm23, ymm6, 68
	vpternlogq ymm17, ymm23, ymm31, 216
	vpermq ymm6, ymm6, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm6, ymm22, ymm31, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpermq ymm18, ymm22, 68
	vpermq ymm23, ymm7, 68
	vpternlogq ymm18, ymm23, ymm31, 216
	vpermq ymm7, ymm7, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm7, ymm22, ymm31, 216
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpermq ymm19, ymm22, 68
	vpermq ymm23, ymm8, 68
	vpternlogq ymm19, ymm23, ymm31, 216
	vpermq ymm8, ymm8, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm8, ymm22, ymm31, 216
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpermq ymm20, ymm22, 68
	vpermq ymm23, ymm9, 68
	vpternlogq ymm20, ymm23, ymm31, 216
	vpermq ymm9, ymm9, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm9, ymm22, ymm31, 216
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpermq ymm21, ymm22, 68
	vpermq ymm23, ymm10, 68
	vpternlogq ymm21, ymm23, ymm31, 216
	vpermq ymm10, ymm10, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm10, ymm22, ymm31, 216
	ret
	.p2align 6

.globl m_vg_p521_hcomb_dw4_ifma
.p2align 6

m_vg_p521_hcomb_dw4_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm0, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm1, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm2, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm3, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm4, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm5, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm6, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm7, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm8, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm9, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm10, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm22
	ret
	.p2align 6

.globl m_vg_p521_hcomb_dw3_ifma
.p2align 6

m_vg_p521_hcomb_dw3_ifma:
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+152]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm0, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm0, ymm24, ymm30, 216
	vpternlogq ymm0, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 0
	vmovdqa64 ymm11, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm1, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm1, ymm24, ymm30, 216
	vpternlogq ymm1, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 0
	vmovdqa64 ymm12, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm2, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm2, ymm24, ymm30, 216
	vpternlogq ymm2, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 0
	vmovdqa64 ymm13, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm3, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm3, ymm24, ymm30, 216
	vpternlogq ymm3, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 0
	vmovdqa64 ymm14, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm4, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm4, ymm24, ymm30, 216
	vpternlogq ymm4, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 0
	vmovdqa64 ymm15, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm5, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm5, ymm24, ymm30, 216
	vpternlogq ymm5, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 0
	vmovdqa64 ymm16, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm6, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm6, ymm24, ymm30, 216
	vpternlogq ymm6, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 0
	vmovdqa64 ymm17, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm7, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm7, ymm24, ymm30, 216
	vpternlogq ymm7, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 0
	vmovdqa64 ymm18, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm8, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm8, ymm24, ymm30, 216
	vpternlogq ymm8, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 0
	vmovdqa64 ymm19, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm9, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm9, ymm24, ymm30, 216
	vpternlogq ymm9, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vpermq ymm9, ymm9, 0
	vmovdqa64 ymm20, ymm25
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vpermq ymm26, ymm22, 255
	vpermq ymm22, ymm22, 85
	vpermq ymm23, ymm10, 0
	vpaddq ymm24, ymm22, ymm22
	vpsubq ymm24, ymm23, ymm24
	vpsubq ymm25, ymm22, ymm24
	vpternlogq ymm10, ymm24, ymm30, 216
	vpternlogq ymm10, ymm26, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 0
	vmovdqa64 ymm21, ymm25
	ret
	.p2align 6

.globl m_vg_p521_hcomb_dw2_ifma
.p2align 6

m_vg_p521_hcomb_dw2_ifma:
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+168]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpaddq ymm23, ymm0, ymm0
	vpaddq ymm23, ymm23, ymm0
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm23
	vpermq ymm0, ymm0, 170
	vpternlogq ymm0, ymm23, ymm29, 216
	vmovdqa64 ymm11, ymm23
	vpternlogq ymm11, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpaddq ymm23, ymm1, ymm1
	vpaddq ymm23, ymm23, ymm1
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm23
	vpermq ymm1, ymm1, 170
	vpternlogq ymm1, ymm23, ymm29, 216
	vmovdqa64 ymm12, ymm23
	vpternlogq ymm12, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpaddq ymm23, ymm2, ymm2
	vpaddq ymm23, ymm23, ymm2
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm23
	vpermq ymm2, ymm2, 170
	vpternlogq ymm2, ymm23, ymm29, 216
	vmovdqa64 ymm13, ymm23
	vpternlogq ymm13, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpaddq ymm23, ymm3, ymm3
	vpaddq ymm23, ymm23, ymm3
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm23
	vpermq ymm3, ymm3, 170
	vpternlogq ymm3, ymm23, ymm29, 216
	vmovdqa64 ymm14, ymm23
	vpternlogq ymm14, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpaddq ymm23, ymm4, ymm4
	vpaddq ymm23, ymm23, ymm4
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm23
	vpermq ymm4, ymm4, 170
	vpternlogq ymm4, ymm23, ymm29, 216
	vmovdqa64 ymm15, ymm23
	vpternlogq ymm15, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpaddq ymm23, ymm5, ymm5
	vpaddq ymm23, ymm23, ymm5
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm23
	vpermq ymm5, ymm5, 170
	vpternlogq ymm5, ymm23, ymm29, 216
	vmovdqa64 ymm16, ymm23
	vpternlogq ymm16, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpaddq ymm23, ymm6, ymm6
	vpaddq ymm23, ymm23, ymm6
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm23
	vpermq ymm6, ymm6, 170
	vpternlogq ymm6, ymm23, ymm29, 216
	vmovdqa64 ymm17, ymm23
	vpternlogq ymm17, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpaddq ymm23, ymm7, ymm7
	vpaddq ymm23, ymm23, ymm7
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm23
	vpermq ymm7, ymm7, 170
	vpternlogq ymm7, ymm23, ymm29, 216
	vmovdqa64 ymm18, ymm23
	vpternlogq ymm18, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpaddq ymm23, ymm8, ymm8
	vpaddq ymm23, ymm23, ymm8
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm23
	vpermq ymm8, ymm8, 170
	vpternlogq ymm8, ymm23, ymm29, 216
	vmovdqa64 ymm19, ymm23
	vpternlogq ymm19, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpaddq ymm23, ymm9, ymm9
	vpaddq ymm23, ymm23, ymm9
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm23
	vpermq ymm9, ymm9, 170
	vpternlogq ymm9, ymm23, ymm29, 216
	vmovdqa64 ymm20, ymm23
	vpternlogq ymm20, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpaddq ymm23, ymm10, ymm10
	vpaddq ymm23, ymm23, ymm10
	vpermq ymm23, ymm23, 0
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm23
	vpermq ymm10, ymm10, 170
	vpternlogq ymm10, ymm23, ymm29, 216
	vmovdqa64 ymm21, ymm23
	vpternlogq ymm21, ymm22, ymm30, 216
	ret
	.p2align 6

.globl m_vg_p521_hcomb_dw1_ifma
.p2align 6

m_vg_p521_hcomb_dw1_ifma:
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+128]
	vmovdqu64 ymm31, YMMWORD PTR [r10+152]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm0, 0
	vpermq ymm11, ymm0, 85
	vpermq ymm0, ymm22, 255
	vpsubq ymm24, ymm0, ymm23
	vpaddq ymm23, ymm0, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm0, ymm24, ymm29, 216
	vpternlogq ymm0, ymm25, ymm30, 216
	vpternlogq ymm0, ymm11, ymm31, 216
	vpternlogq ymm11, ymm23, ymm29, 216
	vpternlogq ymm11, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm1, 0
	vpermq ymm12, ymm1, 85
	vpermq ymm1, ymm22, 255
	vpsubq ymm24, ymm1, ymm23
	vpaddq ymm23, ymm1, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm1, ymm24, ymm29, 216
	vpternlogq ymm1, ymm25, ymm30, 216
	vpternlogq ymm1, ymm12, ymm31, 216
	vpternlogq ymm12, ymm23, ymm29, 216
	vpternlogq ymm12, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm2, 0
	vpermq ymm13, ymm2, 85
	vpermq ymm2, ymm22, 255
	vpsubq ymm24, ymm2, ymm23
	vpaddq ymm23, ymm2, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm2, ymm24, ymm29, 216
	vpternlogq ymm2, ymm25, ymm30, 216
	vpternlogq ymm2, ymm13, ymm31, 216
	vpternlogq ymm13, ymm23, ymm29, 216
	vpternlogq ymm13, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm3, 0
	vpermq ymm14, ymm3, 85
	vpermq ymm3, ymm22, 255
	vpsubq ymm24, ymm3, ymm23
	vpaddq ymm23, ymm3, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm3, ymm24, ymm29, 216
	vpternlogq ymm3, ymm25, ymm30, 216
	vpternlogq ymm3, ymm14, ymm31, 216
	vpternlogq ymm14, ymm23, ymm29, 216
	vpternlogq ymm14, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm4, 0
	vpermq ymm15, ymm4, 85
	vpermq ymm4, ymm22, 255
	vpsubq ymm24, ymm4, ymm23
	vpaddq ymm23, ymm4, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm4, ymm24, ymm29, 216
	vpternlogq ymm4, ymm25, ymm30, 216
	vpternlogq ymm4, ymm15, ymm31, 216
	vpternlogq ymm15, ymm23, ymm29, 216
	vpternlogq ymm15, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm5, 0
	vpermq ymm16, ymm5, 85
	vpermq ymm5, ymm22, 255
	vpsubq ymm24, ymm5, ymm23
	vpaddq ymm23, ymm5, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm5, ymm24, ymm29, 216
	vpternlogq ymm5, ymm25, ymm30, 216
	vpternlogq ymm5, ymm16, ymm31, 216
	vpternlogq ymm16, ymm23, ymm29, 216
	vpternlogq ymm16, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm6, 0
	vpermq ymm17, ymm6, 85
	vpermq ymm6, ymm22, 255
	vpsubq ymm24, ymm6, ymm23
	vpaddq ymm23, ymm6, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm6, ymm24, ymm29, 216
	vpternlogq ymm6, ymm25, ymm30, 216
	vpternlogq ymm6, ymm17, ymm31, 216
	vpternlogq ymm17, ymm23, ymm29, 216
	vpternlogq ymm17, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm7, 0
	vpermq ymm18, ymm7, 85
	vpermq ymm7, ymm22, 255
	vpsubq ymm24, ymm7, ymm23
	vpaddq ymm23, ymm7, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm7, ymm24, ymm29, 216
	vpternlogq ymm7, ymm25, ymm30, 216
	vpternlogq ymm7, ymm18, ymm31, 216
	vpternlogq ymm18, ymm23, ymm29, 216
	vpternlogq ymm18, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm8, 0
	vpermq ymm19, ymm8, 85
	vpermq ymm8, ymm22, 255
	vpsubq ymm24, ymm8, ymm23
	vpaddq ymm23, ymm8, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm8, ymm24, ymm29, 216
	vpternlogq ymm8, ymm25, ymm30, 216
	vpternlogq ymm8, ymm19, ymm31, 216
	vpternlogq ymm19, ymm23, ymm29, 216
	vpternlogq ymm19, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm9, 0
	vpermq ymm20, ymm9, 85
	vpermq ymm9, ymm22, 255
	vpsubq ymm24, ymm9, ymm23
	vpaddq ymm23, ymm9, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm9, ymm24, ymm29, 216
	vpternlogq ymm9, ymm25, ymm30, 216
	vpternlogq ymm9, ymm20, ymm31, 216
	vpternlogq ymm20, ymm23, ymm29, 216
	vpternlogq ymm20, ymm26, ymm31, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm10, 0
	vpermq ymm21, ymm10, 85
	vpermq ymm10, ymm22, 255
	vpsubq ymm24, ymm10, ymm23
	vpaddq ymm23, ymm10, ymm23
	vpaddq ymm25, ymm22, ymm22
	vpermq ymm26, ymm22, 0
	vpternlogq ymm10, ymm24, ymm29, 216
	vpternlogq ymm10, ymm25, ymm30, 216
	vpternlogq ymm10, ymm21, ymm31, 216
	vpternlogq ymm21, ymm23, ymm29, 216
	vpternlogq ymm21, ymm26, ymm31, 216
	ret
	.p2align 6

.globl m_vg_p521_hcomb_dw0_ifma
.p2align 6

m_vg_p521_hcomb_dw0_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10+136]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4032]
	vpaddq ymm22, ymm0, ymm0
	vpermq ymm22, ymm22, 170
	vpternlogq ymm0, ymm22, ymm31, 216
	vpternlogq ymm11, ymm22, ymm31, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+4064]
	vpaddq ymm22, ymm1, ymm1
	vpermq ymm22, ymm22, 170
	vpternlogq ymm1, ymm22, ymm31, 216
	vpternlogq ymm12, ymm22, ymm31, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4096]
	vpaddq ymm22, ymm2, ymm2
	vpermq ymm22, ymm22, 170
	vpternlogq ymm2, ymm22, ymm31, 216
	vpternlogq ymm13, ymm22, ymm31, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+4128]
	vpaddq ymm22, ymm3, ymm3
	vpermq ymm22, ymm22, 170
	vpternlogq ymm3, ymm22, ymm31, 216
	vpternlogq ymm14, ymm22, ymm31, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+4160]
	vpaddq ymm22, ymm4, ymm4
	vpermq ymm22, ymm22, 170
	vpternlogq ymm4, ymm22, ymm31, 216
	vpternlogq ymm15, ymm22, ymm31, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+4192]
	vpaddq ymm22, ymm5, ymm5
	vpermq ymm22, ymm22, 170
	vpternlogq ymm5, ymm22, ymm31, 216
	vpternlogq ymm16, ymm22, ymm31, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4224]
	vpaddq ymm22, ymm6, ymm6
	vpermq ymm22, ymm22, 170
	vpternlogq ymm6, ymm22, ymm31, 216
	vpternlogq ymm17, ymm22, ymm31, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+4256]
	vpaddq ymm22, ymm7, ymm7
	vpermq ymm22, ymm22, 170
	vpternlogq ymm7, ymm22, ymm31, 216
	vpternlogq ymm18, ymm22, ymm31, 216
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4288]
	vpaddq ymm22, ymm8, ymm8
	vpermq ymm22, ymm22, 170
	vpternlogq ymm8, ymm22, ymm31, 216
	vpternlogq ymm19, ymm22, ymm31, 216
	vmovdqu64 ymm9, YMMWORD PTR [rdi+4320]
	vpaddq ymm22, ymm9, ymm9
	vpermq ymm22, ymm22, 170
	vpternlogq ymm9, ymm22, ymm31, 216
	vpternlogq ymm20, ymm22, ymm31, 216
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4352]
	vpaddq ymm22, ymm10, ymm10
	vpermq ymm22, ymm22, 170
	vpternlogq ymm10, ymm22, ymm31, 216
	vpternlogq ymm21, ymm22, ymm31, 216
	ret
	.p2align 6

.globl m_vg_p521_hcomb_hsum0_ifma
.p2align 6

m_vg_p521_hcomb_hsum0_ifma:
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vextracti64x4 YMMWORD PTR [rdi+4032], zmm0, 1
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vextracti64x4 YMMWORD PTR [rdi+4064], zmm1, 1
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vextracti64x4 YMMWORD PTR [rdi+4096], zmm2, 1
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vextracti64x4 YMMWORD PTR [rdi+4128], zmm3, 1
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vextracti64x4 YMMWORD PTR [rdi+4160], zmm4, 1
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vextracti64x4 YMMWORD PTR [rdi+4192], zmm5, 1
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vextracti64x4 YMMWORD PTR [rdi+4224], zmm6, 1
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vextracti64x4 YMMWORD PTR [rdi+4256], zmm7, 1
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vextracti64x4 YMMWORD PTR [rdi+4288], zmm8, 1
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vextracti64x4 YMMWORD PTR [rdi+4320], zmm9, 1
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vextracti64x4 YMMWORD PTR [rdi+4352], zmm10, 1
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	ret
	.p2align 6

.globl m_vg_p521_hcomb_madd4_ifma
.p2align 6

m_vg_p521_hcomb_madd4_ifma:
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+240]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm0, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm0, 255
	vpsubq zmm24, zmm0, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4032]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm23
	vpternlogq zmm22, zmm0, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm1, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm1, 255
	vpsubq zmm24, zmm1, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4096]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm23
	vpternlogq zmm22, zmm1, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm2, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm2, 255
	vpsubq zmm24, zmm2, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4160]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm23
	vpternlogq zmm22, zmm2, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm3, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm3, 255
	vpsubq zmm24, zmm3, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4224]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm23
	vpternlogq zmm22, zmm3, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm4, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm4, 255
	vpsubq zmm24, zmm4, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4288]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm23
	vpternlogq zmm22, zmm4, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm5, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm5, 255
	vpsubq zmm24, zmm5, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4352]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm23
	vpternlogq zmm22, zmm5, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm6, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm6, 255
	vpsubq zmm24, zmm6, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4416]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm23
	vpternlogq zmm22, zmm6, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm7, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm7, 255
	vpsubq zmm24, zmm7, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm23
	vpternlogq zmm22, zmm7, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm8, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm8, 255
	vpsubq zmm24, zmm8, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm23
	vpternlogq zmm22, zmm8, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm9, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm9, 255
	vpsubq zmm24, zmm9, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm23
	vpternlogq zmm22, zmm9, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm10, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm10, 255
	vpsubq zmm24, zmm10, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm23
	vpternlogq zmm22, zmm10, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	ret
	.p2align 6

.globl m_vg_p521_mul8_ifma
.p2align 6

m_vg_p521_mul8_ifma:
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10]
	vpaddq zmm31, zmm0, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+32]
	vpaddq zmm30, zmm1, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10]
	vpaddq zmm29, zmm2, zmm29
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+32]
	vpaddq zmm28, zmm3, zmm28
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10]
	vpaddq zmm27, zmm4, zmm27
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10]
	vpaddq zmm26, zmm5, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+32]
	vpaddq zmm25, zmm6, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10]
	vpaddq zmm24, zmm7, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10]
	vpaddq zmm23, zmm8, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+32]
	vpaddq zmm22, zmm9, zmm22
	vbroadcasti64x4 zmm9, YMMWORD PTR [r10]
	vpaddq zmm9, zmm10, zmm9
	vbroadcasti64x4 zmm10, YMMWORD PTR [r10+96]
	vpandq zmm10, zmm31, zmm10
	vbroadcasti64x4 zmm8, YMMWORD PTR [r10+64]
	vpandq zmm8, zmm30, zmm8
	vbroadcasti64x4 zmm7, YMMWORD PTR [r10+96]
	vpandq zmm7, zmm29, zmm7
	vbroadcasti64x4 zmm6, YMMWORD PTR [r10+64]
	vpandq zmm6, zmm28, zmm6
	vbroadcasti64x4 zmm5, YMMWORD PTR [r10+64]
	vpandq zmm5, zmm27, zmm5
	vbroadcasti64x4 zmm4, YMMWORD PTR [r10+96]
	vpandq zmm4, zmm26, zmm4
	vbroadcasti64x4 zmm3, YMMWORD PTR [r10+64]
	vpandq zmm3, zmm25, zmm3
	vbroadcasti64x4 zmm2, YMMWORD PTR [r10+64]
	vpandq zmm2, zmm24, zmm2
	vbroadcasti64x4 zmm1, YMMWORD PTR [r10+96]
	vpandq zmm1, zmm23, zmm1
	vbroadcasti64x4 zmm0, YMMWORD PTR [r10+64]
	vpandq zmm0, zmm22, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+6144], zmm21
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+64]
	vpandq zmm21, zmm9, zmm21
	vpsrlq zmm31, zmm31, 48
	vpsrlq zmm30, zmm30, 47
	vpsrlq zmm29, zmm29, 48
	vpsrlq zmm28, zmm28, 47
	vpsrlq zmm27, zmm27, 47
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 47
	vpsrlq zmm24, zmm24, 47
	vpsrlq zmm23, zmm23, 48
	vpsrlq zmm22, zmm22, 47
	vpsrlq zmm9, zmm9, 47
	vpaddq zmm10, zmm10, zmm9
	vpaddq zmm31, zmm8, zmm31
	vpaddq zmm30, zmm7, zmm30
	vpaddq zmm29, zmm6, zmm29
	vpaddq zmm28, zmm5, zmm28
	vpaddq zmm5, zmm4, zmm27
	vpaddq zmm6, zmm3, zmm26
	vpaddq zmm7, zmm2, zmm25
	vpaddq zmm8, zmm1, zmm24
	vpaddq zmm9, zmm0, zmm23
	vpaddq zmm27, zmm21, zmm22
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10]
	vpaddq zmm26, zmm11, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+32]
	vpaddq zmm25, zmm12, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10]
	vpaddq zmm24, zmm13, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+32]
	vpaddq zmm23, zmm14, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10]
	vpaddq zmm22, zmm15, zmm22
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10]
	vpaddq zmm21, zmm16, zmm21
	vbroadcasti64x4 zmm16, YMMWORD PTR [r10+32]
	vpaddq zmm16, zmm17, zmm16
	vbroadcasti64x4 zmm17, YMMWORD PTR [r10]
	vpaddq zmm17, zmm18, zmm17
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10]
	vpaddq zmm18, zmm19, zmm18
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+32]
	vpaddq zmm19, zmm20, zmm19
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+6144]
	vbroadcasti64x4 zmm15, YMMWORD PTR [r10]
	vpaddq zmm15, zmm20, zmm15
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+96]
	vpandq zmm20, zmm26, zmm20
	vbroadcasti64x4 zmm14, YMMWORD PTR [r10+64]
	vpandq zmm14, zmm25, zmm14
	vbroadcasti64x4 zmm13, YMMWORD PTR [r10+96]
	vpandq zmm13, zmm24, zmm13
	vbroadcasti64x4 zmm12, YMMWORD PTR [r10+64]
	vpandq zmm12, zmm23, zmm12
	vbroadcasti64x4 zmm11, YMMWORD PTR [r10+64]
	vpandq zmm11, zmm22, zmm11
	vbroadcasti64x4 zmm4, YMMWORD PTR [r10+96]
	vpandq zmm4, zmm21, zmm4
	vbroadcasti64x4 zmm3, YMMWORD PTR [r10+64]
	vpandq zmm3, zmm16, zmm3
	vbroadcasti64x4 zmm2, YMMWORD PTR [r10+64]
	vpandq zmm2, zmm17, zmm2
	vbroadcasti64x4 zmm1, YMMWORD PTR [r10+96]
	vpandq zmm1, zmm18, zmm1
	vbroadcasti64x4 zmm0, YMMWORD PTR [r10+64]
	vpandq zmm0, zmm19, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm27
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+64]
	vpandq zmm27, zmm15, zmm27
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 47
	vpsrlq zmm24, zmm24, 48
	vpsrlq zmm23, zmm23, 47
	vpsrlq zmm22, zmm22, 47
	vpsrlq zmm21, zmm21, 48
	vpsrlq zmm16, zmm16, 47
	vpsrlq zmm17, zmm17, 47
	vpsrlq zmm18, zmm18, 48
	vpsrlq zmm19, zmm19, 47
	vpsrlq zmm15, zmm15, 47
	vpaddq zmm20, zmm20, zmm15
	vpaddq zmm26, zmm14, zmm26
	vpaddq zmm13, zmm13, zmm25
	vpaddq zmm14, zmm12, zmm24
	vpaddq zmm15, zmm11, zmm23
	vpaddq zmm25, zmm4, zmm22
	vpaddq zmm24, zmm3, zmm21
	vpaddq zmm23, zmm2, zmm16
	vpaddq zmm22, zmm1, zmm17
	vpaddq zmm21, zmm0, zmm18
	vpaddq zmm27, zmm27, zmm19
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+6208]
	vmovdqa64 zmm0, zmm10
	vmovdqa64 zmm1, zmm31
	vmovdqa64 zmm2, zmm30
	vmovdqa64 zmm3, zmm29
	vmovdqa64 zmm4, zmm28
	vmovdqa64 zmm10, zmm19
	vmovdqa64 zmm11, zmm20
	vmovdqa64 zmm12, zmm26
	vmovdqa64 zmm16, zmm25
	vmovdqa64 zmm17, zmm24
	vmovdqa64 zmm18, zmm23
	vmovdqa64 zmm19, zmm22
	vmovdqa64 zmm20, zmm21
	vmovdqa64 zmm21, zmm27
	vpxorq zmm31, zmm31, zmm31
	vpmadd52luq zmm31, zmm0, zmm11
	vpxorq zmm30, zmm30, zmm30
	vpmadd52huq zmm30, zmm0, zmm11
	vpxorq zmm29, zmm29, zmm29
	vpmadd52luq zmm29, zmm0, zmm12
	vpxorq zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm0, zmm12
	vpxorq zmm27, zmm27, zmm27
	vpmadd52luq zmm27, zmm0, zmm13
	vpxorq zmm26, zmm26, zmm26
	vpmadd52huq zmm26, zmm0, zmm13
	vpxorq zmm25, zmm25, zmm25
	vpmadd52luq zmm25, zmm0, zmm14
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm0, zmm14
	vpxorq zmm23, zmm23, zmm23
	vpmadd52luq zmm23, zmm0, zmm15
	vpxorq zmm22, zmm22, zmm22
	vpmadd52huq zmm22, zmm0, zmm15
	vmovdqu64 ZMMWORD PTR [rdi+6144], zmm10
	vpxorq zmm10, zmm10, zmm10
	vpmadd52luq zmm10, zmm0, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm9
	vpxorq zmm9, zmm9, zmm9
	vpmadd52huq zmm9, zmm0, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+6272], zmm0
	vpaddq zmm0, zmm1, zmm1
	vpmadd52luq zmm31, zmm0, zmm21
	vpmadd52huq zmm30, zmm0, zmm21
	vpmadd52luq zmm29, zmm1, zmm11
	vpmadd52huq zmm28, zmm1, zmm11
	vpmadd52luq zmm27, zmm0, zmm12
	vpmadd52huq zmm26, zmm0, zmm12
	vpmadd52luq zmm25, zmm1, zmm13
	vpmadd52huq zmm24, zmm1, zmm13
	vpmadd52luq zmm23, zmm0, zmm14
	vpmadd52huq zmm22, zmm0, zmm14
	vpmadd52luq zmm10, zmm0, zmm15
	vpmadd52huq zmm9, zmm0, zmm15
	vpaddq zmm0, zmm2, zmm2
	vpmadd52luq zmm31, zmm0, zmm20
	vpmadd52huq zmm30, zmm0, zmm20
	vpmadd52luq zmm29, zmm2, zmm21
	vpmadd52huq zmm28, zmm2, zmm21
	vpmadd52luq zmm27, zmm2, zmm11
	vpmadd52huq zmm26, zmm2, zmm11
	vpmadd52luq zmm25, zmm2, zmm12
	vpmadd52huq zmm24, zmm2, zmm12
	vpmadd52luq zmm23, zmm2, zmm13
	vpmadd52huq zmm22, zmm2, zmm13
	vpmadd52luq zmm10, zmm0, zmm14
	vpmadd52huq zmm9, zmm0, zmm14
	vpaddq zmm0, zmm3, zmm3
	vpmadd52luq zmm31, zmm0, zmm19
	vpmadd52huq zmm30, zmm0, zmm19
	vpmadd52luq zmm29, zmm0, zmm20
	vpmadd52huq zmm28, zmm0, zmm20
	vpmadd52luq zmm27, zmm0, zmm21
	vpmadd52huq zmm26, zmm0, zmm21
	vpmadd52luq zmm25, zmm3, zmm11
	vpmadd52huq zmm24, zmm3, zmm11
	vpmadd52luq zmm23, zmm0, zmm12
	vpmadd52huq zmm22, zmm0, zmm12
	vpmadd52luq zmm10, zmm0, zmm13
	vpmadd52huq zmm9, zmm0, zmm13
	vpaddq zmm0, zmm4, zmm4
	vpmadd52luq zmm31, zmm0, zmm18
	vpmadd52huq zmm30, zmm0, zmm18
	vpmadd52luq zmm29, zmm4, zmm19
	vpmadd52huq zmm28, zmm4, zmm19
	vpmadd52luq zmm27, zmm0, zmm20
	vpmadd52huq zmm26, zmm0, zmm20
	vpmadd52luq zmm25, zmm4, zmm21
	vpmadd52huq zmm24, zmm4, zmm21
	vpmadd52luq zmm23, zmm4, zmm11
	vpmadd52huq zmm22, zmm4, zmm11
	vpmadd52luq zmm10, zmm0, zmm12
	vpmadd52huq zmm9, zmm0, zmm12
	vpaddq zmm0, zmm5, zmm5
	vpmadd52luq zmm31, zmm0, zmm17
	vpmadd52huq zmm30, zmm0, zmm17
	vpmadd52luq zmm29, zmm5, zmm18
	vpmadd52huq zmm28, zmm5, zmm18
	vpmadd52luq zmm27, zmm5, zmm19
	vpmadd52huq zmm26, zmm5, zmm19
	vpmadd52luq zmm25, zmm5, zmm20
	vpmadd52huq zmm24, zmm5, zmm20
	vpmadd52luq zmm23, zmm5, zmm21
	vpmadd52huq zmm22, zmm5, zmm21
	vpmadd52luq zmm10, zmm5, zmm11
	vpmadd52huq zmm9, zmm5, zmm11
	vpaddq zmm0, zmm6, zmm6
	vpmadd52luq zmm31, zmm0, zmm16
	vpmadd52huq zmm30, zmm0, zmm16
	vpmadd52luq zmm29, zmm0, zmm17
	vpmadd52huq zmm28, zmm0, zmm17
	vpmadd52luq zmm27, zmm0, zmm18
	vpmadd52huq zmm26, zmm0, zmm18
	vpmadd52luq zmm25, zmm6, zmm19
	vpmadd52huq zmm24, zmm6, zmm19
	vpmadd52luq zmm23, zmm0, zmm20
	vpmadd52huq zmm22, zmm0, zmm20
	vpmadd52luq zmm10, zmm0, zmm21
	vpmadd52huq zmm9, zmm0, zmm21
	vpaddq zmm0, zmm7, zmm7
	vpmadd52luq zmm31, zmm0, zmm15
	vpmadd52huq zmm30, zmm0, zmm15
	vpmadd52luq zmm29, zmm7, zmm16
	vpmadd52huq zmm28, zmm7, zmm16
	vpmadd52luq zmm27, zmm0, zmm17
	vpmadd52huq zmm26, zmm0, zmm17
	vpmadd52luq zmm25, zmm7, zmm18
	vpmadd52huq zmm24, zmm7, zmm18
	vpmadd52luq zmm23, zmm7, zmm19
	vpmadd52huq zmm22, zmm7, zmm19
	vpmadd52luq zmm10, zmm0, zmm20
	vpmadd52huq zmm9, zmm0, zmm20
	vpaddq zmm0, zmm8, zmm8
	vpmadd52luq zmm31, zmm0, zmm14
	vpmadd52huq zmm30, zmm0, zmm14
	vpmadd52luq zmm29, zmm8, zmm15
	vpmadd52huq zmm28, zmm8, zmm15
	vpmadd52luq zmm27, zmm8, zmm16
	vpmadd52huq zmm26, zmm8, zmm16
	vpmadd52luq zmm25, zmm8, zmm17
	vpmadd52huq zmm24, zmm8, zmm17
	vpmadd52luq zmm23, zmm8, zmm18
	vpmadd52huq zmm22, zmm8, zmm18
	vpmadd52luq zmm10, zmm8, zmm19
	vpmadd52huq zmm9, zmm8, zmm19
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+6208]
	vmovdqu64 ZMMWORD PTR [rdi+6336], zmm8
	vpaddq zmm8, zmm0, zmm0
	vpmadd52luq zmm31, zmm8, zmm13
	vpmadd52huq zmm30, zmm8, zmm13
	vpmadd52luq zmm29, zmm8, zmm14
	vpmadd52huq zmm28, zmm8, zmm14
	vpmadd52luq zmm27, zmm8, zmm15
	vpmadd52huq zmm26, zmm8, zmm15
	vpmadd52luq zmm25, zmm0, zmm16
	vpmadd52huq zmm24, zmm0, zmm16
	vpmadd52luq zmm23, zmm8, zmm17
	vpmadd52huq zmm22, zmm8, zmm17
	vpmadd52luq zmm10, zmm8, zmm18
	vpmadd52huq zmm9, zmm8, zmm18
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+6144]
	vpaddq zmm0, zmm8, zmm8
	vpmadd52luq zmm31, zmm0, zmm12
	vpmadd52huq zmm30, zmm0, zmm12
	vpmadd52luq zmm29, zmm8, zmm13
	vpmadd52huq zmm28, zmm8, zmm13
	vpmadd52luq zmm27, zmm0, zmm14
	vpmadd52huq zmm26, zmm0, zmm14
	vpmadd52luq zmm25, zmm8, zmm15
	vpmadd52huq zmm24, zmm8, zmm15
	vpmadd52luq zmm23, zmm8, zmm16
	vpmadd52huq zmm22, zmm8, zmm16
	vpmadd52luq zmm10, zmm0, zmm17
	vpmadd52huq zmm9, zmm0, zmm17
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+6272]
	vmovdqu64 ZMMWORD PTR [rdi+6400], zmm9
	vpxorq zmm9, zmm9, zmm9
	vpmadd52luq zmm9, zmm0, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+6464], zmm10
	vpxorq zmm10, zmm10, zmm10
	vpmadd52huq zmm10, zmm0, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+6528], zmm22
	vpxorq zmm22, zmm22, zmm22
	vpmadd52luq zmm22, zmm0, zmm18
	vmovdqu64 ZMMWORD PTR [rdi+6592], zmm23
	vpxorq zmm23, zmm23, zmm23
	vpmadd52huq zmm23, zmm0, zmm18
	vmovdqu64 ZMMWORD PTR [rdi+6656], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm0, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+6720], zmm25
	vpxorq zmm25, zmm25, zmm25
	vpmadd52huq zmm25, zmm0, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+6784], zmm26
	vpxorq zmm26, zmm26, zmm26
	vpmadd52luq zmm26, zmm0, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+6848], zmm27
	vpxorq zmm27, zmm27, zmm27
	vpmadd52huq zmm27, zmm0, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+6912], zmm28
	vpxorq zmm28, zmm28, zmm28
	vpmadd52luq zmm28, zmm0, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+6976], zmm29
	vpxorq zmm29, zmm29, zmm29
	vpmadd52huq zmm29, zmm0, zmm21
	vpaddq zmm0, zmm1, zmm1
	vpmadd52luq zmm9, zmm1, zmm16
	vpmadd52huq zmm10, zmm1, zmm16
	vpmadd52luq zmm22, zmm0, zmm17
	vpmadd52huq zmm23, zmm0, zmm17
	vpmadd52luq zmm24, zmm0, zmm18
	vpmadd52huq zmm25, zmm0, zmm18
	vpmadd52luq zmm26, zmm1, zmm19
	vpmadd52huq zmm27, zmm1, zmm19
	vpmadd52luq zmm28, zmm0, zmm20
	vpmadd52huq zmm29, zmm0, zmm20
	vpaddq zmm1, zmm2, zmm2
	vpmadd52luq zmm9, zmm2, zmm15
	vpmadd52huq zmm10, zmm2, zmm15
	vpmadd52luq zmm22, zmm2, zmm16
	vpmadd52huq zmm23, zmm2, zmm16
	vpmadd52luq zmm24, zmm1, zmm17
	vpmadd52huq zmm25, zmm1, zmm17
	vpmadd52luq zmm26, zmm2, zmm18
	vpmadd52huq zmm27, zmm2, zmm18
	vpmadd52luq zmm28, zmm2, zmm19
	vpmadd52huq zmm29, zmm2, zmm19
	vpaddq zmm3, zmm3, zmm3
	vpmadd52luq zmm9, zmm3, zmm14
	vpmadd52huq zmm10, zmm3, zmm14
	vpmadd52luq zmm22, zmm3, zmm15
	vpmadd52huq zmm23, zmm3, zmm15
	vpmadd52luq zmm24, zmm3, zmm16
	vpmadd52huq zmm25, zmm3, zmm16
	vpmadd52luq zmm26, zmm3, zmm17
	vpmadd52huq zmm27, zmm3, zmm17
	vpmadd52luq zmm28, zmm3, zmm18
	vpmadd52huq zmm29, zmm3, zmm18
	vpaddq zmm3, zmm4, zmm4
	vpmadd52luq zmm9, zmm4, zmm13
	vpmadd52huq zmm10, zmm4, zmm13
	vpmadd52luq zmm22, zmm3, zmm14
	vpmadd52huq zmm23, zmm3, zmm14
	vpmadd52luq zmm24, zmm3, zmm15
	vpmadd52huq zmm25, zmm3, zmm15
	vpmadd52luq zmm26, zmm4, zmm16
	vpmadd52huq zmm27, zmm4, zmm16
	vpmadd52luq zmm28, zmm3, zmm17
	vpmadd52huq zmm29, zmm3, zmm17
	vpaddq zmm17, zmm5, zmm5
	vpmadd52luq zmm9, zmm5, zmm12
	vpmadd52huq zmm10, zmm5, zmm12
	vpmadd52luq zmm22, zmm5, zmm13
	vpmadd52huq zmm23, zmm5, zmm13
	vpmadd52luq zmm24, zmm17, zmm14
	vpmadd52huq zmm25, zmm17, zmm14
	vpmadd52luq zmm26, zmm5, zmm15
	vpmadd52huq zmm27, zmm5, zmm15
	vpmadd52luq zmm28, zmm5, zmm16
	vpmadd52huq zmm29, zmm5, zmm16
	vpaddq zmm17, zmm6, zmm6
	vpmadd52luq zmm9, zmm6, zmm11
	vpmadd52huq zmm10, zmm6, zmm11
	vpmadd52luq zmm22, zmm17, zmm12
	vpmadd52huq zmm23, zmm17, zmm12
	vpmadd52luq zmm24, zmm17, zmm13
	vpmadd52huq zmm25, zmm17, zmm13
	vpmadd52luq zmm26, zmm17, zmm14
	vpmadd52huq zmm27, zmm17, zmm14
	vpmadd52luq zmm28, zmm17, zmm15
	vpmadd52huq zmm29, zmm17, zmm15
	vpaddq zmm17, zmm7, zmm7
	vpmadd52luq zmm9, zmm7, zmm21
	vpmadd52huq zmm10, zmm7, zmm21
	vpmadd52luq zmm22, zmm7, zmm11
	vpmadd52huq zmm23, zmm7, zmm11
	vpmadd52luq zmm24, zmm17, zmm12
	vpmadd52huq zmm25, zmm17, zmm12
	vpmadd52luq zmm26, zmm7, zmm13
	vpmadd52huq zmm27, zmm7, zmm13
	vpmadd52luq zmm28, zmm17, zmm14
	vpmadd52huq zmm29, zmm17, zmm14
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+6336]
	vpmadd52luq zmm9, zmm17, zmm20
	vpmadd52huq zmm10, zmm17, zmm20
	vpmadd52luq zmm22, zmm17, zmm21
	vpmadd52huq zmm23, zmm17, zmm21
	vpmadd52luq zmm24, zmm17, zmm11
	vpmadd52huq zmm25, zmm17, zmm11
	vpmadd52luq zmm26, zmm17, zmm12
	vpmadd52huq zmm27, zmm17, zmm12
	vpmadd52luq zmm28, zmm17, zmm13
	vpmadd52huq zmm29, zmm17, zmm13
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+6208]
	vpaddq zmm16, zmm17, zmm17
	vpmadd52luq zmm9, zmm17, zmm19
	vpmadd52huq zmm10, zmm17, zmm19
	vpmadd52luq zmm22, zmm16, zmm20
	vpmadd52huq zmm23, zmm16, zmm20
	vpmadd52luq zmm24, zmm16, zmm21
	vpmadd52huq zmm25, zmm16, zmm21
	vpmadd52luq zmm26, zmm17, zmm11
	vpmadd52huq zmm27, zmm17, zmm11
	vpmadd52luq zmm28, zmm16, zmm12
	vpmadd52huq zmm29, zmm16, zmm12
	vpaddq zmm17, zmm8, zmm8
	vpmadd52luq zmm9, zmm8, zmm18
	vpmadd52huq zmm10, zmm8, zmm18
	vpmadd52luq zmm22, zmm8, zmm19
	vpmadd52huq zmm23, zmm8, zmm19
	vpmadd52luq zmm24, zmm17, zmm20
	vpmadd52huq zmm25, zmm17, zmm20
	vpmadd52luq zmm26, zmm8, zmm21
	vpmadd52huq zmm27, zmm8, zmm21
	vpmadd52luq zmm28, zmm8, zmm11
	vpmadd52huq zmm29, zmm8, zmm11
	vpsllq zmm29, zmm29, 5
	vpaddq zmm0, zmm31, zmm29
	vpsllq zmm31, zmm30, 4
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+6976]
	vpaddq zmm1, zmm30, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6912]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+6848]
	vpaddq zmm2, zmm30, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6784]
	vpsllq zmm31, zmm31, 4
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+6720]
	vpaddq zmm3, zmm30, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6656]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+6592]
	vpaddq zmm4, zmm30, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6528]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+6464]
	vpaddq zmm5, zmm30, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+6400]
	vpsllq zmm31, zmm31, 4
	vpaddq zmm6, zmm9, zmm31
	vpsllq zmm31, zmm10, 5
	vpaddq zmm7, zmm22, zmm31
	vpsllq zmm31, zmm23, 5
	vpaddq zmm8, zmm24, zmm31
	vpsllq zmm31, zmm25, 4
	vpaddq zmm9, zmm26, zmm31
	vpsllq zmm31, zmm27, 5
	vpaddq zmm10, zmm28, zmm31
	ret
	.p2align 6

.globl m_vg_p521_hcomb_madd3_ifma
.p2align 6

m_vg_p521_hcomb_madd3_ifma:
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vpermq zmm11, zmm0, 255
	vpaddq zmm22, zmm0, zmm0
	vpaddq zmm22, zmm22, zmm11
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3328]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm0, zmm22
	vpternlogq zmm11, zmm24, zmm30, 216
	vpternlogq zmm0, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm0, zmm22
	vpermq zmm12, zmm1, 255
	vpaddq zmm22, zmm1, zmm1
	vpaddq zmm22, zmm22, zmm12
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3392]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm1, zmm22
	vpternlogq zmm12, zmm24, zmm30, 216
	vpternlogq zmm1, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm1, zmm22
	vpermq zmm13, zmm2, 255
	vpaddq zmm22, zmm2, zmm2
	vpaddq zmm22, zmm22, zmm13
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3456]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm2, zmm22
	vpternlogq zmm13, zmm24, zmm30, 216
	vpternlogq zmm2, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm2, zmm22
	vpermq zmm14, zmm3, 255
	vpaddq zmm22, zmm3, zmm3
	vpaddq zmm22, zmm22, zmm14
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3520]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm3, zmm22
	vpternlogq zmm14, zmm24, zmm30, 216
	vpternlogq zmm3, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm3, zmm22
	vpermq zmm15, zmm4, 255
	vpaddq zmm22, zmm4, zmm4
	vpaddq zmm22, zmm22, zmm15
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3584]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm4, zmm22
	vpternlogq zmm15, zmm24, zmm30, 216
	vpternlogq zmm4, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm4, zmm22
	vpermq zmm16, zmm5, 255
	vpaddq zmm22, zmm5, zmm5
	vpaddq zmm22, zmm22, zmm16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3648]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm5, zmm22
	vpternlogq zmm16, zmm24, zmm30, 216
	vpternlogq zmm5, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm5, zmm22
	vpermq zmm17, zmm6, 255
	vpaddq zmm22, zmm6, zmm6
	vpaddq zmm22, zmm22, zmm17
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3712]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm6, zmm22
	vpternlogq zmm17, zmm24, zmm30, 216
	vpternlogq zmm6, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm6, zmm22
	vpermq zmm18, zmm7, 255
	vpaddq zmm22, zmm7, zmm7
	vpaddq zmm22, zmm22, zmm18
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3776]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm7, zmm22
	vpternlogq zmm18, zmm24, zmm30, 216
	vpternlogq zmm7, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm7, zmm22
	vpermq zmm19, zmm8, 255
	vpaddq zmm22, zmm8, zmm8
	vpaddq zmm22, zmm22, zmm19
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3840]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm8, zmm22
	vpternlogq zmm19, zmm24, zmm30, 216
	vpternlogq zmm8, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm8, zmm22
	vpermq zmm20, zmm9, 255
	vpaddq zmm22, zmm9, zmm9
	vpaddq zmm22, zmm22, zmm20
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3904]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm9, zmm22
	vpternlogq zmm20, zmm24, zmm30, 216
	vpternlogq zmm9, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm9, zmm22
	vpermq zmm21, zmm10, 255
	vpaddq zmm22, zmm10, zmm10
	vpaddq zmm22, zmm22, zmm21
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3968]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm10, zmm22
	vpternlogq zmm21, zmm24, zmm30, 216
	vpternlogq zmm10, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm10, zmm22
	ret
	.p2align 6

.globl m_vg_p521_hcomb_madd2_ifma
.p2align 6

m_vg_p521_hcomb_madd2_ifma:
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm0
	vpermq zmm11, zmm0, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm1
	vpermq zmm12, zmm1, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm2
	vpermq zmm13, zmm2, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm3
	vpermq zmm14, zmm3, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm4
	vpermq zmm15, zmm4, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm5
	vpermq zmm16, zmm5, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm6
	vpermq zmm17, zmm6, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm7
	vpermq zmm18, zmm7, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm8
	vpermq zmm19, zmm8, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm8, zmm31, 216
	vmovdqa64 zmm8, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm9
	vpermq zmm20, zmm9, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm9, zmm31, 216
	vmovdqa64 zmm9, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm10
	vpermq zmm21, zmm10, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm10, zmm31, 216
	vmovdqa64 zmm10, zmm22
	ret
	.p2align 6

.globl m_vg_p521_hcomb_madd1_ifma
.p2align 6

m_vg_p521_hcomb_madd1_ifma:
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	ret
	.p2align 6

.globl m_vg_p521_hcomb_point_ifma
.p2align 6

m_vg_p521_hcomb_point_ifma:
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

.globl m_vg_p521_hcomb_start_ifma
.p2align 6

m_vg_p521_hcomb_start_ifma:
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+3328]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm0, zmm22, zmm31, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+3392]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm1, zmm22, zmm31, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+3456]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm2, zmm22, zmm31, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+3520]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm3, zmm22, zmm31, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+3584]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm4, zmm22, zmm31, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+3648]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm5, zmm22, zmm31, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+3712]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm6, zmm22, zmm31, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+3776]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm7, zmm22, zmm31, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+3840]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm8, zmm22, zmm31, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+3904]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm9, zmm22, zmm31, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+3968]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vpermq zmm22, zmm22, 16
	vpternlogq zmm10, zmm22, zmm31, 216
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vinserti64x4 zmm11, zmm11, ymm11, 1
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vinserti64x4 zmm12, zmm12, ymm12, 1
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vinserti64x4 zmm13, zmm13, ymm13, 1
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vinserti64x4 zmm14, zmm14, ymm14, 1
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vinserti64x4 zmm15, zmm15, ymm15, 1
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vinserti64x4 zmm16, zmm16, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vinserti64x4 zmm17, zmm17, ymm17, 1
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vinserti64x4 zmm18, zmm18, ymm18, 1
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vinserti64x4 zmm19, zmm19, ymm19, 1
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vinserti64x4 zmm20, zmm20, ymm20, 1
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	vinserti64x4 zmm21, zmm21, ymm21, 1
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+176]
	vpermq zmm22, zmm0, 21
	vpsubq zmm22, zmm22, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vpternlogq zmm0, zmm11, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm0
	vpermq zmm22, zmm1, 21
	vpsubq zmm22, zmm22, zmm1
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vpternlogq zmm1, zmm12, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm1
	vpermq zmm22, zmm2, 21
	vpsubq zmm22, zmm22, zmm2
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vpternlogq zmm2, zmm13, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm2
	vpermq zmm22, zmm3, 21
	vpsubq zmm22, zmm22, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vpternlogq zmm3, zmm14, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm3
	vpermq zmm22, zmm4, 21
	vpsubq zmm22, zmm22, zmm4
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vpternlogq zmm4, zmm15, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm4
	vpermq zmm22, zmm5, 21
	vpsubq zmm22, zmm22, zmm5
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vpternlogq zmm5, zmm16, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm5
	vpermq zmm22, zmm6, 21
	vpsubq zmm22, zmm22, zmm6
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vpternlogq zmm6, zmm17, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm6
	vpermq zmm22, zmm7, 21
	vpsubq zmm22, zmm22, zmm7
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vpternlogq zmm7, zmm18, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm7
	vpermq zmm22, zmm8, 21
	vpsubq zmm22, zmm22, zmm8
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vpternlogq zmm8, zmm19, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm8
	vpermq zmm22, zmm9, 21
	vpsubq zmm22, zmm22, zmm9
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vpternlogq zmm9, zmm20, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm9
	vpermq zmm22, zmm10, 21
	vpsubq zmm22, zmm22, zmm10
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	vpternlogq zmm10, zmm21, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm10
	ret
	.p2align 6

.section .note.GNU-stack,"",@progbits
