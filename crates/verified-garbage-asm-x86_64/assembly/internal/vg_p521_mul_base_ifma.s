// The functions of `src/internal/vg_p521_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_base_ifma:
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
	call {vg_p521_hcomb_point_ifma}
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
	call {vg_p521_hcomb_point_ifma}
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
	call {vg_p521_hcomb_point_ifma}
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
	call {vg_p521_hcomb_point_ifma}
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
	call {vg_p521_hcomb_start_ifma}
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
	call {vg_p521_hcomb_point_ifma}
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
	call {vg_p521_hcomb_point_ifma}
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
	call {vg_p521_hcomb_madd1_ifma}
	call {vg_p521_mul8_ifma}
	call {vg_p521_hcomb_madd2_ifma}
	call {vg_p521_mul8_ifma}
	call {vg_p521_hcomb_madd3_ifma}
	call {vg_p521_mul8_ifma}
	call {vg_p521_hcomb_madd4_ifma}
	cmp rbx, 44
	jne 20b
	call {vg_p521_hcomb_hsum0_ifma}
	call {vg_p521_hcomb_dw0_ifma}
	call {vg_p521_mul4_ifma}
	call {vg_p521_hcomb_dw1_ifma}
	call {vg_p521_mul4_ifma}
	call {vg_p521_hcomb_dw2_ifma}
	call {vg_p521_mul4_ifma}
	call {vg_p521_hcomb_dw3_ifma}
	call {vg_p521_mul4_ifma}
	call {vg_p521_hcomb_dw4_ifma}
	call {vg_p521_hcomb_sum0_ifma}
	call {vg_p521_mul4_ifma}
	call {vg_p521_hcomb_sum1_ifma}
	call {vg_p521_mul4_ifma}
	call {vg_p521_hcomb_sum2_ifma}
	call {vg_p521_mul4_ifma}
	call {vg_p521_hcomb_sum3_ifma}
	call {vg_p521_mul4_ifma}
	call {vg_p521_hcomb_sum4_ifma}
	call {vg_p521_mul4_ifma}
	call {vg_p521_words_ifma}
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
	call {vg_p521_mul_mod_p_adx}
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rbx, QWORD PTR [rdi+2152]
	mov r12, QWORD PTR [rdi+2168]
	mov r13, QWORD PTR [rdi+2176]
	mov r14, QWORD PTR [rdi+2184]
	mov r15, QWORD PTR [rdi+2192]
	ret
	.p2align 6
