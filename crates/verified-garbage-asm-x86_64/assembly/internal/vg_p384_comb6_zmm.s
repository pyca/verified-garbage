// The functions of `src/internal/vg_p384_comb6_zmm.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb6_zmm:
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
	mov r9d, 1552
	mov r8d, 1552
	mov r11d, 3472
	call {vg_p384_select}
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
	call {vg_p384_comb6_setup_ifma}
	call {vg_p384_comb6_entry_ifma}
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	call {vg_p384_plane_dbl_zmm}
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
	call {vg_p384_plane_dbl_zmm}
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
	call {vg_p384_plane_dbl_zmm}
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
	call {vg_p384_plane_dbl_zmm}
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
	call {vg_p384_plane_dbl_zmm}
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
	call {vg_p384_plane_dbl_zmm}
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
	call {vg_p384_comb6_tail_ifma}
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
	mov r9d, 784
	mov r8d, 784
	mov r11d, 1504
	call {vg_p384_select}
	ret
	.p2align 6
