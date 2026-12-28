// The functions of `src/ecdh_p384.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_p384_ifma:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_p384_setup}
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
	call {vg_p384_peer}
	call {vg_p384_check_point_adx}
	call {vg_p384_comb6_ifma}
	mov r9d, 880
	mov r8d, 64
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 832
	call {vg_p384_copy}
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
	call {vg_inv6_ifma}
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p_adx}
	call {vg_ecdh_p384_finish}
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

vg_ecdh_p384_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_p384_setup}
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
	call {vg_p384_peer}
	call {vg_p384_check_point}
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
	movabs rax, -2749391679524285723
	mov QWORD PTR [rdi+3472], rax
	movabs rax, -5749940705495527691
	mov QWORD PTR [rdi+3480], rax
	movabs rax, -8158663233848321090
	mov QWORD PTR [rdi+3488], rax
	mov rax, -1
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov eax, 65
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
21:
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
	jne 21b
	mov eax, 1
	mov QWORD PTR [rdi+928], rax
	xor eax, eax
	mov QWORD PTR [rdi+936], rax
	mov QWORD PTR [rdi+944], rax
	mov QWORD PTR [rdi+952], rax
	mov QWORD PTR [rdi+960], rax
	mov QWORD PTR [rdi+968], rax
	mov esi, 736
	mov edx, 1888
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 784
	mov edx, 2128
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	call {vg_p384_consts_avx2}
	mov r10, rdi
	add r10, 3296
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm0
	vmovdqu YMMWORD PTR [rdi+2304], ymm0
	vmovdqu YMMWORD PTR [rdi+2336], ymm0
	vmovdqu YMMWORD PTR [rdi+2368], ymm0
	vmovdqu YMMWORD PTR [rdi+2400], ymm0
	vmovdqu YMMWORD PTR [rdi+2432], ymm0
	vmovdqu YMMWORD PTR [rdi+2464], ymm0
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+736]
	mov rcx, QWORD PTR [rdi+744]
	mov rdx, QWORD PTR [rdi+752]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2240], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2272], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2304], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2336], rdx
	mov rax, QWORD PTR [rdi+760]
	mov rcx, QWORD PTR [rdi+768]
	mov rdx, QWORD PTR [rdi+776]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2368], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2400], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2432], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2464], rdx
	mov rax, QWORD PTR [rdi+784]
	mov rcx, QWORD PTR [rdi+792]
	mov rdx, QWORD PTR [rdi+800]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2248], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2280], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2312], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2344], rdx
	mov rax, QWORD PTR [rdi+808]
	mov rcx, QWORD PTR [rdi+816]
	mov rdx, QWORD PTR [rdi+824]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2376], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2408], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2440], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2472], rdx
	mov eax, 1
	mov QWORD PTR [rdi+2264], rax
	vmovdqu ymm0, YMMWORD PTR [rdi+2240]
	vmovdqu ymm1, YMMWORD PTR [rdi+2272]
	vmovdqu ymm2, YMMWORD PTR [rdi+2304]
	vmovdqu ymm3, YMMWORD PTR [rdi+2336]
	vmovdqu ymm4, YMMWORD PTR [rdi+2368]
	vmovdqu ymm5, YMMWORD PTR [rdi+2400]
	vmovdqu ymm6, YMMWORD PTR [rdi+2432]
	vmovdqu ymm7, YMMWORD PTR [rdi+2464]
	call {vg_p384_table_double_avx2}
	xor ebx, ebx
22:
	call {vg_p384_table_add_avx2}
	mov rdx, rbx
	shl rdx, 8
	add rdx, rdi
	add rdx, 4096
	vmovdqu ymm15, YMMWORD PTR [rdi+3008]
	vmovdqu YMMWORD PTR [rdx], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3040]
	vmovdqu YMMWORD PTR [rdx+32], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3072]
	vmovdqu YMMWORD PTR [rdx+64], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3104]
	vmovdqu YMMWORD PTR [rdx+96], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3136]
	vmovdqu YMMWORD PTR [rdx+128], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3168]
	vmovdqu YMMWORD PTR [rdx+160], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3200]
	vmovdqu YMMWORD PTR [rdx+192], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+3232]
	vmovdqu YMMWORD PTR [rdx+224], ymm15
	add rbx, 1
	cmp rbx, 15
	jne 22b
	call {vg_p384_table_z_avx2}
	mov r9d, 3008
	mov r8d, 3568
	call {vg_p384_copy}
	mov r9d, 3056
	mov r8d, 3616
	call {vg_p384_copy}
	mov r9d, 3104
	mov r8d, 3664
	call {vg_p384_copy}
	mov r9d, 3152
	mov r8d, 3712
	call {vg_p384_copy}
	mov r9d, 3200
	mov r8d, 3760
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+3808]
	mov QWORD PTR [rdi+3248], rax
	mov rax, QWORD PTR [rdi+3816]
	mov QWORD PTR [rdi+3256], rax
	mov rax, QWORD PTR [rdi+3824]
	mov QWORD PTR [rdi+3264], rax
	mov rax, QWORD PTR [rdi+3832]
	mov QWORD PTR [rdi+3272], rax
	mov rax, QWORD PTR [rdi+3840]
	mov QWORD PTR [rdi+3280], rax
	mov r9d, 3288
	mov r8d, 1504
	call {vg_p384_copy}
	mov r9d, 880
	mov r8d, 64
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 832
	call {vg_p384_copy}
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r9d, 7936
	mov r8d, 1456
	call {vg_p384_copy}
	mov r9d, 1504
	mov r8d, 3288
	call {vg_p384_copy}
	mov r9d, 3568
	mov r8d, 3008
	call {vg_p384_copy}
	mov r9d, 3616
	mov r8d, 3056
	call {vg_p384_copy}
	mov r9d, 3664
	mov r8d, 3104
	call {vg_p384_copy}
	mov r9d, 3712
	mov r8d, 3152
	call {vg_p384_copy}
	mov r9d, 3760
	mov r8d, 3200
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+3248]
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3256]
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3264]
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3272]
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3280]
	mov QWORD PTR [rdi+3840], rax
	movabs rax, -133143986170
	mov QWORD PTR [rdi+928], rax
	movabs rax, -85899345960
	mov QWORD PTR [rdi+936], rax
	movabs rax, -17179869187
	mov QWORD PTR [rdi+944], rax
	movabs rax, -12884901894
	mov QWORD PTR [rdi+952], rax
	movabs rax, 51539607554
	mov QWORD PTR [rdi+960], rax
	movabs rax, 85899345940
	mov QWORD PTR [rdi+968], rax
	mov esi, 7936
	mov edx, 7936
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	call {vg_p384_consts_avx2}
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+7936]
	mov rcx, QWORD PTR [rdi+7944]
	mov rdx, QWORD PTR [rdi+7952]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2240], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2272], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2304], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2336], rdx
	mov rax, QWORD PTR [rdi+7960]
	mov rcx, QWORD PTR [rdi+7968]
	mov rdx, QWORD PTR [rdi+7976]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2368], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2400], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2432], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2464], rdx
	mov ebx, 15
23:
	call {vg_p384_table_entry_avx2}
	jne 23b
	mov r9d, 4096
	mov r8d, 736
	call {vg_p384_copy}
	mov r9d, 4144
	mov r8d, 784
	call {vg_p384_copy}
	mov r10, rdi
	add r10, 3296
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm0
	vmovdqu YMMWORD PTR [rdi+2304], ymm0
	vmovdqu YMMWORD PTR [rdi+2336], ymm0
	vmovdqu YMMWORD PTR [rdi+2368], ymm0
	vmovdqu YMMWORD PTR [rdi+2400], ymm0
	vmovdqu YMMWORD PTR [rdi+2432], ymm0
	vmovdqu YMMWORD PTR [rdi+2464], ymm0
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+4096]
	mov rcx, QWORD PTR [rdi+4104]
	mov rdx, QWORD PTR [rdi+4112]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2240], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2272], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2304], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2336], rdx
	mov rax, QWORD PTR [rdi+4120]
	mov rcx, QWORD PTR [rdi+4128]
	mov rdx, QWORD PTR [rdi+4136]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2368], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2400], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2432], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2464], rdx
	mov rax, QWORD PTR [rdi+4144]
	mov rcx, QWORD PTR [rdi+4152]
	mov rdx, QWORD PTR [rdi+4160]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2248], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2280], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2312], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2344], rdx
	mov rax, QWORD PTR [rdi+4168]
	mov rcx, QWORD PTR [rdi+4176]
	mov rdx, QWORD PTR [rdi+4184]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2376], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2408], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2440], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2472], rdx
	mov eax, 1
	mov QWORD PTR [rdi+2264], rax
	vmovdqu ymm0, YMMWORD PTR [rdi+2240]
	vmovdqu ymm1, YMMWORD PTR [rdi+2272]
	vmovdqu ymm2, YMMWORD PTR [rdi+2304]
	vmovdqu ymm3, YMMWORD PTR [rdi+2336]
	vmovdqu ymm4, YMMWORD PTR [rdi+2368]
	vmovdqu ymm5, YMMWORD PTR [rdi+2400]
	vmovdqu ymm6, YMMWORD PTR [rdi+2432]
	vmovdqu ymm7, YMMWORD PTR [rdi+2464]
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2240]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm0, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vpsubq ymm0, ymm0, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2496], ymm12
	vpaddq ymm10, ymm0, ymm0
	vpaddq ymm10, ymm10, ymm0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2752], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2272]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm1, ymm1, 0
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vpsubq ymm1, ymm1, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2528], ymm12
	vpaddq ymm10, ymm1, ymm1
	vpaddq ymm10, ymm10, ymm1
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2784], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2304]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm2, ymm2, 0
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vpsubq ymm2, ymm2, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2560], ymm12
	vpaddq ymm10, ymm2, ymm2
	vpaddq ymm10, ymm10, ymm2
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2816], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2336]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm3, ymm3, 0
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vpsubq ymm3, ymm3, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2592], ymm12
	vpaddq ymm10, ymm3, ymm3
	vpaddq ymm10, ymm10, ymm3
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2848], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2368]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm4, ymm4, 0
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vpsubq ymm4, ymm4, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2624], ymm12
	vpaddq ymm10, ymm4, ymm4
	vpaddq ymm10, ymm10, ymm4
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2880], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2400]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm5, ymm5, 0
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vpsubq ymm5, ymm5, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2656], ymm12
	vpaddq ymm10, ymm5, ymm5
	vpaddq ymm10, ymm10, ymm5
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2912], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2432]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm6, ymm6, 0
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vpsubq ymm6, ymm6, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2688], ymm12
	vpaddq ymm10, ymm6, ymm6
	vpaddq ymm10, ymm10, ymm6
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2944], ymm11
	vmovdqu ymm9, YMMWORD PTR [rdi+2464]
	vpermq ymm10, ymm9, 0
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm10, ymm11, ymm10
	vpermq ymm12, ymm9, 255
	vpermq ymm7, ymm7, 0
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vpsubq ymm7, ymm7, ymm12
	vpblendd ymm12, ymm12, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+2720], ymm12
	vpaddq ymm10, ymm7, ymm7
	vpaddq ymm10, ymm10, ymm7
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm11, ymm11, ymm10, 192
	vpermq ymm9, ymm9, 85
	vpaddq ymm9, ymm9, ymm9
	vpblendd ymm11, ymm11, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+2976], ymm11
	xor eax, eax
	mov QWORD PTR [rdi+2264], rax
	mov ebx, 77
24:
	call {vg_p384_win_select}
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+7984]
	sbb r9, QWORD PTR [rdi+7992]
	sbb r10, QWORD PTR [rdi+8000]
	sbb r11, QWORD PTR [rdi+8008]
	sbb r12, QWORD PTR [rdi+8016]
	sbb r13, QWORD PTR [rdi+8024]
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
	mov rax, rbx
	mov ecx, 5
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+3573]
	sub rax, 1
	mov rcx, rax
	mov r9d, 7984
	mov r8d, 7984
	mov r11d, 1504
	call {vg_p384_select}
	mov r9, -1
	shr r9, 16
	mov rax, QWORD PTR [rdi+7936]
	mov rcx, QWORD PTR [rdi+7944]
	mov rdx, QWORD PTR [rdi+7952]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2240], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2272], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2304], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2336], rdx
	mov rax, QWORD PTR [rdi+7960]
	mov rcx, QWORD PTR [rdi+7968]
	mov rdx, QWORD PTR [rdi+7976]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2368], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2400], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2432], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2464], rdx
	mov rax, QWORD PTR [rdi+7984]
	mov rcx, QWORD PTR [rdi+7992]
	mov rdx, QWORD PTR [rdi+8000]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2248], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2280], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2312], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2344], rdx
	mov rax, QWORD PTR [rdi+8008]
	mov rcx, QWORD PTR [rdi+8016]
	mov rdx, QWORD PTR [rdi+8024]
	mov r8, rax
	and r8, r9
	mov QWORD PTR [rdi+2376], r8
	shr rax, 48
	mov r8, rcx
	shl r8, 16
	or rax, r8
	and rax, r9
	mov QWORD PTR [rdi+2408], rax
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	or rcx, r8
	and rcx, r9
	mov QWORD PTR [rdi+2440], rcx
	shr rdx, 16
	mov QWORD PTR [rdi+2472], rdx
	mov r10, rdi
	add r10, 3296
	vmovdqu ymm0, YMMWORD PTR [rdi+2752]
	vmovq xmm8, QWORD PTR [rdi+2496]
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm8
	vmovdqu ymm1, YMMWORD PTR [rdi+2784]
	vmovq xmm8, QWORD PTR [rdi+2528]
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+2816]
	vmovq xmm8, QWORD PTR [rdi+2560]
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm8
	vmovdqu ymm3, YMMWORD PTR [rdi+2848]
	vmovq xmm8, QWORD PTR [rdi+2592]
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm8
	vmovdqu ymm4, YMMWORD PTR [rdi+2880]
	vmovq xmm8, QWORD PTR [rdi+2624]
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm8
	vmovdqu ymm5, YMMWORD PTR [rdi+2912]
	vmovq xmm8, QWORD PTR [rdi+2656]
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm8
	vmovdqu ymm6, YMMWORD PTR [rdi+2944]
	vmovq xmm8, QWORD PTR [rdi+2688]
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm8
	vmovdqu ymm7, YMMWORD PTR [rdi+2976]
	vmovq xmm8, QWORD PTR [rdi+2720]
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm8
	mov r11d, 5
25:
	call {vg_p384_double_avx2}
	sub r11, 1
	jne 25b
	call {vg_p384_add_avx2}
	test rbx, rbx
	jne 24b
	call {vg_p384_result_avx2}
	mov esi, 736
	mov edx, 736
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 784
	mov edx, 784
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 832
	mov edx, 832
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rax, QWORD PTR [rdi+832]
	or rax, QWORD PTR [rdi+840]
	or rax, QWORD PTR [rdi+848]
	or rax, QWORD PTR [rdi+856]
	or rax, QWORD PTR [rdi+864]
	or rax, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov r9d, 784
	mov r8d, 208
	mov r11d, 784
	call {vg_p384_select}
	xor rcx, -1
	movabs rax, -4294967295
	and rax, rcx
	or rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+784], rax
	mov eax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+792], rax
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+800], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+808], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+816], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+824], rax
	mov esi, 736
	mov edx, 736
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 832
	mov edx, 1168
	mov ecx, 832
	call {vg_p384_mul_mod_p}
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
	mov r9d, 880
	mov r8d, 64
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 832
	call {vg_p384_copy}
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	call {vg_ecdh_p384_middle}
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
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 16
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 16
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_ecdh_p384:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_p384_setup}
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
	call {vg_p384_peer}
	call {vg_p384_check_point}
	movabs rax, 595056260442243600
	mov QWORD PTR [rdi+3472], rax
	movabs rax, 1190112520884487201
	mov QWORD PTR [rdi+3480], rax
	movabs rax, 2380225041768974402
	mov QWORD PTR [rdi+3488], rax
	movabs rax, 4760450083537948804
	mov QWORD PTR [rdi+3496], rax
	movabs rax, -8925843906633654008
	mov QWORD PTR [rdi+3504], rax
	movabs rax, 595056260442243600
	mov QWORD PTR [rdi+3512], rax
	mov eax, 33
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
21:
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
	jne 21b
	mov r9d, 7936
	mov r8d, 1888
	call {vg_p384_copy}
	mov r9d, 7984
	mov r8d, 2128
	call {vg_p384_copy}
	mov r9d, 8032
	mov r8d, 304
	call {vg_p384_copy}
	mov r9d, 8080
	mov r8d, 304
	call {vg_p384_copy}
	mov r9d, 8128
	mov r8d, 304
	call {vg_p384_copy}
	mov ebx, 1
	mov rax, rbx
	sub rax, 1
	mov ecx, 240
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdx+88], rax
	mov rax, QWORD PTR [rdi+8032]
	mov QWORD PTR [rdx+96], rax
	mov rax, QWORD PTR [rdi+8040]
	mov QWORD PTR [rdx+104], rax
	mov rax, QWORD PTR [rdi+8048]
	mov QWORD PTR [rdx+112], rax
	mov rax, QWORD PTR [rdi+8056]
	mov QWORD PTR [rdx+120], rax
	mov rax, QWORD PTR [rdi+8064]
	mov QWORD PTR [rdx+128], rax
	mov rax, QWORD PTR [rdi+8072]
	mov QWORD PTR [rdx+136], rax
	mov rax, QWORD PTR [rdi+8080]
	mov QWORD PTR [rdx+144], rax
	mov rax, QWORD PTR [rdi+8088]
	mov QWORD PTR [rdx+152], rax
	mov rax, QWORD PTR [rdi+8096]
	mov QWORD PTR [rdx+160], rax
	mov rax, QWORD PTR [rdi+8104]
	mov QWORD PTR [rdx+168], rax
	mov rax, QWORD PTR [rdi+8112]
	mov QWORD PTR [rdx+176], rax
	mov rax, QWORD PTR [rdi+8120]
	mov QWORD PTR [rdx+184], rax
	mov rax, QWORD PTR [rdi+8128]
	mov QWORD PTR [rdx+192], rax
	mov rax, QWORD PTR [rdi+8136]
	mov QWORD PTR [rdx+200], rax
	mov rax, QWORD PTR [rdi+8144]
	mov QWORD PTR [rdx+208], rax
	mov rax, QWORD PTR [rdi+8152]
	mov QWORD PTR [rdx+216], rax
	mov rax, QWORD PTR [rdi+8160]
	mov QWORD PTR [rdx+224], rax
	mov rax, QWORD PTR [rdi+8168]
	mov QWORD PTR [rdx+232], rax
	mov esi, 1168
	mov edx, 1888
	mov ecx, 1888
	call {vg_p384_mul_mod_p}
	mov esi, 1216
	mov edx, 2128
	mov ecx, 2128
	call {vg_p384_mul_mod_p}
	mov esi, 1264
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1888
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 1312
	mov ecx, 1312
	call {vg_p384_add}
	mov esi, 1312
	mov edx, 1312
	mov ecx, 1312
	call {vg_p384_add}
	mov esi, 1360
	mov edx, 1168
	mov ecx, 304
	call {vg_p384_sub}
	mov esi, 1408
	mov edx, 1360
	mov ecx, 1360
	call {vg_p384_add}
	mov esi, 1360
	mov edx, 1408
	mov ecx, 1360
	call {vg_p384_add}
	mov esi, 7936
	mov edx, 1360
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov esi, 7936
	mov edx, 7936
	mov ecx, 1312
	call {vg_p384_sub}
	mov esi, 7936
	mov edx, 7936
	mov ecx, 1312
	call {vg_p384_sub}
	mov esi, 1408
	mov edx, 1312
	mov ecx, 7936
	call {vg_p384_sub}
	mov esi, 7984
	mov edx, 1360
	mov ecx, 1408
	call {vg_p384_mul_mod_p}
	mov esi, 1264
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 1264
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 1264
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 7984
	mov edx, 7984
	mov ecx, 1264
	call {vg_p384_sub}
	mov esi, 8032
	mov edx, 2128
	mov ecx, 2128
	call {vg_p384_add}
	mov esi, 8080
	mov edx, 8032
	mov ecx, 8032
	call {vg_p384_mul_mod_p}
	mov esi, 8128
	mov edx, 8080
	mov ecx, 8032
	call {vg_p384_mul_mod_p}
	mov r9d, 880
	mov r8d, 1312
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 1264
	call {vg_p384_copy}
	mov ebx, 2
	mov rax, rbx
	sub rax, 1
	mov ecx, 240
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdx+88], rax
	mov rax, QWORD PTR [rdi+8032]
	mov QWORD PTR [rdx+96], rax
	mov rax, QWORD PTR [rdi+8040]
	mov QWORD PTR [rdx+104], rax
	mov rax, QWORD PTR [rdi+8048]
	mov QWORD PTR [rdx+112], rax
	mov rax, QWORD PTR [rdi+8056]
	mov QWORD PTR [rdx+120], rax
	mov rax, QWORD PTR [rdi+8064]
	mov QWORD PTR [rdx+128], rax
	mov rax, QWORD PTR [rdi+8072]
	mov QWORD PTR [rdx+136], rax
	mov rax, QWORD PTR [rdi+8080]
	mov QWORD PTR [rdx+144], rax
	mov rax, QWORD PTR [rdi+8088]
	mov QWORD PTR [rdx+152], rax
	mov rax, QWORD PTR [rdi+8096]
	mov QWORD PTR [rdx+160], rax
	mov rax, QWORD PTR [rdi+8104]
	mov QWORD PTR [rdx+168], rax
	mov rax, QWORD PTR [rdi+8112]
	mov QWORD PTR [rdx+176], rax
	mov rax, QWORD PTR [rdi+8120]
	mov QWORD PTR [rdx+184], rax
	mov rax, QWORD PTR [rdi+8128]
	mov QWORD PTR [rdx+192], rax
	mov rax, QWORD PTR [rdi+8136]
	mov QWORD PTR [rdx+200], rax
	mov rax, QWORD PTR [rdi+8144]
	mov QWORD PTR [rdx+208], rax
	mov rax, QWORD PTR [rdi+8152]
	mov QWORD PTR [rdx+216], rax
	mov rax, QWORD PTR [rdi+8160]
	mov QWORD PTR [rdx+224], rax
	mov rax, QWORD PTR [rdi+8168]
	mov QWORD PTR [rdx+232], rax
22:
	add rbx, 1
	mov esi, 1168
	mov edx, 880
	mov ecx, 7936
	call {vg_p384_sub}
	mov esi, 1216
	mov edx, 1168
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 8032
	mov edx, 8032
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 880
	mov edx, 880
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 7936
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1360
	mov edx, 928
	mov ecx, 7984
	call {vg_p384_sub}
	mov esi, 1408
	mov edx, 1360
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov esi, 1264
	mov edx, 880
	mov ecx, 1312
	call {vg_p384_sub}
	mov esi, 928
	mov edx, 928
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov esi, 7936
	mov edx, 1408
	mov ecx, 880
	call {vg_p384_sub}
	mov esi, 7936
	mov edx, 7936
	mov ecx, 1312
	call {vg_p384_sub}
	mov esi, 7984
	mov edx, 880
	mov ecx, 7936
	call {vg_p384_sub}
	mov esi, 7984
	mov edx, 1360
	mov ecx, 7984
	call {vg_p384_mul_mod_p}
	mov esi, 7984
	mov edx, 7984
	mov ecx, 928
	call {vg_p384_sub}
	mov esi, 8080
	mov edx, 8080
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 8128
	mov edx, 8080
	mov ecx, 8032
	call {vg_p384_mul_mod_p}
	mov rax, rbx
	sub rax, 1
	mov ecx, 240
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdx+88], rax
	mov rax, QWORD PTR [rdi+8032]
	mov QWORD PTR [rdx+96], rax
	mov rax, QWORD PTR [rdi+8040]
	mov QWORD PTR [rdx+104], rax
	mov rax, QWORD PTR [rdi+8048]
	mov QWORD PTR [rdx+112], rax
	mov rax, QWORD PTR [rdi+8056]
	mov QWORD PTR [rdx+120], rax
	mov rax, QWORD PTR [rdi+8064]
	mov QWORD PTR [rdx+128], rax
	mov rax, QWORD PTR [rdi+8072]
	mov QWORD PTR [rdx+136], rax
	mov rax, QWORD PTR [rdi+8080]
	mov QWORD PTR [rdx+144], rax
	mov rax, QWORD PTR [rdi+8088]
	mov QWORD PTR [rdx+152], rax
	mov rax, QWORD PTR [rdi+8096]
	mov QWORD PTR [rdx+160], rax
	mov rax, QWORD PTR [rdi+8104]
	mov QWORD PTR [rdx+168], rax
	mov rax, QWORD PTR [rdi+8112]
	mov QWORD PTR [rdx+176], rax
	mov rax, QWORD PTR [rdi+8120]
	mov QWORD PTR [rdx+184], rax
	mov rax, QWORD PTR [rdi+8128]
	mov QWORD PTR [rdx+192], rax
	mov rax, QWORD PTR [rdi+8136]
	mov QWORD PTR [rdx+200], rax
	mov rax, QWORD PTR [rdi+8144]
	mov QWORD PTR [rdx+208], rax
	mov rax, QWORD PTR [rdi+8152]
	mov QWORD PTR [rdx+216], rax
	mov rax, QWORD PTR [rdi+8160]
	mov QWORD PTR [rdx+224], rax
	mov rax, QWORD PTR [rdi+8168]
	mov QWORD PTR [rdx+232], rax
	cmp rbx, 16
	jne 22b
	mov esi, 4480
	mov edx, 4192
	mov ecx, 4432
	call {vg_p384_mul_mod_p}
	mov esi, 4720
	mov edx, 4480
	mov ecx, 4672
	call {vg_p384_mul_mod_p}
	mov esi, 4960
	mov edx, 4720
	mov ecx, 4912
	call {vg_p384_mul_mod_p}
	mov esi, 5200
	mov edx, 4960
	mov ecx, 5152
	call {vg_p384_mul_mod_p}
	mov esi, 5440
	mov edx, 5200
	mov ecx, 5392
	call {vg_p384_mul_mod_p}
	mov esi, 5680
	mov edx, 5440
	mov ecx, 5632
	call {vg_p384_mul_mod_p}
	mov esi, 5920
	mov edx, 5680
	mov ecx, 5872
	call {vg_p384_mul_mod_p}
	mov esi, 6160
	mov edx, 5920
	mov ecx, 6112
	call {vg_p384_mul_mod_p}
	mov esi, 6400
	mov edx, 6160
	mov ecx, 6352
	call {vg_p384_mul_mod_p}
	mov esi, 6640
	mov edx, 6400
	mov ecx, 6592
	call {vg_p384_mul_mod_p}
	mov esi, 6880
	mov edx, 6640
	mov ecx, 6832
	call {vg_p384_mul_mod_p}
	mov esi, 7120
	mov edx, 6880
	mov ecx, 7072
	call {vg_p384_mul_mod_p}
	mov esi, 7360
	mov edx, 7120
	mov ecx, 7312
	call {vg_p384_mul_mod_p}
	mov esi, 7600
	mov edx, 7360
	mov ecx, 7552
	call {vg_p384_mul_mod_p}
	mov esi, 832
	mov edx, 7600
	mov ecx, 7792
	call {vg_p384_mul_mod_p}
	mov r9d, 3008
	mov r8d, 3568
	call {vg_p384_copy}
	mov r9d, 3056
	mov r8d, 3616
	call {vg_p384_copy}
	mov r9d, 3104
	mov r8d, 3664
	call {vg_p384_copy}
	mov r9d, 3152
	mov r8d, 3712
	call {vg_p384_copy}
	mov r9d, 3200
	mov r8d, 3760
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+3808]
	mov QWORD PTR [rdi+3248], rax
	mov rax, QWORD PTR [rdi+3816]
	mov QWORD PTR [rdi+3256], rax
	mov rax, QWORD PTR [rdi+3824]
	mov QWORD PTR [rdi+3264], rax
	mov rax, QWORD PTR [rdi+3832]
	mov QWORD PTR [rdi+3272], rax
	mov rax, QWORD PTR [rdi+3840]
	mov QWORD PTR [rdi+3280], rax
	mov r9d, 3288
	mov r8d, 1504
	call {vg_p384_copy}
	mov r9d, 880
	mov r8d, 64
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 832
	call {vg_p384_copy}
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r9d, 7936
	mov r8d, 1456
	call {vg_p384_copy}
	mov r9d, 1504
	mov r8d, 3288
	call {vg_p384_copy}
	mov r9d, 3568
	mov r8d, 3008
	call {vg_p384_copy}
	mov r9d, 3616
	mov r8d, 3056
	call {vg_p384_copy}
	mov r9d, 3664
	mov r8d, 3104
	call {vg_p384_copy}
	mov r9d, 3712
	mov r8d, 3152
	call {vg_p384_copy}
	mov r9d, 3760
	mov r8d, 3200
	call {vg_p384_copy}
	mov rax, QWORD PTR [rdi+3248]
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3256]
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3264]
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3272]
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3280]
	mov QWORD PTR [rdi+3840], rax
	mov ebx, 7600
23:
	mov esi, 880
	mov edx, 7936
	lea rcx, QWORD PTR [rbx]
	call {vg_p384_mul_mod_p}
	mov esi, 7936
	mov edx, 7936
	lea rcx, QWORD PTR [rbx+192]
	call {vg_p384_mul_mod_p}
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	lea rsi, QWORD PTR [rbx+96]
	lea rdx, QWORD PTR [rbx+96]
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	lea rsi, QWORD PTR [rbx+144]
	lea rdx, QWORD PTR [rbx+144]
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	sub rbx, 240
	cmp rbx, 4240
	jne 23b
	mov esi, 880
	mov edx, 7936
	mov ecx, 4192
	call {vg_p384_mul_mod_p}
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4432
	call {vg_p384_mul_mod_p}
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov esi, 4336
	mov edx, 4336
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov esi, 4384
	mov edx, 4384
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov esi, 928
	mov edx, 7936
	mov ecx, 7936
	call {vg_p384_mul_mod_p}
	mov esi, 4096
	mov edx, 4096
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov esi, 976
	mov edx, 928
	mov ecx, 7936
	call {vg_p384_mul_mod_p}
	mov esi, 4144
	mov edx, 4144
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rdx, rdi
	add rdx, 4096
	mov ecx, 16
24:
	movabs rax, -4294967295
	mov QWORD PTR [rdx+96], rax
	mov eax, -1
	mov QWORD PTR [rdx+104], rax
	mov eax, 1
	mov QWORD PTR [rdx+112], rax
	xor eax, eax
	mov QWORD PTR [rdx+120], rax
	mov QWORD PTR [rdx+128], rax
	mov QWORD PTR [rdx+136], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdx+144], rax
	mov eax, -1
	mov QWORD PTR [rdx+152], rax
	mov eax, 1
	mov QWORD PTR [rdx+160], rax
	xor eax, eax
	mov QWORD PTR [rdx+168], rax
	mov QWORD PTR [rdx+176], rax
	mov QWORD PTR [rdx+184], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdx+192], rax
	mov eax, -1
	mov QWORD PTR [rdx+200], rax
	mov eax, 1
	mov QWORD PTR [rdx+208], rax
	xor eax, eax
	mov QWORD PTR [rdx+216], rax
	mov QWORD PTR [rdx+224], rax
	mov QWORD PTR [rdx+232], rax
	add rdx, 240
	sub rcx, 1
	jne 24b
	mov r9d, 736
	mov r8d, 208
	call {vg_p384_copy}
	mov r9d, 784
	mov r8d, 208
	call {vg_p384_copy}
	mov r9d, 832
	mov r8d, 208
	call {vg_p384_copy}
	mov ebx, 78
25:
	sub rbx, 1
	cmp rbx, 77
	je 26f
	add rbx, 20480
27:
	call {vg_p384_double_in}
	sub rbx, 4096
	cmp rbx, 4096
	jae 27b
26:
	mov rax, rbx
	mov ecx, 5
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3572]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3571]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3570]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3569]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3568]
	add rax, rdx
	sub rax, 16
	mov rdx, rax
	shr rdx, 63
	xor r8d, r8d
	sub r8, rdx
	xor rax, r8
	sub rax, r8
	mov r8, rax
	mov rdx, rdi
	add rdx, 4096
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	mov ecx, 1
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+16]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+32]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+48]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+64]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+80]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 2
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+240]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+256]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+272]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+288]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+304]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+320]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 3
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+480]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+496]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+512]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+528]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+544]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+560]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 4
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+720]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+736]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+752]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+768]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+784]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+800]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 5
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+960]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+976]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+992]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1008]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1024]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1040]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 6
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1200]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1216]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1232]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1248]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1264]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1280]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 7
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1440]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1456]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1472]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1488]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1504]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1520]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 8
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1680]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1696]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1712]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1728]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1744]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1760]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 9
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1920]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1936]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1952]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1968]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1984]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2000]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 10
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2160]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2176]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2192]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2208]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2224]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2240]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 11
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2400]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2416]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2432]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2448]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2464]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2480]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 12
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2640]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2656]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2672]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2688]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2704]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2720]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 13
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+2880]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2896]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2912]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2928]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2944]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+2960]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 14
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+3120]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3136]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3152]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3168]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3184]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3200]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 15
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+3360]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3376]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3392]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3408]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3424]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3440]
	pand xmm14, xmm15
	por xmm5, xmm14
	mov ecx, 16
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+3600]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3616]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3632]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3648]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3664]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+3680]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu XMMWORD PTR [rdi+7936], xmm0
	movdqu XMMWORD PTR [rdi+7952], xmm1
	movdqu XMMWORD PTR [rdi+7968], xmm2
	movdqu XMMWORD PTR [rdi+7984], xmm3
	movdqu XMMWORD PTR [rdi+8000], xmm4
	movdqu XMMWORD PTR [rdi+8016], xmm5
	movabs rax, -4294967295
	mov QWORD PTR [rdi+8032], rax
	mov eax, -1
	mov QWORD PTR [rdi+8040], rax
	mov eax, 1
	mov QWORD PTR [rdi+8048], rax
	xor eax, eax
	mov QWORD PTR [rdi+8056], rax
	mov QWORD PTR [rdi+8064], rax
	mov QWORD PTR [rdi+8072], rax
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+7984]
	sbb r9, QWORD PTR [rdi+7992]
	sbb r10, QWORD PTR [rdi+8000]
	sbb r11, QWORD PTR [rdi+8008]
	sbb r12, QWORD PTR [rdi+8016]
	sbb r13, QWORD PTR [rdi+8024]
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
	mov rax, rbx
	mov ecx, 5
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+3572]
	sub rax, 1
	mov rcx, rax
	mov r9d, 7984
	mov r8d, 7984
	mov r11d, 1504
	call {vg_p384_select}
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 1216
	mov edx, 7936
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 1264
	mov edx, 832
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 1264
	mov edx, 7984
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 736
	call {vg_p384_sub}
	mov esi, 1264
	mov edx, 1264
	mov ecx, 784
	call {vg_p384_sub}
	mov esi, 1312
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1360
	mov edx, 1216
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 736
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov esi, 880
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov esi, 880
	mov edx, 880
	mov ecx, 1360
	call {vg_p384_sub}
	mov esi, 1408
	mov edx, 1312
	mov ecx, 1312
	call {vg_p384_add}
	mov esi, 880
	mov edx, 880
	mov ecx, 1408
	call {vg_p384_sub}
	mov esi, 1312
	mov edx, 1312
	mov ecx, 880
	call {vg_p384_sub}
	mov esi, 1312
	mov edx, 1264
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov esi, 1360
	mov edx, 784
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov esi, 928
	mov edx, 1312
	mov ecx, 1360
	call {vg_p384_sub}
	mov esi, 976
	mov edx, 832
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rax, QWORD PTR [rdi+832]
	or rax, QWORD PTR [rdi+840]
	or rax, QWORD PTR [rdi+848]
	or rax, QWORD PTR [rdi+856]
	or rax, QWORD PTR [rdi+864]
	or rax, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov r9d, 880
	mov r8d, 7936
	mov r11d, 880
	call {vg_p384_select}
	mov r9d, 928
	mov r8d, 7984
	mov r11d, 928
	call {vg_p384_select}
	mov r9d, 976
	mov r8d, 8032
	mov r11d, 976
	call {vg_p384_select}
	mov rax, rbx
	mov ecx, 5
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3572]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3571]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3570]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3569]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+3568]
	add rax, rdx
	sub rax, 16
	mov rdx, rax
	shr rdx, 63
	xor r8d, r8d
	sub r8, rdx
	xor rax, r8
	sub rax, r8
	mov r8, rax
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	mov r9d, 736
	mov r8d, 880
	mov r11d, 736
	call {vg_p384_select}
	mov r9d, 784
	mov r8d, 928
	mov r11d, 784
	call {vg_p384_select}
	mov r9d, 832
	mov r8d, 976
	mov r11d, 832
	call {vg_p384_select}
	test rbx, rbx
	jne 25b
	mov rax, QWORD PTR [rdi+832]
	or rax, QWORD PTR [rdi+840]
	or rax, QWORD PTR [rdi+848]
	or rax, QWORD PTR [rdi+856]
	or rax, QWORD PTR [rdi+864]
	or rax, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov r9d, 784
	mov r8d, 208
	mov r11d, 784
	call {vg_p384_select}
	xor rcx, -1
	movabs rax, -4294967295
	and rax, rcx
	or rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+784], rax
	mov eax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+792], rax
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+800], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+808], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+816], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+824], rax
	mov esi, 736
	mov edx, 736
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov esi, 832
	mov edx, 1168
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov r9d, 880
	mov r8d, 64
	call {vg_p384_copy}
	mov r9d, 928
	mov r8d, 832
	call {vg_p384_copy}
	movabs rax, 4294967297
	mov QWORD PTR [rdi+4048], rax
	xor eax, eax
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -17592186042368
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -17592186044416
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 17592186046463
	mov QWORD PTR [rdi+1536], rax
	mov eax, 2048
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	call {vg_ecdh_p384_middle}
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	add rsp, 8
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	ret
	.p2align 6
