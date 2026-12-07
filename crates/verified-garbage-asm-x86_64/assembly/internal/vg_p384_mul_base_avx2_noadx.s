// The functions of `src/internal/vg_p384_mul_base_avx2_noadx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_base_avx2_noadx:
	mov QWORD PTR [rdi+6080], rbx
	mov QWORD PTR [rdi+6088], rbp
	mov QWORD PTR [rdi+6096], r12
	mov QWORD PTR [rdi+6104], r13
	mov QWORD PTR [rdi+6112], r14
	mov QWORD PTR [rdi+6120], r15
	xor eax, eax
	mov QWORD PTR [rdi+3776], rax
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3784], rax
	mov rax, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3824], rax
	movabs rax, -1374695839762142861
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rdi+1032], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rdi+1040], rax
	mov rax, -1
	mov QWORD PTR [rdi+1048], rax
	mov QWORD PTR [rdi+1056], rax
	mov QWORD PTR [rdi+1064], rax
	mov r8, QWORD PTR [rdi+1024]
	sub r8, QWORD PTR [rdi+3784]
	mov QWORD PTR [rdi+1024], r8
	mov r8, QWORD PTR [rdi+1032]
	sbb r8, QWORD PTR [rdi+3792]
	mov QWORD PTR [rdi+1032], r8
	mov r8, QWORD PTR [rdi+1040]
	sbb r8, QWORD PTR [rdi+3800]
	mov QWORD PTR [rdi+1040], r8
	mov r8, QWORD PTR [rdi+1048]
	sbb r8, QWORD PTR [rdi+3808]
	mov QWORD PTR [rdi+1048], r8
	mov r8, QWORD PTR [rdi+1056]
	sbb r8, QWORD PTR [rdi+3816]
	mov QWORD PTR [rdi+1056], r8
	mov r8, QWORD PTR [rdi+1064]
	sbb r8, QWORD PTR [rdi+3824]
	mov QWORD PTR [rdi+1064], r8
	mov rcx, QWORD PTR [rdi+3784]
	and rcx, 1
	sub rcx, 1
	mov rax, QWORD PTR [rdi+3784]
	mov rdx, QWORD PTR [rdi+1024]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3784], rax
	mov rax, QWORD PTR [rdi+3792]
	mov rdx, QWORD PTR [rdi+1032]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3800]
	mov rdx, QWORD PTR [rdi+1040]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3808]
	mov rdx, QWORD PTR [rdi+1048]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3816]
	mov rdx, QWORD PTR [rdi+1056]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3824]
	mov rdx, QWORD PTR [rdi+1064]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3824], rax
	movabs rax, 281341832724486
	mov QWORD PTR [rdi+6016], rax
	movabs rax, 281474974154751
	mov QWORD PTR [rdi+6024], rax
	movabs rax, 281466386776043
	mov QWORD PTR [rdi+6032], rax
	movabs rax, 281474976448511
	mov QWORD PTR [rdi+6040], rax
	movabs rax, 281462091808762
	mov QWORD PTR [rdi+6048], rax
	mov eax, 196607
	mov QWORD PTR [rdi+6056], rax
	movabs rax, 85899345932
	mov QWORD PTR [rdi+6064], rax
	mov eax, 1310720
	mov QWORD PTR [rdi+6072], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3296], rax
	mov QWORD PTR [rdi+3304], rax
	mov QWORD PTR [rdi+3312], rax
	mov QWORD PTR [rdi+3320], rax
	mov eax, 16777215
	mov QWORD PTR [rdi+3328], rax
	mov QWORD PTR [rdi+3336], rax
	mov QWORD PTR [rdi+3344], rax
	mov QWORD PTR [rdi+3352], rax
	movabs rax, 4611756387171549184
	mov QWORD PTR [rdi+3360], rax
	mov QWORD PTR [rdi+3368], rax
	mov QWORD PTR [rdi+3376], rax
	mov QWORD PTR [rdi+3384], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+3392], rax
	mov QWORD PTR [rdi+3400], rax
	mov QWORD PTR [rdi+3408], rax
	mov QWORD PTR [rdi+3416], rax
	movabs rax, 4611615649683177472
	mov QWORD PTR [rdi+3424], rax
	mov QWORD PTR [rdi+3432], rax
	mov QWORD PTR [rdi+3440], rax
	mov QWORD PTR [rdi+3448], rax
	movabs rax, 4611686018427387904
	mov QWORD PTR [rdi+3456], rax
	mov QWORD PTR [rdi+3464], rax
	mov QWORD PTR [rdi+3472], rax
	mov QWORD PTR [rdi+3480], rax
	movabs rax, 70368744177664
	mov QWORD PTR [rdi+3488], rax
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov r10, rdi
	add r10, 3296
	xor ebx, ebx
	call {vg_p384_comb_point_avx2}
	xor eax, eax
	mov QWORD PTR [rdi+2296], rax
	mov QWORD PTR [rdi+2328], rax
	mov QWORD PTR [rdi+2360], rax
	mov QWORD PTR [rdi+2392], rax
	mov QWORD PTR [rdi+2424], rax
	mov QWORD PTR [rdi+2456], rax
	mov QWORD PTR [rdi+2488], rax
	mov eax, 1
	mov QWORD PTR [rdi+2264], rax
	vmovdqu ymm0, YMMWORD PTR [rdi+2240]
	vpermq ymm0, ymm0, 31
	vmovdqu ymm1, YMMWORD PTR [rdi+2272]
	vpermq ymm1, ymm1, 31
	vmovdqu ymm2, YMMWORD PTR [rdi+2304]
	vpermq ymm2, ymm2, 31
	vmovdqu ymm3, YMMWORD PTR [rdi+2336]
	vpermq ymm3, ymm3, 31
	vmovdqu ymm4, YMMWORD PTR [rdi+2368]
	vpermq ymm4, ymm4, 31
	vmovdqu ymm5, YMMWORD PTR [rdi+2400]
	vpermq ymm5, ymm5, 31
	vmovdqu ymm6, YMMWORD PTR [rdi+2432]
	vpermq ymm6, ymm6, 31
	vmovdqu ymm7, YMMWORD PTR [rdi+2464]
	vpermq ymm7, ymm7, 31
	vmovdqu ymm8, YMMWORD PTR [rdi+6016]
	vpermq ymm8, ymm8, 0
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6016]
	vpermq ymm8, ymm8, 85
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6016]
	vpermq ymm8, ymm8, 170
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6016]
	vpermq ymm8, ymm8, 255
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6048]
	vpermq ymm8, ymm8, 0
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6048]
	vpermq ymm8, ymm8, 85
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6048]
	vpermq ymm8, ymm8, 170
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+6048]
	vpermq ymm8, ymm8, 255
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vmovdqu YMMWORD PTR [rdi+2752], ymm0
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vmovdqu YMMWORD PTR [rdi+2784], ymm1
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vmovdqu YMMWORD PTR [rdi+2816], ymm2
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vmovdqu YMMWORD PTR [rdi+2848], ymm3
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vmovdqu YMMWORD PTR [rdi+2880], ymm4
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vmovdqu YMMWORD PTR [rdi+2912], ymm5
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vmovdqu YMMWORD PTR [rdi+2944], ymm6
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	vmovdqu YMMWORD PTR [rdi+2976], ymm7
	xor r12d, r12d
	sub r12, 1
20:
	mov QWORD PTR [r10+224], r12
	mov QWORD PTR [r10+232], r12
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	add rbx, 1
	cmp rbx, 55
	je 21f
	call {vg_p384_comb_point_avx2}
21:
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+2496]
	vmovdqu ymm9, YMMWORD PTR [rdi+2752]
	vmovdqu ymm8, YMMWORD PTR [rdi+2240]
	vpblendd ymm0, ymm0, ymm9, 240
	vpblendd ymm8, ymm8, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm1, YMMWORD PTR [rdi+2528]
	vmovdqu ymm9, YMMWORD PTR [rdi+2784]
	vmovdqu ymm8, YMMWORD PTR [rdi+2272]
	vpblendd ymm1, ymm1, ymm9, 240
	vpblendd ymm8, ymm8, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+2560]
	vmovdqu ymm9, YMMWORD PTR [rdi+2816]
	vmovdqu ymm8, YMMWORD PTR [rdi+2304]
	vpblendd ymm2, ymm2, ymm9, 240
	vpblendd ymm8, ymm8, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm3, YMMWORD PTR [rdi+2592]
	vmovdqu ymm9, YMMWORD PTR [rdi+2848]
	vmovdqu ymm8, YMMWORD PTR [rdi+2336]
	vpblendd ymm3, ymm3, ymm9, 240
	vpblendd ymm8, ymm8, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm4, YMMWORD PTR [rdi+2624]
	vmovdqu ymm9, YMMWORD PTR [rdi+2880]
	vmovdqu ymm8, YMMWORD PTR [rdi+2368]
	vpblendd ymm4, ymm4, ymm9, 240
	vpblendd ymm8, ymm8, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm5, YMMWORD PTR [rdi+2656]
	vmovdqu ymm9, YMMWORD PTR [rdi+2912]
	vmovdqu ymm8, YMMWORD PTR [rdi+2400]
	vpblendd ymm5, ymm5, ymm9, 240
	vpblendd ymm8, ymm8, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm6, YMMWORD PTR [rdi+2688]
	vmovdqu ymm9, YMMWORD PTR [rdi+2944]
	vmovdqu ymm8, YMMWORD PTR [rdi+2432]
	vpblendd ymm6, ymm6, ymm9, 240
	vpblendd ymm8, ymm8, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm7, YMMWORD PTR [rdi+2720]
	vmovdqu ymm9, YMMWORD PTR [rdi+2976]
	vmovdqu ymm8, YMMWORD PTR [rdi+2464]
	vpblendd ymm7, ymm7, ymm9, 240
	vpblendd ymm8, ymm8, ymm9, 240
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	vpermq ymm8, ymm0, 255
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vpermq ymm9, ymm9, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+2752]
	vpblendd ymm9, ymm9, ymm10, 192
	vpblendd ymm9, ymm9, ymm0, 3
	vmovdqa ymm0, ymm9
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu YMMWORD PTR [rdi+2272], ymm1
	vpermq ymm8, ymm1, 255
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vpermq ymm9, ymm9, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+2784]
	vpblendd ymm9, ymm9, ymm10, 192
	vpblendd ymm9, ymm9, ymm1, 3
	vmovdqa ymm1, ymm9
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu YMMWORD PTR [rdi+2304], ymm2
	vpermq ymm8, ymm2, 255
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vpermq ymm9, ymm9, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+2816]
	vpblendd ymm9, ymm9, ymm10, 192
	vpblendd ymm9, ymm9, ymm2, 3
	vmovdqa ymm2, ymm9
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu YMMWORD PTR [rdi+2336], ymm3
	vpermq ymm8, ymm3, 255
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vpermq ymm9, ymm9, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+2848]
	vpblendd ymm9, ymm9, ymm10, 192
	vpblendd ymm9, ymm9, ymm3, 3
	vmovdqa ymm3, ymm9
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu YMMWORD PTR [rdi+2368], ymm4
	vpermq ymm8, ymm4, 255
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vpermq ymm9, ymm9, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+2880]
	vpblendd ymm9, ymm9, ymm10, 192
	vpblendd ymm9, ymm9, ymm4, 3
	vmovdqa ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu YMMWORD PTR [rdi+2400], ymm5
	vpermq ymm8, ymm5, 255
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vpermq ymm9, ymm9, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+2912]
	vpblendd ymm9, ymm9, ymm10, 192
	vpblendd ymm9, ymm9, ymm5, 3
	vmovdqa ymm5, ymm9
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu YMMWORD PTR [rdi+2432], ymm6
	vpermq ymm8, ymm6, 255
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vpermq ymm9, ymm9, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+2944]
	vpblendd ymm9, ymm9, ymm10, 192
	vpblendd ymm9, ymm9, ymm6, 3
	vmovdqa ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu YMMWORD PTR [rdi+2464], ymm7
	vpermq ymm8, ymm7, 255
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vpermq ymm9, ymm9, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+2976]
	vpblendd ymm9, ymm9, ymm10, 192
	vpblendd ymm9, ymm9, ymm7, 3
	vmovdqa ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm8, ymm0, 255
	vpaddq ymm9, ymm0, ymm0
	vpaddq ymm9, ymm9, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+2240]
	vpsubq ymm9, ymm10, ymm9
	vpsubq ymm11, ymm0, ymm9
	vpblendd ymm8, ymm8, ymm11, 48
	vpblendd ymm0, ymm0, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vpermq ymm9, ymm9, 149
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2752]
	vpblendd ymm9, ymm9, ymm11, 48
	vmovdqa ymm0, ymm9
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm8, ymm1, 255
	vpaddq ymm9, ymm1, ymm1
	vpaddq ymm9, ymm9, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+2272]
	vpsubq ymm9, ymm10, ymm9
	vpsubq ymm11, ymm1, ymm9
	vpblendd ymm8, ymm8, ymm11, 48
	vpblendd ymm1, ymm1, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vpermq ymm9, ymm9, 149
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2784]
	vpblendd ymm9, ymm9, ymm11, 48
	vmovdqa ymm1, ymm9
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm8, ymm2, 255
	vpaddq ymm9, ymm2, ymm2
	vpaddq ymm9, ymm9, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+2304]
	vpsubq ymm9, ymm10, ymm9
	vpsubq ymm11, ymm2, ymm9
	vpblendd ymm8, ymm8, ymm11, 48
	vpblendd ymm2, ymm2, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vpermq ymm9, ymm9, 149
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2816]
	vpblendd ymm9, ymm9, ymm11, 48
	vmovdqa ymm2, ymm9
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm8, ymm3, 255
	vpaddq ymm9, ymm3, ymm3
	vpaddq ymm9, ymm9, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+2336]
	vpsubq ymm9, ymm10, ymm9
	vpsubq ymm11, ymm3, ymm9
	vpblendd ymm8, ymm8, ymm11, 48
	vpblendd ymm3, ymm3, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vpermq ymm9, ymm9, 149
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2848]
	vpblendd ymm9, ymm9, ymm11, 48
	vmovdqa ymm3, ymm9
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm8, ymm4, 255
	vpaddq ymm9, ymm4, ymm4
	vpaddq ymm9, ymm9, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+2368]
	vpsubq ymm9, ymm10, ymm9
	vpsubq ymm11, ymm4, ymm9
	vpblendd ymm8, ymm8, ymm11, 48
	vpblendd ymm4, ymm4, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vpermq ymm9, ymm9, 149
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2880]
	vpblendd ymm9, ymm9, ymm11, 48
	vmovdqa ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm8, ymm5, 255
	vpaddq ymm9, ymm5, ymm5
	vpaddq ymm9, ymm9, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+2400]
	vpsubq ymm9, ymm10, ymm9
	vpsubq ymm11, ymm5, ymm9
	vpblendd ymm8, ymm8, ymm11, 48
	vpblendd ymm5, ymm5, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vpermq ymm9, ymm9, 149
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2912]
	vpblendd ymm9, ymm9, ymm11, 48
	vmovdqa ymm5, ymm9
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm8, ymm6, 255
	vpaddq ymm9, ymm6, ymm6
	vpaddq ymm9, ymm9, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+2432]
	vpsubq ymm9, ymm10, ymm9
	vpsubq ymm11, ymm6, ymm9
	vpblendd ymm8, ymm8, ymm11, 48
	vpblendd ymm6, ymm6, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vpermq ymm9, ymm9, 149
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2944]
	vpblendd ymm9, ymm9, ymm11, 48
	vmovdqa ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm8, ymm7, 255
	vpaddq ymm9, ymm7, ymm7
	vpaddq ymm9, ymm9, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+2464]
	vpsubq ymm9, ymm10, ymm9
	vpsubq ymm11, ymm7, ymm9
	vpblendd ymm8, ymm8, ymm11, 48
	vpblendd ymm7, ymm7, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vpermq ymm9, ymm9, 149
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2976]
	vpblendd ymm9, ymm9, ymm11, 48
	vmovdqa ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vmovdqu ymm12, YMMWORD PTR [r10+224]
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+3008]
	vmovdqa ymm10, ymm9
	vpblendd ymm10, ymm10, ymm0, 3
	vpermq ymm10, ymm10, 161
	vpermq ymm11, ymm0, 255
	vpsubq ymm11, ymm0, ymm11
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+2496]
	vpsubq ymm11, ymm11, ymm10
	vpand ymm11, ymm11, ymm12
	vpaddq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+2496], ymm10
	vpblendd ymm9, ymm9, ymm0, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2240]
	vpsubq ymm11, ymm11, ymm9
	vpand ymm11, ymm11, ymm12
	vpaddq ymm9, ymm9, ymm11
	vpermq ymm9, ymm9, 21
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+2752], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3040]
	vmovdqa ymm10, ymm9
	vpblendd ymm10, ymm10, ymm1, 3
	vpermq ymm10, ymm10, 161
	vpermq ymm11, ymm1, 255
	vpsubq ymm11, ymm1, ymm11
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+2528]
	vpsubq ymm11, ymm11, ymm10
	vpand ymm11, ymm11, ymm12
	vpaddq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+2528], ymm10
	vpblendd ymm9, ymm9, ymm1, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2272]
	vpsubq ymm11, ymm11, ymm9
	vpand ymm11, ymm11, ymm12
	vpaddq ymm9, ymm9, ymm11
	vpermq ymm9, ymm9, 21
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+2784], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3072]
	vmovdqa ymm10, ymm9
	vpblendd ymm10, ymm10, ymm2, 3
	vpermq ymm10, ymm10, 161
	vpermq ymm11, ymm2, 255
	vpsubq ymm11, ymm2, ymm11
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+2560]
	vpsubq ymm11, ymm11, ymm10
	vpand ymm11, ymm11, ymm12
	vpaddq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+2560], ymm10
	vpblendd ymm9, ymm9, ymm2, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2304]
	vpsubq ymm11, ymm11, ymm9
	vpand ymm11, ymm11, ymm12
	vpaddq ymm9, ymm9, ymm11
	vpermq ymm9, ymm9, 21
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+2816], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3104]
	vmovdqa ymm10, ymm9
	vpblendd ymm10, ymm10, ymm3, 3
	vpermq ymm10, ymm10, 161
	vpermq ymm11, ymm3, 255
	vpsubq ymm11, ymm3, ymm11
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+2592]
	vpsubq ymm11, ymm11, ymm10
	vpand ymm11, ymm11, ymm12
	vpaddq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+2592], ymm10
	vpblendd ymm9, ymm9, ymm3, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2336]
	vpsubq ymm11, ymm11, ymm9
	vpand ymm11, ymm11, ymm12
	vpaddq ymm9, ymm9, ymm11
	vpermq ymm9, ymm9, 21
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+2848], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3136]
	vmovdqa ymm10, ymm9
	vpblendd ymm10, ymm10, ymm4, 3
	vpermq ymm10, ymm10, 161
	vpermq ymm11, ymm4, 255
	vpsubq ymm11, ymm4, ymm11
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+2624]
	vpsubq ymm11, ymm11, ymm10
	vpand ymm11, ymm11, ymm12
	vpaddq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+2624], ymm10
	vpblendd ymm9, ymm9, ymm4, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2368]
	vpsubq ymm11, ymm11, ymm9
	vpand ymm11, ymm11, ymm12
	vpaddq ymm9, ymm9, ymm11
	vpermq ymm9, ymm9, 21
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+2880], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3168]
	vmovdqa ymm10, ymm9
	vpblendd ymm10, ymm10, ymm5, 3
	vpermq ymm10, ymm10, 161
	vpermq ymm11, ymm5, 255
	vpsubq ymm11, ymm5, ymm11
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+2656]
	vpsubq ymm11, ymm11, ymm10
	vpand ymm11, ymm11, ymm12
	vpaddq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+2656], ymm10
	vpblendd ymm9, ymm9, ymm5, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2400]
	vpsubq ymm11, ymm11, ymm9
	vpand ymm11, ymm11, ymm12
	vpaddq ymm9, ymm9, ymm11
	vpermq ymm9, ymm9, 21
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+2912], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3200]
	vmovdqa ymm10, ymm9
	vpblendd ymm10, ymm10, ymm6, 3
	vpermq ymm10, ymm10, 161
	vpermq ymm11, ymm6, 255
	vpsubq ymm11, ymm6, ymm11
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+2688]
	vpsubq ymm11, ymm11, ymm10
	vpand ymm11, ymm11, ymm12
	vpaddq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+2688], ymm10
	vpblendd ymm9, ymm9, ymm6, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2432]
	vpsubq ymm11, ymm11, ymm9
	vpand ymm11, ymm11, ymm12
	vpaddq ymm9, ymm9, ymm11
	vpermq ymm9, ymm9, 21
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+2944], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3232]
	vmovdqa ymm10, ymm9
	vpblendd ymm10, ymm10, ymm7, 3
	vpermq ymm10, ymm10, 161
	vpermq ymm11, ymm7, 255
	vpsubq ymm11, ymm7, ymm11
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+2720]
	vpsubq ymm11, ymm11, ymm10
	vpand ymm11, ymm11, ymm12
	vpaddq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+2720], ymm10
	vpblendd ymm9, ymm9, ymm7, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+2464]
	vpsubq ymm11, ymm11, ymm9
	vpand ymm11, ymm11, ymm12
	vpaddq ymm9, ymm9, ymm11
	vpermq ymm9, ymm9, 21
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+2976], ymm9
	cmp rbx, 55
	jne 20b
	vmovdqu ymm0, YMMWORD PTR [rdi+2496]
	vpermq ymm8, ymm0, 81
	vpermq ymm0, ymm0, 11
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm1, YMMWORD PTR [rdi+2528]
	vpermq ymm8, ymm1, 81
	vpermq ymm1, ymm1, 11
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+2560]
	vpermq ymm8, ymm2, 81
	vpermq ymm2, ymm2, 11
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm3, YMMWORD PTR [rdi+2592]
	vpermq ymm8, ymm3, 81
	vpermq ymm3, ymm3, 11
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm4, YMMWORD PTR [rdi+2624]
	vpermq ymm8, ymm4, 81
	vpermq ymm4, ymm4, 11
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm5, YMMWORD PTR [rdi+2656]
	vpermq ymm8, ymm5, 81
	vpermq ymm5, ymm5, 11
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm6, YMMWORD PTR [rdi+2688]
	vpermq ymm8, ymm6, 81
	vpermq ymm6, ymm6, 11
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm7, YMMWORD PTR [rdi+2720]
	vpermq ymm8, ymm7, 81
	vpermq ymm7, ymm7, 11
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
	vpsrlq ymm8, ymm7, 48
	vpsllq ymm9, ymm8, 32
	vpaddq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vpaddq ymm2, ymm2, ymm8
	vpaddq ymm2, ymm2, ymm9
	vmovdqu ymm15, YMMWORD PTR [r10]
	vpand ymm7, ymm7, ymm15
	vpsrlq ymm10, ymm6, 48
	vpaddq ymm7, ymm7, ymm10
	vpand ymm6, ymm6, ymm15
	vpsrlq ymm10, ymm5, 48
	vpaddq ymm6, ymm6, ymm10
	vpand ymm5, ymm5, ymm15
	vpsrlq ymm10, ymm4, 48
	vpaddq ymm5, ymm5, ymm10
	vpand ymm4, ymm4, ymm15
	vpsrlq ymm10, ymm3, 48
	vpaddq ymm4, ymm4, ymm10
	vpand ymm3, ymm3, ymm15
	vpsrlq ymm10, ymm2, 48
	vpaddq ymm3, ymm3, ymm10
	vpand ymm2, ymm2, ymm15
	vpsrlq ymm10, ymm1, 48
	vpaddq ymm2, ymm2, ymm10
	vpand ymm1, ymm1, ymm15
	vpsrlq ymm10, ymm0, 48
	vpaddq ymm1, ymm1, ymm10
	vpand ymm0, ymm0, ymm15
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vzeroupper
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
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], rdx
	mov QWORD PTR [rdi+776], r11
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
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
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], rax
	mov QWORD PTR [rdi+800], r9
	mov QWORD PTR [rdi+808], r10
	mov QWORD PTR [rdi+816], rdx
	mov QWORD PTR [rdi+824], r11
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	movabs rax, -8589934591
	mov QWORD PTR [rdi+880], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+888], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+896], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+904], rax
	mov eax, 1
	mov QWORD PTR [rdi+912], rax
	xor eax, eax
	mov QWORD PTR [rdi+920], rax
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1024], r8
	mov QWORD PTR [rdi+1032], r9
	mov QWORD PTR [rdi+1040], r10
	mov QWORD PTR [rdi+1048], r11
	mov QWORD PTR [rdi+1056], r12
	mov QWORD PTR [rdi+1064], r13
	mov rcx, QWORD PTR [rdi+1552]
	and rcx, 1
	sub rcx, 1
	mov rax, QWORD PTR [rdi+784]
	mov rdx, QWORD PTR [rdi+1024]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+792]
	mov rdx, QWORD PTR [rdi+1032]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+800]
	mov rdx, QWORD PTR [rdi+1040]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+808]
	mov rdx, QWORD PTR [rdi+1048]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+816]
	mov rdx, QWORD PTR [rdi+1056]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+824]
	mov rdx, QWORD PTR [rdi+1064]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rbx, QWORD PTR [rdi+6080]
	mov rbp, QWORD PTR [rdi+6088]
	mov r12, QWORD PTR [rdi+6096]
	mov r13, QWORD PTR [rdi+6104]
	mov r14, QWORD PTR [rdi+6112]
	mov r15, QWORD PTR [rdi+6120]
	ret
	.p2align 6
