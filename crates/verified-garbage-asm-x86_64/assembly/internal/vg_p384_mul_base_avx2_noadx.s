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
	movabs rax, -8536024116973704378
	mov QWORD PTR [rdi+3776], rax
	movabs rax, 6049171194801269826
	mov QWORD PTR [rdi+3784], rax
	movabs rax, 2039665808462080272
	mov QWORD PTR [rdi+3792], rax
	xor eax, eax
	mov QWORD PTR [rdi+3800], rax
	mov QWORD PTR [rdi+3808], rax
	mov QWORD PTR [rdi+3816], rax
	mov QWORD PTR [rdi+3824], rax
	mov r8, QWORD PTR [rdi+3776]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3776], r8
	mov r8, QWORD PTR [rdi+3784]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3784], r8
	mov r8, QWORD PTR [rdi+3792]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3792], r8
	mov r8, QWORD PTR [rdi+3800]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3800], r8
	mov r8, QWORD PTR [rdi+3808]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3808], r8
	mov r8, QWORD PTR [rdi+3816]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3816], r8
	mov r8, QWORD PTR [rdi+3824]
	adc r8, 0
	mov QWORD PTR [rdi+3824], r8
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+3776]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+6272], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+6273], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+6274], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+6275], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+6276], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+6277], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+6278], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+6279], dl
	add rbx, 1
	cmp rbx, 56
	jne 20b
	mov rax, QWORD PTR [rdi+6649]
	mov QWORD PTR [rdi+7032], rax
	mov rax, QWORD PTR [rdi+6273]
	mov QWORD PTR [rdi+6656], rax
	mov rax, QWORD PTR [rdi+6281]
	mov QWORD PTR [rdi+6664], rax
	mov rax, QWORD PTR [rdi+6289]
	mov QWORD PTR [rdi+6672], rax
	mov rax, QWORD PTR [rdi+6297]
	mov QWORD PTR [rdi+6680], rax
	mov rax, QWORD PTR [rdi+6305]
	mov QWORD PTR [rdi+6688], rax
	mov rax, QWORD PTR [rdi+6313]
	mov QWORD PTR [rdi+6696], rax
	mov rax, QWORD PTR [rdi+6321]
	mov QWORD PTR [rdi+6704], rax
	mov rax, QWORD PTR [rdi+6329]
	mov QWORD PTR [rdi+6712], rax
	mov rax, QWORD PTR [rdi+6337]
	mov QWORD PTR [rdi+6720], rax
	mov rax, QWORD PTR [rdi+6345]
	mov QWORD PTR [rdi+6728], rax
	mov rax, QWORD PTR [rdi+6353]
	mov QWORD PTR [rdi+6736], rax
	mov rax, QWORD PTR [rdi+6361]
	mov QWORD PTR [rdi+6744], rax
	mov rax, QWORD PTR [rdi+6369]
	mov QWORD PTR [rdi+6752], rax
	mov rax, QWORD PTR [rdi+6377]
	mov QWORD PTR [rdi+6760], rax
	mov rax, QWORD PTR [rdi+6385]
	mov QWORD PTR [rdi+6768], rax
	mov rax, QWORD PTR [rdi+6393]
	mov QWORD PTR [rdi+6776], rax
	mov rax, QWORD PTR [rdi+6401]
	mov QWORD PTR [rdi+6784], rax
	mov rax, QWORD PTR [rdi+6409]
	mov QWORD PTR [rdi+6792], rax
	mov rax, QWORD PTR [rdi+6417]
	mov QWORD PTR [rdi+6800], rax
	mov rax, QWORD PTR [rdi+6425]
	mov QWORD PTR [rdi+6808], rax
	mov rax, QWORD PTR [rdi+6433]
	mov QWORD PTR [rdi+6816], rax
	mov rax, QWORD PTR [rdi+6441]
	mov QWORD PTR [rdi+6824], rax
	mov rax, QWORD PTR [rdi+6449]
	mov QWORD PTR [rdi+6832], rax
	mov rax, QWORD PTR [rdi+6457]
	mov QWORD PTR [rdi+6840], rax
	mov rax, QWORD PTR [rdi+6465]
	mov QWORD PTR [rdi+6848], rax
	mov rax, QWORD PTR [rdi+6473]
	mov QWORD PTR [rdi+6856], rax
	mov rax, QWORD PTR [rdi+6481]
	mov QWORD PTR [rdi+6864], rax
	mov rax, QWORD PTR [rdi+6489]
	mov QWORD PTR [rdi+6872], rax
	mov rax, QWORD PTR [rdi+6497]
	mov QWORD PTR [rdi+6880], rax
	mov rax, QWORD PTR [rdi+6505]
	mov QWORD PTR [rdi+6888], rax
	mov rax, QWORD PTR [rdi+6513]
	mov QWORD PTR [rdi+6896], rax
	mov rax, QWORD PTR [rdi+6521]
	mov QWORD PTR [rdi+6904], rax
	mov rax, QWORD PTR [rdi+6529]
	mov QWORD PTR [rdi+6912], rax
	mov rax, QWORD PTR [rdi+6537]
	mov QWORD PTR [rdi+6920], rax
	mov rax, QWORD PTR [rdi+6545]
	mov QWORD PTR [rdi+6928], rax
	mov rax, QWORD PTR [rdi+6553]
	mov QWORD PTR [rdi+6936], rax
	mov rax, QWORD PTR [rdi+6561]
	mov QWORD PTR [rdi+6944], rax
	mov rax, QWORD PTR [rdi+6569]
	mov QWORD PTR [rdi+6952], rax
	mov rax, QWORD PTR [rdi+6577]
	mov QWORD PTR [rdi+6960], rax
	mov rax, QWORD PTR [rdi+6585]
	mov QWORD PTR [rdi+6968], rax
	mov rax, QWORD PTR [rdi+6593]
	mov QWORD PTR [rdi+6976], rax
	mov rax, QWORD PTR [rdi+6601]
	mov QWORD PTR [rdi+6984], rax
	mov rax, QWORD PTR [rdi+6609]
	mov QWORD PTR [rdi+6992], rax
	mov rax, QWORD PTR [rdi+6617]
	mov QWORD PTR [rdi+7000], rax
	mov rax, QWORD PTR [rdi+6625]
	mov QWORD PTR [rdi+7008], rax
	mov rax, QWORD PTR [rdi+6633]
	mov QWORD PTR [rdi+7016], rax
	mov rax, QWORD PTR [rdi+6641]
	mov QWORD PTR [rdi+7024], rax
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
	call {vg_p384_hcomb_point_avx2}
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
21:
	mov QWORD PTR [r10+224], r12
	mov QWORD PTR [r10+232], r12
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	add rbx, 1
	cmp rbx, 32
	je 22f
	call {vg_p384_hcomb_point_avx2}
22:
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
	cmp rbx, 32
	jne 21b
	vmovdqu ymm0, YMMWORD PTR [rdi+2496]
	vmovdqu YMMWORD PTR [rdi+2752], ymm0
	vmovdqu ymm1, YMMWORD PTR [rdi+2528]
	vmovdqu YMMWORD PTR [rdi+2784], ymm1
	vmovdqu ymm2, YMMWORD PTR [rdi+2560]
	vmovdqu YMMWORD PTR [rdi+2816], ymm2
	vmovdqu ymm3, YMMWORD PTR [rdi+2592]
	vmovdqu YMMWORD PTR [rdi+2848], ymm3
	vmovdqu ymm4, YMMWORD PTR [rdi+2624]
	vmovdqu YMMWORD PTR [rdi+2880], ymm4
	vmovdqu ymm5, YMMWORD PTR [rdi+2656]
	vmovdqu YMMWORD PTR [rdi+2912], ymm5
	vmovdqu ymm6, YMMWORD PTR [rdi+2688]
	vmovdqu YMMWORD PTR [rdi+2944], ymm6
	vmovdqu ymm7, YMMWORD PTR [rdi+2720]
	vmovdqu YMMWORD PTR [rdi+2976], ymm7
	movabs rax, 281470681743361
	mov QWORD PTR [rdi+6016], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+6024], rax
	movabs rax, 4294967296
	mov QWORD PTR [rdi+6032], rax
	xor eax, eax
	mov QWORD PTR [rdi+6040], rax
	mov QWORD PTR [rdi+6048], rax
	mov QWORD PTR [rdi+6056], rax
	mov QWORD PTR [rdi+6064], rax
	mov QWORD PTR [rdi+6072], rax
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
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+2752]
	vpaddq ymm9, ymm0, ymm0
	vpermq ymm9, ymm9, 170
	vpblendd ymm0, ymm0, ymm9, 12
	vmovdqu ymm8, YMMWORD PTR [rdi+992]
	vpblendd ymm8, ymm8, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm1, YMMWORD PTR [rdi+2784]
	vpaddq ymm9, ymm1, ymm1
	vpermq ymm9, ymm9, 170
	vpblendd ymm1, ymm1, ymm9, 12
	vmovdqu ymm8, YMMWORD PTR [rdi+1024]
	vpblendd ymm8, ymm8, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+2816]
	vpaddq ymm9, ymm2, ymm2
	vpermq ymm9, ymm9, 170
	vpblendd ymm2, ymm2, ymm9, 12
	vmovdqu ymm8, YMMWORD PTR [rdi+1056]
	vpblendd ymm8, ymm8, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm3, YMMWORD PTR [rdi+2848]
	vpaddq ymm9, ymm3, ymm3
	vpermq ymm9, ymm9, 170
	vpblendd ymm3, ymm3, ymm9, 12
	vmovdqu ymm8, YMMWORD PTR [rdi+1088]
	vpblendd ymm8, ymm8, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm4, YMMWORD PTR [rdi+2880]
	vpaddq ymm9, ymm4, ymm4
	vpermq ymm9, ymm9, 170
	vpblendd ymm4, ymm4, ymm9, 12
	vmovdqu ymm8, YMMWORD PTR [rdi+1120]
	vpblendd ymm8, ymm8, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm5, YMMWORD PTR [rdi+2912]
	vpaddq ymm9, ymm5, ymm5
	vpermq ymm9, ymm9, 170
	vpblendd ymm5, ymm5, ymm9, 12
	vmovdqu ymm8, YMMWORD PTR [rdi+1152]
	vpblendd ymm8, ymm8, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm6, YMMWORD PTR [rdi+2944]
	vpaddq ymm9, ymm6, ymm6
	vpermq ymm9, ymm9, 170
	vpblendd ymm6, ymm6, ymm9, 12
	vmovdqu ymm8, YMMWORD PTR [rdi+1184]
	vpblendd ymm8, ymm8, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm7, YMMWORD PTR [rdi+2976]
	vpaddq ymm9, ymm7, ymm7
	vpermq ymm9, ymm9, 170
	vpblendd ymm7, ymm7, ymm9, 12
	vmovdqu ymm8, YMMWORD PTR [rdi+1216]
	vpblendd ymm8, ymm8, ymm9, 12
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2752]
	vpermq ymm10, ymm0, 0
	vpermq ymm8, ymm0, 85
	vpermq ymm0, ymm9, 255
	vpsubq ymm11, ymm0, ymm10
	vpaddq ymm10, ymm0, ymm10
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm0, ymm0, ymm11, 3
	vpblendd ymm0, ymm0, ymm12, 48
	vpblendd ymm0, ymm0, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2784]
	vpermq ymm10, ymm1, 0
	vpermq ymm8, ymm1, 85
	vpermq ymm1, ymm9, 255
	vpsubq ymm11, ymm1, ymm10
	vpaddq ymm10, ymm1, ymm10
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm1, ymm1, ymm11, 3
	vpblendd ymm1, ymm1, ymm12, 48
	vpblendd ymm1, ymm1, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm2, 0
	vpermq ymm8, ymm2, 85
	vpermq ymm2, ymm9, 255
	vpsubq ymm11, ymm2, ymm10
	vpaddq ymm10, ymm2, ymm10
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm2, ymm2, ymm11, 3
	vpblendd ymm2, ymm2, ymm12, 48
	vpblendd ymm2, ymm2, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2848]
	vpermq ymm10, ymm3, 0
	vpermq ymm8, ymm3, 85
	vpermq ymm3, ymm9, 255
	vpsubq ymm11, ymm3, ymm10
	vpaddq ymm10, ymm3, ymm10
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm3, ymm3, ymm11, 3
	vpblendd ymm3, ymm3, ymm12, 48
	vpblendd ymm3, ymm3, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2880]
	vpermq ymm10, ymm4, 0
	vpermq ymm8, ymm4, 85
	vpermq ymm4, ymm9, 255
	vpsubq ymm11, ymm4, ymm10
	vpaddq ymm10, ymm4, ymm10
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm4, ymm4, ymm11, 3
	vpblendd ymm4, ymm4, ymm12, 48
	vpblendd ymm4, ymm4, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2912]
	vpermq ymm10, ymm5, 0
	vpermq ymm8, ymm5, 85
	vpermq ymm5, ymm9, 255
	vpsubq ymm11, ymm5, ymm10
	vpaddq ymm10, ymm5, ymm10
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm5, ymm5, ymm11, 3
	vpblendd ymm5, ymm5, ymm12, 48
	vpblendd ymm5, ymm5, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2944]
	vpermq ymm10, ymm6, 0
	vpermq ymm8, ymm6, 85
	vpermq ymm6, ymm9, 255
	vpsubq ymm11, ymm6, ymm10
	vpaddq ymm10, ymm6, ymm10
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm6, ymm6, ymm11, 3
	vpblendd ymm6, ymm6, ymm12, 48
	vpblendd ymm6, ymm6, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2976]
	vpermq ymm10, ymm7, 0
	vpermq ymm8, ymm7, 85
	vpermq ymm7, ymm9, 255
	vpsubq ymm11, ymm7, ymm10
	vpaddq ymm10, ymm7, ymm10
	vpaddq ymm12, ymm9, ymm9
	vpermq ymm13, ymm9, 0
	vpblendd ymm7, ymm7, ymm11, 3
	vpblendd ymm7, ymm7, ymm12, 48
	vpblendd ymm7, ymm7, ymm8, 192
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm8, ymm8, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vmovdqu ymm9, YMMWORD PTR [rdi+2752]
	vpaddq ymm10, ymm0, ymm0
	vpaddq ymm10, ymm10, ymm0
	vpermq ymm10, ymm10, 0
	vmovdqu YMMWORD PTR [rdi+2240], ymm10
	vpermq ymm0, ymm0, 170
	vpblendd ymm0, ymm0, ymm10, 3
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vmovdqu ymm9, YMMWORD PTR [rdi+2784]
	vpaddq ymm10, ymm1, ymm1
	vpaddq ymm10, ymm10, ymm1
	vpermq ymm10, ymm10, 0
	vmovdqu YMMWORD PTR [rdi+2272], ymm10
	vpermq ymm1, ymm1, 170
	vpblendd ymm1, ymm1, ymm10, 3
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vmovdqu ymm9, YMMWORD PTR [rdi+2816]
	vpaddq ymm10, ymm2, ymm2
	vpaddq ymm10, ymm10, ymm2
	vpermq ymm10, ymm10, 0
	vmovdqu YMMWORD PTR [rdi+2304], ymm10
	vpermq ymm2, ymm2, 170
	vpblendd ymm2, ymm2, ymm10, 3
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vmovdqu ymm9, YMMWORD PTR [rdi+2848]
	vpaddq ymm10, ymm3, ymm3
	vpaddq ymm10, ymm10, ymm3
	vpermq ymm10, ymm10, 0
	vmovdqu YMMWORD PTR [rdi+2336], ymm10
	vpermq ymm3, ymm3, 170
	vpblendd ymm3, ymm3, ymm10, 3
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vmovdqu ymm9, YMMWORD PTR [rdi+2880]
	vpaddq ymm10, ymm4, ymm4
	vpaddq ymm10, ymm10, ymm4
	vpermq ymm10, ymm10, 0
	vmovdqu YMMWORD PTR [rdi+2368], ymm10
	vpermq ymm4, ymm4, 170
	vpblendd ymm4, ymm4, ymm10, 3
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vmovdqu ymm9, YMMWORD PTR [rdi+2912]
	vpaddq ymm10, ymm5, ymm5
	vpaddq ymm10, ymm10, ymm5
	vpermq ymm10, ymm10, 0
	vmovdqu YMMWORD PTR [rdi+2400], ymm10
	vpermq ymm5, ymm5, 170
	vpblendd ymm5, ymm5, ymm10, 3
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vmovdqu ymm9, YMMWORD PTR [rdi+2944]
	vpaddq ymm10, ymm6, ymm6
	vpaddq ymm10, ymm10, ymm6
	vpermq ymm10, ymm10, 0
	vmovdqu YMMWORD PTR [rdi+2432], ymm10
	vpermq ymm6, ymm6, 170
	vpblendd ymm6, ymm6, ymm10, 3
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vmovdqu ymm9, YMMWORD PTR [rdi+2976]
	vpaddq ymm10, ymm7, ymm7
	vpaddq ymm10, ymm10, ymm7
	vpermq ymm10, ymm10, 0
	vmovdqu YMMWORD PTR [rdi+2464], ymm10
	vpermq ymm7, ymm7, 170
	vpblendd ymm7, ymm7, ymm10, 3
	vmovdqa ymm8, ymm10
	vpblendd ymm8, ymm8, ymm9, 60
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+3008]
	vpermq ymm13, ymm9, 255
	vpermq ymm9, ymm9, 85
	vpermq ymm10, ymm0, 0
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm10, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm0, ymm0, ymm11, 192
	vpblendd ymm0, ymm0, ymm13, 3
	vmovdqu YMMWORD PTR [rdi+2752], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+2240]
	vpermq ymm0, ymm0, 0
	vmovdqa ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+3040]
	vpermq ymm13, ymm9, 255
	vpermq ymm9, ymm9, 85
	vpermq ymm10, ymm1, 0
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm10, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm1, ymm1, ymm11, 192
	vpblendd ymm1, ymm1, ymm13, 3
	vmovdqu YMMWORD PTR [rdi+2784], ymm1
	vmovdqu ymm1, YMMWORD PTR [rdi+2272]
	vpermq ymm1, ymm1, 0
	vmovdqa ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+3072]
	vpermq ymm13, ymm9, 255
	vpermq ymm9, ymm9, 85
	vpermq ymm10, ymm2, 0
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm10, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm2, ymm2, ymm11, 192
	vpblendd ymm2, ymm2, ymm13, 3
	vmovdqu YMMWORD PTR [rdi+2816], ymm2
	vmovdqu ymm2, YMMWORD PTR [rdi+2304]
	vpermq ymm2, ymm2, 0
	vmovdqa ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+3104]
	vpermq ymm13, ymm9, 255
	vpermq ymm9, ymm9, 85
	vpermq ymm10, ymm3, 0
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm10, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm3, ymm3, ymm11, 192
	vpblendd ymm3, ymm3, ymm13, 3
	vmovdqu YMMWORD PTR [rdi+2848], ymm3
	vmovdqu ymm3, YMMWORD PTR [rdi+2336]
	vpermq ymm3, ymm3, 0
	vmovdqa ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+3136]
	vpermq ymm13, ymm9, 255
	vpermq ymm9, ymm9, 85
	vpermq ymm10, ymm4, 0
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm10, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm4, ymm4, ymm11, 192
	vpblendd ymm4, ymm4, ymm13, 3
	vmovdqu YMMWORD PTR [rdi+2880], ymm4
	vmovdqu ymm4, YMMWORD PTR [rdi+2368]
	vpermq ymm4, ymm4, 0
	vmovdqa ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+3168]
	vpermq ymm13, ymm9, 255
	vpermq ymm9, ymm9, 85
	vpermq ymm10, ymm5, 0
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm10, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm5, ymm5, ymm11, 192
	vpblendd ymm5, ymm5, ymm13, 3
	vmovdqu YMMWORD PTR [rdi+2912], ymm5
	vmovdqu ymm5, YMMWORD PTR [rdi+2400]
	vpermq ymm5, ymm5, 0
	vmovdqa ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+3200]
	vpermq ymm13, ymm9, 255
	vpermq ymm9, ymm9, 85
	vpermq ymm10, ymm6, 0
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm10, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm6, ymm6, ymm11, 192
	vpblendd ymm6, ymm6, ymm13, 3
	vmovdqu YMMWORD PTR [rdi+2944], ymm6
	vmovdqu ymm6, YMMWORD PTR [rdi+2432]
	vpermq ymm6, ymm6, 0
	vmovdqa ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+3232]
	vpermq ymm13, ymm9, 255
	vpermq ymm9, ymm9, 85
	vpermq ymm10, ymm7, 0
	vpaddq ymm11, ymm9, ymm9
	vpsubq ymm11, ymm10, ymm11
	vpsubq ymm12, ymm9, ymm11
	vpblendd ymm7, ymm7, ymm11, 192
	vpblendd ymm7, ymm7, ymm13, 3
	vmovdqu YMMWORD PTR [rdi+2976], ymm7
	vmovdqu ymm7, YMMWORD PTR [rdi+2464]
	vpermq ymm7, ymm7, 0
	vmovdqa ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2752]
	vpermq ymm10, ymm0, 0
	vpsubq ymm10, ymm10, ymm9
	vpblendd ymm9, ymm9, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+2752], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+2784]
	vpermq ymm10, ymm1, 0
	vpsubq ymm10, ymm10, ymm9
	vpblendd ymm9, ymm9, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+2784], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm2, 0
	vpsubq ymm10, ymm10, ymm9
	vpblendd ymm9, ymm9, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+2816], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+2848]
	vpermq ymm10, ymm3, 0
	vpsubq ymm10, ymm10, ymm9
	vpblendd ymm9, ymm9, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+2848], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+2880]
	vpermq ymm10, ymm4, 0
	vpsubq ymm10, ymm10, ymm9
	vpblendd ymm9, ymm9, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+2880], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+2912]
	vpermq ymm10, ymm5, 0
	vpsubq ymm10, ymm10, ymm9
	vpblendd ymm9, ymm9, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+2912], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+2944]
	vpermq ymm10, ymm6, 0
	vpsubq ymm10, ymm10, ymm9
	vpblendd ymm9, ymm9, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+2944], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+2976]
	vpermq ymm10, ymm7, 0
	vpsubq ymm10, ymm10, ymm9
	vpblendd ymm9, ymm9, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+2976], ymm9
	vmovdqu ymm0, YMMWORD PTR [rdi+2752]
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vmovdqu ymm1, YMMWORD PTR [rdi+2784]
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vmovdqu ymm2, YMMWORD PTR [rdi+2816]
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vmovdqu ymm3, YMMWORD PTR [rdi+2848]
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vmovdqu ymm4, YMMWORD PTR [rdi+2880]
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vmovdqu ymm5, YMMWORD PTR [rdi+2912]
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vmovdqu ymm6, YMMWORD PTR [rdi+2944]
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vmovdqu ymm7, YMMWORD PTR [rdi+2976]
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	sub rbx, 1
	xor r12d, r12d
	sub r12, 1
23:
	mov QWORD PTR [r10+224], r12
	mov QWORD PTR [r10+232], r12
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	add rbx, 1
	cmp rbx, 64
	je 24f
	call {vg_p384_hcomb_point_avx2}
24:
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
	cmp rbx, 64
	jne 23b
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
	mov rax, -717
	mov QWORD PTR [rdi+880], rax
	mov rax, -1
	mov QWORD PTR [rdi+888], rax
	mov QWORD PTR [rdi+896], rax
	mov QWORD PTR [rdi+904], rax
	mov QWORD PTR [rdi+912], rax
	mov QWORD PTR [rdi+920], rax
	xor eax, eax
	mov QWORD PTR [rdi+928], rax
	mov r8, QWORD PTR [rdi+880]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+880], r8
	mov r8, QWORD PTR [rdi+888]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+888], r8
	mov r8, QWORD PTR [rdi+896]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+896], r8
	mov r8, QWORD PTR [rdi+904]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+904], r8
	mov r8, QWORD PTR [rdi+912]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+912], r8
	mov r8, QWORD PTR [rdi+920]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+920], r8
	mov r8, QWORD PTR [rdi+928]
	adc r8, 0
	mov QWORD PTR [rdi+928], r8
	mov rax, QWORD PTR [rdi+880]
	or rax, QWORD PTR [rdi+888]
	or rax, QWORD PTR [rdi+896]
	or rax, QWORD PTR [rdi+904]
	or rax, QWORD PTR [rdi+912]
	or rax, QWORD PTR [rdi+920]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	movabs rax, -6678367432134475087
	mov QWORD PTR [rdi+1024], rax
	movabs rax, -8974717712999599431
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 8606660267378757137
	mov QWORD PTR [rdi+1040], rax
	movabs rax, -5309143374490529556
	mov QWORD PTR [rdi+1048], rax
	movabs rax, -3759433360123545031
	mov QWORD PTR [rdi+1056], rax
	movabs rax, -2466739049325045298
	mov QWORD PTR [rdi+1064], rax
	movabs rax, -1543806980965708113
	mov QWORD PTR [rdi+1072], rax
	movabs rax, -986317999442497580
	mov QWORD PTR [rdi+1080], rax
	movabs rax, 1286173069014154817
	mov QWORD PTR [rdi+1088], rax
	movabs rax, 4729670978751890070
	mov QWORD PTR [rdi+1096], rax
	movabs rax, 4655864131493120644
	mov QWORD PTR [rdi+1104], rax
	movabs rax, 169613620023433163
	mov QWORD PTR [rdi+1112], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+1120], rax
	mov eax, -1
	mov QWORD PTR [rdi+1128], rax
	mov eax, 1
	mov QWORD PTR [rdi+1136], rax
	xor eax, eax
	mov QWORD PTR [rdi+1144], rax
	mov QWORD PTR [rdi+1152], rax
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1024]
	mov rdx, QWORD PTR [rdi+736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1032]
	mov rdx, QWORD PTR [rdi+744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+1040]
	mov rdx, QWORD PTR [rdi+752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+1048]
	mov rdx, QWORD PTR [rdi+760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+1056]
	mov rdx, QWORD PTR [rdi+768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+1064]
	mov rdx, QWORD PTR [rdi+776]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+1072]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+1080]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+1088]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+1096]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+1104]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+1112]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+1120]
	mov rdx, QWORD PTR [rdi+832]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+1128]
	mov rdx, QWORD PTR [rdi+840]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+1136]
	mov rdx, QWORD PTR [rdi+848]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1144]
	mov rdx, QWORD PTR [rdi+856]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1152]
	mov rdx, QWORD PTR [rdi+864]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1160]
	mov rdx, QWORD PTR [rdi+872]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+872], rax
	movabs rax, 1374695839762143578
	mov QWORD PTR [rdi+880], rax
	movabs rax, -6348401684107011963
	mov QWORD PTR [rdi+888], rax
	movabs rax, 4079331616924160544
	mov QWORD PTR [rdi+896], rax
	xor eax, eax
	mov QWORD PTR [rdi+904], rax
	mov QWORD PTR [rdi+912], rax
	mov QWORD PTR [rdi+920], rax
	mov QWORD PTR [rdi+928], rax
	mov r8, QWORD PTR [rdi+880]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+880], r8
	mov r8, QWORD PTR [rdi+888]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+888], r8
	mov r8, QWORD PTR [rdi+896]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+896], r8
	mov r8, QWORD PTR [rdi+904]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+904], r8
	mov r8, QWORD PTR [rdi+912]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+912], r8
	mov r8, QWORD PTR [rdi+920]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+920], r8
	mov r8, QWORD PTR [rdi+928]
	adc r8, 0
	mov QWORD PTR [rdi+928], r8
	mov rax, QWORD PTR [rdi+880]
	or rax, QWORD PTR [rdi+888]
	or rax, QWORD PTR [rdi+896]
	or rax, QWORD PTR [rdi+904]
	or rax, QWORD PTR [rdi+912]
	or rax, QWORD PTR [rdi+920]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	movabs rax, -6678367432134475087
	mov QWORD PTR [rdi+1024], rax
	movabs rax, -8974717712999599431
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 8606660267378757137
	mov QWORD PTR [rdi+1040], rax
	movabs rax, -5309143374490529556
	mov QWORD PTR [rdi+1048], rax
	movabs rax, -3759433360123545031
	mov QWORD PTR [rdi+1056], rax
	movabs rax, -2466739049325045298
	mov QWORD PTR [rdi+1064], rax
	movabs rax, 1543806985260675408
	mov QWORD PTR [rdi+1072], rax
	movabs rax, 986317995147530283
	mov QWORD PTR [rdi+1080], rax
	movabs rax, -1286173069014154819
	mov QWORD PTR [rdi+1088], rax
	movabs rax, -4729670978751890071
	mov QWORD PTR [rdi+1096], rax
	movabs rax, -4655864131493120645
	mov QWORD PTR [rdi+1104], rax
	movabs rax, -169613620023433164
	mov QWORD PTR [rdi+1112], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+1120], rax
	mov eax, -1
	mov QWORD PTR [rdi+1128], rax
	mov eax, 1
	mov QWORD PTR [rdi+1136], rax
	xor eax, eax
	mov QWORD PTR [rdi+1144], rax
	mov QWORD PTR [rdi+1152], rax
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1024]
	mov rdx, QWORD PTR [rdi+736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1032]
	mov rdx, QWORD PTR [rdi+744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+1040]
	mov rdx, QWORD PTR [rdi+752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+1048]
	mov rdx, QWORD PTR [rdi+760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+1056]
	mov rdx, QWORD PTR [rdi+768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+1064]
	mov rdx, QWORD PTR [rdi+776]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+1072]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+1080]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+1088]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+1096]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+1104]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+1112]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+1120]
	mov rdx, QWORD PTR [rdi+832]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+1128]
	mov rdx, QWORD PTR [rdi+840]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+1136]
	mov rdx, QWORD PTR [rdi+848]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1144]
	mov rdx, QWORD PTR [rdi+856]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1152]
	mov rdx, QWORD PTR [rdi+864]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1160]
	mov rdx, QWORD PTR [rdi+872]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+872], rax
	mov rbx, QWORD PTR [rdi+6080]
	mov rbp, QWORD PTR [rdi+6088]
	mov r12, QWORD PTR [rdi+6096]
	mov r13, QWORD PTR [rdi+6104]
	mov r14, QWORD PTR [rdi+6112]
	mov r15, QWORD PTR [rdi+6120]
	ret
	.p2align 6
