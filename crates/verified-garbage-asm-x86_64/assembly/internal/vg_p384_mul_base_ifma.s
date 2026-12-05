// The functions of `src/internal/vg_p384_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_base_ifma:
	mov QWORD PTR [rdi+1456], rbx
	mov QWORD PTR [rdi+1464], rbp
	mov QWORD PTR [rdi+1472], r12
	mov QWORD PTR [rdi+1480], r13
	mov QWORD PTR [rdi+1488], r14
	mov QWORD PTR [rdi+1496], r15
	xor eax, eax
	mov QWORD PTR [rdi+3968], rax
	mov QWORD PTR [rdi+4024], rax
	mov rax, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3976], rax
	mov rax, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3984], rax
	mov rax, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3992], rax
	mov rax, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+4000], rax
	mov rax, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+4008], rax
	mov rax, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+4016], rax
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
	sub r8, QWORD PTR [rdi+3976]
	mov QWORD PTR [rdi+1024], r8
	mov r8, QWORD PTR [rdi+1032]
	sbb r8, QWORD PTR [rdi+3984]
	mov QWORD PTR [rdi+1032], r8
	mov r8, QWORD PTR [rdi+1040]
	sbb r8, QWORD PTR [rdi+3992]
	mov QWORD PTR [rdi+1040], r8
	mov r8, QWORD PTR [rdi+1048]
	sbb r8, QWORD PTR [rdi+4000]
	mov QWORD PTR [rdi+1048], r8
	mov r8, QWORD PTR [rdi+1056]
	sbb r8, QWORD PTR [rdi+4008]
	mov QWORD PTR [rdi+1056], r8
	mov r8, QWORD PTR [rdi+1064]
	sbb r8, QWORD PTR [rdi+4016]
	mov QWORD PTR [rdi+1064], r8
	mov rcx, QWORD PTR [rdi+3976]
	and rcx, 1
	sub rcx, 1
	mov rax, QWORD PTR [rdi+3976]
	mov rdx, QWORD PTR [rdi+1024]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3976], rax
	mov rax, QWORD PTR [rdi+3984]
	mov rdx, QWORD PTR [rdi+1032]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3984], rax
	mov rax, QWORD PTR [rdi+3992]
	mov rdx, QWORD PTR [rdi+1040]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+3992], rax
	mov rax, QWORD PTR [rdi+4000]
	mov rdx, QWORD PTR [rdi+1048]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4000], rax
	mov rax, QWORD PTR [rdi+4008]
	mov rdx, QWORD PTR [rdi+1056]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4008], rax
	mov rax, QWORD PTR [rdi+4016]
	mov rdx, QWORD PTR [rdi+1064]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+4016], rax
	mov eax, 2
	mov QWORD PTR [rdi+1024], rax
	xor eax, eax
	mov QWORD PTR [rdi+1032], rax
	mov QWORD PTR [rdi+1040], rax
	mov QWORD PTR [rdi+1048], rax
	mov QWORD PTR [rdi+1056], rax
	mov QWORD PTR [rdi+1064], rax
	mov r8, QWORD PTR [rdi+3976]
	add r8, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+3976], r8
	mov r8, QWORD PTR [rdi+3984]
	adc r8, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+3984], r8
	mov r8, QWORD PTR [rdi+3992]
	adc r8, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+3992], r8
	mov r8, QWORD PTR [rdi+4000]
	adc r8, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+4000], r8
	mov r8, QWORD PTR [rdi+4008]
	adc r8, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+4008], r8
	mov r8, QWORD PTR [rdi+4016]
	adc r8, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+4016], r8
	movabs rax, 281341832724486
	mov QWORD PTR [rdi+4096], rax
	movabs rax, 281474974154751
	mov QWORD PTR [rdi+4104], rax
	movabs rax, 281466386776043
	mov QWORD PTR [rdi+4112], rax
	movabs rax, 281474976448511
	mov QWORD PTR [rdi+4120], rax
	movabs rax, 281462091808762
	mov QWORD PTR [rdi+4128], rax
	mov eax, 196607
	mov QWORD PTR [rdi+4136], rax
	movabs rax, 85899345932
	mov QWORD PTR [rdi+4144], rax
	mov eax, 1310720
	mov QWORD PTR [rdi+4152], rax
	movabs rax, 4611756387171549184
	mov QWORD PTR [rdi+3296], rax
	mov QWORD PTR [rdi+3304], rax
	mov QWORD PTR [rdi+3312], rax
	mov QWORD PTR [rdi+3320], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+3328], rax
	mov QWORD PTR [rdi+3336], rax
	mov QWORD PTR [rdi+3344], rax
	mov QWORD PTR [rdi+3352], rax
	movabs rax, 4611615649683177472
	mov QWORD PTR [rdi+3360], rax
	mov QWORD PTR [rdi+3368], rax
	mov QWORD PTR [rdi+3376], rax
	mov QWORD PTR [rdi+3384], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3392], rax
	mov QWORD PTR [rdi+3400], rax
	mov QWORD PTR [rdi+3408], rax
	mov QWORD PTR [rdi+3416], rax
	xor eax, eax
	mov QWORD PTR [rdi+3424], rax
	mov QWORD PTR [rdi+3432], rax
	mov rax, -1
	mov QWORD PTR [rdi+3440], rax
	xor eax, eax
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3456], rax
	mov QWORD PTR [rdi+3464], rax
	mov rax, -1
	mov QWORD PTR [rdi+3472], rax
	mov QWORD PTR [rdi+3480], rax
	xor eax, eax
	mov QWORD PTR [rdi+3488], rax
	mov QWORD PTR [rdi+3496], rax
	movabs rax, -9187342138168278912
	mov QWORD PTR [rdi+3504], rax
	movabs rax, -9187333307715518336
	mov QWORD PTR [rdi+3512], rax
	movabs rax, -9187342138168278912
	mov QWORD PTR [rdi+3520], rax
	movabs rax, -9187333307715518336
	mov QWORD PTR [rdi+3528], rax
	mov r10, rdi
	add r10, 3296
	xor ebx, ebx
	call {vg_p384_comb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+5696], ymm0
	vmovdqu64 YMMWORD PTR [rdi+5760], ymm1
	vmovdqu64 YMMWORD PTR [rdi+5824], ymm2
	vmovdqu64 YMMWORD PTR [rdi+5888], ymm3
	vmovdqu64 YMMWORD PTR [rdi+5952], ymm4
	vmovdqu64 YMMWORD PTR [rdi+6016], ymm5
	vmovdqu64 YMMWORD PTR [rdi+6080], ymm6
	vmovdqu64 YMMWORD PTR [rdi+6144], ymm7
	lea rdx, {VG_P384_COMB}
	add rdx, 96
	xor r9d, r9d
	sub r9, 1
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm28, YMMWORD PTR [r10+176]
	vmovdqu64 ymm27, YMMWORD PTR [r10+96]
	vpandq ymm28, ymm28, ymm27
	vpbroadcastq ymm0, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+48]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpandq ymm0, ymm0, ymm28
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpbroadcastq ymm1, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+54]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpandq ymm1, ymm1, ymm28
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpbroadcastq ymm2, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+60]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpandq ymm2, ymm2, ymm28
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpbroadcastq ymm3, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+66]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpandq ymm3, ymm3, ymm28
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpbroadcastq ymm4, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpandq ymm4, ymm4, ymm28
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpbroadcastq ymm5, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpandq ymm5, ymm5, ymm28
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpbroadcastq ymm6, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpandq ymm6, ymm6, ymm28
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpbroadcastq ymm7, QWORD PTR [rdx+40]
	vpbroadcastq ymm17, QWORD PTR [rdx+88]
	vpsrlq ymm7, ymm7, 16
	vpsrlq ymm17, ymm17, 16
	vpternlogq ymm7, ymm17, ymm29, 216
	vpandq ymm7, ymm7, ymm28
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vmovdqu64 YMMWORD PTR [rdi+5728], ymm0
	vmovdqu64 YMMWORD PTR [rdi+5792], ymm1
	vmovdqu64 YMMWORD PTR [rdi+5856], ymm2
	vmovdqu64 YMMWORD PTR [rdi+5920], ymm3
	vmovdqu64 YMMWORD PTR [rdi+5984], ymm4
	vmovdqu64 YMMWORD PTR [rdi+6048], ymm5
	vmovdqu64 YMMWORD PTR [rdi+6112], ymm6
	vmovdqu64 YMMWORD PTR [rdi+6176], ymm7
	add rbx, 1
	call {vg_p384_comb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	mov r13, r12
	add rbx, 27
	call {vg_p384_comb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm7
	sub rbx, 27
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5696]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm0, zmm16, zmm31, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5760]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm1, zmm16, zmm31, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5824]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm2, zmm16, zmm31, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5888]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm3, zmm16, zmm31, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5952]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm4, zmm16, zmm31, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6016]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm5, zmm16, zmm31, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6080]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm6, zmm16, zmm31, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6144]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm7, zmm16, zmm31, 216
	vpbroadcastq ymm8, QWORD PTR [rdi+4096]
	vinserti64x4 zmm8, zmm8, ymm8, 1
	vpbroadcastq ymm9, QWORD PTR [rdi+4104]
	vinserti64x4 zmm9, zmm9, ymm9, 1
	vpbroadcastq ymm10, QWORD PTR [rdi+4112]
	vinserti64x4 zmm10, zmm10, ymm10, 1
	vpbroadcastq ymm11, QWORD PTR [rdi+4120]
	vinserti64x4 zmm11, zmm11, ymm11, 1
	vpbroadcastq ymm12, QWORD PTR [rdi+4128]
	vinserti64x4 zmm12, zmm12, ymm12, 1
	vpbroadcastq ymm13, QWORD PTR [rdi+4136]
	vinserti64x4 zmm13, zmm13, ymm13, 1
	vpbroadcastq ymm14, QWORD PTR [rdi+4144]
	vinserti64x4 zmm14, zmm14, ymm14, 1
	vpbroadcastq ymm15, QWORD PTR [rdi+4152]
	vinserti64x4 zmm15, zmm15, ymm15, 1
	call {vg_p384_mul8_ifma}
	vpbroadcastq ymm8, QWORD PTR [rdi+4096]
	vinserti64x4 zmm8, zmm8, ymm8, 1
	vpbroadcastq ymm9, QWORD PTR [rdi+4104]
	vinserti64x4 zmm9, zmm9, ymm9, 1
	vpbroadcastq ymm10, QWORD PTR [rdi+4112]
	vinserti64x4 zmm10, zmm10, ymm10, 1
	vpbroadcastq ymm11, QWORD PTR [rdi+4120]
	vinserti64x4 zmm11, zmm11, ymm11, 1
	vpbroadcastq ymm12, QWORD PTR [rdi+4128]
	vinserti64x4 zmm12, zmm12, ymm12, 1
	vpbroadcastq ymm13, QWORD PTR [rdi+4136]
	vinserti64x4 zmm13, zmm13, ymm13, 1
	vpbroadcastq ymm14, QWORD PTR [rdi+4144]
	vinserti64x4 zmm14, zmm14, ymm14, 1
	vpbroadcastq ymm15, QWORD PTR [rdi+4152]
	vinserti64x4 zmm15, zmm15, ymm15, 1
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+176]
	vpermq zmm16, zmm0, 21
	vpsubq zmm16, zmm16, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm16
	vpternlogq zmm0, zmm8, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm0
	vpermq zmm16, zmm1, 21
	vpsubq zmm16, zmm16, zmm1
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm16
	vpternlogq zmm1, zmm9, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm1
	vpermq zmm16, zmm2, 21
	vpsubq zmm16, zmm16, zmm2
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm16
	vpternlogq zmm2, zmm10, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm2
	vpermq zmm16, zmm3, 21
	vpsubq zmm16, zmm16, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm16
	vpternlogq zmm3, zmm11, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm3
	vpermq zmm16, zmm4, 21
	vpsubq zmm16, zmm16, zmm4
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm16
	vpternlogq zmm4, zmm12, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm4
	vpermq zmm16, zmm5, 21
	vpsubq zmm16, zmm16, zmm5
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm16
	vpternlogq zmm5, zmm13, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm5
	vpermq zmm16, zmm6, 21
	vpsubq zmm16, zmm16, zmm6
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm16
	vpternlogq zmm6, zmm14, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm6
	vpermq zmm16, zmm7, 21
	vpsubq zmm16, zmm16, zmm7
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm16
	vpternlogq zmm7, zmm15, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm7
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
	cmp rbx, 28
	je 21f
	call {vg_p384_comb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	mov r13, r12
	add rbx, 27
	call {vg_p384_comb_point_ifma}
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm0
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm1
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm2
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm3
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm4
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm5
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm7
	sub rbx, 27
21:
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4160]
	vpternlogq zmm0, zmm16, zmm29, 216
	vpternlogq zmm8, zmm16, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4224]
	vpternlogq zmm1, zmm16, zmm29, 216
	vpternlogq zmm9, zmm16, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4288]
	vpternlogq zmm2, zmm16, zmm29, 216
	vpternlogq zmm10, zmm16, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+4352]
	vpternlogq zmm3, zmm16, zmm29, 216
	vpternlogq zmm11, zmm16, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5440]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+4416]
	vpternlogq zmm4, zmm16, zmm29, 216
	vpternlogq zmm12, zmm16, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5504]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm5, zmm16, zmm29, 216
	vpternlogq zmm13, zmm16, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5568]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm6, zmm16, zmm29, 216
	vpternlogq zmm14, zmm16, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5632]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm7, zmm16, zmm29, 216
	vpternlogq zmm15, zmm16, zmm29, 216
	call {vg_p384_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm0
	vpermq zmm8, zmm0, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4672]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm1
	vpermq zmm9, zmm1, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4736]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm2
	vpermq zmm10, zmm2, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4800]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm3
	vpermq zmm11, zmm3, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4864]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm4
	vpermq zmm12, zmm4, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4928]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5440]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm5
	vpermq zmm13, zmm5, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5504]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm6
	vpermq zmm14, zmm6, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5056]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5568]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm7
	vpermq zmm15, zmm7, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5120]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5632]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm16
	call {vg_p384_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vpermq zmm8, zmm0, 255
	vpaddq zmm16, zmm0, zmm0
	vpaddq zmm16, zmm16, zmm8
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4160]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm0, zmm16
	vpternlogq zmm8, zmm18, zmm30, 216
	vpternlogq zmm0, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4672]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm0, zmm16
	vpermq zmm9, zmm1, 255
	vpaddq zmm16, zmm1, zmm1
	vpaddq zmm16, zmm16, zmm9
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4224]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm1, zmm16
	vpternlogq zmm9, zmm18, zmm30, 216
	vpternlogq zmm1, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm1
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4736]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm1, zmm16
	vpermq zmm10, zmm2, 255
	vpaddq zmm16, zmm2, zmm2
	vpaddq zmm16, zmm16, zmm10
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4288]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm2, zmm16
	vpternlogq zmm10, zmm18, zmm30, 216
	vpternlogq zmm2, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm2
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4800]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm2, zmm16
	vpermq zmm11, zmm3, 255
	vpaddq zmm16, zmm3, zmm3
	vpaddq zmm16, zmm16, zmm11
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4352]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm3, zmm16
	vpternlogq zmm11, zmm18, zmm30, 216
	vpternlogq zmm3, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm3
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4864]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm3, zmm16
	vpermq zmm12, zmm4, 255
	vpaddq zmm16, zmm4, zmm4
	vpaddq zmm16, zmm16, zmm12
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4416]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm4, zmm16
	vpternlogq zmm12, zmm18, zmm30, 216
	vpternlogq zmm4, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm4
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4928]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5440]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm4, zmm16
	vpermq zmm13, zmm5, 255
	vpaddq zmm16, zmm5, zmm5
	vpaddq zmm16, zmm16, zmm13
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4480]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm5, zmm16
	vpternlogq zmm13, zmm18, zmm30, 216
	vpternlogq zmm5, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm5
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5504]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm5, zmm16
	vpermq zmm14, zmm6, 255
	vpaddq zmm16, zmm6, zmm6
	vpaddq zmm16, zmm16, zmm14
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4544]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm6, zmm16
	vpternlogq zmm14, zmm18, zmm30, 216
	vpternlogq zmm6, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm6
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5056]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5568]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm6, zmm16
	vpermq zmm15, zmm7, 255
	vpaddq zmm16, zmm7, zmm7
	vpaddq zmm16, zmm16, zmm15
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4608]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm7, zmm16
	vpternlogq zmm15, zmm18, zmm30, 216
	vpternlogq zmm7, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6144], zmm7
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5120]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5632]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm7, zmm16
	call {vg_p384_mul8_ifma}
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+240]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5696]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm0, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm0, 255
	vpsubq zmm18, zmm0, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm17
	vpternlogq zmm16, zmm0, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4160]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5760]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm1, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm1, 255
	vpsubq zmm18, zmm1, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm17
	vpternlogq zmm16, zmm1, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4224]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5824]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm2, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm2, 255
	vpsubq zmm18, zmm2, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm17
	vpternlogq zmm16, zmm2, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4288]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5888]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm3, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm3, 255
	vpsubq zmm18, zmm3, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm17
	vpternlogq zmm16, zmm3, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4352]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5952]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm4, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm4, 255
	vpsubq zmm18, zmm4, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm17
	vpternlogq zmm16, zmm4, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4416]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm5, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm5, 255
	vpsubq zmm18, zmm5, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm17
	vpternlogq zmm16, zmm5, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm6, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm6, 255
	vpsubq zmm18, zmm6, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm17
	vpternlogq zmm16, zmm6, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6144]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm7, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm7, 255
	vpsubq zmm18, zmm7, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm17
	vpternlogq zmm16, zmm7, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm16
	cmp rbx, 28
	jne 20b
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5120]
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vextracti64x4 YMMWORD PTR [rdi+2752], zmm0, 1
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vextracti64x4 YMMWORD PTR [rdi+2784], zmm1, 1
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vextracti64x4 YMMWORD PTR [rdi+2816], zmm2, 1
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vextracti64x4 YMMWORD PTR [rdi+2848], zmm3, 1
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vextracti64x4 YMMWORD PTR [rdi+2880], zmm4, 1
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vextracti64x4 YMMWORD PTR [rdi+2912], zmm5, 1
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vextracti64x4 YMMWORD PTR [rdi+2944], zmm6, 1
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	vextracti64x4 YMMWORD PTR [rdi+2976], zmm7, 1
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vpermq ymm8, ymm16, 68
	vpermq ymm17, ymm0, 68
	vpternlogq ymm8, ymm17, ymm31, 216
	vpermq ymm0, ymm0, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm0, ymm16, ymm31, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vpermq ymm9, ymm16, 68
	vpermq ymm17, ymm1, 68
	vpternlogq ymm9, ymm17, ymm31, 216
	vpermq ymm1, ymm1, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm1, ymm16, ymm31, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm16, 68
	vpermq ymm17, ymm2, 68
	vpternlogq ymm10, ymm17, ymm31, 216
	vpermq ymm2, ymm2, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm2, ymm16, ymm31, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vpermq ymm11, ymm16, 68
	vpermq ymm17, ymm3, 68
	vpternlogq ymm11, ymm17, ymm31, 216
	vpermq ymm3, ymm3, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm3, ymm16, ymm31, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vpermq ymm12, ymm16, 68
	vpermq ymm17, ymm4, 68
	vpternlogq ymm12, ymm17, ymm31, 216
	vpermq ymm4, ymm4, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm4, ymm16, ymm31, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vpermq ymm13, ymm16, 68
	vpermq ymm17, ymm5, 68
	vpternlogq ymm13, ymm17, ymm31, 216
	vpermq ymm5, ymm5, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm5, ymm16, ymm31, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vpermq ymm14, ymm16, 68
	vpermq ymm17, ymm6, 68
	vpternlogq ymm14, ymm17, ymm31, 216
	vpermq ymm6, ymm6, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm6, ymm16, ymm31, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vpermq ymm15, ymm16, 68
	vpermq ymm17, ymm7, 68
	vpternlogq ymm15, ymm17, ymm31, 216
	vpermq ymm7, ymm7, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm7, ymm16, ymm31, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vpermq ymm16, ymm0, 238
	vpsubq ymm0, ymm16, ymm0
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm8, ymm0
	vpternlogq ymm8, ymm17, ymm31, 216
	vpternlogq ymm0, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vpermq ymm16, ymm1, 238
	vpsubq ymm1, ymm16, ymm1
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm9, ymm1
	vpternlogq ymm9, ymm17, ymm31, 216
	vpternlogq ymm1, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vpermq ymm16, ymm2, 238
	vpsubq ymm2, ymm16, ymm2
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm10, ymm2
	vpternlogq ymm10, ymm17, ymm31, 216
	vpternlogq ymm2, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vpermq ymm16, ymm3, 238
	vpsubq ymm3, ymm16, ymm3
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm11, ymm3
	vpternlogq ymm11, ymm17, ymm31, 216
	vpternlogq ymm3, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vpermq ymm16, ymm4, 238
	vpsubq ymm4, ymm16, ymm4
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm12, ymm4
	vpternlogq ymm12, ymm17, ymm31, 216
	vpternlogq ymm4, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vpermq ymm16, ymm5, 238
	vpsubq ymm5, ymm16, ymm5
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm13, ymm5
	vpternlogq ymm13, ymm17, ymm31, 216
	vpternlogq ymm5, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vpermq ymm16, ymm6, 238
	vpsubq ymm6, ymm16, ymm6
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm14, ymm6
	vpternlogq ymm14, ymm17, ymm31, 216
	vpternlogq ymm6, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vpermq ymm16, ymm7, 238
	vpsubq ymm7, ymm16, ymm7
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm15, ymm7
	vpternlogq ymm15, ymm17, ymm31, 216
	vpternlogq ymm7, ymm16, ymm31, 216
	call {vg_p384_mul4_ifma}
	vpbroadcastq ymm8, QWORD PTR [rdi+4096]
	vpbroadcastq ymm9, QWORD PTR [rdi+4104]
	vpbroadcastq ymm10, QWORD PTR [rdi+4112]
	vpbroadcastq ymm11, QWORD PTR [rdi+4120]
	vpbroadcastq ymm12, QWORD PTR [rdi+4128]
	vpbroadcastq ymm13, QWORD PTR [rdi+4136]
	vpbroadcastq ymm14, QWORD PTR [rdi+4144]
	vpbroadcastq ymm15, QWORD PTR [rdi+4152]
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm16, ymm0, 0
	vpternlogq ymm16, ymm8, ymm30, 216
	vmovdqa64 ymm8, ymm16
	vpermq ymm0, ymm0, 149
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vpternlogq ymm0, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3008]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm0, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm16, ymm1, 0
	vpternlogq ymm16, ymm9, ymm30, 216
	vmovdqa64 ymm9, ymm16
	vpermq ymm1, ymm1, 149
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vpternlogq ymm1, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3040]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm1, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm16, ymm2, 0
	vpternlogq ymm16, ymm10, ymm30, 216
	vmovdqa64 ymm10, ymm16
	vpermq ymm2, ymm2, 149
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vpternlogq ymm2, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3072]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm2, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm16, ymm3, 0
	vpternlogq ymm16, ymm11, ymm30, 216
	vmovdqa64 ymm11, ymm16
	vpermq ymm3, ymm3, 149
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vpternlogq ymm3, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3104]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm3, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm16, ymm4, 0
	vpternlogq ymm16, ymm12, ymm30, 216
	vmovdqa64 ymm12, ymm16
	vpermq ymm4, ymm4, 149
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vpternlogq ymm4, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3136]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm4, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm16, ymm5, 0
	vpternlogq ymm16, ymm13, ymm30, 216
	vmovdqa64 ymm13, ymm16
	vpermq ymm5, ymm5, 149
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vpternlogq ymm5, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3168]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm5, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm16, ymm6, 0
	vpternlogq ymm16, ymm14, ymm30, 216
	vmovdqa64 ymm14, ymm16
	vpermq ymm6, ymm6, 149
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vpternlogq ymm6, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3200]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm6, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	vpermq ymm16, ymm7, 0
	vpternlogq ymm16, ymm15, ymm30, 216
	vmovdqa64 ymm15, ymm16
	vpermq ymm7, ymm7, 149
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vpternlogq ymm7, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3232]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm7, ymm17, ymm31, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpermq ymm16, ymm0, 85
	vpermq ymm17, ymm0, 170
	vpermq ymm8, ymm0, 0
	vpsubq ymm16, ymm16, ymm8
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm8, ymm17, ymm29, 216
	vpternlogq ymm0, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
	vpermq ymm0, ymm0, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
	vpternlogq ymm0, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2496]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm0, ymm17, ymm31, 216
	vpermq ymm16, ymm1, 85
	vpermq ymm17, ymm1, 170
	vpermq ymm9, ymm1, 0
	vpsubq ymm16, ymm16, ymm9
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm9, ymm17, ymm29, 216
	vpternlogq ymm1, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
	vpermq ymm1, ymm1, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
	vpternlogq ymm1, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm1, ymm17, ymm31, 216
	vpermq ymm16, ymm2, 85
	vpermq ymm17, ymm2, 170
	vpermq ymm10, ymm2, 0
	vpsubq ymm16, ymm16, ymm10
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm10, ymm17, ymm29, 216
	vpternlogq ymm2, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
	vpermq ymm2, ymm2, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
	vpternlogq ymm2, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2560]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm2, ymm17, ymm31, 216
	vpermq ymm16, ymm3, 85
	vpermq ymm17, ymm3, 170
	vpermq ymm11, ymm3, 0
	vpsubq ymm16, ymm16, ymm11
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm11, ymm17, ymm29, 216
	vpternlogq ymm3, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
	vpermq ymm3, ymm3, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
	vpternlogq ymm3, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2592]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm3, ymm17, ymm31, 216
	vpermq ymm16, ymm4, 85
	vpermq ymm17, ymm4, 170
	vpermq ymm12, ymm4, 0
	vpsubq ymm16, ymm16, ymm12
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm12, ymm17, ymm29, 216
	vpternlogq ymm4, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
	vpermq ymm4, ymm4, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
	vpternlogq ymm4, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2624]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm4, ymm17, ymm31, 216
	vpermq ymm16, ymm5, 85
	vpermq ymm17, ymm5, 170
	vpermq ymm13, ymm5, 0
	vpsubq ymm16, ymm16, ymm13
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm13, ymm17, ymm29, 216
	vpternlogq ymm5, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
	vpermq ymm5, ymm5, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
	vpternlogq ymm5, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2656]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm5, ymm17, ymm31, 216
	vpermq ymm16, ymm6, 85
	vpermq ymm17, ymm6, 170
	vpermq ymm14, ymm6, 0
	vpsubq ymm16, ymm16, ymm14
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm14, ymm17, ymm29, 216
	vpternlogq ymm6, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
	vpermq ymm6, ymm6, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
	vpternlogq ymm6, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2688]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm6, ymm17, ymm31, 216
	vpermq ymm16, ymm7, 85
	vpermq ymm17, ymm7, 170
	vpermq ymm15, ymm7, 0
	vpsubq ymm16, ymm16, ymm15
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm15, ymm17, ymm29, 216
	vpternlogq ymm7, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
	vpermq ymm7, ymm7, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
	vpternlogq ymm7, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2720]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm7, ymm17, ymm31, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vpermq ymm16, ymm0, 0
	vpsubq ymm16, ymm16, ymm0
	vpermq ymm8, ymm0, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vpermq ymm0, ymm17, 255
	vpternlogq ymm8, ymm0, ymm30, 216
	vpternlogq ymm0, ymm17, ymm29, 216
	vpternlogq ymm0, ymm16, ymm30, 216
	vpermq ymm16, ymm1, 0
	vpsubq ymm16, ymm16, ymm1
	vpermq ymm9, ymm1, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vpermq ymm1, ymm17, 255
	vpternlogq ymm9, ymm1, ymm30, 216
	vpternlogq ymm1, ymm17, ymm29, 216
	vpternlogq ymm1, ymm16, ymm30, 216
	vpermq ymm16, ymm2, 0
	vpsubq ymm16, ymm16, ymm2
	vpermq ymm10, ymm2, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vpermq ymm2, ymm17, 255
	vpternlogq ymm10, ymm2, ymm30, 216
	vpternlogq ymm2, ymm17, ymm29, 216
	vpternlogq ymm2, ymm16, ymm30, 216
	vpermq ymm16, ymm3, 0
	vpsubq ymm16, ymm16, ymm3
	vpermq ymm11, ymm3, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vpermq ymm3, ymm17, 255
	vpternlogq ymm11, ymm3, ymm30, 216
	vpternlogq ymm3, ymm17, ymm29, 216
	vpternlogq ymm3, ymm16, ymm30, 216
	vpermq ymm16, ymm4, 0
	vpsubq ymm16, ymm16, ymm4
	vpermq ymm12, ymm4, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vpermq ymm4, ymm17, 255
	vpternlogq ymm12, ymm4, ymm30, 216
	vpternlogq ymm4, ymm17, ymm29, 216
	vpternlogq ymm4, ymm16, ymm30, 216
	vpermq ymm16, ymm5, 0
	vpsubq ymm16, ymm16, ymm5
	vpermq ymm13, ymm5, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vpermq ymm5, ymm17, 255
	vpternlogq ymm13, ymm5, ymm30, 216
	vpternlogq ymm5, ymm17, ymm29, 216
	vpternlogq ymm5, ymm16, ymm30, 216
	vpermq ymm16, ymm6, 0
	vpsubq ymm16, ymm16, ymm6
	vpermq ymm14, ymm6, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vpermq ymm6, ymm17, 255
	vpternlogq ymm14, ymm6, ymm30, 216
	vpternlogq ymm6, ymm17, ymm29, 216
	vpternlogq ymm6, ymm16, ymm30, 216
	vpermq ymm16, ymm7, 0
	vpsubq ymm16, ymm16, ymm7
	vpermq ymm15, ymm7, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vpermq ymm7, ymm17, 255
	vpternlogq ymm15, ymm7, ymm30, 216
	vpternlogq ymm7, ymm17, ymm29, 216
	vpternlogq ymm7, ymm16, ymm30, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+32]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+32]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+32]
	vpaddq ymm24, ymm7, ymm24
	vpsrlq ymm23, ymm24, 48
	vpsllq ymm22, ymm23, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm24, ymm21
	vpsubq ymm31, ymm31, ymm22
	vpaddq ymm31, ymm31, ymm23
	vpaddq ymm29, ymm29, ymm22
	vpaddq ymm29, ymm29, ymm23
	vmovdqu64 ymm0, YMMWORD PTR [r10+96]
	vpandq ymm0, ymm31, ymm0
	vmovdqu64 ymm24, YMMWORD PTR [r10+96]
	vpandq ymm24, ymm30, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+96]
	vpandq ymm23, ymm29, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+96]
	vpandq ymm22, ymm28, ymm22
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm27, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+96]
	vpandq ymm19, ymm26, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm25, ymm18
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 48
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 48
	vpsrlq ymm27, ymm27, 48
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 48
	vpaddq ymm1, ymm24, ymm31
	vpaddq ymm2, ymm23, ymm30
	vpaddq ymm3, ymm22, ymm29
	vpaddq ymm4, ymm20, ymm28
	vpaddq ymm5, ymm19, ymm27
	vpaddq ymm6, ymm18, ymm26
	vpaddq ymm7, ymm21, ymm25
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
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
	call {vg_p384_mul_mod_p_adx}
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
	mov rbx, QWORD PTR [rdi+1456]
	mov rbp, QWORD PTR [rdi+1464]
	mov r12, QWORD PTR [rdi+1472]
	mov r13, QWORD PTR [rdi+1480]
	mov r14, QWORD PTR [rdi+1488]
	mov r15, QWORD PTR [rdi+1496]
	ret
	.p2align 6
