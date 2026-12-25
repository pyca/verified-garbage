//! Prototype, unproven.
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mldsa_masks_ahead4_avx512() { core::arch::naked_asm!(r#"
	test r9, r9
	jne 1f
	jmp {old}
1:
	mov eax, 14
	kmovw k1, eax
	vpxorq zmm0, zmm0, zmm0
	vpxorq zmm1, zmm1, zmm1
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm2, zmm2, zmm2
	vpxorq zmm3, zmm3, zmm3
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm5, zmm5, zmm5
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm4, zmm4, zmm4
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm6, zmm6, zmm6
	vpxorq zmm7, zmm7, zmm7
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm8, zmm8, zmm8
	vpxorq zmm9, zmm9, zmm9
	vpbroadcastq ymm0{{k1}}, QWORD PTR [rdi+0]
	vpbroadcastq ymm1{{k1}}, QWORD PTR [rdi+8]
	vpbroadcastq ymm16{{k1}}, QWORD PTR [rdi+16]
	vpbroadcastq ymm17{{k1}}, QWORD PTR [rdi+24]
	vpbroadcastq ymm18{{k1}}, QWORD PTR [rdi+32]
	vpbroadcastq ymm19{{k1}}, QWORD PTR [rdi+40]
	vpbroadcastq ymm20{{k1}}, QWORD PTR [rdi+48]
	vpbroadcastq ymm2{{k1}}, QWORD PTR [rdi+56]
	mov rax, 0x8000000000000000
	vpbroadcastq ymm6{{k1}}, rax
	mov r9, rdi
	mov rax, [r9+64]
	add rax, 0x1f0000
	mov QWORD PTR [r8], 0
	mov [r8+8], rax
	add rax, 1
	mov [r8+16], rax
	add rax, 1
	mov [r8+24], rax
	add rax, 1
	vmovdqu64 ymm3, YMMWORD PTR [r8]
	mov [r8+2400], rax
	mov QWORD PTR [r8+2408], r9
	mov rdi, rdx
	lea r9, [rdi+680]
	lea r10, [rdi+1360]
	lea r11, [rdi+2040]
	call 5f
	vmovdqu64 YMMWORD PTR [r8+0], ymm0
	vmovdqu64 YMMWORD PTR [r8+32], ymm1
	vmovdqu64 YMMWORD PTR [r8+64], ymm16
	vmovdqu64 YMMWORD PTR [r8+96], ymm17
	vmovdqu64 YMMWORD PTR [r8+128], ymm18
	vmovdqu64 YMMWORD PTR [r8+160], ymm19
	vmovdqu64 YMMWORD PTR [r8+192], ymm20
	vmovdqu64 YMMWORD PTR [r8+224], ymm2
	vmovdqu64 YMMWORD PTR [r8+256], ymm3
	vmovdqu64 YMMWORD PTR [r8+288], ymm21
	vmovdqu64 YMMWORD PTR [r8+320], ymm5
	vmovdqu64 YMMWORD PTR [r8+352], ymm22
	vmovdqu64 YMMWORD PTR [r8+384], ymm23
	vmovdqu64 YMMWORD PTR [r8+416], ymm24
	vmovdqu64 YMMWORD PTR [r8+448], ymm4
	vmovdqu64 YMMWORD PTR [r8+480], ymm25
	vmovdqu64 YMMWORD PTR [r8+512], ymm6
	vmovdqu64 YMMWORD PTR [r8+544], ymm7
	vmovdqu64 YMMWORD PTR [r8+576], ymm26
	vmovdqu64 YMMWORD PTR [r8+608], ymm27
	vmovdqu64 YMMWORD PTR [r8+640], ymm28
	vmovdqu64 YMMWORD PTR [r8+672], ymm29
	vmovdqu64 YMMWORD PTR [r8+704], ymm30
	vmovdqu64 YMMWORD PTR [r8+736], ymm8
	vmovdqu64 YMMWORD PTR [r8+768], ymm9
	mov eax, 8
	kmovw k1, eax
	mov rdx, [r8+2408]
	vpbroadcastq ymm0{{k1}}, QWORD PTR [rdx+0]
	vpbroadcastq ymm1{{k1}}, QWORD PTR [rdx+8]
	vpbroadcastq ymm16{{k1}}, QWORD PTR [rdx+16]
	vpbroadcastq ymm17{{k1}}, QWORD PTR [rdx+24]
	vpbroadcastq ymm18{{k1}}, QWORD PTR [rdx+32]
	vpbroadcastq ymm19{{k1}}, QWORD PTR [rdx+40]
	vpbroadcastq ymm20{{k1}}, QWORD PTR [rdx+48]
	vpbroadcastq ymm2{{k1}}, QWORD PTR [rdx+56]
	vpbroadcastq ymm3{{k1}}, QWORD PTR [r8+2400]
	mov eax, 7
	kmovw k2, eax
	vmovdqa64 ymm21{{k2}}{{z}}, ymm21
	vmovdqa64 ymm5{{k2}}{{z}}, ymm5
	vmovdqa64 ymm22{{k2}}{{z}}, ymm22
	vmovdqa64 ymm23{{k2}}{{z}}, ymm23
	vmovdqa64 ymm24{{k2}}{{z}}, ymm24
	vmovdqa64 ymm4{{k2}}{{z}}, ymm4
	vmovdqa64 ymm25{{k2}}{{z}}, ymm25
	mov rax, 0x8000000000000000
	vpbroadcastq ymm6{{k1}}, rax
	vmovdqa64 ymm7{{k2}}{{z}}, ymm7
	vmovdqa64 ymm26{{k2}}{{z}}, ymm26
	vmovdqa64 ymm27{{k2}}{{z}}, ymm27
	vmovdqa64 ymm28{{k2}}{{z}}, ymm28
	vmovdqa64 ymm29{{k2}}{{z}}, ymm29
	vmovdqa64 ymm30{{k2}}{{z}}, ymm30
	vmovdqa64 ymm8{{k2}}{{z}}, ymm8
	vmovdqa64 ymm9{{k2}}{{z}}, ymm9
	lea r11, [rdi+2720]
	call 5f
	call 5f
	vmovdqu64 YMMWORD PTR [r8+800], ymm0
	vmovdqu64 YMMWORD PTR [r8+832], ymm1
	vmovdqu64 YMMWORD PTR [r8+864], ymm16
	vmovdqu64 YMMWORD PTR [r8+896], ymm17
	vmovdqu64 YMMWORD PTR [r8+928], ymm18
	vmovdqu64 YMMWORD PTR [r8+960], ymm19
	vmovdqu64 YMMWORD PTR [r8+992], ymm20
	vmovdqu64 YMMWORD PTR [r8+1024], ymm2
	vmovdqu64 YMMWORD PTR [r8+1056], ymm3
	vmovdqu64 YMMWORD PTR [r8+1088], ymm21
	vmovdqu64 YMMWORD PTR [r8+1120], ymm5
	vmovdqu64 YMMWORD PTR [r8+1152], ymm22
	vmovdqu64 YMMWORD PTR [r8+1184], ymm23
	vmovdqu64 YMMWORD PTR [r8+1216], ymm24
	vmovdqu64 YMMWORD PTR [r8+1248], ymm4
	vmovdqu64 YMMWORD PTR [r8+1280], ymm25
	vmovdqu64 YMMWORD PTR [r8+1312], ymm6
	vmovdqu64 YMMWORD PTR [r8+1344], ymm7
	vmovdqu64 YMMWORD PTR [r8+1376], ymm26
	vmovdqu64 YMMWORD PTR [r8+1408], ymm27
	vmovdqu64 YMMWORD PTR [r8+1440], ymm28
	vmovdqu64 YMMWORD PTR [r8+1472], ymm29
	vmovdqu64 YMMWORD PTR [r8+1504], ymm30
	vmovdqu64 YMMWORD PTR [r8+1536], ymm8
	vmovdqu64 YMMWORD PTR [r8+1568], ymm9
	mov eax, 4
	kmovw k1, eax
	vpbroadcastq ymm0{{k1}}, QWORD PTR [r8+24]
	vpbroadcastq ymm1{{k1}}, QWORD PTR [r8+56]
	vpbroadcastq ymm16{{k1}}, QWORD PTR [r8+88]
	vpbroadcastq ymm17{{k1}}, QWORD PTR [r8+120]
	vpbroadcastq ymm18{{k1}}, QWORD PTR [r8+152]
	vpbroadcastq ymm19{{k1}}, QWORD PTR [r8+184]
	vpbroadcastq ymm20{{k1}}, QWORD PTR [r8+216]
	vpbroadcastq ymm2{{k1}}, QWORD PTR [r8+248]
	vpbroadcastq ymm3{{k1}}, QWORD PTR [r8+280]
	vpbroadcastq ymm21{{k1}}, QWORD PTR [r8+312]
	vpbroadcastq ymm5{{k1}}, QWORD PTR [r8+344]
	vpbroadcastq ymm22{{k1}}, QWORD PTR [r8+376]
	vpbroadcastq ymm23{{k1}}, QWORD PTR [r8+408]
	vpbroadcastq ymm24{{k1}}, QWORD PTR [r8+440]
	vpbroadcastq ymm4{{k1}}, QWORD PTR [r8+472]
	vpbroadcastq ymm25{{k1}}, QWORD PTR [r8+504]
	vpbroadcastq ymm6{{k1}}, QWORD PTR [r8+536]
	vpbroadcastq ymm7{{k1}}, QWORD PTR [r8+568]
	vpbroadcastq ymm26{{k1}}, QWORD PTR [r8+600]
	vpbroadcastq ymm27{{k1}}, QWORD PTR [r8+632]
	vpbroadcastq ymm28{{k1}}, QWORD PTR [r8+664]
	vpbroadcastq ymm29{{k1}}, QWORD PTR [r8+696]
	vpbroadcastq ymm30{{k1}}, QWORD PTR [r8+728]
	vpbroadcastq ymm8{{k1}}, QWORD PTR [r8+760]
	vpbroadcastq ymm9{{k1}}, QWORD PTR [r8+792]
	lea r10, [rdi+2176]
	call 5f
	call 5f
	mov eax, 2
	kmovw k1, eax
	vpbroadcastq ymm0{{k1}}, QWORD PTR [r8+816]
	vpbroadcastq ymm1{{k1}}, QWORD PTR [r8+848]
	vpbroadcastq ymm16{{k1}}, QWORD PTR [r8+880]
	vpbroadcastq ymm17{{k1}}, QWORD PTR [r8+912]
	vpbroadcastq ymm18{{k1}}, QWORD PTR [r8+944]
	vpbroadcastq ymm19{{k1}}, QWORD PTR [r8+976]
	vpbroadcastq ymm20{{k1}}, QWORD PTR [r8+1008]
	vpbroadcastq ymm2{{k1}}, QWORD PTR [r8+1040]
	vpbroadcastq ymm3{{k1}}, QWORD PTR [r8+1072]
	vpbroadcastq ymm21{{k1}}, QWORD PTR [r8+1104]
	vpbroadcastq ymm5{{k1}}, QWORD PTR [r8+1136]
	vpbroadcastq ymm22{{k1}}, QWORD PTR [r8+1168]
	vpbroadcastq ymm23{{k1}}, QWORD PTR [r8+1200]
	vpbroadcastq ymm24{{k1}}, QWORD PTR [r8+1232]
	vpbroadcastq ymm4{{k1}}, QWORD PTR [r8+1264]
	vpbroadcastq ymm25{{k1}}, QWORD PTR [r8+1296]
	vpbroadcastq ymm6{{k1}}, QWORD PTR [r8+1328]
	vpbroadcastq ymm7{{k1}}, QWORD PTR [r8+1360]
	vpbroadcastq ymm26{{k1}}, QWORD PTR [r8+1392]
	vpbroadcastq ymm27{{k1}}, QWORD PTR [r8+1424]
	vpbroadcastq ymm28{{k1}}, QWORD PTR [r8+1456]
	vpbroadcastq ymm29{{k1}}, QWORD PTR [r8+1488]
	vpbroadcastq ymm30{{k1}}, QWORD PTR [r8+1520]
	vpbroadcastq ymm8{{k1}}, QWORD PTR [r8+1552]
	vpbroadcastq ymm9{{k1}}, QWORD PTR [r8+1584]
	lea r9, [rdi+1768]
	call 5f
	lea r11, [r8+1600]
	call 5f
	vmovq QWORD PTR [rcx+0], xmm0
	vmovq QWORD PTR [rcx+8], xmm1
	vmovq QWORD PTR [rcx+16], xmm16
	vmovq QWORD PTR [rcx+24], xmm17
	vmovq QWORD PTR [rcx+32], xmm18
	vmovq QWORD PTR [rcx+40], xmm19
	vmovq QWORD PTR [rcx+48], xmm20
	vmovq QWORD PTR [rcx+56], xmm2
	vmovq QWORD PTR [rcx+64], xmm3
	vmovq QWORD PTR [rcx+72], xmm21
	vmovq QWORD PTR [rcx+80], xmm5
	vmovq QWORD PTR [rcx+88], xmm22
	vmovq QWORD PTR [rcx+96], xmm23
	vmovq QWORD PTR [rcx+104], xmm24
	vmovq QWORD PTR [rcx+112], xmm4
	vmovq QWORD PTR [rcx+120], xmm25
	vmovq QWORD PTR [rcx+128], xmm6
	vmovq QWORD PTR [rcx+136], xmm7
	vmovq QWORD PTR [rcx+144], xmm26
	vmovq QWORD PTR [rcx+152], xmm27
	vmovq QWORD PTR [rcx+160], xmm28
	vmovq QWORD PTR [rcx+168], xmm29
	vmovq QWORD PTR [rcx+176], xmm30
	vmovq QWORD PTR [rcx+184], xmm8
	vmovq QWORD PTR [rcx+192], xmm9
	vzeroupper
	ret
	.p2align 6
5:
	vmovq xmm10, QWORD PTR [rsi+0]
	vpxorq ymm0, ymm0, ymm10
	vmovq xmm10, QWORD PTR [rsi+8]
	vpxorq ymm1, ymm1, ymm10
	vmovq xmm10, QWORD PTR [rsi+16]
	vpxorq ymm16, ymm16, ymm10
	vmovq xmm10, QWORD PTR [rsi+24]
	vpxorq ymm17, ymm17, ymm10
	vmovq xmm10, QWORD PTR [rsi+32]
	vpxorq ymm18, ymm18, ymm10
	vmovq xmm10, QWORD PTR [rsi+40]
	vpxorq ymm19, ymm19, ymm10
	vmovq xmm10, QWORD PTR [rsi+48]
	vpxorq ymm20, ymm20, ymm10
	vmovq xmm10, QWORD PTR [rsi+56]
	vpxorq ymm2, ymm2, ymm10
	vmovq xmm10, QWORD PTR [rsi+64]
	vpxorq ymm3, ymm3, ymm10
	vmovq xmm10, QWORD PTR [rsi+72]
	vpxorq ymm21, ymm21, ymm10
	vmovq xmm10, QWORD PTR [rsi+80]
	vpxorq ymm5, ymm5, ymm10
	vmovq xmm10, QWORD PTR [rsi+88]
	vpxorq ymm22, ymm22, ymm10
	vmovq xmm10, QWORD PTR [rsi+96]
	vpxorq ymm23, ymm23, ymm10
	vmovq xmm10, QWORD PTR [rsi+104]
	vpxorq ymm24, ymm24, ymm10
	vmovq xmm10, QWORD PTR [rsi+112]
	vpxorq ymm4, ymm4, ymm10
	vmovq xmm10, QWORD PTR [rsi+120]
	vpxorq ymm25, ymm25, ymm10
	vmovq xmm10, QWORD PTR [rsi+128]
	vpxorq ymm6, ymm6, ymm10
	add rsi, 136
	lea rdx, [rip+{rc}]
	mov rax, -1536
22:
	vmovdqa64 ymm14, ymm17
	vmovdqa64 ymm13, ymm1
	vpternlogq ymm14, ymm3, ymm24, 150
	vmovdqa64 ymm12, ymm18
	vpternlogq ymm12, ymm21, ymm4, 150
	vmovdqa64 ymm10, ymm0
	vpternlogq ymm10, ymm19, ymm5, 150
	vmovdqa64 ymm11, ymm16
	vpternlogq ymm11, ymm2, ymm23, 150
	vpternlogq ymm11, ymm7, ymm30, 150
	vprorq ymm31, ymm11, 63
	vpternlogq ymm13, ymm20, ymm22, 150
	vpternlogq ymm10, ymm25, ymm28, 150
	vpternlogq ymm22, ymm10, ymm31, 150
	vpternlogq ymm13, ymm6, ymm29, 150
	vpternlogq ymm6, ymm10, ymm31, 150
	vpternlogq ymm12, ymm27, ymm9, 150
	vpternlogq ymm20, ymm10, ymm31, 150
	vpternlogq ymm29, ymm10, ymm31, 150
	vpternlogq ymm1, ymm10, ymm31, 150
	vprorq ymm31, ymm12, 63
	vpternlogq ymm3, ymm11, ymm31, 150
	vpternlogq ymm14, ymm26, ymm8, 150
	vpternlogq ymm8, ymm11, ymm31, 150
	vprorq ymm10, ymm10, 63
	vpternlogq ymm18, ymm14, ymm10, 150
	vpternlogq ymm17, ymm11, ymm31, 150
	vpternlogq ymm26, ymm11, ymm31, 150
	vpternlogq ymm24, ymm11, ymm31, 150
	vprorq ymm11, ymm14, 63
	vpternlogq ymm30, ymm13, ymm11, 150
	vpternlogq ymm9, ymm14, ymm10, 150
	vpternlogq ymm16, ymm13, ymm11, 150
	vprorq ymm31, ymm13, 63
	vpternlogq ymm28, ymm12, ymm31, 150
	vpternlogq ymm25, ymm12, ymm31, 150
	vpternlogq ymm0, ymm12, ymm31, 150
	vpternlogq ymm19, ymm12, ymm31, 150
	vpternlogq ymm5, ymm12, ymm31, 150
	vprorq ymm12, ymm20, 20
	vpternlogq ymm23, ymm13, ymm11, 150
	vprorq ymm31, ymm22, 54
	vprorq ymm20, ymm26, 43
	vprorq ymm26, ymm9, 50
	vprorq ymm9, ymm23, 21
	vpternlogq ymm21, ymm14, ymm10, 150
	vprorq ymm22, ymm6, 19
	vprorq ymm5, ymm5, 61
	vpternlogq ymm4, ymm14, ymm10, 150
	vmovdqa64 ymm23, ymm12
	vprorq ymm6, ymm17, 36
	vpternlogq ymm27, ymm14, ymm10, 150
	vprorq ymm14, ymm1, 63
	vprorq ymm1, ymm24, 39
	vpternlogq ymm23, ymm9, ymm20, 210
	vprorq ymm17, ymm21, 44
	vprorq ymm21, ymm30, 3
	vpternlogq ymm7, ymm13, ymm11, 150
	vpternlogq ymm2, ymm13, ymm11, 150
	vprorq ymm24, ymm27, 56
	vprorq ymm27, ymm2, 58
	vprorq ymm13, ymm29, 62
	vmovdqu ymm15, YMMWORD PTR [rdx+rax*1+1536]
	vmovdqa64 ymm2, ymm9
	vpternlogq ymm9, ymm20, ymm26, 210
	vmovdqa64 ymm11, ymm21
	vmovdqa64 ymm30, ymm22
	vpternlogq ymm30, ymm21, ymm6, 210
	vpternlogq ymm21, ymm6, ymm17, 210
	vpternlogq ymm6, ymm17, ymm5, 210
	vpternlogq ymm17, ymm5, ymm22, 210
	vpternlogq ymm5, ymm22, ymm11, 210
	vmovdqa64 ymm11, ymm9
	vprorq ymm22, ymm8, 8
	vprorq ymm8, ymm18, 37
	vpternlogq ymm20, ymm26, ymm0, 210
	vprorq ymm28, ymm28, 46
	vprorq ymm19, ymm19, 28
	vprorq ymm18, ymm7, 49
	vpternlogq ymm26, ymm0, ymm12, 210
	vmovdqa64 ymm7, ymm31
	vprorq ymm29, ymm3, 9
	vpternlogq ymm0, ymm12, ymm2, 210
	vmovdqa64 ymm2, ymm14
	vmovdqa64 ymm10, ymm27
	vprorq ymm3, ymm4, 25
	vpternlogq ymm2, ymm27, ymm1, 210
	vpternlogq ymm27, ymm1, ymm24, 210
	vpternlogq ymm1, ymm24, ymm28, 210
	vpternlogq ymm11, ymm5, ymm1, 150
	vprorq ymm25, ymm25, 23
	vpxorq ymm0, ymm0, ymm15
	vprorq ymm4, ymm16, 2
	vmovdqa64 ymm16, ymm13
	vpternlogq ymm24, ymm28, ymm14, 210
	vpternlogq ymm28, ymm14, ymm10, 210
	vmovdqa64 ymm10, ymm18
	vmovdqa64 ymm14, ymm4
	vmovdqa64 ymm12, ymm26
	vpternlogq ymm12, ymm21, ymm28, 150
	vpternlogq ymm7, ymm18, ymm22, 210
	vpternlogq ymm18, ymm22, ymm8, 210
	vpternlogq ymm22, ymm8, ymm19, 210
	vpternlogq ymm8, ymm19, ymm31, 210
	vpternlogq ymm19, ymm31, ymm10, 210
	vpternlogq ymm16, ymm4, ymm29, 210
	vpternlogq ymm4, ymm29, ymm3, 210
	vpternlogq ymm29, ymm3, ymm25, 210
	vpternlogq ymm12, ymm22, ymm16, 150
	vpternlogq ymm3, ymm25, ymm13, 210
	vmovdqa64 ymm10, ymm0
	vprorq ymm31, ymm12, 63
	vpternlogq ymm25, ymm13, ymm14, 210
	vmovdqa64 ymm13, ymm23
	vpternlogq ymm13, ymm17, ymm27, 150
	vpternlogq ymm11, ymm7, ymm3, 150
	vprorq ymm14, ymm11, 63
	vpternlogq ymm10, ymm6, ymm2, 150
	vpternlogq ymm13, ymm19, ymm29, 150
	vpternlogq ymm10, ymm8, ymm4, 150
	vpternlogq ymm17, ymm10, ymm14, 150
	vpternlogq ymm23, ymm10, ymm14, 150
	vpternlogq ymm19, ymm10, ymm14, 150
	vpternlogq ymm29, ymm10, ymm14, 150
	vpternlogq ymm27, ymm10, ymm14, 150
	vmovdqa64 ymm14, ymm20
	vpternlogq ymm14, ymm30, ymm24, 150
	vpternlogq ymm30, ymm11, ymm31, 150
	vpternlogq ymm14, ymm18, ymm25, 150
	vprorq ymm10, ymm10, 63
	vpternlogq ymm16, ymm14, ymm10, 150
	vpternlogq ymm25, ymm11, ymm31, 150
	vpternlogq ymm18, ymm11, ymm31, 150
	vpternlogq ymm20, ymm11, ymm31, 150
	vpternlogq ymm24, ymm11, ymm31, 150
	vprorq ymm11, ymm14, 63
	vpternlogq ymm3, ymm13, ymm11, 150
	vprorq ymm31, ymm29, 62
	vpternlogq ymm22, ymm14, ymm10, 150
	vprorq ymm29, ymm13, 63
	vpternlogq ymm6, ymm12, ymm29, 150
	vpternlogq ymm0, ymm12, ymm29, 150
	vpternlogq ymm28, ymm14, ymm10, 150
	vpternlogq ymm21, ymm14, ymm10, 150
	vpternlogq ymm26, ymm14, ymm10, 150
	vprorq ymm10, ymm19, 19
	vprorq ymm19, ymm20, 36
	vprorq ymm20, ymm21, 44
	vprorq ymm21, ymm3, 3
	vpternlogq ymm4, ymm12, ymm29, 150
	vpternlogq ymm2, ymm12, ymm29, 150
	vprorq ymm2, ymm2, 61
	vmovdqu ymm15, YMMWORD PTR [rdx+rax*1+1600]
	vpternlogq ymm8, ymm12, ymm29, 150
	vprorq ymm12, ymm23, 63
	vprorq ymm29, ymm17, 20
	vprorq ymm17, ymm18, 43
	vprorq ymm4, ymm4, 46
	vpternlogq ymm1, ymm13, ymm11, 150
	vprorq ymm18, ymm16, 50
	vprorq ymm16, ymm1, 21
	vpternlogq ymm5, ymm13, ymm11, 150
	vmovdqa64 ymm3, ymm10
	vpternlogq ymm3, ymm21, ymm19, 210
	vprorq ymm23, ymm24, 39
	vprorq ymm24, ymm22, 56
	vprorq ymm22, ymm5, 58
	vmovdqa64 ymm5, ymm16
	vprorq ymm14, ymm27, 54
	vmovdqa64 ymm1, ymm29
	vpternlogq ymm1, ymm16, ymm17, 210
	vpternlogq ymm16, ymm17, ymm18, 210
	vpternlogq ymm9, ymm13, ymm11, 150
	vpternlogq ymm17, ymm18, ymm0, 210
	vpternlogq ymm7, ymm13, ymm11, 150
	vpternlogq ymm18, ymm0, ymm29, 210
	vpternlogq ymm0, ymm29, ymm5, 210
	vmovdqa64 ymm13, ymm21
	vmovdqa64 ymm5, ymm12
	vprorq ymm6, ymm6, 28
	vprorq ymm29, ymm30, 9
	vprorq ymm30, ymm28, 25
	vprorq ymm28, ymm9, 2
	vprorq ymm27, ymm25, 8
	vprorq ymm25, ymm26, 37
	vprorq ymm26, ymm7, 49
	vpxorq ymm0, ymm0, ymm15
	vpternlogq ymm5, ymm22, ymm23, 210
	vmovdqa64 ymm11, ymm22
	vpternlogq ymm22, ymm23, ymm24, 210
	vpternlogq ymm23, ymm24, ymm4, 210
	vpternlogq ymm24, ymm4, ymm12, 210
	vpternlogq ymm4, ymm12, ymm11, 210
	vpternlogq ymm21, ymm19, ymm20, 210
	vpternlogq ymm19, ymm20, ymm2, 210
	vmovdqa64 ymm9, ymm31
	vmovdqa64 ymm12, ymm28
	vpternlogq ymm20, ymm2, ymm10, 210
	vmovdqa64 ymm11, ymm26
	vmovdqa64 ymm7, ymm14
	vpternlogq ymm7, ymm26, ymm27, 210
	vpternlogq ymm26, ymm27, ymm25, 210
	vprorq ymm8, ymm8, 23
	vpternlogq ymm9, ymm28, ymm29, 210
	vpternlogq ymm28, ymm29, ymm30, 210
	vpternlogq ymm27, ymm25, ymm6, 210
	vpternlogq ymm29, ymm30, ymm8, 210
	vpternlogq ymm30, ymm8, ymm31, 210
	vpternlogq ymm2, ymm10, ymm13, 210
	vpternlogq ymm25, ymm6, ymm14, 210
	vpternlogq ymm6, ymm14, ymm11, 210
	vpternlogq ymm8, ymm31, ymm12, 210
	add rax, 128
	jne 22b
	vinserti64x4 zmm10, zmm0, ymm16, 1
	vinserti64x4 zmm11, zmm1, ymm17, 1
	vinserti64x4 zmm12, zmm18, ymm20, 1
	vinserti64x4 zmm13, zmm19, ymm2, 1
	vpunpcklqdq zmm14, zmm10, zmm11
	vpunpcklqdq zmm15, zmm12, zmm13
	vpunpckhqdq zmm10, zmm10, zmm11
	vpunpckhqdq zmm12, zmm12, zmm13
	vshufi64x2 zmm11, zmm10, zmm12, 0x88
	vmovdqu64 ZMMWORD PTR [r9+0], zmm11
	vshufi64x2 zmm11, zmm14, zmm15, 0xDD
	vmovdqu64 ZMMWORD PTR [r10+0], zmm11
	vshufi64x2 zmm11, zmm10, zmm12, 0xDD
	vmovdqu64 ZMMWORD PTR [r11+0], zmm11
	vinserti64x4 zmm10, zmm3, ymm5, 1
	vinserti64x4 zmm11, zmm21, ymm22, 1
	vinserti64x4 zmm12, zmm23, ymm4, 1
	vinserti64x4 zmm13, zmm24, ymm25, 1
	vpunpcklqdq zmm14, zmm10, zmm11
	vpunpcklqdq zmm15, zmm12, zmm13
	vpunpckhqdq zmm10, zmm10, zmm11
	vpunpckhqdq zmm12, zmm12, zmm13
	vshufi64x2 zmm11, zmm10, zmm12, 0x88
	vmovdqu64 ZMMWORD PTR [r9+64], zmm11
	vshufi64x2 zmm11, zmm14, zmm15, 0xDD
	vmovdqu64 ZMMWORD PTR [r10+64], zmm11
	vshufi64x2 zmm11, zmm10, zmm12, 0xDD
	vmovdqu64 ZMMWORD PTR [r11+64], zmm11
	vinserti64x4 zmm10, zmm21, ymm22, 1
	vinserti64x4 zmm11, zmm5, ymm23, 1
	vinserti64x4 zmm12, zmm24, ymm25, 1
	vinserti64x4 zmm13, zmm4, ymm6, 1
	vpunpcklqdq zmm14, zmm10, zmm11
	vpunpcklqdq zmm15, zmm12, zmm13
	vpunpckhqdq zmm10, zmm10, zmm11
	vpunpckhqdq zmm12, zmm12, zmm13
	vshufi64x2 zmm11, zmm10, zmm12, 0x88
	vmovdqu64 ZMMWORD PTR [r9+72], zmm11
	vshufi64x2 zmm11, zmm14, zmm15, 0xDD
	vmovdqu64 ZMMWORD PTR [r10+72], zmm11
	vshufi64x2 zmm11, zmm10, zmm12, 0xDD
	vmovdqu64 ZMMWORD PTR [r11+72], zmm11
	add r9, 136
	add r10, 136
	add r11, 136
	ret
"#, rc = sym crate::consts::VG_KECCAK_RC_X8, old = sym old) }
#[unsafe(naked)]
unsafe extern "sysv64" fn old() {
    core::arch::naked_asm!(
        r#".base64 "TYXJ"
jne 20f
.base64 "SYnSTInGSIHGgA8AAEG7AAAAAEiJ8rhVAAAA"
22:
.base64 "TIkaSIPCCEiD6AE="
jne 22b
.base64 "SIsHSIkGSItHCEiJRghIi0cQSIlGEEiLRxhIiUYYSItHIEiJRiBIi0coSIlGKEiLRzBIiUYwSItHOEiJRjhIi0dASAUDAB8ASIlGQEi4AAAAAAAAAIBIiYaAAAAATInSSIHCIAIAAEnHwQAAAAI="
call {vg_mldsa_masks_core_avx512}
.base64 "SIn6uBkAAAA="
23:
.base64 "TIsaTYkZSYPBCEiDwiBIg+gB"
jne 23b
.base64 "SYHoyAQAAMTBfm+AIAIAAMTBfn+AoAoAAEyJwrgVAAAA"
24:
.base64 "xf5vgigCAADF/n+CqAoAAEiDwiBIg+gB"
jne 24b
.base64 "xMF+b4CoEwAAxMF+f4CoAgAATInCuBUAAAA="
25:
.base64 "xf5vgrATAADF/n+CsAIAAEiDwiBIg+gB"
jne 25b
.base64 "xMF+b4DQDQAAxMF+f4BQBQAATInCuBUAAAA="
26:
.base64 "xf5vgtgNAADF/n+CWAUAAEiDwiBIg+gB"
jne 26b
.base64 "xfh3"
jmp 21f
20:
.base64 "SIHCIAIAAEm5ABQwwAkAAAA="
call {vg_mldsa_masks_core_avx512}
.base64 "SIn6uBkAAAA="
27:
.base64 "TIsaTYkZSYPBCEiDwiBIg+gB"
jne 27b
.base64 "SYHo2AUAAMTBfm+A0A0AAMTBfn+AUAUAAEyJwrgIAAAA"
28:
.base64 "xf5vguANAADF/n+CYAUAAEiDwiBIg+gB"
jne 28b
.base64 "xMF+b4AYCgAAxMF+f4BgBgAATInCuAwAAAA="
29:
.base64 "xf5vgjAKAADF/n+CeAYAAEiDwiBIg+gB"
jne 29b
.base64 "xMF+b4DYFgAAxMF+f4AYCgAATInCuAQAAAA="
210:
.base64 "xf5vguAWAADF/n+CIAoAAEiDwiBIg+gB"
jne 210b
.base64 "xMF+b4CoEwAAxMF+f4CoAgAATInCuBUAAAA="
211:
.base64 "xf5vgrATAADF/n+CsAIAAEiDwiBIg+gB"
jne 211b
.base64 "xMF+b4DgDgAAxMF+f4CgCgAATInCuBUAAAA="
212:
.base64 "xf5vgugOAADF/n+CqAoAAEiDwiBIg+gB"
jne 212b
.base64 "xfh3"
21:
.base64 "ww=="
.p2align 6"#,
        vg_mldsa_masks_core_avx512 = sym crate::mldsa44::vg_mldsa_masks_core_avx512::vg_mldsa_masks_core_avx512,
    )
}
