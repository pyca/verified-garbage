// The functions of `src/internal/vg_p384_comb6_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb6_ifma:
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
	lea r10, {VG_P384_ECDH_IFMA}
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
	call {vg_p384_mulni_ifma}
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
	call {vg_p384_mulni_ifma}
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
	call {vg_p384_mulni_ifma}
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
	call {vg_p384_mulni_ifma}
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
	call {vg_p384_mulni_ifma}
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	call {vg_p384_plane_dbl_ifma}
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
	call {vg_p384_plane_dbl_ifma}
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
	call {vg_p384_plane_dbl_ifma}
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
	call {vg_p384_plane_dbl_ifma}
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
	call {vg_p384_plane_dbl_ifma}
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
	call {vg_p384_plane_dbl_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4064]
	lea rdx, QWORD PTR [rdi+4064]
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+640]
	lea r9, QWORD PTR [rdi+1664]
	lea rdx, QWORD PTR [rdi+1664]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+640]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+640]
	lea rdx, QWORD PTR [rdi+4320]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+4576]
	lea r9, QWORD PTR [rdi+4320]
	lea rdx, QWORD PTR [rdi+4576]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+5856]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+7136]
	lea rdx, QWORD PTR [rdi+7136]
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+6624]
	lea rdx, QWORD PTR [rdi+6624]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+6368]
	lea rdx, QWORD PTR [rdi+7904]
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+6368]
	lea rdx, QWORD PTR [rdi+7904]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+7904]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+7392]
	lea r9, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+7392]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+7648]
	lea r9, QWORD PTR [rdi+7392]
	lea rdx, QWORD PTR [rdi+7648]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+7904]
	lea rdx, QWORD PTR [rdi+7904]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5600]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+1920]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+1920]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5600]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+5600]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+4064]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5856]
	lea r9, QWORD PTR [rdi+4064]
	lea rdx, QWORD PTR [rdi+5856]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5088]
	lea r9, QWORD PTR [rdi+5856]
	lea rdx, QWORD PTR [rdi+5088]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+4320]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+3552]
	lea rdx, QWORD PTR [rdi+3296]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+2240]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+7392]
	lea r9, QWORD PTR [rdi+7904]
	lea rdx, QWORD PTR [rdi+7392]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+1664]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+1664]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+1664]
	lea rdx, QWORD PTR [rdi+5856]
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+5856]
	lea r9, QWORD PTR [rdi+1664]
	lea rdx, QWORD PTR [rdi+5088]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5856]
	lea r9, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+6112]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5856]
	lea r9, QWORD PTR [rdi+7136]
	lea rdx, QWORD PTR [rdi+7136]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5088]
	lea r9, QWORD PTR [rdi+6624]
	lea rdx, QWORD PTR [rdi+4576]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+4320]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+3808]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+640]
	lea r9, QWORD PTR [rdi+5088]
	lea rdx, QWORD PTR [rdi+640]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+1664]
	lea rdx, QWORD PTR [rdi+1920]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3552]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+3552]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3552]
	lea rdx, QWORD PTR [rdi+1152]
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+3552]
	lea rdx, QWORD PTR [rdi+6112]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+6880]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+6368]
	lea rdx, QWORD PTR [rdi+6368]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+7136]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+7392]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5088]
	lea rdx, QWORD PTR [rdi+1664]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+4320]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+3552]
	lea rdx, QWORD PTR [rdi+1920]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+7392]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+7392]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+7648]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+7648]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3808]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+3808]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+2240]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+7904]
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+7136]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+1920]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+640]
	lea rdx, QWORD PTR [rdi+640]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+7904]
	lea r9, QWORD PTR [rdi+5344]
	lea rdx, QWORD PTR [rdi+5344]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4064]
	lea r9, QWORD PTR [rdi+7904]
	lea rdx, QWORD PTR [rdi+4064]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+7136]
	lea rdx, QWORD PTR [rdi+4320]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+7136]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+7136]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+1920]
	lea rdx, QWORD PTR [rdi+1152]
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+1152]
	lea r9, QWORD PTR [rdi+1920]
	lea rdx, QWORD PTR [rdi+1152]
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+3552]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+6368]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5600]
	lea rdx, QWORD PTR [rdi+6112]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+6368]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+3808]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_sqrmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	vpsubq ymm18, ymm18, ymm17
	vpblendmq zmm17 {k7}, zmm17, zmm18
	vmovdqu64 ymm19, YMMWORD PTR [r11+2240]
	vpblendmq zmm19 {k4}, zmm19, zmm16
	vpblendmq zmm19 {k5}, zmm19, zmm17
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
	call {vg_p384_mulmm_ifma}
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
	vpsubq ymm18, ymm18, ymm17
	vpblendmq zmm17 {k7}, zmm17, zmm18
	vmovdqu64 ymm19, YMMWORD PTR [r11+5344]
	vpblendmq zmm19 {k4}, zmm19, zmm16
	vpblendmq zmm19 {k5}, zmm19, zmm17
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
	call {vg_p384_mulmm_ifma}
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
