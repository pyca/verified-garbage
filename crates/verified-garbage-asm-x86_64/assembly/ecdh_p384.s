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
	movq rsi, xmm10
	xor ebx, ebx
22:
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
	jne 22b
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
23:
	call {vg_p384_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 23b
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	mov ebx, 64
24:
	call {vg_p384_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 24b
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	mov ebx, 64
25:
	call {vg_p384_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 25b
	vmovdqu64 YMMWORD PTR [rdi+3296], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm7
	mov ebx, 64
26:
	call {vg_p384_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 26b
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm7
	mov ebx, 64
27:
	call {vg_p384_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 27b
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
28:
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
	jne 28b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
29:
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
	jne 29b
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
210:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4064]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
	vmovdqa64 ymm18, ymm16
	vpsllq ymm30, ymm17, 2
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+5088], ymm18
	add r11, 32
	sub rcx, 1
	jne 210b
	lea r8, QWORD PTR [rdi+5088]
	lea rdx, QWORD PTR [rdi+5344]
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+4576]
	lea r9, QWORD PTR [rdi+4320]
	lea rdx, QWORD PTR [rdi+4576]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
211:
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
	jne 211b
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
212:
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
	jne 212b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
213:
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
	jne 213b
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
214:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7136]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6624]
	vmovdqa64 ymm18, ymm16
	vpsllq ymm30, ymm17, 2
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+2240], ymm18
	add r11, 32
	sub rcx, 1
	jne 214b
	lea r8, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_sqrmm_ifma}
	lea r8, QWORD PTR [rdi+7648]
	lea r9, QWORD PTR [rdi+7392]
	lea rdx, QWORD PTR [rdi+7648]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
215:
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
	jne 215b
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
216:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1920]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+1152], ymm17
	add r11, 32
	sub rcx, 1
	jne 216b
	lea r8, QWORD PTR [rdi+1920]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+640]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
217:
	vmovdqu64 ymm16, YMMWORD PTR [r11+640]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+1664], ymm17
	add r11, 32
	sub rcx, 1
	jne 217b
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
218:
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
	jne 218b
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
219:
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
	jne 219b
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
220:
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
	jne 220b
	lea r8, QWORD PTR [rdi+5600]
	lea rdx, QWORD PTR [rdi+3552]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
221:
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
	jne 221b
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
222:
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
	jne 222b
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
223:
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
	jne 223b
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
224:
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
	jne 224b
	mov eax, 3
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
225:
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
	jne 225b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
226:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1664]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+1152], ymm17
	add r11, 32
	sub rcx, 1
	jne 226b
	lea r8, QWORD PTR [rdi+1664]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
227:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+4064], ymm17
	add r11, 32
	sub rcx, 1
	jne 227b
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
228:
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
	jne 228b
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+4320]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
229:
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
	jne 229b
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+3552]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
230:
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
	jne 230b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+1152]
	lea rdx, QWORD PTR [rdi+2240]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+3808]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
231:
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
	jne 231b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+7392]
	lea rdx, QWORD PTR [rdi+2240]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
232:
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
	jne 232b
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
233:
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
	jne 233b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
234:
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
	jne 234b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
235:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3552]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+4832], ymm17
	add r11, 32
	sub rcx, 1
	jne 235b
	lea r8, QWORD PTR [rdi+3552]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+6624]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
236:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6624]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+7648], ymm17
	add r11, 32
	sub rcx, 1
	jne 236b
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
237:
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
	jne 237b
	lea r8, QWORD PTR [rdi+3808]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+3808]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+7392]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
238:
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
	jne 238b
	lea r8, QWORD PTR [rdi+3808]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+3808]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
239:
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
	jne 239b
	lea r8, QWORD PTR [rdi+5088]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+5088]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5088]
	lea rdx, QWORD PTR [rdi+1664]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
240:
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
	jne 240b
	lea r8, QWORD PTR [rdi+5088]
	lea r9, QWORD PTR [rdi+7904]
	lea rdx, QWORD PTR [rdi+5088]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
241:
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
	jne 241b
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
242:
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
	jne 242b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
243:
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
	jne 243b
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
244:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4832]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+6880], ymm17
	add r11, 32
	sub rcx, 1
	jne 244b
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+6368]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
245:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6368]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+1664], ymm17
	add r11, 32
	sub rcx, 1
	jne 245b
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
246:
	vmovdqu64 ymm16, YMMWORD PTR [r11+896]
	vpermq ymm17, ymm16, 255
	vmovdqu64 YMMWORD PTR [r11+5088], ymm17
	add r11, 32
	sub rcx, 1
	jne 246b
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
247:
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
	jne 247b
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+7392]
	lea rdx, QWORD PTR [rdi+6112]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+3552]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
248:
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
	jne 248b
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+5600]
	lea rdx, QWORD PTR [rdi+6112]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
249:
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
	jne 249b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+7392]
	lea rdx, QWORD PTR [rdi+3296]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+6368]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
250:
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
	jne 250b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+6880]
	lea rdx, QWORD PTR [rdi+3296]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
251:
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
	jne 251b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
252:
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
	jne 252b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+5088]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
253:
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
	jne 253b
	lea r8, QWORD PTR [rdi+5600]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+5600]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+5600]
	lea rdx, QWORD PTR [rdi+6112]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
254:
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
	jne 254b
	lea r8, QWORD PTR [rdi+5600]
	lea r9, QWORD PTR [rdi+6368]
	lea rdx, QWORD PTR [rdi+5600]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
255:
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
	jne 255b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+3296]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
256:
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
	jne 256b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+3296]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
257:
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
	jne 257b
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+6112]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+6112]
	lea rdx, QWORD PTR [rdi+6368]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
258:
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
	jne 258b
	lea r8, QWORD PTR [rdi+6112]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+6112]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
259:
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
	jne 259b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+3296]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3296]
	lea rdx, QWORD PTR [rdi+3808]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
260:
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
	jne 260b
	lea r8, QWORD PTR [rdi+3296]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+3296]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
261:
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
	jne 261b
	lea r8, QWORD PTR [rdi+3808]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+3808]
	call {vg_p384_mulmm_ifma}
	lea r8, QWORD PTR [rdi+3808]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_sqrmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
262:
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
	jne 262b
	lea r8, QWORD PTR [rdi+3808]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+3808]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
263:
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
	jne 263b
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
	mov ecx, 1
	shlx rcx, rcx, rax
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
264:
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
	jne 264b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
265:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm17, YMMWORD PTR [r11+896]
	vpermq ymm18, ymm16, 238
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k5}, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+5344], ymm18
	vmovdqu64 YMMWORD PTR [r11+640], ymm19
	add r11, 32
	sub rcx, 1
	jne 265b
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
266:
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
	jne 266b
	lea r8, QWORD PTR [rdi+4832]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_mulmm_ifma}
	mov ebx, 64
267:
	lea rcx, QWORD PTR [rbx-2]
	and rcx, 63
	movzx eax, BYTE PTR [rdi+rcx*1+1408]
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	and rdx, 15
	kmovw k7, edx
	and rax, 31
	mov ecx, 1
	shlx rcx, rcx, rax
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
268:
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
	jne 268b
	mov eax, 7
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
269:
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
	jne 269b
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
270:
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
	jne 270b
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
271:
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
	jne 271b
	lea r8, QWORD PTR [rdi+7136]
	lea r9, QWORD PTR [rdi+4064]
	lea rdx, QWORD PTR [rdi+4064]
	call {vg_p384_mulmm_ifma}
	mov eax, 11
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
272:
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
	jne 272b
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
273:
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
	jne 273b
	lea r8, QWORD PTR [rdi+7136]
	lea r9, QWORD PTR [rdi+4832]
	lea rdx, QWORD PTR [rdi+4832]
	call {vg_p384_mulmm_ifma}
	mov eax, 13
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
274:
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
	jne 274b
	sub rbx, 1
	jne 267b
	mov eax, 7
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
275:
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
	jne 275b
	lea r8, QWORD PTR [rdi+4320]
	lea r9, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+4320]
	call {vg_p384_mulmm_ifma}
	mov eax, 6
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
276:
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
	jne 276b
	lea r8, QWORD PTR [rdi+4576]
	lea r9, QWORD PTR [rdi+5856]
	lea rdx, QWORD PTR [rdi+4576]
	call {vg_p384_mulmm_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
277:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4576]
	vmovdqu64 YMMWORD PTR [r11+3008], ymm16
	add r11, 32
	sub rcx, 1
	jne 277b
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
	call {vg_inv6_ifma}
	mov r12, rsi
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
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
	sub rsp, 24
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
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
	mov r12, rsi
	mov esi, 736
	mov edx, 1888
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 2128
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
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
	mov rax, QWORD PTR [rdi+3568]
	mov QWORD PTR [rdi+3008], rax
	mov rax, QWORD PTR [rdi+3576]
	mov QWORD PTR [rdi+3016], rax
	mov rax, QWORD PTR [rdi+3584]
	mov QWORD PTR [rdi+3024], rax
	mov rax, QWORD PTR [rdi+3592]
	mov QWORD PTR [rdi+3032], rax
	mov rax, QWORD PTR [rdi+3600]
	mov QWORD PTR [rdi+3040], rax
	mov rax, QWORD PTR [rdi+3608]
	mov QWORD PTR [rdi+3048], rax
	mov rax, QWORD PTR [rdi+3616]
	mov QWORD PTR [rdi+3056], rax
	mov rax, QWORD PTR [rdi+3624]
	mov QWORD PTR [rdi+3064], rax
	mov rax, QWORD PTR [rdi+3632]
	mov QWORD PTR [rdi+3072], rax
	mov rax, QWORD PTR [rdi+3640]
	mov QWORD PTR [rdi+3080], rax
	mov rax, QWORD PTR [rdi+3648]
	mov QWORD PTR [rdi+3088], rax
	mov rax, QWORD PTR [rdi+3656]
	mov QWORD PTR [rdi+3096], rax
	mov rax, QWORD PTR [rdi+3664]
	mov QWORD PTR [rdi+3104], rax
	mov rax, QWORD PTR [rdi+3672]
	mov QWORD PTR [rdi+3112], rax
	mov rax, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3120], rax
	mov rax, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3128], rax
	mov rax, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3136], rax
	mov rax, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3144], rax
	mov rax, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3152], rax
	mov rax, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3160], rax
	mov rax, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3168], rax
	mov rax, QWORD PTR [rdi+3736]
	mov QWORD PTR [rdi+3176], rax
	mov rax, QWORD PTR [rdi+3744]
	mov QWORD PTR [rdi+3184], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3192], rax
	mov rax, QWORD PTR [rdi+3760]
	mov QWORD PTR [rdi+3200], rax
	mov rax, QWORD PTR [rdi+3768]
	mov QWORD PTR [rdi+3208], rax
	mov rax, QWORD PTR [rdi+3776]
	mov QWORD PTR [rdi+3216], rax
	mov rax, QWORD PTR [rdi+3784]
	mov QWORD PTR [rdi+3224], rax
	mov rax, QWORD PTR [rdi+3792]
	mov QWORD PTR [rdi+3232], rax
	mov rax, QWORD PTR [rdi+3800]
	mov QWORD PTR [rdi+3240], rax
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
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+3288], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+3296], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+3304], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+3312], rax
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+3320], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+3328], rax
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
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7936], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7944], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7952], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7960], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7968], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7976], rax
	mov rax, QWORD PTR [rdi+3288]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+3296]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+3304]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+3312]
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [rdi+3320]
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [rdi+3328]
	mov QWORD PTR [rdi+1544], rax
	mov rax, QWORD PTR [rdi+3008]
	mov QWORD PTR [rdi+3568], rax
	mov rax, QWORD PTR [rdi+3016]
	mov QWORD PTR [rdi+3576], rax
	mov rax, QWORD PTR [rdi+3024]
	mov QWORD PTR [rdi+3584], rax
	mov rax, QWORD PTR [rdi+3032]
	mov QWORD PTR [rdi+3592], rax
	mov rax, QWORD PTR [rdi+3040]
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+3048]
	mov QWORD PTR [rdi+3608], rax
	mov rax, QWORD PTR [rdi+3056]
	mov QWORD PTR [rdi+3616], rax
	mov rax, QWORD PTR [rdi+3064]
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+3072]
	mov QWORD PTR [rdi+3632], rax
	mov rax, QWORD PTR [rdi+3080]
	mov QWORD PTR [rdi+3640], rax
	mov rax, QWORD PTR [rdi+3088]
	mov QWORD PTR [rdi+3648], rax
	mov rax, QWORD PTR [rdi+3096]
	mov QWORD PTR [rdi+3656], rax
	mov rax, QWORD PTR [rdi+3104]
	mov QWORD PTR [rdi+3664], rax
	mov rax, QWORD PTR [rdi+3112]
	mov QWORD PTR [rdi+3672], rax
	mov rax, QWORD PTR [rdi+3120]
	mov QWORD PTR [rdi+3680], rax
	mov rax, QWORD PTR [rdi+3128]
	mov QWORD PTR [rdi+3688], rax
	mov rax, QWORD PTR [rdi+3136]
	mov QWORD PTR [rdi+3696], rax
	mov rax, QWORD PTR [rdi+3144]
	mov QWORD PTR [rdi+3704], rax
	mov rax, QWORD PTR [rdi+3152]
	mov QWORD PTR [rdi+3712], rax
	mov rax, QWORD PTR [rdi+3160]
	mov QWORD PTR [rdi+3720], rax
	mov rax, QWORD PTR [rdi+3168]
	mov QWORD PTR [rdi+3728], rax
	mov rax, QWORD PTR [rdi+3176]
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3184]
	mov QWORD PTR [rdi+3744], rax
	mov rax, QWORD PTR [rdi+3192]
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3200]
	mov QWORD PTR [rdi+3760], rax
	mov rax, QWORD PTR [rdi+3208]
	mov QWORD PTR [rdi+3768], rax
	mov rax, QWORD PTR [rdi+3216]
	mov QWORD PTR [rdi+3776], rax
	mov rax, QWORD PTR [rdi+3224]
	mov QWORD PTR [rdi+3784], rax
	mov rax, QWORD PTR [rdi+3232]
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3240]
	mov QWORD PTR [rdi+3800], rax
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
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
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
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+4096], rax
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+4104], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+4112], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+4120], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+4128], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+4136], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+4144], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+4152], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+4160], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+4168], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+4176], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+4184], rax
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
	mov rax, QWORD PTR [rdi+7984]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+7984], rax
	mov rax, QWORD PTR [rdi+7992]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+7992], rax
	mov rax, QWORD PTR [rdi+8000]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8000], rax
	mov rax, QWORD PTR [rdi+8008]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8008], rax
	mov rax, QWORD PTR [rdi+8016]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8016], rax
	mov rax, QWORD PTR [rdi+8024]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8024], rax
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
	mov r12, rsi
	mov esi, 736
	mov edx, 736
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 784
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+832]
	or rax, QWORD PTR [rdi+840]
	or rax, QWORD PTR [rdi+848]
	or rax, QWORD PTR [rdi+856]
	or rax, QWORD PTR [rdi+864]
	or rax, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+216]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+232]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+248]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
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
	mov r12, rsi
	mov esi, 736
	mov edx, 736
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 1168
	mov ecx, 832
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
	mov r12, rsi
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov rsi, r12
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
	mov rax, QWORD PTR [rdi+1888]
	mov QWORD PTR [rdi+7936], rax
	mov rax, QWORD PTR [rdi+1896]
	mov QWORD PTR [rdi+7944], rax
	mov rax, QWORD PTR [rdi+1904]
	mov QWORD PTR [rdi+7952], rax
	mov rax, QWORD PTR [rdi+1912]
	mov QWORD PTR [rdi+7960], rax
	mov rax, QWORD PTR [rdi+1920]
	mov QWORD PTR [rdi+7968], rax
	mov rax, QWORD PTR [rdi+1928]
	mov QWORD PTR [rdi+7976], rax
	mov rax, QWORD PTR [rdi+2128]
	mov QWORD PTR [rdi+7984], rax
	mov rax, QWORD PTR [rdi+2136]
	mov QWORD PTR [rdi+7992], rax
	mov rax, QWORD PTR [rdi+2144]
	mov QWORD PTR [rdi+8000], rax
	mov rax, QWORD PTR [rdi+2152]
	mov QWORD PTR [rdi+8008], rax
	mov rax, QWORD PTR [rdi+2160]
	mov QWORD PTR [rdi+8016], rax
	mov rax, QWORD PTR [rdi+2168]
	mov QWORD PTR [rdi+8024], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+8032], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+8040], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+8048], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+8056], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+8064], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+8072], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+8080], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+8088], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+8096], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+8104], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+8112], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+8120], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+8128], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+8136], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+8144], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+8152], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+8160], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+8168], rax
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
	mov r12, rsi
	mov esi, 1168
	mov edx, 1888
	mov ecx, 1888
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 2128
	mov ecx, 2128
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 1888
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1312]
	adc r9, QWORD PTR [rdi+1320]
	adc r10, QWORD PTR [rdi+1328]
	adc r11, QWORD PTR [rdi+1336]
	adc r12, QWORD PTR [rdi+1344]
	adc r13, QWORD PTR [rdi+1352]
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
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1312]
	adc r9, QWORD PTR [rdi+1320]
	adc r10, QWORD PTR [rdi+1328]
	adc r11, QWORD PTR [rdi+1336]
	adc r12, QWORD PTR [rdi+1344]
	adc r13, QWORD PTR [rdi+1352]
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
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+1168]
	mov r9, QWORD PTR [rdi+1176]
	mov r10, QWORD PTR [rdi+1184]
	mov r11, QWORD PTR [rdi+1192]
	mov r12, QWORD PTR [rdi+1200]
	mov r13, QWORD PTR [rdi+1208]
	sub r8, QWORD PTR [rdi+304]
	sbb r9, QWORD PTR [rdi+312]
	sbb r10, QWORD PTR [rdi+320]
	sbb r11, QWORD PTR [rdi+328]
	sbb r12, QWORD PTR [rdi+336]
	sbb r13, QWORD PTR [rdi+344]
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
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov QWORD PTR [rdi+1376], r10
	mov QWORD PTR [rdi+1384], r11
	mov QWORD PTR [rdi+1392], r12
	mov QWORD PTR [rdi+1400], r13
	mov r8, QWORD PTR [rdi+1360]
	mov r9, QWORD PTR [rdi+1368]
	mov r10, QWORD PTR [rdi+1376]
	mov r11, QWORD PTR [rdi+1384]
	mov r12, QWORD PTR [rdi+1392]
	mov r13, QWORD PTR [rdi+1400]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1360]
	adc r9, QWORD PTR [rdi+1368]
	adc r10, QWORD PTR [rdi+1376]
	adc r11, QWORD PTR [rdi+1384]
	adc r12, QWORD PTR [rdi+1392]
	adc r13, QWORD PTR [rdi+1400]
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
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1360]
	adc r9, QWORD PTR [rdi+1368]
	adc r10, QWORD PTR [rdi+1376]
	adc r11, QWORD PTR [rdi+1384]
	adc r12, QWORD PTR [rdi+1392]
	adc r13, QWORD PTR [rdi+1400]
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
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov QWORD PTR [rdi+1376], r10
	mov QWORD PTR [rdi+1384], r11
	mov QWORD PTR [rdi+1392], r12
	mov QWORD PTR [rdi+1400], r13
	mov r12, rsi
	mov esi, 7936
	mov edx, 1360
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+7936]
	mov r9, QWORD PTR [rdi+7944]
	mov r10, QWORD PTR [rdi+7952]
	mov r11, QWORD PTR [rdi+7960]
	mov r12, QWORD PTR [rdi+7968]
	mov r13, QWORD PTR [rdi+7976]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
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
	mov QWORD PTR [rdi+7936], r8
	mov QWORD PTR [rdi+7944], r9
	mov QWORD PTR [rdi+7952], r10
	mov QWORD PTR [rdi+7960], r11
	mov QWORD PTR [rdi+7968], r12
	mov QWORD PTR [rdi+7976], r13
	mov r8, QWORD PTR [rdi+7936]
	mov r9, QWORD PTR [rdi+7944]
	mov r10, QWORD PTR [rdi+7952]
	mov r11, QWORD PTR [rdi+7960]
	mov r12, QWORD PTR [rdi+7968]
	mov r13, QWORD PTR [rdi+7976]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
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
	mov QWORD PTR [rdi+7936], r8
	mov QWORD PTR [rdi+7944], r9
	mov QWORD PTR [rdi+7952], r10
	mov QWORD PTR [rdi+7960], r11
	mov QWORD PTR [rdi+7968], r12
	mov QWORD PTR [rdi+7976], r13
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	sub r8, QWORD PTR [rdi+7936]
	sbb r9, QWORD PTR [rdi+7944]
	sbb r10, QWORD PTR [rdi+7952]
	sbb r11, QWORD PTR [rdi+7960]
	sbb r12, QWORD PTR [rdi+7968]
	sbb r13, QWORD PTR [rdi+7976]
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
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov r12, rsi
	mov esi, 7984
	mov edx, 1360
	mov ecx, 1408
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1264]
	adc r9, QWORD PTR [rdi+1272]
	adc r10, QWORD PTR [rdi+1280]
	adc r11, QWORD PTR [rdi+1288]
	adc r12, QWORD PTR [rdi+1296]
	adc r13, QWORD PTR [rdi+1304]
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
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1264]
	adc r9, QWORD PTR [rdi+1272]
	adc r10, QWORD PTR [rdi+1280]
	adc r11, QWORD PTR [rdi+1288]
	adc r12, QWORD PTR [rdi+1296]
	adc r13, QWORD PTR [rdi+1304]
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
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1264]
	adc r9, QWORD PTR [rdi+1272]
	adc r10, QWORD PTR [rdi+1280]
	adc r11, QWORD PTR [rdi+1288]
	adc r12, QWORD PTR [rdi+1296]
	adc r13, QWORD PTR [rdi+1304]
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
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r8, QWORD PTR [rdi+7984]
	mov r9, QWORD PTR [rdi+7992]
	mov r10, QWORD PTR [rdi+8000]
	mov r11, QWORD PTR [rdi+8008]
	mov r12, QWORD PTR [rdi+8016]
	mov r13, QWORD PTR [rdi+8024]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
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
	mov QWORD PTR [rdi+7984], r8
	mov QWORD PTR [rdi+7992], r9
	mov QWORD PTR [rdi+8000], r10
	mov QWORD PTR [rdi+8008], r11
	mov QWORD PTR [rdi+8016], r12
	mov QWORD PTR [rdi+8024], r13
	mov r8, QWORD PTR [rdi+2128]
	mov r9, QWORD PTR [rdi+2136]
	mov r10, QWORD PTR [rdi+2144]
	mov r11, QWORD PTR [rdi+2152]
	mov r12, QWORD PTR [rdi+2160]
	mov r13, QWORD PTR [rdi+2168]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+2128]
	adc r9, QWORD PTR [rdi+2136]
	adc r10, QWORD PTR [rdi+2144]
	adc r11, QWORD PTR [rdi+2152]
	adc r12, QWORD PTR [rdi+2160]
	adc r13, QWORD PTR [rdi+2168]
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
	mov QWORD PTR [rdi+8032], r8
	mov QWORD PTR [rdi+8040], r9
	mov QWORD PTR [rdi+8048], r10
	mov QWORD PTR [rdi+8056], r11
	mov QWORD PTR [rdi+8064], r12
	mov QWORD PTR [rdi+8072], r13
	mov r12, rsi
	mov esi, 8080
	mov edx, 8032
	mov ecx, 8032
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8128
	mov edx, 8080
	mov ecx, 8032
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+968], rax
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
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+7936]
	sbb r9, QWORD PTR [rdi+7944]
	sbb r10, QWORD PTR [rdi+7952]
	sbb r11, QWORD PTR [rdi+7960]
	sbb r12, QWORD PTR [rdi+7968]
	sbb r13, QWORD PTR [rdi+7976]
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
	mov QWORD PTR [rdi+1168], r8
	mov QWORD PTR [rdi+1176], r9
	mov QWORD PTR [rdi+1184], r10
	mov QWORD PTR [rdi+1192], r11
	mov QWORD PTR [rdi+1200], r12
	mov QWORD PTR [rdi+1208], r13
	mov r12, rsi
	mov esi, 1216
	mov edx, 1168
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8032
	mov edx, 8032
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 880
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 7936
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+928]
	mov r9, QWORD PTR [rdi+936]
	mov r10, QWORD PTR [rdi+944]
	mov r11, QWORD PTR [rdi+952]
	mov r12, QWORD PTR [rdi+960]
	mov r13, QWORD PTR [rdi+968]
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
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov QWORD PTR [rdi+1376], r10
	mov QWORD PTR [rdi+1384], r11
	mov QWORD PTR [rdi+1392], r12
	mov QWORD PTR [rdi+1400], r13
	mov r12, rsi
	mov esi, 1408
	mov edx, 1360
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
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
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r12, rsi
	mov esi, 928
	mov edx, 928
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	sub r8, QWORD PTR [rdi+880]
	sbb r9, QWORD PTR [rdi+888]
	sbb r10, QWORD PTR [rdi+896]
	sbb r11, QWORD PTR [rdi+904]
	sbb r12, QWORD PTR [rdi+912]
	sbb r13, QWORD PTR [rdi+920]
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
	mov QWORD PTR [rdi+7936], r8
	mov QWORD PTR [rdi+7944], r9
	mov QWORD PTR [rdi+7952], r10
	mov QWORD PTR [rdi+7960], r11
	mov QWORD PTR [rdi+7968], r12
	mov QWORD PTR [rdi+7976], r13
	mov r8, QWORD PTR [rdi+7936]
	mov r9, QWORD PTR [rdi+7944]
	mov r10, QWORD PTR [rdi+7952]
	mov r11, QWORD PTR [rdi+7960]
	mov r12, QWORD PTR [rdi+7968]
	mov r13, QWORD PTR [rdi+7976]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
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
	mov QWORD PTR [rdi+7936], r8
	mov QWORD PTR [rdi+7944], r9
	mov QWORD PTR [rdi+7952], r10
	mov QWORD PTR [rdi+7960], r11
	mov QWORD PTR [rdi+7968], r12
	mov QWORD PTR [rdi+7976], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+7936]
	sbb r9, QWORD PTR [rdi+7944]
	sbb r10, QWORD PTR [rdi+7952]
	sbb r11, QWORD PTR [rdi+7960]
	sbb r12, QWORD PTR [rdi+7968]
	sbb r13, QWORD PTR [rdi+7976]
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
	mov QWORD PTR [rdi+7984], r8
	mov QWORD PTR [rdi+7992], r9
	mov QWORD PTR [rdi+8000], r10
	mov QWORD PTR [rdi+8008], r11
	mov QWORD PTR [rdi+8016], r12
	mov QWORD PTR [rdi+8024], r13
	mov r12, rsi
	mov esi, 7984
	mov edx, 1360
	mov ecx, 7984
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+7984]
	mov r9, QWORD PTR [rdi+7992]
	mov r10, QWORD PTR [rdi+8000]
	mov r11, QWORD PTR [rdi+8008]
	mov r12, QWORD PTR [rdi+8016]
	mov r13, QWORD PTR [rdi+8024]
	sub r8, QWORD PTR [rdi+928]
	sbb r9, QWORD PTR [rdi+936]
	sbb r10, QWORD PTR [rdi+944]
	sbb r11, QWORD PTR [rdi+952]
	sbb r12, QWORD PTR [rdi+960]
	sbb r13, QWORD PTR [rdi+968]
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
	mov QWORD PTR [rdi+7984], r8
	mov QWORD PTR [rdi+7992], r9
	mov QWORD PTR [rdi+8000], r10
	mov QWORD PTR [rdi+8008], r11
	mov QWORD PTR [rdi+8016], r12
	mov QWORD PTR [rdi+8024], r13
	mov r12, rsi
	mov esi, 8080
	mov edx, 8080
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 8128
	mov edx, 8080
	mov ecx, 8032
	call {vg_p384_mul_mod_p}
	mov rsi, r12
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
	mov r12, rsi
	mov esi, 4480
	mov edx, 4192
	mov ecx, 4432
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4720
	mov edx, 4480
	mov ecx, 4672
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4960
	mov edx, 4720
	mov ecx, 4912
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5200
	mov edx, 4960
	mov ecx, 5152
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5440
	mov edx, 5200
	mov ecx, 5392
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5680
	mov edx, 5440
	mov ecx, 5632
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5920
	mov edx, 5680
	mov ecx, 5872
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6160
	mov edx, 5920
	mov ecx, 6112
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6400
	mov edx, 6160
	mov ecx, 6352
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6640
	mov edx, 6400
	mov ecx, 6592
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6880
	mov edx, 6640
	mov ecx, 6832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7120
	mov edx, 6880
	mov ecx, 7072
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7360
	mov edx, 7120
	mov ecx, 7312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7600
	mov edx, 7360
	mov ecx, 7552
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 7600
	mov ecx, 7792
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+3568]
	mov QWORD PTR [rdi+3008], rax
	mov rax, QWORD PTR [rdi+3576]
	mov QWORD PTR [rdi+3016], rax
	mov rax, QWORD PTR [rdi+3584]
	mov QWORD PTR [rdi+3024], rax
	mov rax, QWORD PTR [rdi+3592]
	mov QWORD PTR [rdi+3032], rax
	mov rax, QWORD PTR [rdi+3600]
	mov QWORD PTR [rdi+3040], rax
	mov rax, QWORD PTR [rdi+3608]
	mov QWORD PTR [rdi+3048], rax
	mov rax, QWORD PTR [rdi+3616]
	mov QWORD PTR [rdi+3056], rax
	mov rax, QWORD PTR [rdi+3624]
	mov QWORD PTR [rdi+3064], rax
	mov rax, QWORD PTR [rdi+3632]
	mov QWORD PTR [rdi+3072], rax
	mov rax, QWORD PTR [rdi+3640]
	mov QWORD PTR [rdi+3080], rax
	mov rax, QWORD PTR [rdi+3648]
	mov QWORD PTR [rdi+3088], rax
	mov rax, QWORD PTR [rdi+3656]
	mov QWORD PTR [rdi+3096], rax
	mov rax, QWORD PTR [rdi+3664]
	mov QWORD PTR [rdi+3104], rax
	mov rax, QWORD PTR [rdi+3672]
	mov QWORD PTR [rdi+3112], rax
	mov rax, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3120], rax
	mov rax, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3128], rax
	mov rax, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3136], rax
	mov rax, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3144], rax
	mov rax, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3152], rax
	mov rax, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3160], rax
	mov rax, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3168], rax
	mov rax, QWORD PTR [rdi+3736]
	mov QWORD PTR [rdi+3176], rax
	mov rax, QWORD PTR [rdi+3744]
	mov QWORD PTR [rdi+3184], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3192], rax
	mov rax, QWORD PTR [rdi+3760]
	mov QWORD PTR [rdi+3200], rax
	mov rax, QWORD PTR [rdi+3768]
	mov QWORD PTR [rdi+3208], rax
	mov rax, QWORD PTR [rdi+3776]
	mov QWORD PTR [rdi+3216], rax
	mov rax, QWORD PTR [rdi+3784]
	mov QWORD PTR [rdi+3224], rax
	mov rax, QWORD PTR [rdi+3792]
	mov QWORD PTR [rdi+3232], rax
	mov rax, QWORD PTR [rdi+3800]
	mov QWORD PTR [rdi+3240], rax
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
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+3288], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+3296], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+3304], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+3312], rax
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+3320], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+3328], rax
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
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7936], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7944], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7952], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7960], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7968], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7976], rax
	mov rax, QWORD PTR [rdi+3288]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+3296]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+3304]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+3312]
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [rdi+3320]
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [rdi+3328]
	mov QWORD PTR [rdi+1544], rax
	mov rax, QWORD PTR [rdi+3008]
	mov QWORD PTR [rdi+3568], rax
	mov rax, QWORD PTR [rdi+3016]
	mov QWORD PTR [rdi+3576], rax
	mov rax, QWORD PTR [rdi+3024]
	mov QWORD PTR [rdi+3584], rax
	mov rax, QWORD PTR [rdi+3032]
	mov QWORD PTR [rdi+3592], rax
	mov rax, QWORD PTR [rdi+3040]
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+3048]
	mov QWORD PTR [rdi+3608], rax
	mov rax, QWORD PTR [rdi+3056]
	mov QWORD PTR [rdi+3616], rax
	mov rax, QWORD PTR [rdi+3064]
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+3072]
	mov QWORD PTR [rdi+3632], rax
	mov rax, QWORD PTR [rdi+3080]
	mov QWORD PTR [rdi+3640], rax
	mov rax, QWORD PTR [rdi+3088]
	mov QWORD PTR [rdi+3648], rax
	mov rax, QWORD PTR [rdi+3096]
	mov QWORD PTR [rdi+3656], rax
	mov rax, QWORD PTR [rdi+3104]
	mov QWORD PTR [rdi+3664], rax
	mov rax, QWORD PTR [rdi+3112]
	mov QWORD PTR [rdi+3672], rax
	mov rax, QWORD PTR [rdi+3120]
	mov QWORD PTR [rdi+3680], rax
	mov rax, QWORD PTR [rdi+3128]
	mov QWORD PTR [rdi+3688], rax
	mov rax, QWORD PTR [rdi+3136]
	mov QWORD PTR [rdi+3696], rax
	mov rax, QWORD PTR [rdi+3144]
	mov QWORD PTR [rdi+3704], rax
	mov rax, QWORD PTR [rdi+3152]
	mov QWORD PTR [rdi+3712], rax
	mov rax, QWORD PTR [rdi+3160]
	mov QWORD PTR [rdi+3720], rax
	mov rax, QWORD PTR [rdi+3168]
	mov QWORD PTR [rdi+3728], rax
	mov rax, QWORD PTR [rdi+3176]
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3184]
	mov QWORD PTR [rdi+3744], rax
	mov rax, QWORD PTR [rdi+3192]
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3200]
	mov QWORD PTR [rdi+3760], rax
	mov rax, QWORD PTR [rdi+3208]
	mov QWORD PTR [rdi+3768], rax
	mov rax, QWORD PTR [rdi+3216]
	mov QWORD PTR [rdi+3776], rax
	mov rax, QWORD PTR [rdi+3224]
	mov QWORD PTR [rdi+3784], rax
	mov rax, QWORD PTR [rdi+3232]
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3240]
	mov QWORD PTR [rdi+3800], rax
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
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 7600
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7792
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7696
	mov edx, 7696
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7744
	mov edx, 7744
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 7360
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7552
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7456
	mov edx, 7456
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7504
	mov edx, 7504
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 7120
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7216
	mov edx, 7216
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7264
	mov edx, 7264
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 7072
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6976
	mov edx, 6976
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7024
	mov edx, 7024
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6640
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6736
	mov edx, 6736
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6784
	mov edx, 6784
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6400
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6592
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6496
	mov edx, 6496
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6544
	mov edx, 6544
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 6160
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6352
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6256
	mov edx, 6256
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6304
	mov edx, 6304
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5920
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 6112
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6016
	mov edx, 6016
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 6064
	mov edx, 6064
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5680
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5872
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5776
	mov edx, 5776
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5824
	mov edx, 5824
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5440
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5632
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5536
	mov edx, 5536
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5584
	mov edx, 5584
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 5200
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5392
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5296
	mov edx, 5296
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5344
	mov edx, 5344
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4960
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 5152
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5056
	mov edx, 5056
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 5104
	mov edx, 5104
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4720
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4912
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4816
	mov edx, 4816
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4864
	mov edx, 4864
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4480
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4672
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4576
	mov edx, 4576
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4624
	mov edx, 4624
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 7936
	mov ecx, 4192
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 7936
	mov edx, 7936
	mov ecx, 4432
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 880
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4336
	mov edx, 4336
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4384
	mov edx, 4384
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 928
	mov edx, 7936
	mov ecx, 7936
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4096
	mov edx, 4096
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 976
	mov edx, 928
	mov ecx, 7936
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 4144
	mov edx, 4144
	mov ecx, 976
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rdx, rdi
	add rdx, 4096
	mov ecx, 16
23:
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
	jne 23b
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+872], rax
	mov ebx, 78
24:
	sub rbx, 1
	cmp rbx, 77
	je 25f
	add rbx, 20480
26:
	call {vg_p384_double_in}
	sub rbx, 4096
	cmp rbx, 4096
	jae 26b
25:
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
	mov rax, QWORD PTR [rdi+7984]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+7984], rax
	mov rax, QWORD PTR [rdi+7992]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+7992], rax
	mov rax, QWORD PTR [rdi+8000]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8000], rax
	mov rax, QWORD PTR [rdi+8008]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8008], rax
	mov rax, QWORD PTR [rdi+8016]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8016], rax
	mov rax, QWORD PTR [rdi+8024]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+8024], rax
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 7936
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 832
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 7984
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1216]
	mov r9, QWORD PTR [rdi+1224]
	mov r10, QWORD PTR [rdi+1232]
	mov r11, QWORD PTR [rdi+1240]
	mov r12, QWORD PTR [rdi+1248]
	mov r13, QWORD PTR [rdi+1256]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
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
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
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
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r12, rsi
	mov esi, 1312
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 1216
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 736
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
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
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1312]
	adc r9, QWORD PTR [rdi+1320]
	adc r10, QWORD PTR [rdi+1328]
	adc r11, QWORD PTR [rdi+1336]
	adc r12, QWORD PTR [rdi+1344]
	adc r13, QWORD PTR [rdi+1352]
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
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1408]
	sbb r9, QWORD PTR [rdi+1416]
	sbb r10, QWORD PTR [rdi+1424]
	sbb r11, QWORD PTR [rdi+1432]
	sbb r12, QWORD PTR [rdi+1440]
	sbb r13, QWORD PTR [rdi+1448]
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
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	sub r8, QWORD PTR [rdi+880]
	sbb r9, QWORD PTR [rdi+888]
	sbb r10, QWORD PTR [rdi+896]
	sbb r11, QWORD PTR [rdi+904]
	sbb r12, QWORD PTR [rdi+912]
	sbb r13, QWORD PTR [rdi+920]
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
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r12, rsi
	mov esi, 1312
	mov edx, 1264
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 784
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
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
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov r12, rsi
	mov esi, 976
	mov edx, 832
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+832]
	or rax, QWORD PTR [rdi+840]
	or rax, QWORD PTR [rdi+848]
	or rax, QWORD PTR [rdi+856]
	or rax, QWORD PTR [rdi+864]
	or rax, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+7936]
	mov rdx, QWORD PTR [rdi+880]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+7944]
	mov rdx, QWORD PTR [rdi+888]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+7952]
	mov rdx, QWORD PTR [rdi+896]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+7960]
	mov rdx, QWORD PTR [rdi+904]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+7968]
	mov rdx, QWORD PTR [rdi+912]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+7976]
	mov rdx, QWORD PTR [rdi+920]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+7984]
	mov rdx, QWORD PTR [rdi+928]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+7992]
	mov rdx, QWORD PTR [rdi+936]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+8000]
	mov rdx, QWORD PTR [rdi+944]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+8008]
	mov rdx, QWORD PTR [rdi+952]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+8016]
	mov rdx, QWORD PTR [rdi+960]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+8024]
	mov rdx, QWORD PTR [rdi+968]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+8032]
	mov rdx, QWORD PTR [rdi+976]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+8040]
	mov rdx, QWORD PTR [rdi+984]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+8048]
	mov rdx, QWORD PTR [rdi+992]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+8056]
	mov rdx, QWORD PTR [rdi+1000]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+8064]
	mov rdx, QWORD PTR [rdi+1008]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+8072]
	mov rdx, QWORD PTR [rdi+1016]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1016], rax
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
	mov rax, QWORD PTR [rdi+880]
	mov rdx, QWORD PTR [rdi+736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+888]
	mov rdx, QWORD PTR [rdi+744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+896]
	mov rdx, QWORD PTR [rdi+752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+904]
	mov rdx, QWORD PTR [rdi+760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+912]
	mov rdx, QWORD PTR [rdi+768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+920]
	mov rdx, QWORD PTR [rdi+776]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+928]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+936]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+944]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+952]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+960]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+968]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+976]
	mov rdx, QWORD PTR [rdi+832]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+984]
	mov rdx, QWORD PTR [rdi+840]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+992]
	mov rdx, QWORD PTR [rdi+848]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1000]
	mov rdx, QWORD PTR [rdi+856]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1008]
	mov rdx, QWORD PTR [rdi+864]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1016]
	mov rdx, QWORD PTR [rdi+872]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+872], rax
	test rbx, rbx
	jne 24b
	mov rax, QWORD PTR [rdi+832]
	or rax, QWORD PTR [rdi+840]
	or rax, QWORD PTR [rdi+848]
	or rax, QWORD PTR [rdi+856]
	or rax, QWORD PTR [rdi+864]
	or rax, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+216]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+232]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+240]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+248]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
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
	mov r12, rsi
	mov esi, 736
	mov edx, 736
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 1168
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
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
	mov r12, rsi
	mov esi, 1696
	mov edx, 736
	mov ecx, 1456
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 256
	call {vg_p384_mul_mod_p}
	mov rsi, r12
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
