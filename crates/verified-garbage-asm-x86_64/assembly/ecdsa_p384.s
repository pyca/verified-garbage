// The functions of `src/ecdsa_p384.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_verify_ifma:
	lea rsp, [rsp-88]
	mov r9, rsp
	add r9, 8
	cmp rdx, 48
	jb 20f
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r9], r10b
	movzx r10d, BYTE PTR [rsi+1]
	mov BYTE PTR [r9+1], r10b
	movzx r10d, BYTE PTR [rsi+2]
	mov BYTE PTR [r9+2], r10b
	movzx r10d, BYTE PTR [rsi+3]
	mov BYTE PTR [r9+3], r10b
	movzx r10d, BYTE PTR [rsi+4]
	mov BYTE PTR [r9+4], r10b
	movzx r10d, BYTE PTR [rsi+5]
	mov BYTE PTR [r9+5], r10b
	movzx r10d, BYTE PTR [rsi+6]
	mov BYTE PTR [r9+6], r10b
	movzx r10d, BYTE PTR [rsi+7]
	mov BYTE PTR [r9+7], r10b
	movzx r10d, BYTE PTR [rsi+8]
	mov BYTE PTR [r9+8], r10b
	movzx r10d, BYTE PTR [rsi+9]
	mov BYTE PTR [r9+9], r10b
	movzx r10d, BYTE PTR [rsi+10]
	mov BYTE PTR [r9+10], r10b
	movzx r10d, BYTE PTR [rsi+11]
	mov BYTE PTR [r9+11], r10b
	movzx r10d, BYTE PTR [rsi+12]
	mov BYTE PTR [r9+12], r10b
	movzx r10d, BYTE PTR [rsi+13]
	mov BYTE PTR [r9+13], r10b
	movzx r10d, BYTE PTR [rsi+14]
	mov BYTE PTR [r9+14], r10b
	movzx r10d, BYTE PTR [rsi+15]
	mov BYTE PTR [r9+15], r10b
	movzx r10d, BYTE PTR [rsi+16]
	mov BYTE PTR [r9+16], r10b
	movzx r10d, BYTE PTR [rsi+17]
	mov BYTE PTR [r9+17], r10b
	movzx r10d, BYTE PTR [rsi+18]
	mov BYTE PTR [r9+18], r10b
	movzx r10d, BYTE PTR [rsi+19]
	mov BYTE PTR [r9+19], r10b
	movzx r10d, BYTE PTR [rsi+20]
	mov BYTE PTR [r9+20], r10b
	movzx r10d, BYTE PTR [rsi+21]
	mov BYTE PTR [r9+21], r10b
	movzx r10d, BYTE PTR [rsi+22]
	mov BYTE PTR [r9+22], r10b
	movzx r10d, BYTE PTR [rsi+23]
	mov BYTE PTR [r9+23], r10b
	movzx r10d, BYTE PTR [rsi+24]
	mov BYTE PTR [r9+24], r10b
	movzx r10d, BYTE PTR [rsi+25]
	mov BYTE PTR [r9+25], r10b
	movzx r10d, BYTE PTR [rsi+26]
	mov BYTE PTR [r9+26], r10b
	movzx r10d, BYTE PTR [rsi+27]
	mov BYTE PTR [r9+27], r10b
	movzx r10d, BYTE PTR [rsi+28]
	mov BYTE PTR [r9+28], r10b
	movzx r10d, BYTE PTR [rsi+29]
	mov BYTE PTR [r9+29], r10b
	movzx r10d, BYTE PTR [rsi+30]
	mov BYTE PTR [r9+30], r10b
	movzx r10d, BYTE PTR [rsi+31]
	mov BYTE PTR [r9+31], r10b
	movzx r10d, BYTE PTR [rsi+32]
	mov BYTE PTR [r9+32], r10b
	movzx r10d, BYTE PTR [rsi+33]
	mov BYTE PTR [r9+33], r10b
	movzx r10d, BYTE PTR [rsi+34]
	mov BYTE PTR [r9+34], r10b
	movzx r10d, BYTE PTR [rsi+35]
	mov BYTE PTR [r9+35], r10b
	movzx r10d, BYTE PTR [rsi+36]
	mov BYTE PTR [r9+36], r10b
	movzx r10d, BYTE PTR [rsi+37]
	mov BYTE PTR [r9+37], r10b
	movzx r10d, BYTE PTR [rsi+38]
	mov BYTE PTR [r9+38], r10b
	movzx r10d, BYTE PTR [rsi+39]
	mov BYTE PTR [r9+39], r10b
	movzx r10d, BYTE PTR [rsi+40]
	mov BYTE PTR [r9+40], r10b
	movzx r10d, BYTE PTR [rsi+41]
	mov BYTE PTR [r9+41], r10b
	movzx r10d, BYTE PTR [rsi+42]
	mov BYTE PTR [r9+42], r10b
	movzx r10d, BYTE PTR [rsi+43]
	mov BYTE PTR [r9+43], r10b
	movzx r10d, BYTE PTR [rsi+44]
	mov BYTE PTR [r9+44], r10b
	movzx r10d, BYTE PTR [rsi+45]
	mov BYTE PTR [r9+45], r10b
	movzx r10d, BYTE PTR [rsi+46]
	mov BYTE PTR [r9+46], r10b
	movzx r10d, BYTE PTR [rsi+47]
	mov BYTE PTR [r9+47], r10b
	jmp 21f
20:
	xor r10d, r10d
	mov BYTE PTR [r9], r10b
	mov BYTE PTR [r9+1], r10b
	mov BYTE PTR [r9+2], r10b
	mov BYTE PTR [r9+3], r10b
	mov BYTE PTR [r9+4], r10b
	mov BYTE PTR [r9+5], r10b
	mov BYTE PTR [r9+6], r10b
	mov BYTE PTR [r9+7], r10b
	mov BYTE PTR [r9+8], r10b
	mov BYTE PTR [r9+9], r10b
	mov BYTE PTR [r9+10], r10b
	mov BYTE PTR [r9+11], r10b
	mov BYTE PTR [r9+12], r10b
	mov BYTE PTR [r9+13], r10b
	mov BYTE PTR [r9+14], r10b
	mov BYTE PTR [r9+15], r10b
	mov BYTE PTR [r9+16], r10b
	mov BYTE PTR [r9+17], r10b
	mov BYTE PTR [r9+18], r10b
	mov BYTE PTR [r9+19], r10b
	mov BYTE PTR [r9+20], r10b
	mov BYTE PTR [r9+21], r10b
	mov BYTE PTR [r9+22], r10b
	mov BYTE PTR [r9+23], r10b
	mov BYTE PTR [r9+24], r10b
	mov BYTE PTR [r9+25], r10b
	mov BYTE PTR [r9+26], r10b
	mov BYTE PTR [r9+27], r10b
	mov BYTE PTR [r9+28], r10b
	mov BYTE PTR [r9+29], r10b
	mov BYTE PTR [r9+30], r10b
	mov BYTE PTR [r9+31], r10b
	mov BYTE PTR [r9+32], r10b
	mov BYTE PTR [r9+33], r10b
	mov BYTE PTR [r9+34], r10b
	mov BYTE PTR [r9+35], r10b
	mov BYTE PTR [r9+36], r10b
	mov BYTE PTR [r9+37], r10b
	mov BYTE PTR [r9+38], r10b
	mov BYTE PTR [r9+39], r10b
	mov BYTE PTR [r9+40], r10b
	mov BYTE PTR [r9+41], r10b
	mov BYTE PTR [r9+42], r10b
	mov BYTE PTR [r9+43], r10b
	mov BYTE PTR [r9+44], r10b
	mov BYTE PTR [r9+45], r10b
	mov BYTE PTR [r9+46], r10b
	mov BYTE PTR [r9+47], r10b
	mov BYTE PTR [r9+48], r10b
	mov BYTE PTR [r9+49], r10b
	mov BYTE PTR [r9+50], r10b
	mov BYTE PTR [r9+51], r10b
	mov BYTE PTR [r9+52], r10b
	mov BYTE PTR [r9+53], r10b
	mov BYTE PTR [r9+54], r10b
	mov BYTE PTR [r9+55], r10b
	mov BYTE PTR [r9+56], r10b
	mov BYTE PTR [r9+57], r10b
	mov BYTE PTR [r9+58], r10b
	mov BYTE PTR [r9+59], r10b
	mov BYTE PTR [r9+60], r10b
	mov BYTE PTR [r9+61], r10b
	mov BYTE PTR [r9+62], r10b
	mov BYTE PTR [r9+63], r10b
	mov BYTE PTR [r9+64], r10b
	mov BYTE PTR [r9+65], r10b
	mov BYTE PTR [r9+66], r10b
	mov BYTE PTR [r9+67], r10b
	mov BYTE PTR [r9+68], r10b
	mov BYTE PTR [r9+69], r10b
	mov BYTE PTR [r9+70], r10b
	mov BYTE PTR [r9+71], r10b
	mov r11, r9
	add r11, 48
	sub r11, rdx
	test rdx, rdx
	je 22f
23:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 23b
22:
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 48
	mov rdx, rdi
	add rdx, 1
	call {vg_p384_setup}
	mov rax, QWORD PTR [r10+40]
	bswap rax
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [r10+32]
	bswap rax
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [r10+24]
	bswap rax
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [r10+16]
	bswap rax
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [r10+8]
	bswap rax
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	mov QWORD PTR [rdi+1544], rax
	call {vg_p384_peer}
	call {vg_p384_check_point_adx}
	call {vg_ecdsa_p384_verify_scalars_adx}
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+1840]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+1848]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+1856]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+1864]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+1872]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1880]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 7986114184663260229
	mov QWORD PTR [rdi+4048], rax
	movabs rax, -8603390074742768039
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 8257649165167855453
	mov QWORD PTR [rdi+1512], rax
	movabs rax, -7845375356762332948
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 1742953473180835428
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 7658576042069995000
	mov QWORD PTR [rdi+1536], rax
	movabs rax, -9017383750916067680
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	call {vg_ecdsa_p384_verify_uv_adx}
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 2128
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	call {vg_p384_consts_ifma}
	mov r10, rdi
	add r10, 3296
	vpxorq ymm0, ymm0, ymm0
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm0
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
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
	call {vg_p384_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vpermq ymm17, ymm0, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm0, 85
	vmovdqa64 ymm8, ymm19
	vpternlogq ymm8, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm0, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vpermq ymm17, ymm1, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm1, 85
	vmovdqa64 ymm9, ymm19
	vpternlogq ymm9, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm1, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vpermq ymm17, ymm2, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm2, 85
	vmovdqa64 ymm10, ymm19
	vpternlogq ymm10, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm2, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vpermq ymm17, ymm3, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm3, 85
	vmovdqa64 ymm11, ymm19
	vpternlogq ymm11, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm3, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vpermq ymm17, ymm4, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm4, 85
	vmovdqa64 ymm12, ymm19
	vpternlogq ymm12, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm4, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vpermq ymm17, ymm5, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm5, 85
	vmovdqa64 ymm13, ymm19
	vpternlogq ymm13, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm5, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vpermq ymm17, ymm6, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm6, 85
	vmovdqa64 ymm14, ymm19
	vpternlogq ymm14, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm6, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm17
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vpermq ymm17, ymm7, 0
	vpermq ymm18, ymm16, 255
	vpsubq ymm17, ymm17, ymm18
	vpaddq ymm18, ymm17, ymm17
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm7, 85
	vmovdqa64 ymm15, ymm19
	vpternlogq ymm15, ymm17, ymm30, 216
	vpternlogq ymm19, ymm16, ymm29, 216
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqa64 ymm7, ymm19
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm17
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vmovdqu64 ymm31, YMMWORD PTR [r10+208]
	vpermq ymm16, ymm0, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm0, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm0, 85
	vmovdqa64 ymm8, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3008]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm0, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm8, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm20
	vpermq ymm16, ymm1, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm1, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm1, 85
	vmovdqa64 ymm9, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3040]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm1, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm9, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm20
	vpermq ymm16, ymm2, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm2, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm2, 85
	vmovdqa64 ymm10, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3072]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm2, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm10, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm20
	vpermq ymm16, ymm3, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm3, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm3, 85
	vmovdqa64 ymm11, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3104]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm3, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm11, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm20
	vpermq ymm16, ymm4, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm4, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm4, 85
	vmovdqa64 ymm12, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3136]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm4, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm12, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
	vpermq ymm16, ymm5, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm5, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm5, 85
	vmovdqa64 ymm13, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3168]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm5, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm13, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm20
	vpermq ymm16, ymm6, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm6, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm6, 85
	vmovdqa64 ymm14, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3200]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm6, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm14, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm20
	vpermq ymm16, ymm7, 0
	vpsllq ymm17, ymm16, 2
	vpermq ymm18, ymm7, 170
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm18, ymm18, ymm17
	vpsubq ymm19, ymm18, ymm17
	vpermq ymm20, ymm7, 85
	vmovdqa64 ymm15, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3232]
	vpternlogq ymm19, ymm21, ymm29, 216
	vmovdqa64 ymm7, ymm19
	vpsllq ymm20, ymm20, 3
	vpternlogq ymm20, ymm18, ymm30, 216
	vpternlogq ymm20, ymm15, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm20
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+144]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm17, ymm0, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm8, ymm8, ymm8
	vpsubq ymm19, ymm8, ymm19
	vpsubq ymm8, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2240]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm0, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm8, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
	vmovdqa64 ymm0, ymm16
	vpternlogq ymm8, ymm17, ymm31, 216
	vpternlogq ymm8, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm17, ymm1, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm9, ymm9, ymm9
	vpsubq ymm19, ymm9, ymm19
	vpsubq ymm9, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2272]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm1, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm9, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm16
	vmovdqa64 ymm1, ymm16
	vpternlogq ymm9, ymm17, ymm31, 216
	vpternlogq ymm9, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm17, ymm2, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm10, ymm10, ymm10
	vpsubq ymm19, ymm10, ymm19
	vpsubq ymm10, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2304]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm2, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm10, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm16
	vmovdqa64 ymm2, ymm16
	vpternlogq ymm10, ymm17, ymm31, 216
	vpternlogq ymm10, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm17, ymm3, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm11, ymm11, ymm11
	vpsubq ymm19, ymm11, ymm19
	vpsubq ymm11, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2336]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm3, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm11, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm16
	vmovdqa64 ymm3, ymm16
	vpternlogq ymm11, ymm17, ymm31, 216
	vpternlogq ymm11, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm17, ymm4, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm12, ymm12, ymm12
	vpsubq ymm19, ymm12, ymm19
	vpsubq ymm12, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2368]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm4, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm12, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm16
	vmovdqa64 ymm4, ymm16
	vpternlogq ymm12, ymm17, ymm31, 216
	vpternlogq ymm12, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm17, ymm5, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm13, ymm13, ymm13
	vpsubq ymm19, ymm13, ymm19
	vpsubq ymm13, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2400]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm5, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm13, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm16
	vmovdqa64 ymm5, ymm16
	vpternlogq ymm13, ymm17, ymm31, 216
	vpternlogq ymm13, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm17, ymm6, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm14, ymm14, ymm14
	vpsubq ymm19, ymm14, ymm19
	vpsubq ymm14, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2432]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm6, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm14, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm16
	vmovdqa64 ymm6, ymm16
	vpternlogq ymm14, ymm17, ymm31, 216
	vpternlogq ymm14, ymm18, ymm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm17, ymm7, 0
	vpermq ymm18, ymm16, 0
	vpaddq ymm19, ymm17, ymm18
	vpxorq ymm15, ymm15, ymm15
	vpsubq ymm19, ymm15, ymm19
	vpsubq ymm15, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2464]
	vpermq ymm20, ymm20, 85
	vpaddq ymm20, ymm20, ymm20
	vpermq ymm17, ymm7, 85
	vpermq ymm18, ymm16, 170
	vpternlogq ymm16, ymm15, ymm29, 216
	vpternlogq ymm16, ymm20, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm16
	vmovdqa64 ymm7, ymm16
	vpternlogq ymm15, ymm17, ymm31, 216
	vpternlogq ymm15, ymm18, ymm28, 216
	xor ebx, ebx
24:
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vpermq ymm16, ymm0, 85
	vpermq ymm17, ymm0, 170
	vpermq ymm18, ymm0, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm8, ymm16, ymm18
	vpternlogq ymm0, ymm8, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2496]
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm0, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2752]
	vpternlogq ymm0, ymm20, ymm29, 216
	vpternlogq ymm0, ymm8, ymm30, 216
	vpternlogq ymm8, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm19
	vpermq ymm16, ymm1, 85
	vpermq ymm17, ymm1, 170
	vpermq ymm18, ymm1, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm9, ymm16, ymm18
	vpternlogq ymm1, ymm9, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2528]
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm1, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2784]
	vpternlogq ymm1, ymm20, ymm29, 216
	vpternlogq ymm1, ymm9, ymm30, 216
	vpternlogq ymm9, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm19
	vpermq ymm16, ymm2, 85
	vpermq ymm17, ymm2, 170
	vpermq ymm18, ymm2, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm10, ymm16, ymm18
	vpternlogq ymm2, ymm10, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2560]
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm2, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2816]
	vpternlogq ymm2, ymm20, ymm29, 216
	vpternlogq ymm2, ymm10, ymm30, 216
	vpternlogq ymm10, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm19
	vpermq ymm16, ymm3, 85
	vpermq ymm17, ymm3, 170
	vpermq ymm18, ymm3, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm11, ymm16, ymm18
	vpternlogq ymm3, ymm11, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm3, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2848]
	vpternlogq ymm3, ymm20, ymm29, 216
	vpternlogq ymm3, ymm11, ymm30, 216
	vpternlogq ymm11, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm19
	vpermq ymm16, ymm4, 85
	vpermq ymm17, ymm4, 170
	vpermq ymm18, ymm4, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm12, ymm16, ymm18
	vpternlogq ymm4, ymm12, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2624]
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm4, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2880]
	vpternlogq ymm4, ymm20, ymm29, 216
	vpternlogq ymm4, ymm12, ymm30, 216
	vpternlogq ymm12, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm19
	vpermq ymm16, ymm5, 85
	vpermq ymm17, ymm5, 170
	vpermq ymm18, ymm5, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm13, ymm16, ymm18
	vpternlogq ymm5, ymm13, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2656]
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm5, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2912]
	vpternlogq ymm5, ymm20, ymm29, 216
	vpternlogq ymm5, ymm13, ymm30, 216
	vpternlogq ymm13, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm19
	vpermq ymm16, ymm6, 85
	vpermq ymm17, ymm6, 170
	vpermq ymm18, ymm6, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm14, ymm16, ymm18
	vpternlogq ymm6, ymm14, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2688]
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm6, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2944]
	vpternlogq ymm6, ymm20, ymm29, 216
	vpternlogq ymm6, ymm14, ymm30, 216
	vpternlogq ymm14, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm19
	vpermq ymm16, ymm7, 85
	vpermq ymm17, ymm7, 170
	vpermq ymm18, ymm7, 0
	vpsubq ymm18, ymm18, ymm16
	vpsubq ymm18, ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vpsubq ymm15, ymm16, ymm18
	vpternlogq ymm7, ymm15, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2720]
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	vpermq ymm7, ymm19, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2976]
	vpternlogq ymm7, ymm20, ymm29, 216
	vpternlogq ymm7, ymm15, ymm30, 216
	vpternlogq ymm15, ymm17, ymm29, 216
	vpternlogq ymm19, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm19
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+144]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vpermq ymm16, ymm0, 0
	vpermq ymm17, ymm0, 85
	vpermq ymm8, ymm0, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3008]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm19
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
	vpternlogq ymm0, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm19, ymm0, 170
	vpternlogq ymm8, ymm18, ymm29, 216
	vpternlogq ymm8, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm16
	vpermq ymm16, ymm1, 0
	vpermq ymm17, ymm1, 85
	vpermq ymm9, ymm1, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3040]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm19
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
	vpternlogq ymm1, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm19, ymm1, 170
	vpternlogq ymm9, ymm18, ymm29, 216
	vpternlogq ymm9, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm16
	vpermq ymm16, ymm2, 0
	vpermq ymm17, ymm2, 85
	vpermq ymm10, ymm2, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3072]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm19
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
	vpternlogq ymm2, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm19, ymm2, 170
	vpternlogq ymm10, ymm18, ymm29, 216
	vpternlogq ymm10, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm16
	vpermq ymm16, ymm3, 0
	vpermq ymm17, ymm3, 85
	vpermq ymm11, ymm3, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3104]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm19
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
	vpternlogq ymm3, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm19, ymm3, 170
	vpternlogq ymm11, ymm18, ymm29, 216
	vpternlogq ymm11, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm16
	vpermq ymm16, ymm4, 0
	vpermq ymm17, ymm4, 85
	vpermq ymm12, ymm4, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3136]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm19
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
	vpternlogq ymm4, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm19, ymm4, 170
	vpternlogq ymm12, ymm18, ymm29, 216
	vpternlogq ymm12, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm16
	vpermq ymm16, ymm5, 0
	vpermq ymm17, ymm5, 85
	vpermq ymm13, ymm5, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3168]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm19
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
	vpternlogq ymm5, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm19, ymm5, 170
	vpternlogq ymm13, ymm18, ymm29, 216
	vpternlogq ymm13, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm16
	vpermq ymm16, ymm6, 0
	vpermq ymm17, ymm6, 85
	vpermq ymm14, ymm6, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3200]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm19
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
	vpternlogq ymm6, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm19, ymm6, 170
	vpternlogq ymm14, ymm18, ymm29, 216
	vpternlogq ymm14, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm16
	vpermq ymm16, ymm7, 0
	vpermq ymm17, ymm7, 85
	vpermq ymm15, ymm7, 170
	vpsubq ymm17, ymm17, ymm16
	vpsubq ymm18, ymm16, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3232]
	vpternlogq ymm19, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm19
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
	vpternlogq ymm7, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	vpermq ymm19, ymm7, 170
	vpternlogq ymm15, ymm18, ymm29, 216
	vpternlogq ymm15, ymm19, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm16
	mov rdx, rbx
	shl rdx, 8
	add rdx, rdi
	add rdx, 4096
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3008]
	vmovdqu64 YMMWORD PTR [rdx], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3040]
	vmovdqu64 YMMWORD PTR [rdx+32], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3072]
	vmovdqu64 YMMWORD PTR [rdx+64], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3104]
	vmovdqu64 YMMWORD PTR [rdx+96], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3136]
	vmovdqu64 YMMWORD PTR [rdx+128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3168]
	vmovdqu64 YMMWORD PTR [rdx+160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3200]
	vmovdqu64 YMMWORD PTR [rdx+192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3232]
	vmovdqu64 YMMWORD PTR [rdx+224], ymm22
	add rbx, 1
	cmp rbx, 7
	jne 24b
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
	vpermq ymm0, ymm0, 255
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
	vpermq ymm1, ymm1, 255
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
	vpermq ymm2, ymm2, 255
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
	vpermq ymm3, ymm3, 255
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
	vpermq ymm4, ymm4, 255
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
	vpermq ymm5, ymm5, 255
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
	vpermq ymm6, ymm6, 255
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
	vpermq ymm7, ymm7, 255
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
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov QWORD PTR [rdi+864], rdx
	mov QWORD PTR [rdi+872], r11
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	call {vg_p384_consts_ifma}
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
	mov ebx, 7
25:
	sub rbx, 1
	mov r10, rdi
	add r10, 3296
	mov rdx, rbx
	shl rdx, 8
	add rdx, rdi
	add rdx, 4096
	vmovdqu64 ymm22, YMMWORD PTR [rdx]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+32]
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+64]
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+96]
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+128]
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+160]
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+192]
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+224]
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm22
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
	vpermq ymm0, ymm0, 0
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3008]
	vpternlogq ymm8, ymm0, ymm29, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
	vpermq ymm1, ymm1, 0
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3040]
	vpternlogq ymm9, ymm1, ymm29, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
	vpermq ymm2, ymm2, 0
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3072]
	vpternlogq ymm10, ymm2, ymm29, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
	vpermq ymm3, ymm3, 0
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3104]
	vpternlogq ymm11, ymm3, ymm29, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
	vpermq ymm4, ymm4, 0
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3136]
	vpternlogq ymm12, ymm4, ymm29, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
	vpermq ymm5, ymm5, 0
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3168]
	vpternlogq ymm13, ymm5, ymm29, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
	vpermq ymm6, ymm6, 0
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3200]
	vpternlogq ymm14, ymm6, ymm29, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
	vpermq ymm7, ymm7, 0
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3232]
	vpternlogq ymm15, ymm7, ymm29, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vpermq ymm16, ymm0, 170
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3008]
	vpermq ymm8, ymm0, 0
	vpternlogq ymm0, ymm17, ymm29, 216
	vpermq ymm16, ymm1, 170
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3040]
	vpermq ymm9, ymm1, 0
	vpternlogq ymm1, ymm17, ymm29, 216
	vpermq ymm16, ymm2, 170
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3072]
	vpermq ymm10, ymm2, 0
	vpternlogq ymm2, ymm17, ymm29, 216
	vpermq ymm16, ymm3, 170
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3104]
	vpermq ymm11, ymm3, 0
	vpternlogq ymm3, ymm17, ymm29, 216
	vpermq ymm16, ymm4, 170
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3136]
	vpermq ymm12, ymm4, 0
	vpternlogq ymm4, ymm17, ymm29, 216
	vpermq ymm16, ymm5, 170
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3168]
	vpermq ymm13, ymm5, 0
	vpternlogq ymm5, ymm17, ymm29, 216
	vpermq ymm16, ymm6, 170
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3200]
	vpermq ymm14, ymm6, 0
	vpternlogq ymm6, ymm17, ymm29, 216
	vpermq ymm16, ymm7, 170
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3232]
	vpermq ymm15, ymm7, 0
	vpternlogq ymm7, ymm17, ymm29, 216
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
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], rax
	mov QWORD PTR [rdi+896], r9
	mov QWORD PTR [rdi+904], r10
	mov QWORD PTR [rdi+912], rdx
	mov QWORD PTR [rdi+920], r11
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
	add r8, QWORD PTR [rdi+880]
	adc r9, QWORD PTR [rdi+888]
	adc r10, QWORD PTR [rdi+896]
	adc r11, QWORD PTR [rdi+904]
	adc r12, QWORD PTR [rdi+912]
	adc r13, QWORD PTR [rdi+920]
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
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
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
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], rax
	mov QWORD PTR [rdi+944], r9
	mov QWORD PTR [rdi+952], r10
	mov QWORD PTR [rdi+960], rdx
	mov QWORD PTR [rdi+968], r11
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
	add r8, QWORD PTR [rdi+928]
	adc r9, QWORD PTR [rdi+936]
	adc r10, QWORD PTR [rdi+944]
	adc r11, QWORD PTR [rdi+952]
	adc r12, QWORD PTR [rdi+960]
	adc r13, QWORD PTR [rdi+968]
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
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov rdx, rbx
	shl rdx, 8
	mov rax, rbx
	shl rax, 4
	sub rdx, rax
	add rdx, rdi
	add rdx, 4336
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdx+88], rax
	test rbx, rbx
	jne 25b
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
	mov r8, QWORD PTR [rdi+1696]
	mov r9, QWORD PTR [rdi+1704]
	mov r10, QWORD PTR [rdi+1712]
	mov r11, QWORD PTR [rdi+1720]
	mov r12, QWORD PTR [rdi+1728]
	mov r13, QWORD PTR [rdi+1736]
	xor r14d, r14d
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+6400], rax
	mov QWORD PTR [rdi+6408], rax
	mov QWORD PTR [rdi+6416], rax
	mov QWORD PTR [rdi+6424], rax
	mov QWORD PTR [rdi+6432], rax
	mov QWORD PTR [rdi+6440], rax
	mov QWORD PTR [rdi+6448], rax
	mov QWORD PTR [rdi+6456], rax
	mov QWORD PTR [rdi+6464], rax
	mov QWORD PTR [rdi+6472], rax
	mov QWORD PTR [rdi+6480], rax
	mov QWORD PTR [rdi+6488], rax
	mov QWORD PTR [rdi+6496], rax
	mov QWORD PTR [rdi+6504], rax
	mov QWORD PTR [rdi+6512], rax
	mov QWORD PTR [rdi+6520], rax
	mov QWORD PTR [rdi+6528], rax
	mov QWORD PTR [rdi+6536], rax
	mov QWORD PTR [rdi+6544], rax
	mov QWORD PTR [rdi+6552], rax
	mov QWORD PTR [rdi+6560], rax
	mov QWORD PTR [rdi+6568], rax
	mov QWORD PTR [rdi+6576], rax
	mov QWORD PTR [rdi+6584], rax
	mov QWORD PTR [rdi+6592], rax
	mov QWORD PTR [rdi+6600], rax
	mov QWORD PTR [rdi+6608], rax
	mov QWORD PTR [rdi+6616], rax
	mov QWORD PTR [rdi+6624], rax
	mov QWORD PTR [rdi+6632], rax
	mov QWORD PTR [rdi+6640], rax
	mov QWORD PTR [rdi+6648], rax
	mov QWORD PTR [rdi+6656], rax
	mov QWORD PTR [rdi+6664], rax
	mov QWORD PTR [rdi+6672], rax
	mov QWORD PTR [rdi+6680], rax
	mov QWORD PTR [rdi+6688], rax
	mov QWORD PTR [rdi+6696], rax
	mov QWORD PTR [rdi+6704], rax
	mov QWORD PTR [rdi+6712], rax
	mov QWORD PTR [rdi+6720], rax
	mov QWORD PTR [rdi+6728], rax
	mov QWORD PTR [rdi+6736], rax
	mov QWORD PTR [rdi+6744], rax
	mov QWORD PTR [rdi+6752], rax
	mov QWORD PTR [rdi+6760], rax
	mov QWORD PTR [rdi+6768], rax
	mov QWORD PTR [rdi+6776], rax
	mov QWORD PTR [rdi+6784], rax
	mov QWORD PTR [rdi+6792], rax
	mov QWORD PTR [rdi+6800], rax
	mov QWORD PTR [rdi+6808], rax
	mov QWORD PTR [rdi+6816], rax
	mov QWORD PTR [rdi+6824], rax
	mov QWORD PTR [rdi+6832], rax
	mov QWORD PTR [rdi+6840], rax
	mov QWORD PTR [rdi+6848], rax
	mov QWORD PTR [rdi+6856], rax
	mov QWORD PTR [rdi+6864], rax
	mov QWORD PTR [rdi+6872], rax
	mov QWORD PTR [rdi+6880], rax
	mov QWORD PTR [rdi+6888], rax
	mov QWORD PTR [rdi+6896], rax
	mov QWORD PTR [rdi+6904], rax
	mov QWORD PTR [rdi+6912], rax
	mov QWORD PTR [rdi+6920], rax
	mov QWORD PTR [rdi+6928], rax
	mov QWORD PTR [rdi+6936], rax
	mov QWORD PTR [rdi+6944], rax
	mov QWORD PTR [rdi+6952], rax
	mov QWORD PTR [rdi+6960], rax
	mov QWORD PTR [rdi+6968], rax
	mov QWORD PTR [rdi+6976], rax
	mov QWORD PTR [rdi+6984], rax
	mov QWORD PTR [rdi+6992], rax
	mov QWORD PTR [rdi+7000], rax
	mov QWORD PTR [rdi+7008], rax
	mov QWORD PTR [rdi+7016], rax
	mov QWORD PTR [rdi+7024], rax
	mov QWORD PTR [rdi+7032], rax
	mov QWORD PTR [rdi+7040], rax
	mov QWORD PTR [rdi+7048], rax
	mov QWORD PTR [rdi+7056], rax
	mov QWORD PTR [rdi+7064], rax
	mov QWORD PTR [rdi+7072], rax
	mov QWORD PTR [rdi+7080], rax
	mov QWORD PTR [rdi+7088], rax
	mov QWORD PTR [rdi+7096], rax
	mov QWORD PTR [rdi+7104], rax
	mov QWORD PTR [rdi+7112], rax
	mov QWORD PTR [rdi+7120], rax
	mov QWORD PTR [rdi+7128], rax
	mov QWORD PTR [rdi+7136], rax
	mov QWORD PTR [rdi+7144], rax
	mov QWORD PTR [rdi+7152], rax
	mov QWORD PTR [rdi+7160], rax
	mov QWORD PTR [rdi+7168], rax
26:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 27f
	mov rcx, r8
	and rcx, 511
	cmp rcx, 256
	jb 29f
	sub rcx, 512
29:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	mov WORD PTR [rdi+rbx*2+6400], cx
	shr r8, 9
	mov rax, r9
	shl rax, 55
	or r8, rax
	shr r9, 9
	mov rax, r10
	shl rax, 55
	or r9, rax
	shr r10, 9
	mov rax, r11
	shl rax, 55
	or r10, rax
	shr r11, 9
	mov rax, r12
	shl rax, 55
	or r11, rax
	shr r12, 9
	mov rax, r13
	shl rax, 55
	or r12, rax
	shr r13, 9
	mov rax, r14
	shl rax, 55
	or r13, rax
	shr r14, 9
	add rbx, 9
	jmp 28f
27:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	add rbx, 1
28:
	cmp rbx, 385
	jb 26b
	mov r8, QWORD PTR [rdi+1744]
	mov r9, QWORD PTR [rdi+1752]
	mov r10, QWORD PTR [rdi+1760]
	mov r11, QWORD PTR [rdi+1768]
	mov r12, QWORD PTR [rdi+1776]
	mov r13, QWORD PTR [rdi+1784]
	xor r14d, r14d
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+3568], rax
	mov QWORD PTR [rdi+3576], rax
	mov QWORD PTR [rdi+3584], rax
	mov QWORD PTR [rdi+3592], rax
	mov QWORD PTR [rdi+3600], rax
	mov QWORD PTR [rdi+3608], rax
	mov QWORD PTR [rdi+3616], rax
	mov QWORD PTR [rdi+3624], rax
	mov QWORD PTR [rdi+3632], rax
	mov QWORD PTR [rdi+3640], rax
	mov QWORD PTR [rdi+3648], rax
	mov QWORD PTR [rdi+3656], rax
	mov QWORD PTR [rdi+3664], rax
	mov QWORD PTR [rdi+3672], rax
	mov QWORD PTR [rdi+3680], rax
	mov QWORD PTR [rdi+3688], rax
	mov QWORD PTR [rdi+3696], rax
	mov QWORD PTR [rdi+3704], rax
	mov QWORD PTR [rdi+3712], rax
	mov QWORD PTR [rdi+3720], rax
	mov QWORD PTR [rdi+3728], rax
	mov QWORD PTR [rdi+3736], rax
	mov QWORD PTR [rdi+3744], rax
	mov QWORD PTR [rdi+3752], rax
	mov QWORD PTR [rdi+3760], rax
	mov QWORD PTR [rdi+3768], rax
	mov QWORD PTR [rdi+3776], rax
	mov QWORD PTR [rdi+3784], rax
	mov QWORD PTR [rdi+3792], rax
	mov QWORD PTR [rdi+3800], rax
	mov QWORD PTR [rdi+3808], rax
	mov QWORD PTR [rdi+3816], rax
	mov QWORD PTR [rdi+3824], rax
	mov QWORD PTR [rdi+3832], rax
	mov QWORD PTR [rdi+3840], rax
	mov QWORD PTR [rdi+3848], rax
	mov QWORD PTR [rdi+3856], rax
	mov QWORD PTR [rdi+3864], rax
	mov QWORD PTR [rdi+3872], rax
	mov QWORD PTR [rdi+3880], rax
	mov QWORD PTR [rdi+3888], rax
	mov QWORD PTR [rdi+3896], rax
	mov QWORD PTR [rdi+3904], rax
	mov QWORD PTR [rdi+3912], rax
	mov QWORD PTR [rdi+3920], rax
	mov QWORD PTR [rdi+3928], rax
	mov QWORD PTR [rdi+3936], rax
	mov QWORD PTR [rdi+3944], rax
	mov QWORD PTR [rdi+3952], rax
210:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 211f
	mov rcx, r8
	and rcx, 31
	cmp rcx, 16
	jb 213f
	sub rcx, 32
213:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	mov BYTE PTR [rdi+rbx*1+3568], cl
	shr r8, 5
	mov rax, r9
	shl rax, 59
	or r8, rax
	shr r9, 5
	mov rax, r10
	shl rax, 59
	or r9, rax
	shr r10, 5
	mov rax, r11
	shl rax, 59
	or r10, rax
	shr r11, 5
	mov rax, r12
	shl rax, 59
	or r11, rax
	shr r12, 5
	mov rax, r13
	shl rax, 59
	or r12, rax
	shr r13, 5
	mov rax, r14
	shl rax, 59
	or r13, rax
	shr r14, 5
	add rbx, 5
	jmp 212f
211:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	add rbx, 1
212:
	cmp rbx, 385
	jb 210b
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
	mov r10, rdi
	add r10, 3296
	vpxorq ymm0, ymm0, ymm0
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2752]
	vpermq ymm0, ymm0, 212
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2784]
	vpermq ymm1, ymm1, 212
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2816]
	vpermq ymm2, ymm2, 212
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2848]
	vpermq ymm3, ymm3, 212
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2880]
	vpermq ymm4, ymm4, 212
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2912]
	vpermq ymm5, ymm5, 212
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2944]
	vpermq ymm6, ymm6, 212
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2976]
	vpermq ymm7, ymm7, 212
	xor r15d, r15d
	mov ebx, 385
214:
	sub rbx, 1
	call {vg_p384_sqr4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+152]
	vpermq ymm8, ymm0, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2496]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm8, ymm1, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2528]
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm1, ymm1, ymm8
	vpsubq ymm1, ymm1, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm8, ymm2, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2560]
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm2, ymm2, ymm8
	vpsubq ymm2, ymm2, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm8, ymm3, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2592]
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm3, ymm3, ymm8
	vpsubq ymm3, ymm3, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm8, ymm4, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2624]
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm4, ymm4, ymm8
	vpsubq ymm4, ymm4, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm8, ymm5, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2656]
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm5, ymm5, ymm8
	vpsubq ymm5, ymm5, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm8, ymm6, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2688]
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm6, ymm6, ymm8
	vpsubq ymm6, ymm6, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm8, ymm7, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2720]
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm7, ymm7, ymm8
	vpsubq ymm7, ymm7, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	call {vg_p384_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2752]
	vpermq ymm10, ymm0, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3008]
	vpsubq ymm8, ymm0, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2496]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm0, ymm30, 216
	vmovdqa64 ymm0, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2784]
	vpermq ymm10, ymm1, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3040]
	vpsubq ymm8, ymm1, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2528]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm1, ymm30, 216
	vmovdqa64 ymm1, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm2, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3072]
	vpsubq ymm8, ymm2, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2560]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm2, ymm30, 216
	vmovdqa64 ymm2, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2848]
	vpermq ymm10, ymm3, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3104]
	vpsubq ymm8, ymm3, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2592]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm3, ymm30, 216
	vmovdqa64 ymm3, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2880]
	vpermq ymm10, ymm4, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3136]
	vpsubq ymm8, ymm4, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2624]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm4, ymm30, 216
	vmovdqa64 ymm4, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2912]
	vpermq ymm10, ymm5, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3168]
	vpsubq ymm8, ymm5, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2656]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm5, ymm30, 216
	vmovdqa64 ymm5, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2944]
	vpermq ymm10, ymm6, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3200]
	vpsubq ymm8, ymm6, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2688]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm6, ymm30, 216
	vmovdqa64 ymm6, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2976]
	vpermq ymm10, ymm7, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3232]
	vpsubq ymm8, ymm7, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2720]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm7, ymm30, 216
	vmovdqa64 ymm7, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm8
	call {vg_p384_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+168]
	vpermq ymm8, ymm0, 2
	vpermq ymm9, ymm0, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3008]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm0, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqa64 ymm0, ymm11
	vpermq ymm8, ymm1, 2
	vpermq ymm9, ymm1, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3040]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm1, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vmovdqa64 ymm1, ymm11
	vpermq ymm8, ymm2, 2
	vpermq ymm9, ymm2, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3072]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm2, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vmovdqa64 ymm2, ymm11
	vpermq ymm8, ymm3, 2
	vpermq ymm9, ymm3, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3104]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm3, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vmovdqa64 ymm3, ymm11
	vpermq ymm8, ymm4, 2
	vpermq ymm9, ymm4, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3136]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm4, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vmovdqa64 ymm4, ymm11
	vpermq ymm8, ymm5, 2
	vpermq ymm9, ymm5, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3168]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm5, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vmovdqa64 ymm5, ymm11
	vpermq ymm8, ymm6, 2
	vpermq ymm9, ymm6, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3200]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm6, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vmovdqa64 ymm6, ymm11
	vpermq ymm8, ymm7, 2
	vpermq ymm9, ymm7, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3232]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm7, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	vmovdqa64 ymm7, ymm11
	movzx r8d, BYTE PTR [rdi+rbx*1+3568]
	test r8, r8
	je 215f
	mov rax, r8
	shr rax, 7
	xor r9d, r9d
	sub r9, rax
	xor r8, r9
	sub r8, r9
	and r8, 255
	mov rdx, r8
	sub rdx, 1
	shl rdx, 3
	mov rcx, rdx
	shl rdx, 4
	sub rdx, rcx
	add rdx, rdi
	add rdx, 4096
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+128]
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
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	call {vg_p384_add_ifma}
215:
	movzx r8d, WORD PTR [rdi+rbx*2+6400]
	test r8, r8
	je 216f
	mov rax, r8
	shr rax, 15
	xor r9d, r9d
	sub r9, rax
	xor r8, r9
	sub r8, r9
	and r8, 65535
	mov rax, r8
	sub rax, 1
	mov ecx, 96
	mul rcx
	lea rdx, {VG_P384_GTAB}
	add rdx, rax
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+128]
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
	vpbroadcastq ymm8, QWORD PTR [rdi+6016]
	vpbroadcastq ymm9, QWORD PTR [rdi+6024]
	vpbroadcastq ymm10, QWORD PTR [rdi+6032]
	vpbroadcastq ymm11, QWORD PTR [rdi+6040]
	vpbroadcastq ymm12, QWORD PTR [rdi+6048]
	vpbroadcastq ymm13, QWORD PTR [rdi+6056]
	vpbroadcastq ymm14, QWORD PTR [rdi+6064]
	vpbroadcastq ymm15, QWORD PTR [rdi+6072]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	call {vg_p384_add_ifma}
216:
	test rbx, rbx
	jne 214b
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm0, ymm19, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm0, ymm17, ymm29, 216
	vpternlogq ymm0, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm1, ymm19, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm1, ymm17, ymm29, 216
	vpternlogq ymm1, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm2, ymm19, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm2, ymm17, ymm29, 216
	vpternlogq ymm2, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm3, ymm19, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm3, ymm17, ymm29, 216
	vpternlogq ymm3, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm4, ymm19, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm4, ymm17, ymm29, 216
	vpternlogq ymm4, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm5, ymm19, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm5, ymm17, ymm29, 216
	vpternlogq ymm5, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm6, ymm19, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm6, ymm17, ymm29, 216
	vpternlogq ymm6, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 170
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
	vpermq ymm19, ymm18, 255
	vpermq ymm20, ymm18, 85
	vpsubq ymm7, ymm19, ymm20
	vpaddq ymm20, ymm20, ymm20
	vpternlogq ymm7, ymm17, ymm29, 216
	vpternlogq ymm7, ymm20, ymm30, 216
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
	movabs rax, -17179869182
	mov QWORD PTR [rdi+928], rax
	movabs rax, 17179869185
	mov QWORD PTR [rdi+936], rax
	movabs rax, -17179869184
	mov QWORD PTR [rdi+944], rax
	movabs rax, 17179869185
	mov QWORD PTR [rdi+952], rax
	mov eax, 2
	mov QWORD PTR [rdi+960], rax
	xor eax, eax
	mov QWORD PTR [rdi+968], rax
	mov r12, rsi
	mov esi, 736
	mov edx, 736
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 784
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	test rdx, rdx
	je 217f
	jmp 218f
217:
	call {vg_p384_joint_adx}
218:
	call {vg_ecdsa_p384_verify_tail_adx}
	lea rsp, [rsp+88]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-112]
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+112]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ecdsa_p384_verify_avx2:
	lea rsp, [rsp-88]
	mov r9, rsp
	add r9, 8
	cmp rdx, 48
	jb 20f
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r9], r10b
	movzx r10d, BYTE PTR [rsi+1]
	mov BYTE PTR [r9+1], r10b
	movzx r10d, BYTE PTR [rsi+2]
	mov BYTE PTR [r9+2], r10b
	movzx r10d, BYTE PTR [rsi+3]
	mov BYTE PTR [r9+3], r10b
	movzx r10d, BYTE PTR [rsi+4]
	mov BYTE PTR [r9+4], r10b
	movzx r10d, BYTE PTR [rsi+5]
	mov BYTE PTR [r9+5], r10b
	movzx r10d, BYTE PTR [rsi+6]
	mov BYTE PTR [r9+6], r10b
	movzx r10d, BYTE PTR [rsi+7]
	mov BYTE PTR [r9+7], r10b
	movzx r10d, BYTE PTR [rsi+8]
	mov BYTE PTR [r9+8], r10b
	movzx r10d, BYTE PTR [rsi+9]
	mov BYTE PTR [r9+9], r10b
	movzx r10d, BYTE PTR [rsi+10]
	mov BYTE PTR [r9+10], r10b
	movzx r10d, BYTE PTR [rsi+11]
	mov BYTE PTR [r9+11], r10b
	movzx r10d, BYTE PTR [rsi+12]
	mov BYTE PTR [r9+12], r10b
	movzx r10d, BYTE PTR [rsi+13]
	mov BYTE PTR [r9+13], r10b
	movzx r10d, BYTE PTR [rsi+14]
	mov BYTE PTR [r9+14], r10b
	movzx r10d, BYTE PTR [rsi+15]
	mov BYTE PTR [r9+15], r10b
	movzx r10d, BYTE PTR [rsi+16]
	mov BYTE PTR [r9+16], r10b
	movzx r10d, BYTE PTR [rsi+17]
	mov BYTE PTR [r9+17], r10b
	movzx r10d, BYTE PTR [rsi+18]
	mov BYTE PTR [r9+18], r10b
	movzx r10d, BYTE PTR [rsi+19]
	mov BYTE PTR [r9+19], r10b
	movzx r10d, BYTE PTR [rsi+20]
	mov BYTE PTR [r9+20], r10b
	movzx r10d, BYTE PTR [rsi+21]
	mov BYTE PTR [r9+21], r10b
	movzx r10d, BYTE PTR [rsi+22]
	mov BYTE PTR [r9+22], r10b
	movzx r10d, BYTE PTR [rsi+23]
	mov BYTE PTR [r9+23], r10b
	movzx r10d, BYTE PTR [rsi+24]
	mov BYTE PTR [r9+24], r10b
	movzx r10d, BYTE PTR [rsi+25]
	mov BYTE PTR [r9+25], r10b
	movzx r10d, BYTE PTR [rsi+26]
	mov BYTE PTR [r9+26], r10b
	movzx r10d, BYTE PTR [rsi+27]
	mov BYTE PTR [r9+27], r10b
	movzx r10d, BYTE PTR [rsi+28]
	mov BYTE PTR [r9+28], r10b
	movzx r10d, BYTE PTR [rsi+29]
	mov BYTE PTR [r9+29], r10b
	movzx r10d, BYTE PTR [rsi+30]
	mov BYTE PTR [r9+30], r10b
	movzx r10d, BYTE PTR [rsi+31]
	mov BYTE PTR [r9+31], r10b
	movzx r10d, BYTE PTR [rsi+32]
	mov BYTE PTR [r9+32], r10b
	movzx r10d, BYTE PTR [rsi+33]
	mov BYTE PTR [r9+33], r10b
	movzx r10d, BYTE PTR [rsi+34]
	mov BYTE PTR [r9+34], r10b
	movzx r10d, BYTE PTR [rsi+35]
	mov BYTE PTR [r9+35], r10b
	movzx r10d, BYTE PTR [rsi+36]
	mov BYTE PTR [r9+36], r10b
	movzx r10d, BYTE PTR [rsi+37]
	mov BYTE PTR [r9+37], r10b
	movzx r10d, BYTE PTR [rsi+38]
	mov BYTE PTR [r9+38], r10b
	movzx r10d, BYTE PTR [rsi+39]
	mov BYTE PTR [r9+39], r10b
	movzx r10d, BYTE PTR [rsi+40]
	mov BYTE PTR [r9+40], r10b
	movzx r10d, BYTE PTR [rsi+41]
	mov BYTE PTR [r9+41], r10b
	movzx r10d, BYTE PTR [rsi+42]
	mov BYTE PTR [r9+42], r10b
	movzx r10d, BYTE PTR [rsi+43]
	mov BYTE PTR [r9+43], r10b
	movzx r10d, BYTE PTR [rsi+44]
	mov BYTE PTR [r9+44], r10b
	movzx r10d, BYTE PTR [rsi+45]
	mov BYTE PTR [r9+45], r10b
	movzx r10d, BYTE PTR [rsi+46]
	mov BYTE PTR [r9+46], r10b
	movzx r10d, BYTE PTR [rsi+47]
	mov BYTE PTR [r9+47], r10b
	jmp 21f
20:
	xor r10d, r10d
	mov BYTE PTR [r9], r10b
	mov BYTE PTR [r9+1], r10b
	mov BYTE PTR [r9+2], r10b
	mov BYTE PTR [r9+3], r10b
	mov BYTE PTR [r9+4], r10b
	mov BYTE PTR [r9+5], r10b
	mov BYTE PTR [r9+6], r10b
	mov BYTE PTR [r9+7], r10b
	mov BYTE PTR [r9+8], r10b
	mov BYTE PTR [r9+9], r10b
	mov BYTE PTR [r9+10], r10b
	mov BYTE PTR [r9+11], r10b
	mov BYTE PTR [r9+12], r10b
	mov BYTE PTR [r9+13], r10b
	mov BYTE PTR [r9+14], r10b
	mov BYTE PTR [r9+15], r10b
	mov BYTE PTR [r9+16], r10b
	mov BYTE PTR [r9+17], r10b
	mov BYTE PTR [r9+18], r10b
	mov BYTE PTR [r9+19], r10b
	mov BYTE PTR [r9+20], r10b
	mov BYTE PTR [r9+21], r10b
	mov BYTE PTR [r9+22], r10b
	mov BYTE PTR [r9+23], r10b
	mov BYTE PTR [r9+24], r10b
	mov BYTE PTR [r9+25], r10b
	mov BYTE PTR [r9+26], r10b
	mov BYTE PTR [r9+27], r10b
	mov BYTE PTR [r9+28], r10b
	mov BYTE PTR [r9+29], r10b
	mov BYTE PTR [r9+30], r10b
	mov BYTE PTR [r9+31], r10b
	mov BYTE PTR [r9+32], r10b
	mov BYTE PTR [r9+33], r10b
	mov BYTE PTR [r9+34], r10b
	mov BYTE PTR [r9+35], r10b
	mov BYTE PTR [r9+36], r10b
	mov BYTE PTR [r9+37], r10b
	mov BYTE PTR [r9+38], r10b
	mov BYTE PTR [r9+39], r10b
	mov BYTE PTR [r9+40], r10b
	mov BYTE PTR [r9+41], r10b
	mov BYTE PTR [r9+42], r10b
	mov BYTE PTR [r9+43], r10b
	mov BYTE PTR [r9+44], r10b
	mov BYTE PTR [r9+45], r10b
	mov BYTE PTR [r9+46], r10b
	mov BYTE PTR [r9+47], r10b
	mov BYTE PTR [r9+48], r10b
	mov BYTE PTR [r9+49], r10b
	mov BYTE PTR [r9+50], r10b
	mov BYTE PTR [r9+51], r10b
	mov BYTE PTR [r9+52], r10b
	mov BYTE PTR [r9+53], r10b
	mov BYTE PTR [r9+54], r10b
	mov BYTE PTR [r9+55], r10b
	mov BYTE PTR [r9+56], r10b
	mov BYTE PTR [r9+57], r10b
	mov BYTE PTR [r9+58], r10b
	mov BYTE PTR [r9+59], r10b
	mov BYTE PTR [r9+60], r10b
	mov BYTE PTR [r9+61], r10b
	mov BYTE PTR [r9+62], r10b
	mov BYTE PTR [r9+63], r10b
	mov BYTE PTR [r9+64], r10b
	mov BYTE PTR [r9+65], r10b
	mov BYTE PTR [r9+66], r10b
	mov BYTE PTR [r9+67], r10b
	mov BYTE PTR [r9+68], r10b
	mov BYTE PTR [r9+69], r10b
	mov BYTE PTR [r9+70], r10b
	mov BYTE PTR [r9+71], r10b
	mov r11, r9
	add r11, 48
	sub r11, rdx
	test rdx, rdx
	je 22f
23:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 23b
22:
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 48
	mov rdx, rdi
	add rdx, 1
	call {vg_p384_setup}
	mov rax, QWORD PTR [r10+40]
	bswap rax
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [r10+32]
	bswap rax
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [r10+24]
	bswap rax
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [r10+16]
	bswap rax
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [r10+8]
	bswap rax
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	mov QWORD PTR [rdi+1544], rax
	call {vg_p384_peer}
	call {vg_p384_check_point_adx}
	call {vg_ecdsa_p384_verify_scalars_adx}
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+1840]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+1848]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+1856]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+1864]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+1872]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1880]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 7986114184663260229
	mov QWORD PTR [rdi+4048], rax
	movabs rax, -8603390074742768039
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 8257649165167855453
	mov QWORD PTR [rdi+1512], rax
	movabs rax, -7845375356762332948
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 1742953473180835428
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 7658576042069995000
	mov QWORD PTR [rdi+1536], rax
	movabs rax, -9017383750916067680
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	call {vg_ecdsa_p384_verify_uv_adx}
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
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 2128
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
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
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2240]
	vpermq ymm10, ymm0, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm0, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+3008], ymm10
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2272]
	vpermq ymm10, ymm1, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm1, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm1, ymm12
	vmovdqu YMMWORD PTR [rdi+3040], ymm10
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2304]
	vpermq ymm10, ymm2, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm2, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm2, ymm12
	vmovdqu YMMWORD PTR [rdi+3072], ymm10
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2336]
	vpermq ymm10, ymm3, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm3, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm3, ymm12
	vmovdqu YMMWORD PTR [rdi+3104], ymm10
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2368]
	vpermq ymm10, ymm4, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm4, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm4, ymm12
	vmovdqu YMMWORD PTR [rdi+3136], ymm10
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2400]
	vpermq ymm10, ymm5, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm5, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm5, ymm12
	vmovdqu YMMWORD PTR [rdi+3168], ymm10
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2432]
	vpermq ymm10, ymm6, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm6, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+3200], ymm10
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2464]
	vpermq ymm10, ymm7, 0
	vpermq ymm11, ymm9, 255
	vpsubq ymm10, ymm10, ymm11
	vpaddq ymm11, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm12, ymm7, 85
	vmovdqa ymm8, ymm12
	vpblendd ymm8, ymm8, ymm10, 48
	vpblendd ymm12, ymm12, ymm9, 3
	vpblendd ymm12, ymm12, ymm10, 48
	vmovdqa ymm7, ymm12
	vmovdqu YMMWORD PTR [rdi+3232], ymm10
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm0, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm0, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3008]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm0, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2496], ymm13
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm1, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm1, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3040]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm1, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2528], ymm13
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm2, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm2, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3072]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm2, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2560], ymm13
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm3, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm3, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3104]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm3, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2592], ymm13
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm4, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm4, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3136]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm4, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2624], ymm13
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm5, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm5, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3168]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm5, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2656], ymm13
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm6, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm6, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3200]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm6, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2688], ymm13
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 0
	vpsllq ymm10, ymm9, 2
	vpermq ymm11, ymm7, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm11, ymm10
	vpermq ymm13, ymm7, 85
	vmovdqa ymm8, ymm12
	vmovdqu ymm14, YMMWORD PTR [rdi+3232]
	vpblendd ymm12, ymm12, ymm14, 3
	vmovdqa ymm7, ymm12
	vpsllq ymm13, ymm13, 3
	vpblendd ymm13, ymm13, ymm11, 12
	vpblendd ymm13, ymm13, ymm8, 48
	vmovdqu YMMWORD PTR [rdi+2720], ymm13
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vpermq ymm10, ymm0, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2752], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2240]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm0, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2496], ymm9
	vmovdqa ymm0, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vpermq ymm10, ymm1, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2784], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2272]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm1, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2528], ymm9
	vmovdqa ymm1, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vpermq ymm10, ymm2, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2816], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2304]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm2, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2560], ymm9
	vmovdqa ymm2, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vpermq ymm10, ymm3, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2848], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2336]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm3, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2592], ymm9
	vmovdqa ymm3, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vpermq ymm10, ymm4, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2880], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2368]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm4, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2624], ymm9
	vmovdqa ymm4, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vpermq ymm10, ymm5, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2912], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2400]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm5, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2656], ymm9
	vmovdqa ymm5, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vpermq ymm10, ymm6, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2944], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2432]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm6, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2688], ymm9
	vmovdqa ymm6, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vpermq ymm10, ymm7, 0
	vpermq ymm11, ymm9, 0
	vpaddq ymm12, ymm10, ymm11
	vpxor ymm8, ymm8, ymm8
	vpsubq ymm12, ymm8, ymm12
	vpsubq ymm8, ymm12, ymm11
	vmovdqu YMMWORD PTR [rdi+2976], ymm12
	vmovdqu ymm13, YMMWORD PTR [rdi+2464]
	vpermq ymm13, ymm13, 85
	vpaddq ymm13, ymm13, ymm13
	vpermq ymm10, ymm7, 85
	vpermq ymm11, ymm9, 170
	vpblendd ymm9, ymm9, ymm8, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+2720], ymm9
	vmovdqa ymm7, ymm9
	vpblendd ymm8, ymm8, ymm10, 60
	vpblendd ymm8, ymm8, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	xor ebx, ebx
24:
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 85
	vpermq ymm10, ymm0, 170
	vpermq ymm11, ymm0, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm0, ymm0, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2496]
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm0, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2752]
	vpblendd ymm0, ymm0, ymm13, 3
	vpblendd ymm0, ymm0, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3008], ymm12
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 85
	vpermq ymm10, ymm1, 170
	vpermq ymm11, ymm1, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm1, ymm1, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2528]
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm1, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2784]
	vpblendd ymm1, ymm1, ymm13, 3
	vpblendd ymm1, ymm1, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3040], ymm12
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 85
	vpermq ymm10, ymm2, 170
	vpermq ymm11, ymm2, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm2, ymm2, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2560]
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm2, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2816]
	vpblendd ymm2, ymm2, ymm13, 3
	vpblendd ymm2, ymm2, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3072], ymm12
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 85
	vpermq ymm10, ymm3, 170
	vpermq ymm11, ymm3, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm3, ymm3, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2592]
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm3, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2848]
	vpblendd ymm3, ymm3, ymm13, 3
	vpblendd ymm3, ymm3, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3104], ymm12
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 85
	vpermq ymm10, ymm4, 170
	vpermq ymm11, ymm4, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm4, ymm4, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2624]
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm4, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2880]
	vpblendd ymm4, ymm4, ymm13, 3
	vpblendd ymm4, ymm4, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3136], ymm12
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 85
	vpermq ymm10, ymm5, 170
	vpermq ymm11, ymm5, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm5, ymm5, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2656]
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm5, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2912]
	vpblendd ymm5, ymm5, ymm13, 3
	vpblendd ymm5, ymm5, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3168], ymm12
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 85
	vpermq ymm10, ymm6, 170
	vpermq ymm11, ymm6, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm6, ymm6, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2688]
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm6, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2944]
	vpblendd ymm6, ymm6, ymm13, 3
	vpblendd ymm6, ymm6, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3200], ymm12
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 85
	vpermq ymm10, ymm7, 170
	vpermq ymm11, ymm7, 0
	vpsubq ymm11, ymm11, ymm9
	vpsubq ymm11, ymm11, ymm9
	vpaddq ymm11, ymm11, ymm10
	vpsubq ymm8, ymm9, ymm11
	vpblendd ymm7, ymm7, ymm8, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+2720]
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	vpermq ymm7, ymm12, 0
	vmovdqu ymm13, YMMWORD PTR [rdi+2976]
	vpblendd ymm7, ymm7, ymm13, 3
	vpblendd ymm7, ymm7, ymm8, 48
	vpblendd ymm8, ymm8, ymm10, 3
	vpblendd ymm12, ymm12, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+3232], ymm12
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 0
	vpermq ymm10, ymm0, 85
	vpermq ymm8, ymm0, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3008]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3008], ymm12
	vmovdqu ymm0, YMMWORD PTR [rdi+2496]
	vpblendd ymm0, ymm0, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm12, ymm0, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2752], ymm9
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 0
	vpermq ymm10, ymm1, 85
	vpermq ymm8, ymm1, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3040]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3040], ymm12
	vmovdqu ymm1, YMMWORD PTR [rdi+2528]
	vpblendd ymm1, ymm1, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm12, ymm1, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2784], ymm9
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 0
	vpermq ymm10, ymm2, 85
	vpermq ymm8, ymm2, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3072]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3072], ymm12
	vmovdqu ymm2, YMMWORD PTR [rdi+2560]
	vpblendd ymm2, ymm2, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm12, ymm2, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2816], ymm9
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 0
	vpermq ymm10, ymm3, 85
	vpermq ymm8, ymm3, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3104]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3104], ymm12
	vmovdqu ymm3, YMMWORD PTR [rdi+2592]
	vpblendd ymm3, ymm3, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm12, ymm3, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2848], ymm9
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 0
	vpermq ymm10, ymm4, 85
	vpermq ymm8, ymm4, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3136]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3136], ymm12
	vmovdqu ymm4, YMMWORD PTR [rdi+2624]
	vpblendd ymm4, ymm4, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm12, ymm4, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2880], ymm9
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 0
	vpermq ymm10, ymm5, 85
	vpermq ymm8, ymm5, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3168]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3168], ymm12
	vmovdqu ymm5, YMMWORD PTR [rdi+2656]
	vpblendd ymm5, ymm5, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm12, ymm5, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2912], ymm9
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 0
	vpermq ymm10, ymm6, 85
	vpermq ymm8, ymm6, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3200]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3200], ymm12
	vmovdqu ymm6, YMMWORD PTR [rdi+2688]
	vpblendd ymm6, ymm6, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm12, ymm6, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2944], ymm9
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 0
	vpermq ymm10, ymm7, 85
	vpermq ymm8, ymm7, 170
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm11, ymm9, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+3232]
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3232], ymm12
	vmovdqu ymm7, YMMWORD PTR [rdi+2720]
	vpblendd ymm7, ymm7, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	vpermq ymm12, ymm7, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+2976], ymm9
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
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
	cmp rbx, 7
	jne 24b
	vmovdqu ymm0, YMMWORD PTR [rdi+2496]
	vpermq ymm0, ymm0, 255
	vmovdqu ymm1, YMMWORD PTR [rdi+2528]
	vpermq ymm1, ymm1, 255
	vmovdqu ymm2, YMMWORD PTR [rdi+2560]
	vpermq ymm2, ymm2, 255
	vmovdqu ymm3, YMMWORD PTR [rdi+2592]
	vpermq ymm3, ymm3, 255
	vmovdqu ymm4, YMMWORD PTR [rdi+2624]
	vpermq ymm4, ymm4, 255
	vmovdqu ymm5, YMMWORD PTR [rdi+2656]
	vpermq ymm5, ymm5, 255
	vmovdqu ymm6, YMMWORD PTR [rdi+2688]
	vpermq ymm6, ymm6, 255
	vmovdqu ymm7, YMMWORD PTR [rdi+2720]
	vpermq ymm7, ymm7, 255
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
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov QWORD PTR [rdi+864], rdx
	mov QWORD PTR [rdi+872], r11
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
	call {vg_p384_mul_mod_p_adx}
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
	mov ebx, 7
25:
	sub rbx, 1
	mov r10, rdi
	add r10, 3296
	mov rdx, rbx
	shl rdx, 8
	add rdx, rdi
	add rdx, 4096
	vmovdqu ymm15, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rdi+3008], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+32]
	vmovdqu YMMWORD PTR [rdi+3040], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+64]
	vmovdqu YMMWORD PTR [rdi+3072], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+96]
	vmovdqu YMMWORD PTR [rdi+3104], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+128]
	vmovdqu YMMWORD PTR [rdi+3136], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+160]
	vmovdqu YMMWORD PTR [rdi+3168], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+192]
	vmovdqu YMMWORD PTR [rdi+3200], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+224]
	vmovdqu YMMWORD PTR [rdi+3232], ymm15
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+2240]
	vpermq ymm0, ymm0, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3008]
	vpblendd ymm8, ymm8, ymm0, 3
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm1, YMMWORD PTR [rdi+2272]
	vpermq ymm1, ymm1, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3040]
	vpblendd ymm8, ymm8, ymm1, 3
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+2304]
	vpermq ymm2, ymm2, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3072]
	vpblendd ymm8, ymm8, ymm2, 3
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm3, YMMWORD PTR [rdi+2336]
	vpermq ymm3, ymm3, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3104]
	vpblendd ymm8, ymm8, ymm3, 3
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm4, YMMWORD PTR [rdi+2368]
	vpermq ymm4, ymm4, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3136]
	vpblendd ymm8, ymm8, ymm4, 3
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm5, YMMWORD PTR [rdi+2400]
	vpermq ymm5, ymm5, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3168]
	vpblendd ymm8, ymm8, ymm5, 3
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm6, YMMWORD PTR [rdi+2432]
	vpermq ymm6, ymm6, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3200]
	vpblendd ymm8, ymm8, ymm6, 3
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm7, YMMWORD PTR [rdi+2464]
	vpermq ymm7, ymm7, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3232]
	vpblendd ymm8, ymm8, ymm7, 3
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 170
	vmovdqu YMMWORD PTR [rdi+2240], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3008]
	vpermq ymm8, ymm0, 0
	vpblendd ymm0, ymm0, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 170
	vmovdqu YMMWORD PTR [rdi+2272], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3040]
	vpermq ymm8, ymm1, 0
	vpblendd ymm1, ymm1, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 170
	vmovdqu YMMWORD PTR [rdi+2304], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3072]
	vpermq ymm8, ymm2, 0
	vpblendd ymm2, ymm2, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 170
	vmovdqu YMMWORD PTR [rdi+2336], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3104]
	vpermq ymm8, ymm3, 0
	vpblendd ymm3, ymm3, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 170
	vmovdqu YMMWORD PTR [rdi+2368], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3136]
	vpermq ymm8, ymm4, 0
	vpblendd ymm4, ymm4, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 170
	vmovdqu YMMWORD PTR [rdi+2400], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3168]
	vpermq ymm8, ymm5, 0
	vpblendd ymm5, ymm5, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 170
	vmovdqu YMMWORD PTR [rdi+2432], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3200]
	vpermq ymm8, ymm6, 0
	vpblendd ymm6, ymm6, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 170
	vmovdqu YMMWORD PTR [rdi+2464], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3232]
	vpermq ymm8, ymm7, 0
	vpblendd ymm7, ymm7, ymm10, 3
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
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], rax
	mov QWORD PTR [rdi+896], r9
	mov QWORD PTR [rdi+904], r10
	mov QWORD PTR [rdi+912], rdx
	mov QWORD PTR [rdi+920], r11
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
	add r8, QWORD PTR [rdi+880]
	adc r9, QWORD PTR [rdi+888]
	adc r10, QWORD PTR [rdi+896]
	adc r11, QWORD PTR [rdi+904]
	adc r12, QWORD PTR [rdi+912]
	adc r13, QWORD PTR [rdi+920]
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
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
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
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], rax
	mov QWORD PTR [rdi+944], r9
	mov QWORD PTR [rdi+952], r10
	mov QWORD PTR [rdi+960], rdx
	mov QWORD PTR [rdi+968], r11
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
	add r8, QWORD PTR [rdi+928]
	adc r9, QWORD PTR [rdi+936]
	adc r10, QWORD PTR [rdi+944]
	adc r11, QWORD PTR [rdi+952]
	adc r12, QWORD PTR [rdi+960]
	adc r13, QWORD PTR [rdi+968]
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
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov rdx, rbx
	shl rdx, 8
	mov rax, rbx
	shl rax, 4
	sub rdx, rax
	add rdx, rdi
	add rdx, 4336
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdx+88], rax
	test rbx, rbx
	jne 25b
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
	mov r8, QWORD PTR [rdi+1696]
	mov r9, QWORD PTR [rdi+1704]
	mov r10, QWORD PTR [rdi+1712]
	mov r11, QWORD PTR [rdi+1720]
	mov r12, QWORD PTR [rdi+1728]
	mov r13, QWORD PTR [rdi+1736]
	xor r14d, r14d
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+6400], rax
	mov QWORD PTR [rdi+6408], rax
	mov QWORD PTR [rdi+6416], rax
	mov QWORD PTR [rdi+6424], rax
	mov QWORD PTR [rdi+6432], rax
	mov QWORD PTR [rdi+6440], rax
	mov QWORD PTR [rdi+6448], rax
	mov QWORD PTR [rdi+6456], rax
	mov QWORD PTR [rdi+6464], rax
	mov QWORD PTR [rdi+6472], rax
	mov QWORD PTR [rdi+6480], rax
	mov QWORD PTR [rdi+6488], rax
	mov QWORD PTR [rdi+6496], rax
	mov QWORD PTR [rdi+6504], rax
	mov QWORD PTR [rdi+6512], rax
	mov QWORD PTR [rdi+6520], rax
	mov QWORD PTR [rdi+6528], rax
	mov QWORD PTR [rdi+6536], rax
	mov QWORD PTR [rdi+6544], rax
	mov QWORD PTR [rdi+6552], rax
	mov QWORD PTR [rdi+6560], rax
	mov QWORD PTR [rdi+6568], rax
	mov QWORD PTR [rdi+6576], rax
	mov QWORD PTR [rdi+6584], rax
	mov QWORD PTR [rdi+6592], rax
	mov QWORD PTR [rdi+6600], rax
	mov QWORD PTR [rdi+6608], rax
	mov QWORD PTR [rdi+6616], rax
	mov QWORD PTR [rdi+6624], rax
	mov QWORD PTR [rdi+6632], rax
	mov QWORD PTR [rdi+6640], rax
	mov QWORD PTR [rdi+6648], rax
	mov QWORD PTR [rdi+6656], rax
	mov QWORD PTR [rdi+6664], rax
	mov QWORD PTR [rdi+6672], rax
	mov QWORD PTR [rdi+6680], rax
	mov QWORD PTR [rdi+6688], rax
	mov QWORD PTR [rdi+6696], rax
	mov QWORD PTR [rdi+6704], rax
	mov QWORD PTR [rdi+6712], rax
	mov QWORD PTR [rdi+6720], rax
	mov QWORD PTR [rdi+6728], rax
	mov QWORD PTR [rdi+6736], rax
	mov QWORD PTR [rdi+6744], rax
	mov QWORD PTR [rdi+6752], rax
	mov QWORD PTR [rdi+6760], rax
	mov QWORD PTR [rdi+6768], rax
	mov QWORD PTR [rdi+6776], rax
	mov QWORD PTR [rdi+6784], rax
	mov QWORD PTR [rdi+6792], rax
	mov QWORD PTR [rdi+6800], rax
	mov QWORD PTR [rdi+6808], rax
	mov QWORD PTR [rdi+6816], rax
	mov QWORD PTR [rdi+6824], rax
	mov QWORD PTR [rdi+6832], rax
	mov QWORD PTR [rdi+6840], rax
	mov QWORD PTR [rdi+6848], rax
	mov QWORD PTR [rdi+6856], rax
	mov QWORD PTR [rdi+6864], rax
	mov QWORD PTR [rdi+6872], rax
	mov QWORD PTR [rdi+6880], rax
	mov QWORD PTR [rdi+6888], rax
	mov QWORD PTR [rdi+6896], rax
	mov QWORD PTR [rdi+6904], rax
	mov QWORD PTR [rdi+6912], rax
	mov QWORD PTR [rdi+6920], rax
	mov QWORD PTR [rdi+6928], rax
	mov QWORD PTR [rdi+6936], rax
	mov QWORD PTR [rdi+6944], rax
	mov QWORD PTR [rdi+6952], rax
	mov QWORD PTR [rdi+6960], rax
	mov QWORD PTR [rdi+6968], rax
	mov QWORD PTR [rdi+6976], rax
	mov QWORD PTR [rdi+6984], rax
	mov QWORD PTR [rdi+6992], rax
	mov QWORD PTR [rdi+7000], rax
	mov QWORD PTR [rdi+7008], rax
	mov QWORD PTR [rdi+7016], rax
	mov QWORD PTR [rdi+7024], rax
	mov QWORD PTR [rdi+7032], rax
	mov QWORD PTR [rdi+7040], rax
	mov QWORD PTR [rdi+7048], rax
	mov QWORD PTR [rdi+7056], rax
	mov QWORD PTR [rdi+7064], rax
	mov QWORD PTR [rdi+7072], rax
	mov QWORD PTR [rdi+7080], rax
	mov QWORD PTR [rdi+7088], rax
	mov QWORD PTR [rdi+7096], rax
	mov QWORD PTR [rdi+7104], rax
	mov QWORD PTR [rdi+7112], rax
	mov QWORD PTR [rdi+7120], rax
	mov QWORD PTR [rdi+7128], rax
	mov QWORD PTR [rdi+7136], rax
	mov QWORD PTR [rdi+7144], rax
	mov QWORD PTR [rdi+7152], rax
	mov QWORD PTR [rdi+7160], rax
	mov QWORD PTR [rdi+7168], rax
26:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 27f
	mov rcx, r8
	and rcx, 511
	cmp rcx, 256
	jb 29f
	sub rcx, 512
29:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	mov WORD PTR [rdi+rbx*2+6400], cx
	shr r8, 9
	mov rax, r9
	shl rax, 55
	or r8, rax
	shr r9, 9
	mov rax, r10
	shl rax, 55
	or r9, rax
	shr r10, 9
	mov rax, r11
	shl rax, 55
	or r10, rax
	shr r11, 9
	mov rax, r12
	shl rax, 55
	or r11, rax
	shr r12, 9
	mov rax, r13
	shl rax, 55
	or r12, rax
	shr r13, 9
	mov rax, r14
	shl rax, 55
	or r13, rax
	shr r14, 9
	add rbx, 9
	jmp 28f
27:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	add rbx, 1
28:
	cmp rbx, 385
	jb 26b
	mov r8, QWORD PTR [rdi+1744]
	mov r9, QWORD PTR [rdi+1752]
	mov r10, QWORD PTR [rdi+1760]
	mov r11, QWORD PTR [rdi+1768]
	mov r12, QWORD PTR [rdi+1776]
	mov r13, QWORD PTR [rdi+1784]
	xor r14d, r14d
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+3568], rax
	mov QWORD PTR [rdi+3576], rax
	mov QWORD PTR [rdi+3584], rax
	mov QWORD PTR [rdi+3592], rax
	mov QWORD PTR [rdi+3600], rax
	mov QWORD PTR [rdi+3608], rax
	mov QWORD PTR [rdi+3616], rax
	mov QWORD PTR [rdi+3624], rax
	mov QWORD PTR [rdi+3632], rax
	mov QWORD PTR [rdi+3640], rax
	mov QWORD PTR [rdi+3648], rax
	mov QWORD PTR [rdi+3656], rax
	mov QWORD PTR [rdi+3664], rax
	mov QWORD PTR [rdi+3672], rax
	mov QWORD PTR [rdi+3680], rax
	mov QWORD PTR [rdi+3688], rax
	mov QWORD PTR [rdi+3696], rax
	mov QWORD PTR [rdi+3704], rax
	mov QWORD PTR [rdi+3712], rax
	mov QWORD PTR [rdi+3720], rax
	mov QWORD PTR [rdi+3728], rax
	mov QWORD PTR [rdi+3736], rax
	mov QWORD PTR [rdi+3744], rax
	mov QWORD PTR [rdi+3752], rax
	mov QWORD PTR [rdi+3760], rax
	mov QWORD PTR [rdi+3768], rax
	mov QWORD PTR [rdi+3776], rax
	mov QWORD PTR [rdi+3784], rax
	mov QWORD PTR [rdi+3792], rax
	mov QWORD PTR [rdi+3800], rax
	mov QWORD PTR [rdi+3808], rax
	mov QWORD PTR [rdi+3816], rax
	mov QWORD PTR [rdi+3824], rax
	mov QWORD PTR [rdi+3832], rax
	mov QWORD PTR [rdi+3840], rax
	mov QWORD PTR [rdi+3848], rax
	mov QWORD PTR [rdi+3856], rax
	mov QWORD PTR [rdi+3864], rax
	mov QWORD PTR [rdi+3872], rax
	mov QWORD PTR [rdi+3880], rax
	mov QWORD PTR [rdi+3888], rax
	mov QWORD PTR [rdi+3896], rax
	mov QWORD PTR [rdi+3904], rax
	mov QWORD PTR [rdi+3912], rax
	mov QWORD PTR [rdi+3920], rax
	mov QWORD PTR [rdi+3928], rax
	mov QWORD PTR [rdi+3936], rax
	mov QWORD PTR [rdi+3944], rax
	mov QWORD PTR [rdi+3952], rax
210:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 211f
	mov rcx, r8
	and rcx, 31
	cmp rcx, 16
	jb 213f
	sub rcx, 32
213:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	mov BYTE PTR [rdi+rbx*1+3568], cl
	shr r8, 5
	mov rax, r9
	shl rax, 59
	or r8, rax
	shr r9, 5
	mov rax, r10
	shl rax, 59
	or r9, rax
	shr r10, 5
	mov rax, r11
	shl rax, 59
	or r10, rax
	shr r11, 5
	mov rax, r12
	shl rax, 59
	or r11, rax
	shr r12, 5
	mov rax, r13
	shl rax, 59
	or r12, rax
	shr r13, 5
	mov rax, r14
	shl rax, 59
	or r13, rax
	shr r14, 5
	add rbx, 5
	jmp 212f
211:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	add rbx, 1
212:
	cmp rbx, 385
	jb 210b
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
	mov r10, rdi
	add r10, 3296
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vmovdqu YMMWORD PTR [rdi+2528], ymm0
	vmovdqu YMMWORD PTR [rdi+2560], ymm0
	vmovdqu YMMWORD PTR [rdi+2592], ymm0
	vmovdqu YMMWORD PTR [rdi+2624], ymm0
	vmovdqu YMMWORD PTR [rdi+2656], ymm0
	vmovdqu YMMWORD PTR [rdi+2688], ymm0
	vmovdqu YMMWORD PTR [rdi+2720], ymm0
	vmovdqu YMMWORD PTR [rdi+2752], ymm0
	vmovdqu YMMWORD PTR [rdi+2784], ymm0
	vmovdqu YMMWORD PTR [rdi+2816], ymm0
	vmovdqu YMMWORD PTR [rdi+2848], ymm0
	vmovdqu YMMWORD PTR [rdi+2880], ymm0
	vmovdqu YMMWORD PTR [rdi+2912], ymm0
	vmovdqu YMMWORD PTR [rdi+2944], ymm0
	vmovdqu YMMWORD PTR [rdi+2976], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+2752]
	vpermq ymm0, ymm0, 212
	vmovdqu ymm1, YMMWORD PTR [rdi+2784]
	vpermq ymm1, ymm1, 212
	vmovdqu ymm2, YMMWORD PTR [rdi+2816]
	vpermq ymm2, ymm2, 212
	vmovdqu ymm3, YMMWORD PTR [rdi+2848]
	vpermq ymm3, ymm3, 212
	vmovdqu ymm4, YMMWORD PTR [rdi+2880]
	vpermq ymm4, ymm4, 212
	vmovdqu ymm5, YMMWORD PTR [rdi+2912]
	vpermq ymm5, ymm5, 212
	vmovdqu ymm6, YMMWORD PTR [rdi+2944]
	vpermq ymm6, ymm6, 212
	vmovdqu ymm7, YMMWORD PTR [rdi+2976]
	vpermq ymm7, ymm7, 212
	xor r15d, r15d
	mov ebx, 385
214:
	sub rbx, 1
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm8, ymm0, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm8, ymm1, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm1, ymm1, ymm8
	vpsubq ymm1, ymm1, ymm9
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm8, ymm2, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm2, ymm2, ymm8
	vpsubq ymm2, ymm2, ymm9
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm8, ymm3, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm3, ymm3, ymm8
	vpsubq ymm3, ymm3, ymm9
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm8, ymm4, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm4, ymm4, ymm8
	vpsubq ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm8, ymm5, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm5, ymm5, ymm8
	vpsubq ymm5, ymm5, ymm9
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm8, ymm6, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm6, ymm6, ymm8
	vpsubq ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm8, ymm7, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm7, ymm7, ymm8
	vpsubq ymm7, ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm14, YMMWORD PTR [rdi+2752]
	vpermq ymm10, ymm0, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3008]
	vpsubq ymm8, ymm0, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2496]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3008], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm0, 192
	vmovdqa ymm0, ymm8
	vmovdqu YMMWORD PTR [rdi+2496], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2784]
	vpermq ymm10, ymm1, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3040]
	vpsubq ymm8, ymm1, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2528]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3040], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm1, 192
	vmovdqa ymm1, ymm8
	vmovdqu YMMWORD PTR [rdi+2528], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm2, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3072]
	vpsubq ymm8, ymm2, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2560]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3072], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm2, 192
	vmovdqa ymm2, ymm8
	vmovdqu YMMWORD PTR [rdi+2560], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2848]
	vpermq ymm10, ymm3, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3104]
	vpsubq ymm8, ymm3, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2592]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3104], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm3, 192
	vmovdqa ymm3, ymm8
	vmovdqu YMMWORD PTR [rdi+2592], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2880]
	vpermq ymm10, ymm4, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3136]
	vpsubq ymm8, ymm4, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2624]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3136], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm4, 192
	vmovdqa ymm4, ymm8
	vmovdqu YMMWORD PTR [rdi+2624], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2912]
	vpermq ymm10, ymm5, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3168]
	vpsubq ymm8, ymm5, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2656]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3168], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm5, 192
	vmovdqa ymm5, ymm8
	vmovdqu YMMWORD PTR [rdi+2656], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2944]
	vpermq ymm10, ymm6, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3200]
	vpsubq ymm8, ymm6, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2688]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3200], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm6, 192
	vmovdqa ymm6, ymm8
	vmovdqu YMMWORD PTR [rdi+2688], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2976]
	vpermq ymm10, ymm7, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3232]
	vpsubq ymm8, ymm7, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2720]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3232], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm7, 192
	vmovdqa ymm7, ymm8
	vmovdqu YMMWORD PTR [rdi+2720], ymm8
	call {vg_p384_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm8, ymm0, 2
	vpermq ymm9, ymm0, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3008]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm0, ymm0, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2752], ymm0
	vmovdqa ymm0, ymm11
	vpermq ymm8, ymm1, 2
	vpermq ymm9, ymm1, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3040]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm1, ymm1, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2784], ymm1
	vmovdqa ymm1, ymm11
	vpermq ymm8, ymm2, 2
	vpermq ymm9, ymm2, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3072]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm2, ymm2, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2816], ymm2
	vmovdqa ymm2, ymm11
	vpermq ymm8, ymm3, 2
	vpermq ymm9, ymm3, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3104]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm3, ymm3, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2848], ymm3
	vmovdqa ymm3, ymm11
	vpermq ymm8, ymm4, 2
	vpermq ymm9, ymm4, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3136]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm4, ymm4, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2880], ymm4
	vmovdqa ymm4, ymm11
	vpermq ymm8, ymm5, 2
	vpermq ymm9, ymm5, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3168]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm5, ymm5, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2912], ymm5
	vmovdqa ymm5, ymm11
	vpermq ymm8, ymm6, 2
	vpermq ymm9, ymm6, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3200]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm6, ymm6, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2944], ymm6
	vmovdqa ymm6, ymm11
	vpermq ymm8, ymm7, 2
	vpermq ymm9, ymm7, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3232]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm7, ymm7, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2976], ymm7
	vmovdqa ymm7, ymm11
	movzx r8d, BYTE PTR [rdi+rbx*1+3568]
	test r8, r8
	je 215f
	mov rax, r8
	shr rax, 7
	xor r9d, r9d
	sub r9, rax
	xor r8, r9
	sub r8, r9
	and r8, 255
	mov rdx, r8
	sub rdx, 1
	shl rdx, 3
	mov rcx, rdx
	shl rdx, 4
	sub rdx, rcx
	add rdx, rdi
	add rdx, 4096
	vmovq xmm10, r9
	vpermq ymm10, ymm10, 81
	vpxor ymm11, ymm11, ymm11
	vmovdqu ymm9, YMMWORD PTR [r10]
	vpblendd ymm9, ymm9, ymm11, 240
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm8, YMMWORD PTR [rdx+24]
	vpermq ymm8, ymm8, 252
	vpblendd ymm0, ymm0, ymm8, 252
	vpand ymm0, ymm0, ymm9
	vpxor ymm0, ymm0, ymm10
	vpsubq ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdx+6]
	vmovdqu ymm8, YMMWORD PTR [rdx+30]
	vpermq ymm8, ymm8, 252
	vpblendd ymm1, ymm1, ymm8, 252
	vpand ymm1, ymm1, ymm9
	vpxor ymm1, ymm1, ymm10
	vpsubq ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdx+12]
	vmovdqu ymm8, YMMWORD PTR [rdx+36]
	vpermq ymm8, ymm8, 252
	vpblendd ymm2, ymm2, ymm8, 252
	vpand ymm2, ymm2, ymm9
	vpxor ymm2, ymm2, ymm10
	vpsubq ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdx+18]
	vmovdqu ymm8, YMMWORD PTR [rdx+42]
	vpermq ymm8, ymm8, 252
	vpblendd ymm3, ymm3, ymm8, 252
	vpand ymm3, ymm3, ymm9
	vpxor ymm3, ymm3, ymm10
	vpsubq ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdx+24]
	vmovdqu ymm8, YMMWORD PTR [rdx+48]
	vpermq ymm8, ymm8, 252
	vpblendd ymm4, ymm4, ymm8, 252
	vpand ymm4, ymm4, ymm9
	vpxor ymm4, ymm4, ymm10
	vpsubq ymm4, ymm4, ymm10
	vmovdqu ymm5, YMMWORD PTR [rdx+30]
	vmovdqu ymm8, YMMWORD PTR [rdx+54]
	vpermq ymm8, ymm8, 252
	vpblendd ymm5, ymm5, ymm8, 252
	vpand ymm5, ymm5, ymm9
	vpxor ymm5, ymm5, ymm10
	vpsubq ymm5, ymm5, ymm10
	vmovdqu ymm6, YMMWORD PTR [rdx+36]
	vmovdqu ymm8, YMMWORD PTR [rdx+60]
	vpermq ymm8, ymm8, 252
	vpblendd ymm6, ymm6, ymm8, 252
	vpand ymm6, ymm6, ymm9
	vpxor ymm6, ymm6, ymm10
	vpsubq ymm6, ymm6, ymm10
	vmovdqu ymm7, YMMWORD PTR [rdx+40]
	vmovdqu ymm8, YMMWORD PTR [rdx+64]
	vpsrlq ymm7, ymm7, 16
	vpsrlq ymm8, ymm8, 16
	vpermq ymm8, ymm8, 252
	vpblendd ymm7, ymm7, ymm8, 252
	vpand ymm7, ymm7, ymm9
	vpxor ymm7, ymm7, ymm10
	vpsubq ymm7, ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm1
	vmovdqu YMMWORD PTR [rdi+2304], ymm2
	vmovdqu YMMWORD PTR [rdi+2336], ymm3
	vmovdqu YMMWORD PTR [rdi+2368], ymm4
	vmovdqu YMMWORD PTR [rdi+2400], ymm5
	vmovdqu YMMWORD PTR [rdi+2432], ymm6
	vmovdqu YMMWORD PTR [rdi+2464], ymm7
	call {vg_p384_add_avx2}
215:
	movzx r8d, WORD PTR [rdi+rbx*2+6400]
	test r8, r8
	je 216f
	mov rax, r8
	shr rax, 15
	xor r9d, r9d
	sub r9, rax
	xor r8, r9
	sub r8, r9
	and r8, 65535
	mov rax, r8
	sub rax, 1
	mov ecx, 96
	mul rcx
	lea rdx, {VG_P384_GTAB}
	add rdx, rax
	vmovq xmm10, r9
	vpermq ymm10, ymm10, 81
	vpxor ymm11, ymm11, ymm11
	vmovdqu ymm9, YMMWORD PTR [r10]
	vpblendd ymm9, ymm9, ymm11, 240
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm8, YMMWORD PTR [rdx+24]
	vpermq ymm8, ymm8, 252
	vpblendd ymm0, ymm0, ymm8, 252
	vpand ymm0, ymm0, ymm9
	vpxor ymm0, ymm0, ymm10
	vpsubq ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdx+6]
	vmovdqu ymm8, YMMWORD PTR [rdx+30]
	vpermq ymm8, ymm8, 252
	vpblendd ymm1, ymm1, ymm8, 252
	vpand ymm1, ymm1, ymm9
	vpxor ymm1, ymm1, ymm10
	vpsubq ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdx+12]
	vmovdqu ymm8, YMMWORD PTR [rdx+36]
	vpermq ymm8, ymm8, 252
	vpblendd ymm2, ymm2, ymm8, 252
	vpand ymm2, ymm2, ymm9
	vpxor ymm2, ymm2, ymm10
	vpsubq ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdx+18]
	vmovdqu ymm8, YMMWORD PTR [rdx+42]
	vpermq ymm8, ymm8, 252
	vpblendd ymm3, ymm3, ymm8, 252
	vpand ymm3, ymm3, ymm9
	vpxor ymm3, ymm3, ymm10
	vpsubq ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdx+24]
	vmovdqu ymm8, YMMWORD PTR [rdx+48]
	vpermq ymm8, ymm8, 252
	vpblendd ymm4, ymm4, ymm8, 252
	vpand ymm4, ymm4, ymm9
	vpxor ymm4, ymm4, ymm10
	vpsubq ymm4, ymm4, ymm10
	vmovdqu ymm5, YMMWORD PTR [rdx+30]
	vmovdqu ymm8, YMMWORD PTR [rdx+54]
	vpermq ymm8, ymm8, 252
	vpblendd ymm5, ymm5, ymm8, 252
	vpand ymm5, ymm5, ymm9
	vpxor ymm5, ymm5, ymm10
	vpsubq ymm5, ymm5, ymm10
	vmovdqu ymm6, YMMWORD PTR [rdx+36]
	vmovdqu ymm8, YMMWORD PTR [rdx+60]
	vpermq ymm8, ymm8, 252
	vpblendd ymm6, ymm6, ymm8, 252
	vpand ymm6, ymm6, ymm9
	vpxor ymm6, ymm6, ymm10
	vpsubq ymm6, ymm6, ymm10
	vmovdqu ymm7, YMMWORD PTR [rdx+40]
	vmovdqu ymm8, YMMWORD PTR [rdx+64]
	vpsrlq ymm7, ymm7, 16
	vpsrlq ymm8, ymm8, 16
	vpermq ymm8, ymm8, 252
	vpblendd ymm7, ymm7, ymm8, 252
	vpand ymm7, ymm7, ymm9
	vpxor ymm7, ymm7, ymm10
	vpsubq ymm7, ymm7, ymm10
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
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm1
	vmovdqu YMMWORD PTR [rdi+2304], ymm2
	vmovdqu YMMWORD PTR [rdi+2336], ymm3
	vmovdqu YMMWORD PTR [rdi+2368], ymm4
	vmovdqu YMMWORD PTR [rdi+2400], ymm5
	vmovdqu YMMWORD PTR [rdi+2432], ymm6
	vmovdqu YMMWORD PTR [rdi+2464], ymm7
	call {vg_p384_add_avx2}
216:
	test rbx, rbx
	jne 214b
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2752]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm0, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm0, ymm0, ymm10, 3
	vpblendd ymm0, ymm0, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2784]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm1, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm1, ymm1, ymm10, 3
	vpblendd ymm1, ymm1, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2816]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm2, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm2, ymm2, ymm10, 3
	vpblendd ymm2, ymm2, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2848]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm3, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm3, ymm3, ymm10, 3
	vpblendd ymm3, ymm3, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2880]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm4, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm4, ymm4, ymm10, 3
	vpblendd ymm4, ymm4, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2912]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm5, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm5, ymm5, ymm10, 3
	vpblendd ymm5, ymm5, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2944]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm6, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm6, ymm6, ymm10, 3
	vpblendd ymm6, ymm6, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2976]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm7, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm7, ymm7, ymm10, 3
	vpblendd ymm7, ymm7, ymm13, 12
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
	movabs rax, -17179869182
	mov QWORD PTR [rdi+928], rax
	movabs rax, 17179869185
	mov QWORD PTR [rdi+936], rax
	movabs rax, -17179869184
	mov QWORD PTR [rdi+944], rax
	movabs rax, 17179869185
	mov QWORD PTR [rdi+952], rax
	mov eax, 2
	mov QWORD PTR [rdi+960], rax
	xor eax, eax
	mov QWORD PTR [rdi+968], rax
	mov r12, rsi
	mov esi, 736
	mov edx, 736
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 784
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 928
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	test rdx, rdx
	je 217f
	jmp 218f
217:
	call {vg_p384_joint_adx}
218:
	call {vg_ecdsa_p384_verify_tail_adx}
	lea rsp, [rsp+88]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-112]
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+112]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ecdsa_p384_verify:
	lea rsp, [rsp-88]
	mov r9, rsp
	add r9, 8
	cmp rdx, 48
	jb 20f
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r9], r10b
	movzx r10d, BYTE PTR [rsi+1]
	mov BYTE PTR [r9+1], r10b
	movzx r10d, BYTE PTR [rsi+2]
	mov BYTE PTR [r9+2], r10b
	movzx r10d, BYTE PTR [rsi+3]
	mov BYTE PTR [r9+3], r10b
	movzx r10d, BYTE PTR [rsi+4]
	mov BYTE PTR [r9+4], r10b
	movzx r10d, BYTE PTR [rsi+5]
	mov BYTE PTR [r9+5], r10b
	movzx r10d, BYTE PTR [rsi+6]
	mov BYTE PTR [r9+6], r10b
	movzx r10d, BYTE PTR [rsi+7]
	mov BYTE PTR [r9+7], r10b
	movzx r10d, BYTE PTR [rsi+8]
	mov BYTE PTR [r9+8], r10b
	movzx r10d, BYTE PTR [rsi+9]
	mov BYTE PTR [r9+9], r10b
	movzx r10d, BYTE PTR [rsi+10]
	mov BYTE PTR [r9+10], r10b
	movzx r10d, BYTE PTR [rsi+11]
	mov BYTE PTR [r9+11], r10b
	movzx r10d, BYTE PTR [rsi+12]
	mov BYTE PTR [r9+12], r10b
	movzx r10d, BYTE PTR [rsi+13]
	mov BYTE PTR [r9+13], r10b
	movzx r10d, BYTE PTR [rsi+14]
	mov BYTE PTR [r9+14], r10b
	movzx r10d, BYTE PTR [rsi+15]
	mov BYTE PTR [r9+15], r10b
	movzx r10d, BYTE PTR [rsi+16]
	mov BYTE PTR [r9+16], r10b
	movzx r10d, BYTE PTR [rsi+17]
	mov BYTE PTR [r9+17], r10b
	movzx r10d, BYTE PTR [rsi+18]
	mov BYTE PTR [r9+18], r10b
	movzx r10d, BYTE PTR [rsi+19]
	mov BYTE PTR [r9+19], r10b
	movzx r10d, BYTE PTR [rsi+20]
	mov BYTE PTR [r9+20], r10b
	movzx r10d, BYTE PTR [rsi+21]
	mov BYTE PTR [r9+21], r10b
	movzx r10d, BYTE PTR [rsi+22]
	mov BYTE PTR [r9+22], r10b
	movzx r10d, BYTE PTR [rsi+23]
	mov BYTE PTR [r9+23], r10b
	movzx r10d, BYTE PTR [rsi+24]
	mov BYTE PTR [r9+24], r10b
	movzx r10d, BYTE PTR [rsi+25]
	mov BYTE PTR [r9+25], r10b
	movzx r10d, BYTE PTR [rsi+26]
	mov BYTE PTR [r9+26], r10b
	movzx r10d, BYTE PTR [rsi+27]
	mov BYTE PTR [r9+27], r10b
	movzx r10d, BYTE PTR [rsi+28]
	mov BYTE PTR [r9+28], r10b
	movzx r10d, BYTE PTR [rsi+29]
	mov BYTE PTR [r9+29], r10b
	movzx r10d, BYTE PTR [rsi+30]
	mov BYTE PTR [r9+30], r10b
	movzx r10d, BYTE PTR [rsi+31]
	mov BYTE PTR [r9+31], r10b
	movzx r10d, BYTE PTR [rsi+32]
	mov BYTE PTR [r9+32], r10b
	movzx r10d, BYTE PTR [rsi+33]
	mov BYTE PTR [r9+33], r10b
	movzx r10d, BYTE PTR [rsi+34]
	mov BYTE PTR [r9+34], r10b
	movzx r10d, BYTE PTR [rsi+35]
	mov BYTE PTR [r9+35], r10b
	movzx r10d, BYTE PTR [rsi+36]
	mov BYTE PTR [r9+36], r10b
	movzx r10d, BYTE PTR [rsi+37]
	mov BYTE PTR [r9+37], r10b
	movzx r10d, BYTE PTR [rsi+38]
	mov BYTE PTR [r9+38], r10b
	movzx r10d, BYTE PTR [rsi+39]
	mov BYTE PTR [r9+39], r10b
	movzx r10d, BYTE PTR [rsi+40]
	mov BYTE PTR [r9+40], r10b
	movzx r10d, BYTE PTR [rsi+41]
	mov BYTE PTR [r9+41], r10b
	movzx r10d, BYTE PTR [rsi+42]
	mov BYTE PTR [r9+42], r10b
	movzx r10d, BYTE PTR [rsi+43]
	mov BYTE PTR [r9+43], r10b
	movzx r10d, BYTE PTR [rsi+44]
	mov BYTE PTR [r9+44], r10b
	movzx r10d, BYTE PTR [rsi+45]
	mov BYTE PTR [r9+45], r10b
	movzx r10d, BYTE PTR [rsi+46]
	mov BYTE PTR [r9+46], r10b
	movzx r10d, BYTE PTR [rsi+47]
	mov BYTE PTR [r9+47], r10b
	jmp 21f
20:
	xor r10d, r10d
	mov BYTE PTR [r9], r10b
	mov BYTE PTR [r9+1], r10b
	mov BYTE PTR [r9+2], r10b
	mov BYTE PTR [r9+3], r10b
	mov BYTE PTR [r9+4], r10b
	mov BYTE PTR [r9+5], r10b
	mov BYTE PTR [r9+6], r10b
	mov BYTE PTR [r9+7], r10b
	mov BYTE PTR [r9+8], r10b
	mov BYTE PTR [r9+9], r10b
	mov BYTE PTR [r9+10], r10b
	mov BYTE PTR [r9+11], r10b
	mov BYTE PTR [r9+12], r10b
	mov BYTE PTR [r9+13], r10b
	mov BYTE PTR [r9+14], r10b
	mov BYTE PTR [r9+15], r10b
	mov BYTE PTR [r9+16], r10b
	mov BYTE PTR [r9+17], r10b
	mov BYTE PTR [r9+18], r10b
	mov BYTE PTR [r9+19], r10b
	mov BYTE PTR [r9+20], r10b
	mov BYTE PTR [r9+21], r10b
	mov BYTE PTR [r9+22], r10b
	mov BYTE PTR [r9+23], r10b
	mov BYTE PTR [r9+24], r10b
	mov BYTE PTR [r9+25], r10b
	mov BYTE PTR [r9+26], r10b
	mov BYTE PTR [r9+27], r10b
	mov BYTE PTR [r9+28], r10b
	mov BYTE PTR [r9+29], r10b
	mov BYTE PTR [r9+30], r10b
	mov BYTE PTR [r9+31], r10b
	mov BYTE PTR [r9+32], r10b
	mov BYTE PTR [r9+33], r10b
	mov BYTE PTR [r9+34], r10b
	mov BYTE PTR [r9+35], r10b
	mov BYTE PTR [r9+36], r10b
	mov BYTE PTR [r9+37], r10b
	mov BYTE PTR [r9+38], r10b
	mov BYTE PTR [r9+39], r10b
	mov BYTE PTR [r9+40], r10b
	mov BYTE PTR [r9+41], r10b
	mov BYTE PTR [r9+42], r10b
	mov BYTE PTR [r9+43], r10b
	mov BYTE PTR [r9+44], r10b
	mov BYTE PTR [r9+45], r10b
	mov BYTE PTR [r9+46], r10b
	mov BYTE PTR [r9+47], r10b
	mov BYTE PTR [r9+48], r10b
	mov BYTE PTR [r9+49], r10b
	mov BYTE PTR [r9+50], r10b
	mov BYTE PTR [r9+51], r10b
	mov BYTE PTR [r9+52], r10b
	mov BYTE PTR [r9+53], r10b
	mov BYTE PTR [r9+54], r10b
	mov BYTE PTR [r9+55], r10b
	mov BYTE PTR [r9+56], r10b
	mov BYTE PTR [r9+57], r10b
	mov BYTE PTR [r9+58], r10b
	mov BYTE PTR [r9+59], r10b
	mov BYTE PTR [r9+60], r10b
	mov BYTE PTR [r9+61], r10b
	mov BYTE PTR [r9+62], r10b
	mov BYTE PTR [r9+63], r10b
	mov BYTE PTR [r9+64], r10b
	mov BYTE PTR [r9+65], r10b
	mov BYTE PTR [r9+66], r10b
	mov BYTE PTR [r9+67], r10b
	mov BYTE PTR [r9+68], r10b
	mov BYTE PTR [r9+69], r10b
	mov BYTE PTR [r9+70], r10b
	mov BYTE PTR [r9+71], r10b
	mov r11, r9
	add r11, 48
	sub r11, rdx
	test rdx, rdx
	je 22f
23:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 23b
22:
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 48
	mov rdx, rdi
	add rdx, 1
	call {vg_p384_setup}
	mov rax, QWORD PTR [r10+40]
	bswap rax
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [r10+32]
	bswap rax
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [r10+24]
	bswap rax
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [r10+16]
	bswap rax
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [r10+8]
	bswap rax
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	mov QWORD PTR [rdi+1544], rax
	call {vg_p384_peer}
	call {vg_p384_check_point}
	mov rdx, QWORD PTR [rdi+1552]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1560]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1568]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1576]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1584]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1592]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1552]
	or rdx, QWORD PTR [rdi+1560]
	or rdx, QWORD PTR [rdi+1568]
	or rdx, QWORD PTR [rdi+1576]
	or rdx, QWORD PTR [rdi+1584]
	or rdx, QWORD PTR [rdi+1592]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+1504]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1512]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1520]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1528]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1536]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1544]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1504]
	or rdx, QWORD PTR [rdi+1512]
	or rdx, QWORD PTR [rdi+1520]
	or rdx, QWORD PTR [rdi+1528]
	or rdx, QWORD PTR [rdi+1536]
	or rdx, QWORD PTR [rdi+1544]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov r12, rsi
	mov esi, 1840
	mov edx, 1504
	mov ecx, 544
	call {vg_p384_mul_mod_n}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+1840]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+1848]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+1856]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+1864]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+1872]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1880]
	mov QWORD PTR [rdi+968], rax
	movabs rax, 7986114184663260229
	mov QWORD PTR [rdi+4048], rax
	movabs rax, -8603390074742768039
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 8257649165167855453
	mov QWORD PTR [rdi+1512], rax
	movabs rax, -7845375356762332948
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 1742953473180835428
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 7658576042069995000
	mov QWORD PTR [rdi+1536], rax
	movabs rax, -9017383750916067680
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r12, rsi
	mov esi, 1984
	mov edx, 1600
	mov ecx, 544
	call {vg_p384_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1936
	mov edx, 1552
	mov ecx, 544
	call {vg_p384_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2032
	mov edx, 1984
	mov ecx, 1456
	call {vg_p384_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 1936
	mov ecx, 1456
	call {vg_p384_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1696
	mov edx, 2032
	mov ecx, 256
	call {vg_p384_mul_mod_n}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 2080
	mov ecx, 256
	call {vg_p384_mul_mod_n}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1696]
	mov r9, QWORD PTR [rdi+1704]
	mov r10, QWORD PTR [rdi+1712]
	mov r11, QWORD PTR [rdi+1720]
	mov r12, QWORD PTR [rdi+1728]
	mov r13, QWORD PTR [rdi+1736]
	xor r14d, r14d
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+6400], rax
	mov QWORD PTR [rdi+6408], rax
	mov QWORD PTR [rdi+6416], rax
	mov QWORD PTR [rdi+6424], rax
	mov QWORD PTR [rdi+6432], rax
	mov QWORD PTR [rdi+6440], rax
	mov QWORD PTR [rdi+6448], rax
	mov QWORD PTR [rdi+6456], rax
	mov QWORD PTR [rdi+6464], rax
	mov QWORD PTR [rdi+6472], rax
	mov QWORD PTR [rdi+6480], rax
	mov QWORD PTR [rdi+6488], rax
	mov QWORD PTR [rdi+6496], rax
	mov QWORD PTR [rdi+6504], rax
	mov QWORD PTR [rdi+6512], rax
	mov QWORD PTR [rdi+6520], rax
	mov QWORD PTR [rdi+6528], rax
	mov QWORD PTR [rdi+6536], rax
	mov QWORD PTR [rdi+6544], rax
	mov QWORD PTR [rdi+6552], rax
	mov QWORD PTR [rdi+6560], rax
	mov QWORD PTR [rdi+6568], rax
	mov QWORD PTR [rdi+6576], rax
	mov QWORD PTR [rdi+6584], rax
	mov QWORD PTR [rdi+6592], rax
	mov QWORD PTR [rdi+6600], rax
	mov QWORD PTR [rdi+6608], rax
	mov QWORD PTR [rdi+6616], rax
	mov QWORD PTR [rdi+6624], rax
	mov QWORD PTR [rdi+6632], rax
	mov QWORD PTR [rdi+6640], rax
	mov QWORD PTR [rdi+6648], rax
	mov QWORD PTR [rdi+6656], rax
	mov QWORD PTR [rdi+6664], rax
	mov QWORD PTR [rdi+6672], rax
	mov QWORD PTR [rdi+6680], rax
	mov QWORD PTR [rdi+6688], rax
	mov QWORD PTR [rdi+6696], rax
	mov QWORD PTR [rdi+6704], rax
	mov QWORD PTR [rdi+6712], rax
	mov QWORD PTR [rdi+6720], rax
	mov QWORD PTR [rdi+6728], rax
	mov QWORD PTR [rdi+6736], rax
	mov QWORD PTR [rdi+6744], rax
	mov QWORD PTR [rdi+6752], rax
	mov QWORD PTR [rdi+6760], rax
	mov QWORD PTR [rdi+6768], rax
	mov QWORD PTR [rdi+6776], rax
	mov QWORD PTR [rdi+6784], rax
	mov QWORD PTR [rdi+6792], rax
	mov QWORD PTR [rdi+6800], rax
	mov QWORD PTR [rdi+6808], rax
	mov QWORD PTR [rdi+6816], rax
	mov QWORD PTR [rdi+6824], rax
	mov QWORD PTR [rdi+6832], rax
	mov QWORD PTR [rdi+6840], rax
	mov QWORD PTR [rdi+6848], rax
	mov QWORD PTR [rdi+6856], rax
	mov QWORD PTR [rdi+6864], rax
	mov QWORD PTR [rdi+6872], rax
	mov QWORD PTR [rdi+6880], rax
	mov QWORD PTR [rdi+6888], rax
	mov QWORD PTR [rdi+6896], rax
	mov QWORD PTR [rdi+6904], rax
	mov QWORD PTR [rdi+6912], rax
	mov QWORD PTR [rdi+6920], rax
	mov QWORD PTR [rdi+6928], rax
	mov QWORD PTR [rdi+6936], rax
	mov QWORD PTR [rdi+6944], rax
	mov QWORD PTR [rdi+6952], rax
	mov QWORD PTR [rdi+6960], rax
	mov QWORD PTR [rdi+6968], rax
	mov QWORD PTR [rdi+6976], rax
	mov QWORD PTR [rdi+6984], rax
	mov QWORD PTR [rdi+6992], rax
	mov QWORD PTR [rdi+7000], rax
	mov QWORD PTR [rdi+7008], rax
	mov QWORD PTR [rdi+7016], rax
	mov QWORD PTR [rdi+7024], rax
	mov QWORD PTR [rdi+7032], rax
	mov QWORD PTR [rdi+7040], rax
	mov QWORD PTR [rdi+7048], rax
	mov QWORD PTR [rdi+7056], rax
	mov QWORD PTR [rdi+7064], rax
	mov QWORD PTR [rdi+7072], rax
	mov QWORD PTR [rdi+7080], rax
	mov QWORD PTR [rdi+7088], rax
	mov QWORD PTR [rdi+7096], rax
	mov QWORD PTR [rdi+7104], rax
	mov QWORD PTR [rdi+7112], rax
	mov QWORD PTR [rdi+7120], rax
	mov QWORD PTR [rdi+7128], rax
	mov QWORD PTR [rdi+7136], rax
	mov QWORD PTR [rdi+7144], rax
	mov QWORD PTR [rdi+7152], rax
	mov QWORD PTR [rdi+7160], rax
	mov QWORD PTR [rdi+7168], rax
24:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 25f
	mov rcx, r8
	and rcx, 511
	cmp rcx, 256
	jb 27f
	sub rcx, 512
27:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	mov WORD PTR [rdi+rbx*2+6400], cx
	shr r8, 9
	mov rax, r9
	shl rax, 55
	or r8, rax
	shr r9, 9
	mov rax, r10
	shl rax, 55
	or r9, rax
	shr r10, 9
	mov rax, r11
	shl rax, 55
	or r10, rax
	shr r11, 9
	mov rax, r12
	shl rax, 55
	or r11, rax
	shr r12, 9
	mov rax, r13
	shl rax, 55
	or r12, rax
	shr r13, 9
	mov rax, r14
	shl rax, 55
	or r13, rax
	shr r14, 9
	add rbx, 9
	jmp 26f
25:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	add rbx, 1
26:
	cmp rbx, 385
	jb 24b
	mov r8, QWORD PTR [rdi+1744]
	mov r9, QWORD PTR [rdi+1752]
	mov r10, QWORD PTR [rdi+1760]
	mov r11, QWORD PTR [rdi+1768]
	mov r12, QWORD PTR [rdi+1776]
	mov r13, QWORD PTR [rdi+1784]
	xor r14d, r14d
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+3568], rax
	mov QWORD PTR [rdi+3576], rax
	mov QWORD PTR [rdi+3584], rax
	mov QWORD PTR [rdi+3592], rax
	mov QWORD PTR [rdi+3600], rax
	mov QWORD PTR [rdi+3608], rax
	mov QWORD PTR [rdi+3616], rax
	mov QWORD PTR [rdi+3624], rax
	mov QWORD PTR [rdi+3632], rax
	mov QWORD PTR [rdi+3640], rax
	mov QWORD PTR [rdi+3648], rax
	mov QWORD PTR [rdi+3656], rax
	mov QWORD PTR [rdi+3664], rax
	mov QWORD PTR [rdi+3672], rax
	mov QWORD PTR [rdi+3680], rax
	mov QWORD PTR [rdi+3688], rax
	mov QWORD PTR [rdi+3696], rax
	mov QWORD PTR [rdi+3704], rax
	mov QWORD PTR [rdi+3712], rax
	mov QWORD PTR [rdi+3720], rax
	mov QWORD PTR [rdi+3728], rax
	mov QWORD PTR [rdi+3736], rax
	mov QWORD PTR [rdi+3744], rax
	mov QWORD PTR [rdi+3752], rax
	mov QWORD PTR [rdi+3760], rax
	mov QWORD PTR [rdi+3768], rax
	mov QWORD PTR [rdi+3776], rax
	mov QWORD PTR [rdi+3784], rax
	mov QWORD PTR [rdi+3792], rax
	mov QWORD PTR [rdi+3800], rax
	mov QWORD PTR [rdi+3808], rax
	mov QWORD PTR [rdi+3816], rax
	mov QWORD PTR [rdi+3824], rax
	mov QWORD PTR [rdi+3832], rax
	mov QWORD PTR [rdi+3840], rax
	mov QWORD PTR [rdi+3848], rax
	mov QWORD PTR [rdi+3856], rax
	mov QWORD PTR [rdi+3864], rax
	mov QWORD PTR [rdi+3872], rax
	mov QWORD PTR [rdi+3880], rax
	mov QWORD PTR [rdi+3888], rax
	mov QWORD PTR [rdi+3896], rax
	mov QWORD PTR [rdi+3904], rax
	mov QWORD PTR [rdi+3912], rax
	mov QWORD PTR [rdi+3920], rax
	mov QWORD PTR [rdi+3928], rax
	mov QWORD PTR [rdi+3936], rax
	mov QWORD PTR [rdi+3944], rax
	mov QWORD PTR [rdi+3952], rax
28:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 29f
	mov rcx, r8
	and rcx, 31
	cmp rcx, 16
	jb 211f
	sub rcx, 32
211:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	mov BYTE PTR [rdi+rbx*1+3568], cl
	shr r8, 5
	mov rax, r9
	shl rax, 59
	or r8, rax
	shr r9, 5
	mov rax, r10
	shl rax, 59
	or r9, rax
	shr r10, 5
	mov rax, r11
	shl rax, 59
	or r10, rax
	shr r11, 5
	mov rax, r12
	shl rax, 59
	or r11, rax
	shr r12, 5
	mov rax, r13
	shl rax, 59
	or r12, rax
	shr r13, 5
	mov rax, r14
	shl rax, 59
	or r13, rax
	shr r14, 5
	add rbx, 5
	jmp 210f
29:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	add rbx, 1
210:
	cmp rbx, 385
	jb 28b
	mov rax, QWORD PTR [rdi+1888]
	mov QWORD PTR [rdi+4096], rax
	mov rax, QWORD PTR [rdi+1896]
	mov QWORD PTR [rdi+4104], rax
	mov rax, QWORD PTR [rdi+1904]
	mov QWORD PTR [rdi+4112], rax
	mov rax, QWORD PTR [rdi+1912]
	mov QWORD PTR [rdi+4120], rax
	mov rax, QWORD PTR [rdi+1920]
	mov QWORD PTR [rdi+4128], rax
	mov rax, QWORD PTR [rdi+1928]
	mov QWORD PTR [rdi+4136], rax
	mov rax, QWORD PTR [rdi+2128]
	mov QWORD PTR [rdi+4144], rax
	mov rax, QWORD PTR [rdi+2136]
	mov QWORD PTR [rdi+4152], rax
	mov rax, QWORD PTR [rdi+2144]
	mov QWORD PTR [rdi+4160], rax
	mov rax, QWORD PTR [rdi+2152]
	mov QWORD PTR [rdi+4168], rax
	mov rax, QWORD PTR [rdi+2160]
	mov QWORD PTR [rdi+4176], rax
	mov rax, QWORD PTR [rdi+2168]
	mov QWORD PTR [rdi+4184], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+4192], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+4200], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+4208], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+4216], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+4224], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+4232], rax
	mov ebx, 1
	mov rcx, QWORD PTR [rdi+1888]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1896]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1904]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1912]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1920]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1928]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+1896]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1904]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1912]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1920]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1928]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov r14, rbp
	mov rcx, QWORD PTR [rdi+1904]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1912]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1920]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1928]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov r15, rbp
	mov rcx, QWORD PTR [rdi+1912]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1920]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1928]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov r8, rbp
	mov rcx, QWORD PTR [rdi+1920]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1928]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov r9, rbp
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+1888]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1896]
	mul rax
	add rax, rbp
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1904]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1912]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1920]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1928]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov ebp, 0
	adc rbp, 0
	mov QWORD PTR [rdi+1168], r13
	mov QWORD PTR [rdi+1176], r14
	mov QWORD PTR [rdi+1184], r15
	mov QWORD PTR [rdi+1192], r8
	mov QWORD PTR [rdi+1200], r9
	mov QWORD PTR [rdi+1208], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rbp
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1168]
	adc r14, QWORD PTR [rdi+1176]
	adc r15, QWORD PTR [rdi+1184]
	adc r10, QWORD PTR [rdi+1192]
	adc r11, QWORD PTR [rdi+1200]
	adc r12, QWORD PTR [rdi+1208]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1168], r13
	mov QWORD PTR [rdi+1176], r14
	mov QWORD PTR [rdi+1184], r15
	mov QWORD PTR [rdi+1192], r10
	mov QWORD PTR [rdi+1200], r11
	mov QWORD PTR [rdi+1208], r12
	mov rcx, QWORD PTR [rdi+2128]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+2136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+2144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+2152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+2160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+2168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+2136]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+2144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+2152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+2160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+2168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov r14, rbp
	mov rcx, QWORD PTR [rdi+2144]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+2152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+2160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+2168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov r15, rbp
	mov rcx, QWORD PTR [rdi+2152]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+2160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+2168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov r8, rbp
	mov rcx, QWORD PTR [rdi+2160]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+2168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov r9, rbp
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+2128]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+2136]
	mul rax
	add rax, rbp
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+2144]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+2152]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+2160]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+2168]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov ebp, 0
	adc rbp, 0
	mov QWORD PTR [rdi+1216], r13
	mov QWORD PTR [rdi+1224], r14
	mov QWORD PTR [rdi+1232], r15
	mov QWORD PTR [rdi+1240], r8
	mov QWORD PTR [rdi+1248], r9
	mov QWORD PTR [rdi+1256], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rbp
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1216]
	adc r14, QWORD PTR [rdi+1224]
	adc r15, QWORD PTR [rdi+1232]
	adc r10, QWORD PTR [rdi+1240]
	adc r11, QWORD PTR [rdi+1248]
	adc r12, QWORD PTR [rdi+1256]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1216], r13
	mov QWORD PTR [rdi+1224], r14
	mov QWORD PTR [rdi+1232], r15
	mov QWORD PTR [rdi+1240], r10
	mov QWORD PTR [rdi+1248], r11
	mov QWORD PTR [rdi+1256], r12
	mov rcx, QWORD PTR [rdi+1216]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+1224]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov r14, rbp
	mov rcx, QWORD PTR [rdi+1232]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov r15, rbp
	mov rcx, QWORD PTR [rdi+1240]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov r8, rbp
	mov rcx, QWORD PTR [rdi+1248]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov r9, rbp
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+1216]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1224]
	mul rax
	add rax, rbp
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1232]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1240]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1248]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1256]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov ebp, 0
	adc rbp, 0
	mov QWORD PTR [rdi+784], r13
	mov QWORD PTR [rdi+792], r14
	mov QWORD PTR [rdi+800], r15
	mov QWORD PTR [rdi+808], r8
	mov QWORD PTR [rdi+816], r9
	mov QWORD PTR [rdi+824], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rbp
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+784]
	adc r14, QWORD PTR [rdi+792]
	adc r15, QWORD PTR [rdi+800]
	adc r10, QWORD PTR [rdi+808]
	adc r11, QWORD PTR [rdi+816]
	adc r12, QWORD PTR [rdi+824]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+784], r13
	mov QWORD PTR [rdi+792], r14
	mov QWORD PTR [rdi+800], r15
	mov QWORD PTR [rdi+808], r10
	mov QWORD PTR [rdi+816], r11
	mov QWORD PTR [rdi+824], r12
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+1888]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1896]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1904]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1912]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+1920]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+1928]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+736], r14
	mov QWORD PTR [rdi+744], r15
	mov QWORD PTR [rdi+752], r8
	mov QWORD PTR [rdi+760], r9
	mov QWORD PTR [rdi+768], r10
	mov QWORD PTR [rdi+776], r11
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	xor r14d, r14d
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
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	xor r14d, r14d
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov rcx, QWORD PTR [rdi+1264]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+1272]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov r14, rbp
	mov rcx, QWORD PTR [rdi+1280]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov r15, rbp
	mov rcx, QWORD PTR [rdi+1288]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov r8, rbp
	mov rcx, QWORD PTR [rdi+1296]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov r9, rbp
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+1264]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1272]
	mul rax
	add rax, rbp
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1280]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1288]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1296]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1304]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov ebp, 0
	adc rbp, 0
	mov QWORD PTR [rdi+1024], r13
	mov QWORD PTR [rdi+1032], r14
	mov QWORD PTR [rdi+1040], r15
	mov QWORD PTR [rdi+1048], r8
	mov QWORD PTR [rdi+1056], r9
	mov QWORD PTR [rdi+1064], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rbp
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1024]
	adc r14, QWORD PTR [rdi+1032]
	adc r15, QWORD PTR [rdi+1040]
	adc r10, QWORD PTR [rdi+1048]
	adc r11, QWORD PTR [rdi+1056]
	adc r12, QWORD PTR [rdi+1064]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1024], r13
	mov QWORD PTR [rdi+1032], r14
	mov QWORD PTR [rdi+1040], r15
	mov QWORD PTR [rdi+1048], r10
	mov QWORD PTR [rdi+1056], r11
	mov QWORD PTR [rdi+1064], r12
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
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
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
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
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1024]
	sbb r9, QWORD PTR [rdi+1032]
	sbb r10, QWORD PTR [rdi+1040]
	sbb r11, QWORD PTR [rdi+1048]
	sbb r12, QWORD PTR [rdi+1056]
	sbb r13, QWORD PTR [rdi+1064]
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
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+1264]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1272]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1280]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1288]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+1296]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+1304]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1312]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1320]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1328]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1336]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1344]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1352]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r15
	mov QWORD PTR [rdi+1088], r8
	mov QWORD PTR [rdi+1096], r9
	mov QWORD PTR [rdi+1104], r10
	mov QWORD PTR [rdi+1112], r11
	mov r8, QWORD PTR [rdi+784]
	mov r9, QWORD PTR [rdi+792]
	mov r10, QWORD PTR [rdi+800]
	mov r11, QWORD PTR [rdi+808]
	mov r12, QWORD PTR [rdi+816]
	mov r13, QWORD PTR [rdi+824]
	xor r14d, r14d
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
	mov r8, QWORD PTR [rdi+784]
	mov r9, QWORD PTR [rdi+792]
	mov r10, QWORD PTR [rdi+800]
	mov r11, QWORD PTR [rdi+808]
	mov r12, QWORD PTR [rdi+816]
	mov r13, QWORD PTR [rdi+824]
	xor r14d, r14d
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
	mov r8, QWORD PTR [rdi+784]
	mov r9, QWORD PTR [rdi+792]
	mov r10, QWORD PTR [rdi+800]
	mov r11, QWORD PTR [rdi+808]
	mov r12, QWORD PTR [rdi+816]
	mov r13, QWORD PTR [rdi+824]
	xor r14d, r14d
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
	mov r8, QWORD PTR [rdi+1072]
	mov r9, QWORD PTR [rdi+1080]
	mov r10, QWORD PTR [rdi+1088]
	mov r11, QWORD PTR [rdi+1096]
	mov r12, QWORD PTR [rdi+1104]
	mov r13, QWORD PTR [rdi+1112]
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
	mov QWORD PTR [rdi+1072], r8
	mov QWORD PTR [rdi+1080], r9
	mov QWORD PTR [rdi+1088], r10
	mov QWORD PTR [rdi+1096], r11
	mov QWORD PTR [rdi+1104], r12
	mov QWORD PTR [rdi+1112], r13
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
212:
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1168], r8
	mov QWORD PTR [rdi+1176], r9
	mov QWORD PTR [rdi+1184], r10
	mov QWORD PTR [rdi+1192], r11
	mov QWORD PTR [rdi+1200], r12
	mov QWORD PTR [rdi+1208], r13
	mov rcx, QWORD PTR [rdi+1168]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+1176]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov r14, rbp
	mov rcx, QWORD PTR [rdi+1184]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov r15, rbp
	mov rcx, QWORD PTR [rdi+1192]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov r8, rbp
	mov rcx, QWORD PTR [rdi+1200]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov r9, rbp
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+1168]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1176]
	mul rax
	add rax, rbp
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1184]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1192]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1200]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1208]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov ebp, 0
	adc rbp, 0
	mov QWORD PTR [rdi+1216], r13
	mov QWORD PTR [rdi+1224], r14
	mov QWORD PTR [rdi+1232], r15
	mov QWORD PTR [rdi+1240], r8
	mov QWORD PTR [rdi+1248], r9
	mov QWORD PTR [rdi+1256], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rbp
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1216]
	adc r14, QWORD PTR [rdi+1224]
	adc r15, QWORD PTR [rdi+1232]
	adc r10, QWORD PTR [rdi+1240]
	adc r11, QWORD PTR [rdi+1248]
	adc r12, QWORD PTR [rdi+1256]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1216], r13
	mov QWORD PTR [rdi+1224], r14
	mov QWORD PTR [rdi+1232], r15
	mov QWORD PTR [rdi+1240], r10
	mov QWORD PTR [rdi+1248], r11
	mov QWORD PTR [rdi+1256], r12
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+832]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+840]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+848]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+856]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+864]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+872]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1168]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1176]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1184]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1192]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1200]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1208]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+832], r14
	mov QWORD PTR [rdi+840], r15
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	mov QWORD PTR [rdi+864], r10
	mov QWORD PTR [rdi+872], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+1024]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1032]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1040]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1048]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+1056]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+1064]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1024], r14
	mov QWORD PTR [rdi+1032], r15
	mov QWORD PTR [rdi+1040], r8
	mov QWORD PTR [rdi+1048], r9
	mov QWORD PTR [rdi+1056], r10
	mov QWORD PTR [rdi+1064], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+736]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+744]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+752]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+760]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+768]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+776]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1216]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov r8, QWORD PTR [rdi+1072]
	mov r9, QWORD PTR [rdi+1080]
	mov r10, QWORD PTR [rdi+1088]
	mov r11, QWORD PTR [rdi+1096]
	mov r12, QWORD PTR [rdi+1104]
	mov r13, QWORD PTR [rdi+1112]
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
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov QWORD PTR [rdi+1376], r10
	mov QWORD PTR [rdi+1384], r11
	mov QWORD PTR [rdi+1392], r12
	mov QWORD PTR [rdi+1400], r13
	mov rcx, QWORD PTR [rdi+1360]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1368]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1376]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1384]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1392]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+1368]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1376]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1384]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1392]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov r14, rbp
	mov rcx, QWORD PTR [rdi+1376]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1384]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1392]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov r15, rbp
	mov rcx, QWORD PTR [rdi+1384]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1392]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov r8, rbp
	mov rcx, QWORD PTR [rdi+1392]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1400]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov r9, rbp
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+1360]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1368]
	mul rax
	add rax, rbp
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1376]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1384]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1392]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1400]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov ebp, 0
	adc rbp, 0
	mov QWORD PTR [rdi+1408], r13
	mov QWORD PTR [rdi+1416], r14
	mov QWORD PTR [rdi+1424], r15
	mov QWORD PTR [rdi+1432], r8
	mov QWORD PTR [rdi+1440], r9
	mov QWORD PTR [rdi+1448], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rbp
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1408]
	adc r14, QWORD PTR [rdi+1416]
	adc r15, QWORD PTR [rdi+1424]
	adc r10, QWORD PTR [rdi+1432]
	adc r11, QWORD PTR [rdi+1440]
	adc r12, QWORD PTR [rdi+1448]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1408], r13
	mov QWORD PTR [rdi+1416], r14
	mov QWORD PTR [rdi+1424], r15
	mov QWORD PTR [rdi+1432], r10
	mov QWORD PTR [rdi+1440], r11
	mov QWORD PTR [rdi+1448], r12
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+1072]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1080]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1088]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1096]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+1104]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+1112]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1264]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1272]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1280]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1288]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1296]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1304]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r15
	mov QWORD PTR [rdi+1088], r8
	mov QWORD PTR [rdi+1096], r9
	mov QWORD PTR [rdi+1104], r10
	mov QWORD PTR [rdi+1112], r11
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	sub r8, QWORD PTR [rdi+1024]
	sbb r9, QWORD PTR [rdi+1032]
	sbb r10, QWORD PTR [rdi+1040]
	sbb r11, QWORD PTR [rdi+1048]
	sbb r12, QWORD PTR [rdi+1056]
	sbb r13, QWORD PTR [rdi+1064]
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
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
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
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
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
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+1360]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+784]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+792]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1368]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+784]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+792]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1376]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+784]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+792]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1384]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+784]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+792]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+1392]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+784]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+792]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+1400]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+784]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+792]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+784], r14
	mov QWORD PTR [rdi+792], r15
	mov QWORD PTR [rdi+800], r8
	mov QWORD PTR [rdi+808], r9
	mov QWORD PTR [rdi+816], r10
	mov QWORD PTR [rdi+824], r11
	mov r8, QWORD PTR [rdi+784]
	mov r9, QWORD PTR [rdi+792]
	mov r10, QWORD PTR [rdi+800]
	mov r11, QWORD PTR [rdi+808]
	mov r12, QWORD PTR [rdi+816]
	mov r13, QWORD PTR [rdi+824]
	sub r8, QWORD PTR [rdi+1072]
	sbb r9, QWORD PTR [rdi+1080]
	sbb r10, QWORD PTR [rdi+1088]
	sbb r11, QWORD PTR [rdi+1096]
	sbb r12, QWORD PTR [rdi+1104]
	sbb r13, QWORD PTR [rdi+1112]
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
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+736]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+752]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+768]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+784]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+800]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+816]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+832]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+848]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+864]
	movdqu XMMWORD PTR [rdx+128], xmm8
	add rbx, 1
	cmp rbx, 8
	jb 212b
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+5248], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+5256], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+5264], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+5272], rax
	mov rax, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+5280], rax
	mov rax, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+5288], rax
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+5296], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+5304], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+5312], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+5320], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+5328], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+5336], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+5344], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+5352], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+5360], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+5368], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+5376], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+5384], rax
	xor ebx, ebx
213:
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+1120], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+1136], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+1152], xmm2
	mov rcx, QWORD PTR [rdi+1120]
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov r13, rbp
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rcx, QWORD PTR [rdi+1128]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov r14, rbp
	mov rcx, QWORD PTR [rdi+1136]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov r15, rbp
	mov rcx, QWORD PTR [rdi+1144]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov r8, rbp
	mov rcx, QWORD PTR [rdi+1152]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov r9, rbp
	mov rax, QWORD PTR [rdi+4056]
	add rax, rax
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+4064]
	adc rax, rax
	mov QWORD PTR [rdi+4064], rax
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	adc r8, r8
	adc r9, r9
	mov ecx, 0
	adc rcx, rcx
	mov rax, QWORD PTR [rdi+1120]
	mul rax
	mov QWORD PTR [rdi+4048], rax
	add rdx, QWORD PTR [rdi+4056]
	mov QWORD PTR [rdi+4056], rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1128]
	mul rax
	add rax, rbp
	adc rdx, 0
	add rax, QWORD PTR [rdi+4064]
	mov QWORD PTR [rdi+4064], rax
	adc r10, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1136]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc r12, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1144]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc r14, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1152]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc r8, rdx
	mov ebp, 0
	adc rbp, 0
	mov rax, QWORD PTR [rdi+1160]
	mul rax
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rcx, rdx
	mov ebp, 0
	adc rbp, 0
	mov QWORD PTR [rdi+1024], r13
	mov QWORD PTR [rdi+1032], r14
	mov QWORD PTR [rdi+1040], r15
	mov QWORD PTR [rdi+1048], r8
	mov QWORD PTR [rdi+1056], r9
	mov QWORD PTR [rdi+1064], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r10, r13
	sbb r11, 0
	sbb r12, 0
	mov r13, rcx
	sbb r13, 0
	mov rcx, r14
	shl rcx, 32
	add rcx, r14
	xor r14d, r14d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r14, 0
	sub r15, rbp
	sbb r10, rdx
	sbb r11, r14
	sbb r12, 0
	sbb r13, 0
	mov r14, rcx
	sbb r14, 0
	mov rcx, r15
	shl rcx, 32
	add rcx, r15
	xor r15d, r15d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r15, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r15
	sbb r13, 0
	sbb r14, 0
	mov r15, rcx
	sbb r15, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	mov r10, rcx
	sbb r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r10, 0
	mov r11, rcx
	sbb r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r10, 0
	sbb r11, 0
	mov r12, rcx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rdi+1024]
	adc r14, QWORD PTR [rdi+1032]
	adc r15, QWORD PTR [rdi+1040]
	adc r10, QWORD PTR [rdi+1048]
	adc r11, QWORD PTR [rdi+1056]
	adc r12, QWORD PTR [rdi+1064]
	adc r8, 0
	sub r13, QWORD PTR [rdi+64]
	sbb r14, QWORD PTR [rdi+72]
	sbb r15, QWORD PTR [rdi+80]
	sbb r10, QWORD PTR [rdi+88]
	sbb r11, QWORD PTR [rdi+96]
	sbb r12, QWORD PTR [rdi+104]
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rbp
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rdi+1024], r13
	mov QWORD PTR [rdi+1032], r14
	mov QWORD PTR [rdi+1040], r15
	mov QWORD PTR [rdi+1048], r10
	mov QWORD PTR [rdi+1056], r11
	mov QWORD PTR [rdi+1064], r12
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+1024]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1032]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1040]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1048]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+1056]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+1064]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1120]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1128]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1136]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1144]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1152]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1160]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r15
	mov QWORD PTR [rdi+1088], r8
	mov QWORD PTR [rdi+1096], r9
	mov QWORD PTR [rdi+1104], r10
	mov QWORD PTR [rdi+1112], r11
	mov rax, rbx
	mov ecx, 96
	mul rcx
	mov rdx, rdi
	add rdx, 5392
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1024]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1040]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1056]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1072]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1088]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1104]
	movdqu XMMWORD PTR [rdx+80], xmm5
	add rbx, 1
	cmp rbx, 8
	jb 213b
	xor eax, eax
	mov QWORD PTR [rdi+736], rax
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], rax
	mov QWORD PTR [rdi+760], rax
	mov QWORD PTR [rdi+768], rax
	mov QWORD PTR [rdi+776], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+784], rax
	mov eax, -1
	mov QWORD PTR [rdi+792], rax
	mov eax, 1
	mov QWORD PTR [rdi+800], rax
	xor eax, eax
	mov QWORD PTR [rdi+808], rax
	mov QWORD PTR [rdi+816], rax
	mov QWORD PTR [rdi+824], rax
	xor eax, eax
	mov QWORD PTR [rdi+832], rax
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], rax
	mov QWORD PTR [rdi+856], rax
	mov QWORD PTR [rdi+864], rax
	mov QWORD PTR [rdi+872], rax
	mov ebx, 385
214:
	sub rbx, 1
	cmp rbx, 384
	je 215f
	call {vg_p384_double_in}
215:
	movzx r8d, BYTE PTR [rdi+rbx*1+3568]
	test r8, r8
	je 216f
	cmp r8, 128
	jb 217f
	mov eax, 256
	sub rax, r8
	mov r8, rax
	mov rax, r8
	sub rax, 1
	shr rax, 1
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1104], xmm5
	movdqu xmm6, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+1120], xmm6
	movdqu xmm7, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+1136], xmm7
	movdqu xmm8, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+1152], xmm8
	mov rax, r8
	sub rax, 1
	mov ecx, 48
	mul rcx
	mov rdx, rdi
	add rdx, 5392
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+6160], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+6176], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+6192], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+6208], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+6224], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+6240], xmm5
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+1072]
	sbb r9, QWORD PTR [rdi+1080]
	sbb r10, QWORD PTR [rdi+1088]
	sbb r11, QWORD PTR [rdi+1096]
	sbb r12, QWORD PTR [rdi+1104]
	sbb r13, QWORD PTR [rdi+1112]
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
	mov QWORD PTR [rdi+1072], r8
	mov QWORD PTR [rdi+1080], r9
	mov QWORD PTR [rdi+1088], r10
	mov QWORD PTR [rdi+1096], r11
	mov QWORD PTR [rdi+1104], r12
	mov QWORD PTR [rdi+1112], r13
	jmp 218f
217:
	mov rax, r8
	sub rax, 1
	shr rax, 1
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1104], xmm5
	movdqu xmm6, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+1120], xmm6
	movdqu xmm7, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+1136], xmm7
	movdqu xmm8, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+1152], xmm8
	mov rax, r8
	sub rax, 1
	mov ecx, 48
	mul rcx
	mov rdx, rdi
	add rdx, 5392
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+6160], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+6176], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+6192], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+6208], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+6224], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+6240], xmm5
218:
	call {vg_p384_jac_add_cached}
216:
	movzx r8d, WORD PTR [rdi+rbx*2+6400]
	test r8, r8
	je 219f
	cmp r8, 256
	jb 220f
	mov eax, 65536
	sub rax, r8
	mov r8, rax
	mov rax, r8
	sub rax, 1
	mov ecx, 96
	mul rcx
	lea rdx, {VG_P384_GTAB}
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1104], xmm5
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
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+1072]
	sbb r9, QWORD PTR [rdi+1080]
	sbb r10, QWORD PTR [rdi+1088]
	sbb r11, QWORD PTR [rdi+1096]
	sbb r12, QWORD PTR [rdi+1104]
	sbb r13, QWORD PTR [rdi+1112]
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
	mov QWORD PTR [rdi+1072], r8
	mov QWORD PTR [rdi+1080], r9
	mov QWORD PTR [rdi+1088], r10
	mov QWORD PTR [rdi+1096], r11
	mov QWORD PTR [rdi+1104], r12
	mov QWORD PTR [rdi+1112], r13
	jmp 221f
220:
	mov rax, r8
	sub rax, 1
	mov ecx, 96
	mul rcx
	lea rdx, {VG_P384_GTAB}
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1104], xmm5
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
221:
	call {vg_p384_jac_add_affine}
219:
	test rbx, rbx
	jne 214b
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	movabs rax, -8589934591
	mov QWORD PTR [rdi+1696], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+1704], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+1712], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+1720], rax
	mov eax, 1
	mov QWORD PTR [rdi+1728], rax
	xor eax, eax
	mov QWORD PTR [rdi+1736], rax
	movabs rax, 2316802901605165427
	mov QWORD PTR [rdi+1456], rax
	movabs rax, -2580967570294927855
	mov QWORD PTR [rdi+1464], rax
	movabs rax, 633002615215383305
	mov QWORD PTR [rdi+1472], rax
	movabs rax, 5499242126189750188
	mov QWORD PTR [rdi+1480], rax
	movabs rax, -4079331617873953950
	mov QWORD PTR [rdi+1488], rax
	mov rax, -1
	mov QWORD PTR [rdi+1496], rax
	movabs rax, 1374695844057110156
	mov QWORD PTR [rdi+112], rax
	movabs rax, -6348401688401979259
	mov QWORD PTR [rdi+120], rax
	movabs rax, 4079331616924160543
	mov QWORD PTR [rdi+128], rax
	xor eax, eax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rdi+1552]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1696]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1704]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1712]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1720]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1728]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1736]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r15, 0
	mov rcx, r8
	shl rcx, 32
	add rcx, r8
	xor r8d, r8d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r8, 0
	sub r9, rbp
	sbb r10, rdx
	sbb r11, r8
	sbb r12, 0
	sbb r13, 0
	sbb rcx, 0
	add r14, rcx
	adc r15, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1560]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1696]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1704]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1712]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1720]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1728]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1736]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	add r15, rbp
	adc r8, 0
	mov rcx, r9
	shl rcx, 32
	add rcx, r9
	xor r9d, r9d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r9, 0
	sub r10, rbp
	sbb r11, rdx
	sbb r12, r9
	sbb r13, 0
	sbb r14, 0
	sbb rcx, 0
	add r15, rcx
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1568]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1696]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1704]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1712]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1720]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1728]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1736]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, r10
	shl rcx, 32
	add rcx, r10
	xor r10d, r10d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r10, 0
	sub r11, rbp
	sbb r12, rdx
	sbb r13, r10
	sbb r14, 0
	sbb r15, 0
	sbb rcx, 0
	add r8, rcx
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1576]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1696]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1704]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1712]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1720]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1728]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1736]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, r11
	shl rcx, 32
	add rcx, r11
	xor r11d, r11d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r11, 0
	sub r12, rbp
	sbb r13, rdx
	sbb r14, r11
	sbb r15, 0
	sbb r8, 0
	sbb rcx, 0
	add r9, rcx
	adc r10, 0
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+1584]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1696]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1704]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1712]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1720]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1728]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1736]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rcx, r12
	shl rcx, 32
	add rcx, r12
	xor r12d, r12d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r12, 0
	sub r13, rbp
	sbb r14, rdx
	sbb r15, r12
	sbb r8, 0
	sbb r9, 0
	sbb rcx, 0
	add r10, rcx
	adc r11, 0
	xor r12d, r12d
	mov rcx, QWORD PTR [rdi+1592]
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+1696]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1704]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r14, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1712]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r15, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1720]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1728]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1736]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	add r11, rbp
	adc r12, 0
	mov rcx, r13
	shl rcx, 32
	add rcx, r13
	xor r13d, r13d
	movabs rax, -4294967295
	mul rcx
	mov rbp, rdx
	mov eax, -1
	mul rcx
	add rbp, rax
	adc rdx, rcx
	adc r13, 0
	sub r14, rbp
	sbb r15, rdx
	sbb r8, r13
	sbb r9, 0
	sbb r10, 0
	sbb rcx, 0
	add r11, rcx
	adc r12, 0
	xor r13d, r13d
	sub r14, QWORD PTR [rdi+64]
	sbb r15, QWORD PTR [rdi+72]
	sbb r8, QWORD PTR [rdi+80]
	sbb r9, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rbp
	adc r9, rax
	adc r10, rax
	adc r11, rax
	mov QWORD PTR [rdi+1696], r14
	mov QWORD PTR [rdi+1704], r15
	mov QWORD PTR [rdi+1712], r8
	mov QWORD PTR [rdi+1720], r9
	mov QWORD PTR [rdi+1728], r10
	mov QWORD PTR [rdi+1736], r11
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1744]
	sbb r9, QWORD PTR [rdi+1752]
	sbb r10, QWORD PTR [rdi+1760]
	sbb r11, QWORD PTR [rdi+1768]
	sbb r12, QWORD PTR [rdi+1776]
	sbb r13, QWORD PTR [rdi+1784]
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
	mov QWORD PTR [rdi+1984], r8
	mov QWORD PTR [rdi+1992], r9
	mov QWORD PTR [rdi+2000], r10
	mov QWORD PTR [rdi+2008], r11
	mov QWORD PTR [rdi+2016], r12
	mov QWORD PTR [rdi+2024], r13
	mov r8, QWORD PTR [rdi+1696]
	mov r9, QWORD PTR [rdi+1704]
	mov r10, QWORD PTR [rdi+1712]
	mov r11, QWORD PTR [rdi+1720]
	mov r12, QWORD PTR [rdi+1728]
	mov r13, QWORD PTR [rdi+1736]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1456]
	adc r9, QWORD PTR [rdi+1464]
	adc r10, QWORD PTR [rdi+1472]
	adc r11, QWORD PTR [rdi+1480]
	adc r12, QWORD PTR [rdi+1488]
	adc r13, QWORD PTR [rdi+1496]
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
	mov QWORD PTR [rdi+1696], r8
	mov QWORD PTR [rdi+1704], r9
	mov QWORD PTR [rdi+1712], r10
	mov QWORD PTR [rdi+1720], r11
	mov QWORD PTR [rdi+1728], r12
	mov QWORD PTR [rdi+1736], r13
	mov r12, rsi
	mov esi, 1744
	mov edx, 1696
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1744]
	sbb r9, QWORD PTR [rdi+1752]
	sbb r10, QWORD PTR [rdi+1760]
	sbb r11, QWORD PTR [rdi+1768]
	sbb r12, QWORD PTR [rdi+1776]
	sbb r13, QWORD PTR [rdi+1784]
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
	mov QWORD PTR [rdi+1888], r8
	mov QWORD PTR [rdi+1896], r9
	mov QWORD PTR [rdi+1904], r10
	mov QWORD PTR [rdi+1912], r11
	mov QWORD PTR [rdi+1920], r12
	mov QWORD PTR [rdi+1928], r13
	mov rdx, QWORD PTR [rdi+1984]
	or rdx, QWORD PTR [rdi+1992]
	or rdx, QWORD PTR [rdi+2000]
	or rdx, QWORD PTR [rdi+2008]
	or rdx, QWORD PTR [rdi+2016]
	or rdx, QWORD PTR [rdi+2024]
	cmp rdx, 1
	sbb rdx, rdx
	mov rbp, rdx
	mov rdx, QWORD PTR [rdi+1552]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1560]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1568]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1576]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1584]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1592]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov r12, rax
	mov rdx, QWORD PTR [rdi+1888]
	or rdx, QWORD PTR [rdi+1896]
	or rdx, QWORD PTR [rdi+1904]
	or rdx, QWORD PTR [rdi+1912]
	or rdx, QWORD PTR [rdi+1920]
	or rdx, QWORD PTR [rdi+1928]
	cmp rdx, 1
	sbb rdx, rdx
	and rdx, r12
	or rdx, rbp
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
	mov rax, QWORD PTR [rdi+2176]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	lea rsp, [rsp+88]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-104]
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+104]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ecdsa_p384_sign_ifma:
	mov rcx, r8
	mov r10, QWORD PTR [r9+32]
	mov r11, QWORD PTR [r9+40]
	push r9
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push r11
	push r10
	push rdi
	push rsi
	push rdx
	push rcx
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	xor eax, eax
	mov QWORD PTR [rsp+320], rax
	xor eax, eax
	mov QWORD PTR [rsp+328], rax
	xor eax, eax
	mov QWORD PTR [rsp+336], rax
	xor eax, eax
	mov QWORD PTR [rsp+344], rax
	xor eax, eax
	mov QWORD PTR [rsp+352], rax
	xor eax, eax
	mov QWORD PTR [rsp+360], rax
	xor eax, eax
	mov QWORD PTR [rsp+368], rax
	xor eax, eax
	mov QWORD PTR [rsp+376], rax
	xor eax, eax
	mov QWORD PTR [rsp+384], rax
	mov rcx, QWORD PTR [rsp+216]
	mov eax, 48
	cmp rcx, rax
	cmovae rcx, rax
	mov rdi, rsp
	add rdi, 368
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
20:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 20b
	mov rsi, rsp
	add rsi, 320
	mov rax, QWORD PTR [rsi+40]
	bswap rax
	mov QWORD PTR [rsp+64], rax
	movabs rdx, -1374695839762142861
	sub rax, rdx
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsi+32]
	bswap rax
	mov QWORD PTR [rsp+72], rax
	movabs rdx, 6348401684107011962
	sbb rax, rdx
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsi+24]
	bswap rax
	mov QWORD PTR [rsp+80], rax
	movabs rdx, -4079331616924160545
	sbb rax, rdx
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsi+16]
	bswap rax
	mov QWORD PTR [rsp+88], rax
	mov rdx, -1
	sbb rax, rdx
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsi+8]
	bswap rax
	mov QWORD PTR [rsp+96], rax
	mov rdx, -1
	sbb rax, rdx
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov QWORD PTR [rsp+104], rax
	mov rdx, -1
	sbb rax, rdx
	mov QWORD PTR [rsp+40], rax
	sbb rdx, rdx
	mov rax, QWORD PTR [rsp+64]
	mov rcx, QWORD PTR [rsp]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+288], rax
	mov rax, QWORD PTR [rsp+72]
	mov rcx, QWORD PTR [rsp+8]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+16]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+272], rax
	mov rax, QWORD PTR [rsp+88]
	mov rcx, QWORD PTR [rsp+24]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+264], rax
	mov rax, QWORD PTR [rsp+96]
	mov rcx, QWORD PTR [rsp+32]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+256], rax
	mov rax, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+40]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+248], rax
	movabs rax, 72340172838076673
	xor ecx, ecx
	mov QWORD PTR [rsp+64], rax
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+72], rax
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+80], rax
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+88], rax
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+96], rax
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+104], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+112], rax
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+120], rax
	mov QWORD PTR [rsp+56], rcx
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rdi+3553], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rdi+3561], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rdi+3569], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rdi+3577], rax
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 97
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 97
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 1
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rdi+3553], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rdi+3561], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rdi+3569], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rdi+3577], rax
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 97
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 97
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov eax, 8
	mov QWORD PTR [rsp+176], rax
21:
	xor eax, eax
	mov QWORD PTR [rsp+128], rax
22:
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, rsp
	add rsi, 64
	mov rdi, rsp
	add rdi, 464
	add rdi, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+216]
	xor r8d, r8d
23:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 23b
	mov rax, QWORD PTR [rsp+128]
	add rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+128], rax
	cmp rax, 48
	jb 22b
	mov rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+200]
	mov rdx, rsp
	add rdx, 320
	mov rcx, rsp
	add rcx, 464
	mov r8, QWORD PTR [rsp+184]
	call {vg_ecdsa_p384_sign_k_ifma}
	mov rcx, QWORD PTR [rsp+176]
	sub rcx, 1
	mov QWORD PTR [rsp+176], rcx
	cmp eax, 1
	sbb rdx, rdx
	and rdx, rcx
	test rdx, rdx
	jne 24f
	xor edx, edx
	jmp 25f
24:
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 1
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 1
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov edx, 1
	test rdx, rdx
25:
	jne 21b
	xor ecx, ecx
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+56], rcx
	mov QWORD PTR [rsp+64], rcx
	mov QWORD PTR [rsp+72], rcx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], rcx
	mov QWORD PTR [rsp+96], rcx
	mov QWORD PTR [rsp+104], rcx
	mov QWORD PTR [rsp+112], rcx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+232], rcx
	mov QWORD PTR [rsp+240], rcx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rcx
	mov QWORD PTR [rsp+264], rcx
	mov QWORD PTR [rsp+272], rcx
	mov QWORD PTR [rsp+280], rcx
	mov QWORD PTR [rsp+288], rcx
	mov QWORD PTR [rsp+296], rcx
	mov QWORD PTR [rsp+304], rcx
	mov QWORD PTR [rsp+312], rcx
	mov QWORD PTR [rsp+320], rcx
	mov QWORD PTR [rsp+328], rcx
	mov QWORD PTR [rsp+336], rcx
	mov QWORD PTR [rsp+344], rcx
	mov QWORD PTR [rsp+352], rcx
	mov QWORD PTR [rsp+360], rcx
	mov QWORD PTR [rsp+368], rcx
	mov QWORD PTR [rsp+376], rcx
	mov QWORD PTR [rsp+384], rcx
	mov QWORD PTR [rsp+392], rcx
	mov QWORD PTR [rsp+400], rcx
	mov QWORD PTR [rsp+408], rcx
	mov QWORD PTR [rsp+416], rcx
	mov QWORD PTR [rsp+424], rcx
	mov QWORD PTR [rsp+432], rcx
	mov QWORD PTR [rsp+440], rcx
	mov QWORD PTR [rsp+448], rcx
	mov QWORD PTR [rsp+456], rcx
	mov QWORD PTR [rsp+464], rcx
	mov QWORD PTR [rsp+472], rcx
	mov QWORD PTR [rsp+480], rcx
	mov QWORD PTR [rsp+488], rcx
	mov QWORD PTR [rsp+496], rcx
	mov QWORD PTR [rsp+504], rcx
	mov QWORD PTR [rsp+512], rcx
	mov QWORD PTR [rsp+520], rcx
	mov QWORD PTR [rsp+528], rcx
	mov QWORD PTR [rsp+536], rcx
	mov QWORD PTR [rsp+544], rcx
	mov QWORD PTR [rsp+552], rcx
	mov QWORD PTR [rsp+560], rcx
	mov QWORD PTR [rsp+568], rcx
	mov QWORD PTR [rsp+576], rcx
	mov QWORD PTR [rsp+584], rcx
	mov QWORD PTR [rsp+592], rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-632]
	vmovdqu YMMWORD PTR [rsp+600], ymm0
	vmovdqu YMMWORD PTR [rsp+568], ymm0
	vmovdqu YMMWORD PTR [rsp+536], ymm0
	vmovdqu YMMWORD PTR [rsp+504], ymm0
	vmovdqu YMMWORD PTR [rsp+472], ymm0
	vmovdqu YMMWORD PTR [rsp+440], ymm0
	vmovdqu YMMWORD PTR [rsp+408], ymm0
	vmovdqu YMMWORD PTR [rsp+376], ymm0
	vmovdqu YMMWORD PTR [rsp+344], ymm0
	vmovdqu YMMWORD PTR [rsp+312], ymm0
	vmovdqu YMMWORD PTR [rsp+280], ymm0
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	vmovdqu YMMWORD PTR [rsp+184], ymm0
	vmovdqu YMMWORD PTR [rsp+152], ymm0
	vmovdqu YMMWORD PTR [rsp+120], ymm0
	vmovdqu YMMWORD PTR [rsp+88], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+632]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ecdsa_p384_sign:
	mov rcx, r8
	mov r10, QWORD PTR [r9+32]
	mov r11, QWORD PTR [r9+40]
	push r9
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push r11
	push r10
	push rdi
	push rsi
	push rdx
	push rcx
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	xor eax, eax
	mov QWORD PTR [rsp+320], rax
	xor eax, eax
	mov QWORD PTR [rsp+328], rax
	xor eax, eax
	mov QWORD PTR [rsp+336], rax
	xor eax, eax
	mov QWORD PTR [rsp+344], rax
	xor eax, eax
	mov QWORD PTR [rsp+352], rax
	xor eax, eax
	mov QWORD PTR [rsp+360], rax
	xor eax, eax
	mov QWORD PTR [rsp+368], rax
	xor eax, eax
	mov QWORD PTR [rsp+376], rax
	xor eax, eax
	mov QWORD PTR [rsp+384], rax
	mov rcx, QWORD PTR [rsp+216]
	mov eax, 48
	cmp rcx, rax
	cmovae rcx, rax
	mov rdi, rsp
	add rdi, 368
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
20:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 20b
	mov rsi, rsp
	add rsi, 320
	mov rax, QWORD PTR [rsi+40]
	bswap rax
	mov QWORD PTR [rsp+64], rax
	movabs rdx, -1374695839762142861
	sub rax, rdx
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsi+32]
	bswap rax
	mov QWORD PTR [rsp+72], rax
	movabs rdx, 6348401684107011962
	sbb rax, rdx
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsi+24]
	bswap rax
	mov QWORD PTR [rsp+80], rax
	movabs rdx, -4079331616924160545
	sbb rax, rdx
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsi+16]
	bswap rax
	mov QWORD PTR [rsp+88], rax
	mov rdx, -1
	sbb rax, rdx
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsi+8]
	bswap rax
	mov QWORD PTR [rsp+96], rax
	mov rdx, -1
	sbb rax, rdx
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov QWORD PTR [rsp+104], rax
	mov rdx, -1
	sbb rax, rdx
	mov QWORD PTR [rsp+40], rax
	sbb rdx, rdx
	mov rax, QWORD PTR [rsp+64]
	mov rcx, QWORD PTR [rsp]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+288], rax
	mov rax, QWORD PTR [rsp+72]
	mov rcx, QWORD PTR [rsp+8]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+16]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+272], rax
	mov rax, QWORD PTR [rsp+88]
	mov rcx, QWORD PTR [rsp+24]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+264], rax
	mov rax, QWORD PTR [rsp+96]
	mov rcx, QWORD PTR [rsp+32]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+256], rax
	mov rax, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+40]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+248], rax
	movabs rax, 72340172838076673
	xor ecx, ecx
	mov QWORD PTR [rsp+64], rax
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+72], rax
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+80], rax
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+88], rax
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+96], rax
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+104], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+112], rax
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+120], rax
	mov QWORD PTR [rsp+56], rcx
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rdi+3553], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rdi+3561], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rdi+3569], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rdi+3577], rax
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 97
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 97
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 1
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rdi+3553], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rdi+3561], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rdi+3569], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rdi+3577], rax
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 97
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 97
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov eax, 8
	mov QWORD PTR [rsp+176], rax
21:
	xor eax, eax
	mov QWORD PTR [rsp+128], rax
22:
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, rsp
	add rsi, 64
	mov rdi, rsp
	add rdi, 464
	add rdi, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+216]
	xor r8d, r8d
23:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 23b
	mov rax, QWORD PTR [rsp+128]
	add rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+128], rax
	cmp rax, 48
	jb 22b
	mov rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+200]
	mov rdx, rsp
	add rdx, 320
	mov rcx, rsp
	add rcx, 464
	mov r8, QWORD PTR [rsp+184]
	call {vg_ecdsa_p384_sign_k}
	mov rcx, QWORD PTR [rsp+176]
	sub rcx, 1
	mov QWORD PTR [rsp+176], rcx
	cmp eax, 1
	sbb rdx, rdx
	and rdx, rcx
	test rdx, rdx
	jne 24f
	xor edx, edx
	jmp 25f
24:
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 1
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 1
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov edx, 1
	test rdx, rdx
25:
	jne 21b
	xor ecx, ecx
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+56], rcx
	mov QWORD PTR [rsp+64], rcx
	mov QWORD PTR [rsp+72], rcx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], rcx
	mov QWORD PTR [rsp+96], rcx
	mov QWORD PTR [rsp+104], rcx
	mov QWORD PTR [rsp+112], rcx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+232], rcx
	mov QWORD PTR [rsp+240], rcx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rcx
	mov QWORD PTR [rsp+264], rcx
	mov QWORD PTR [rsp+272], rcx
	mov QWORD PTR [rsp+280], rcx
	mov QWORD PTR [rsp+288], rcx
	mov QWORD PTR [rsp+296], rcx
	mov QWORD PTR [rsp+304], rcx
	mov QWORD PTR [rsp+312], rcx
	mov QWORD PTR [rsp+320], rcx
	mov QWORD PTR [rsp+328], rcx
	mov QWORD PTR [rsp+336], rcx
	mov QWORD PTR [rsp+344], rcx
	mov QWORD PTR [rsp+352], rcx
	mov QWORD PTR [rsp+360], rcx
	mov QWORD PTR [rsp+368], rcx
	mov QWORD PTR [rsp+376], rcx
	mov QWORD PTR [rsp+384], rcx
	mov QWORD PTR [rsp+392], rcx
	mov QWORD PTR [rsp+400], rcx
	mov QWORD PTR [rsp+408], rcx
	mov QWORD PTR [rsp+416], rcx
	mov QWORD PTR [rsp+424], rcx
	mov QWORD PTR [rsp+432], rcx
	mov QWORD PTR [rsp+440], rcx
	mov QWORD PTR [rsp+448], rcx
	mov QWORD PTR [rsp+456], rcx
	mov QWORD PTR [rsp+464], rcx
	mov QWORD PTR [rsp+472], rcx
	mov QWORD PTR [rsp+480], rcx
	mov QWORD PTR [rsp+488], rcx
	mov QWORD PTR [rsp+496], rcx
	mov QWORD PTR [rsp+504], rcx
	mov QWORD PTR [rsp+512], rcx
	mov QWORD PTR [rsp+520], rcx
	mov QWORD PTR [rsp+528], rcx
	mov QWORD PTR [rsp+536], rcx
	mov QWORD PTR [rsp+544], rcx
	mov QWORD PTR [rsp+552], rcx
	mov QWORD PTR [rsp+560], rcx
	mov QWORD PTR [rsp+568], rcx
	mov QWORD PTR [rsp+576], rcx
	mov QWORD PTR [rsp+584], rcx
	mov QWORD PTR [rsp+592], rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-632]
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+632]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ecdsa_p384_sign_adx:
	mov rcx, r8
	mov r10, QWORD PTR [r9+32]
	mov r11, QWORD PTR [r9+40]
	push r9
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push r11
	push r10
	push rdi
	push rsi
	push rdx
	push rcx
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	xor eax, eax
	mov QWORD PTR [rsp+320], rax
	xor eax, eax
	mov QWORD PTR [rsp+328], rax
	xor eax, eax
	mov QWORD PTR [rsp+336], rax
	xor eax, eax
	mov QWORD PTR [rsp+344], rax
	xor eax, eax
	mov QWORD PTR [rsp+352], rax
	xor eax, eax
	mov QWORD PTR [rsp+360], rax
	xor eax, eax
	mov QWORD PTR [rsp+368], rax
	xor eax, eax
	mov QWORD PTR [rsp+376], rax
	xor eax, eax
	mov QWORD PTR [rsp+384], rax
	mov rcx, QWORD PTR [rsp+216]
	mov eax, 48
	cmp rcx, rax
	cmovae rcx, rax
	mov rdi, rsp
	add rdi, 368
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
20:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 20b
	mov rsi, rsp
	add rsi, 320
	mov rax, QWORD PTR [rsi+40]
	bswap rax
	mov QWORD PTR [rsp+64], rax
	movabs rdx, -1374695839762142861
	sub rax, rdx
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsi+32]
	bswap rax
	mov QWORD PTR [rsp+72], rax
	movabs rdx, 6348401684107011962
	sbb rax, rdx
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsi+24]
	bswap rax
	mov QWORD PTR [rsp+80], rax
	movabs rdx, -4079331616924160545
	sbb rax, rdx
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsi+16]
	bswap rax
	mov QWORD PTR [rsp+88], rax
	mov rdx, -1
	sbb rax, rdx
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsi+8]
	bswap rax
	mov QWORD PTR [rsp+96], rax
	mov rdx, -1
	sbb rax, rdx
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov QWORD PTR [rsp+104], rax
	mov rdx, -1
	sbb rax, rdx
	mov QWORD PTR [rsp+40], rax
	sbb rdx, rdx
	mov rax, QWORD PTR [rsp+64]
	mov rcx, QWORD PTR [rsp]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+288], rax
	mov rax, QWORD PTR [rsp+72]
	mov rcx, QWORD PTR [rsp+8]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+16]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+272], rax
	mov rax, QWORD PTR [rsp+88]
	mov rcx, QWORD PTR [rsp+24]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+264], rax
	mov rax, QWORD PTR [rsp+96]
	mov rcx, QWORD PTR [rsp+32]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+256], rax
	mov rax, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+40]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+248], rax
	movabs rax, 72340172838076673
	xor ecx, ecx
	mov QWORD PTR [rsp+64], rax
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+72], rax
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+80], rax
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+88], rax
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+96], rax
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+104], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+112], rax
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+120], rax
	mov QWORD PTR [rsp+56], rcx
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rdi+3553], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rdi+3561], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rdi+3569], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rdi+3577], rax
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 97
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 97
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 1
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rdi+3553], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rdi+3561], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rdi+3569], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rdi+3577], rax
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 97
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 97
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov eax, 8
	mov QWORD PTR [rsp+176], rax
21:
	xor eax, eax
	mov QWORD PTR [rsp+128], rax
22:
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, rsp
	add rsi, 64
	mov rdi, rsp
	add rdi, 464
	add rdi, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+216]
	xor r8d, r8d
23:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 23b
	mov rax, QWORD PTR [rsp+128]
	add rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+128], rax
	cmp rax, 48
	jb 22b
	mov rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+200]
	mov rdx, rsp
	add rdx, 320
	mov rcx, rsp
	add rcx, 464
	mov r8, QWORD PTR [rsp+184]
	call {vg_ecdsa_p384_sign_k_adx}
	mov rcx, QWORD PTR [rsp+176]
	sub rcx, 1
	mov QWORD PTR [rsp+176], rcx
	cmp eax, 1
	sbb rdx, rdx
	and rdx, rcx
	test rdx, rdx
	jne 24f
	xor edx, edx
	jmp 25f
24:
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 1
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 1
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov edx, 1
	test rdx, rdx
25:
	jne 21b
	xor ecx, ecx
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+56], rcx
	mov QWORD PTR [rsp+64], rcx
	mov QWORD PTR [rsp+72], rcx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], rcx
	mov QWORD PTR [rsp+96], rcx
	mov QWORD PTR [rsp+104], rcx
	mov QWORD PTR [rsp+112], rcx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+232], rcx
	mov QWORD PTR [rsp+240], rcx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rcx
	mov QWORD PTR [rsp+264], rcx
	mov QWORD PTR [rsp+272], rcx
	mov QWORD PTR [rsp+280], rcx
	mov QWORD PTR [rsp+288], rcx
	mov QWORD PTR [rsp+296], rcx
	mov QWORD PTR [rsp+304], rcx
	mov QWORD PTR [rsp+312], rcx
	mov QWORD PTR [rsp+320], rcx
	mov QWORD PTR [rsp+328], rcx
	mov QWORD PTR [rsp+336], rcx
	mov QWORD PTR [rsp+344], rcx
	mov QWORD PTR [rsp+352], rcx
	mov QWORD PTR [rsp+360], rcx
	mov QWORD PTR [rsp+368], rcx
	mov QWORD PTR [rsp+376], rcx
	mov QWORD PTR [rsp+384], rcx
	mov QWORD PTR [rsp+392], rcx
	mov QWORD PTR [rsp+400], rcx
	mov QWORD PTR [rsp+408], rcx
	mov QWORD PTR [rsp+416], rcx
	mov QWORD PTR [rsp+424], rcx
	mov QWORD PTR [rsp+432], rcx
	mov QWORD PTR [rsp+440], rcx
	mov QWORD PTR [rsp+448], rcx
	mov QWORD PTR [rsp+456], rcx
	mov QWORD PTR [rsp+464], rcx
	mov QWORD PTR [rsp+472], rcx
	mov QWORD PTR [rsp+480], rcx
	mov QWORD PTR [rsp+488], rcx
	mov QWORD PTR [rsp+496], rcx
	mov QWORD PTR [rsp+504], rcx
	mov QWORD PTR [rsp+512], rcx
	mov QWORD PTR [rsp+520], rcx
	mov QWORD PTR [rsp+528], rcx
	mov QWORD PTR [rsp+536], rcx
	mov QWORD PTR [rsp+544], rcx
	mov QWORD PTR [rsp+552], rcx
	mov QWORD PTR [rsp+560], rcx
	mov QWORD PTR [rsp+568], rcx
	mov QWORD PTR [rsp+576], rcx
	mov QWORD PTR [rsp+584], rcx
	mov QWORD PTR [rsp+592], rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-632]
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+632]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6
