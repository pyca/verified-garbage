// The functions of `src/ec_p521.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p521_public_key_ifma:
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_p521_setup}
	call {vg_p521_mul_base_ifma}
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1424], rax
	mov eax, 1
	mov QWORD PTR [rdi+4024], rax
	xor eax, eax
	mov QWORD PTR [rdi+2224], rax
	xor eax, eax
	mov QWORD PTR [rdi+2232], rax
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	mov eax, 8388608
	mov QWORD PTR [rdi+2248], rax
	xor eax, eax
	mov QWORD PTR [rdi+2256], rax
	xor eax, eax
	mov QWORD PTR [rdi+2264], rax
	xor eax, eax
	mov QWORD PTR [rdi+2272], rax
	xor eax, eax
	mov QWORD PTR [rdi+2280], rax
	xor eax, eax
	mov QWORD PTR [rdi+2288], rax
	call {vg_inv9}
	call {vg_ec_p521_public_key_out_adx}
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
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

vg_ec_p521_public_key_avx2_adx:
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_p521_setup}
	call {vg_p521_mul_base_avx2}
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1424], rax
	mov eax, 1
	mov QWORD PTR [rdi+4024], rax
	xor eax, eax
	mov QWORD PTR [rdi+2224], rax
	xor eax, eax
	mov QWORD PTR [rdi+2232], rax
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	mov eax, 8388608
	mov QWORD PTR [rdi+2248], rax
	xor eax, eax
	mov QWORD PTR [rdi+2256], rax
	xor eax, eax
	mov QWORD PTR [rdi+2264], rax
	xor eax, eax
	mov QWORD PTR [rdi+2272], rax
	xor eax, eax
	mov QWORD PTR [rdi+2280], rax
	xor eax, eax
	mov QWORD PTR [rdi+2288], rax
	call {vg_inv9}
	call {vg_ec_p521_public_key_out_adx}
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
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

vg_ec_p521_public_key_avx2:
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_p521_setup}
	call {vg_p521_mul_base_avx2_noadx}
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1424], rax
	mov eax, 1
	mov QWORD PTR [rdi+4024], rax
	xor eax, eax
	mov QWORD PTR [rdi+2224], rax
	xor eax, eax
	mov QWORD PTR [rdi+2232], rax
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	mov eax, 8388608
	mov QWORD PTR [rdi+2248], rax
	xor eax, eax
	mov QWORD PTR [rdi+2256], rax
	xor eax, eax
	mov QWORD PTR [rdi+2264], rax
	xor eax, eax
	mov QWORD PTR [rdi+2272], rax
	xor eax, eax
	mov QWORD PTR [rdi+2280], rax
	xor eax, eax
	mov QWORD PTR [rdi+2288], rax
	call {vg_inv9}
	mov r12, rsi
	mov esi, 2512
	mov edx, 1072
	mov ecx, 2152
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2584
	mov edx, 2512
	mov ecx, 352
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2800
	mov edx, 1144
	mov ecx, 2152
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 3160
	mov edx, 2800
	mov ecx, 352
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+2368]
	sub rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2376]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2384]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2392]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2400]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2408]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2416]
	sbb rdx, QWORD PTR [rdi+184]
	mov rdx, QWORD PTR [rdi+2424]
	sbb rdx, QWORD PTR [rdi+192]
	mov rdx, QWORD PTR [rdi+2432]
	sbb rdx, QWORD PTR [rdi+200]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+2368]
	or rdx, QWORD PTR [rdi+2376]
	or rdx, QWORD PTR [rdi+2384]
	or rdx, QWORD PTR [rdi+2392]
	or rdx, QWORD PTR [rdi+2400]
	or rdx, QWORD PTR [rdi+2408]
	or rdx, QWORD PTR [rdi+2416]
	or rdx, QWORD PTR [rdi+2424]
	or rdx, QWORD PTR [rdi+2432]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov rdx, QWORD PTR [rdi+1216]
	or rdx, QWORD PTR [rdi+1224]
	or rdx, QWORD PTR [rdi+1232]
	or rdx, QWORD PTR [rdi+1240]
	or rdx, QWORD PTR [rdi+1248]
	or rdx, QWORD PTR [rdi+1256]
	or rdx, QWORD PTR [rdi+1264]
	or rdx, QWORD PTR [rdi+1272]
	or rdx, QWORD PTR [rdi+1280]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov rcx, QWORD PTR [rdi+3232]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+2584]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+59], rax
	mov rax, QWORD PTR [rdi+2592]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+51], rax
	mov rax, QWORD PTR [rdi+2600]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+43], rax
	mov rax, QWORD PTR [rdi+2608]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+35], rax
	mov rax, QWORD PTR [rdi+2616]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+27], rax
	mov rax, QWORD PTR [rdi+2624]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+19], rax
	mov rax, QWORD PTR [rdi+2632]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+11], rax
	mov rax, QWORD PTR [rdi+2640]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+3], rax
	mov rax, QWORD PTR [rdi+2648]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsi+1], dl
	mov rdx, rax
	mov BYTE PTR [rsi+2], dl
	mov rax, QWORD PTR [rdi+3160]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+125], rax
	mov rax, QWORD PTR [rdi+3168]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+117], rax
	mov rax, QWORD PTR [rdi+3176]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+109], rax
	mov rax, QWORD PTR [rdi+3184]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+101], rax
	mov rax, QWORD PTR [rdi+3192]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+93], rax
	mov rax, QWORD PTR [rdi+3200]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+85], rax
	mov rax, QWORD PTR [rdi+3208]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+77], rax
	mov rax, QWORD PTR [rdi+3216]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+69], rax
	mov rax, QWORD PTR [rdi+3224]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsi+67], dl
	mov rdx, rax
	mov BYTE PTR [rsi+68], dl
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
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

vg_ec_p521_public_key:
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_p521_setup}
	call {vg_p521_mul_base}
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1424], rax
	mov eax, 1
	mov QWORD PTR [rdi+4024], rax
	xor eax, eax
	mov QWORD PTR [rdi+2224], rax
	xor eax, eax
	mov QWORD PTR [rdi+2232], rax
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	mov eax, 8388608
	mov QWORD PTR [rdi+2248], rax
	xor eax, eax
	mov QWORD PTR [rdi+2256], rax
	xor eax, eax
	mov QWORD PTR [rdi+2264], rax
	xor eax, eax
	mov QWORD PTR [rdi+2272], rax
	xor eax, eax
	mov QWORD PTR [rdi+2280], rax
	xor eax, eax
	mov QWORD PTR [rdi+2288], rax
	call {vg_inv9}
	mov r12, rsi
	mov esi, 2512
	mov edx, 1072
	mov ecx, 2152
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2584
	mov edx, 2512
	mov ecx, 352
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2800
	mov edx, 1144
	mov ecx, 2152
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 3160
	mov edx, 2800
	mov ecx, 352
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rdx, QWORD PTR [rdi+2368]
	sub rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2376]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2384]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2392]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2400]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2408]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2416]
	sbb rdx, QWORD PTR [rdi+184]
	mov rdx, QWORD PTR [rdi+2424]
	sbb rdx, QWORD PTR [rdi+192]
	mov rdx, QWORD PTR [rdi+2432]
	sbb rdx, QWORD PTR [rdi+200]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+2368]
	or rdx, QWORD PTR [rdi+2376]
	or rdx, QWORD PTR [rdi+2384]
	or rdx, QWORD PTR [rdi+2392]
	or rdx, QWORD PTR [rdi+2400]
	or rdx, QWORD PTR [rdi+2408]
	or rdx, QWORD PTR [rdi+2416]
	or rdx, QWORD PTR [rdi+2424]
	or rdx, QWORD PTR [rdi+2432]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov rdx, QWORD PTR [rdi+1216]
	or rdx, QWORD PTR [rdi+1224]
	or rdx, QWORD PTR [rdi+1232]
	or rdx, QWORD PTR [rdi+1240]
	or rdx, QWORD PTR [rdi+1248]
	or rdx, QWORD PTR [rdi+1256]
	or rdx, QWORD PTR [rdi+1264]
	or rdx, QWORD PTR [rdi+1272]
	or rdx, QWORD PTR [rdi+1280]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+3232]
	and rax, rdx
	mov QWORD PTR [rdi+3232], rax
	mov rcx, QWORD PTR [rdi+3232]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+2584]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+59], rax
	mov rax, QWORD PTR [rdi+2592]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+51], rax
	mov rax, QWORD PTR [rdi+2600]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+43], rax
	mov rax, QWORD PTR [rdi+2608]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+35], rax
	mov rax, QWORD PTR [rdi+2616]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+27], rax
	mov rax, QWORD PTR [rdi+2624]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+19], rax
	mov rax, QWORD PTR [rdi+2632]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+11], rax
	mov rax, QWORD PTR [rdi+2640]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+3], rax
	mov rax, QWORD PTR [rdi+2648]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsi+1], dl
	mov rdx, rax
	mov BYTE PTR [rsi+2], dl
	mov rax, QWORD PTR [rdi+3160]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+125], rax
	mov rax, QWORD PTR [rdi+3168]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+117], rax
	mov rax, QWORD PTR [rdi+3176]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+109], rax
	mov rax, QWORD PTR [rdi+3184]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+101], rax
	mov rax, QWORD PTR [rdi+3192]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+93], rax
	mov rax, QWORD PTR [rdi+3200]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+85], rax
	mov rax, QWORD PTR [rdi+3208]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+77], rax
	mov rax, QWORD PTR [rdi+3216]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+69], rax
	mov rax, QWORD PTR [rdi+3224]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsi+67], dl
	mov rdx, rax
	mov BYTE PTR [rsi+68], dl
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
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
