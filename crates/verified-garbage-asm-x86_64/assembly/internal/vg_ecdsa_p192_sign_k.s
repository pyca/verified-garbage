// The functions of `src/internal/vg_ecdsa_p192_sign_k.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p192_sign_k:
	call {vg_p192_setup}
	call {vg_p192_bits_p}
	call {vg_p192_bits_n}
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+512], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+520], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+528], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi+352]
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+360]
	mov QWORD PTR [rdi+552], rax
	mov rax, QWORD PTR [rdi+368]
	mov QWORD PTR [rdi+560], rax
	mov rax, QWORD PTR [rdi+376]
	mov QWORD PTR [rdi+568], rax
	movq xmm0, rbx
	movq xmm1, rbp
	movq xmm2, r12
	movq xmm3, r13
	movq xmm4, r14
	movq xmm5, r15
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+1056]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1504], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1505], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1506], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1507], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1508], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1509], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1510], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1511], dl
	add rbx, 1
	cmp rbx, 32
	jne 20b
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [rdi+1016], rax
	mov rax, QWORD PTR [rdi+544]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+552]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+560]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+568]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+160]
	mov QWORD PTR [rdi+512], rax
	mov rax, QWORD PTR [rdi+168]
	mov QWORD PTR [rdi+520], rax
	mov rax, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+528], rax
	mov rax, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [rdi+552], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+560], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+568], rax
	mov rax, QWORD PTR [rdi+160]
	mov QWORD PTR [rdi+576], rax
	mov rax, QWORD PTR [rdi+168]
	mov QWORD PTR [rdi+584], rax
	mov rax, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+592], rax
	mov rax, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+600], rax
	movabs rax, 6582798449446622100
	mov QWORD PTR [rdi+1024], rax
	movabs rax, -8941764689320492195
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 6306562397672194216
	mov QWORD PTR [rdi+1040], rax
	xor eax, eax
	mov QWORD PTR [rdi+1048], rax
	mov ebx, 256
21:
	sub rbx, 1
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+544]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+552]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+560]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+568]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+576]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+584]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+592]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+600]
	mov QWORD PTR [rdi+792], rax
	call {vg_p192_add_complete}
	mov rax, QWORD PTR [rdi+608]
	mov QWORD PTR [rdi+512], rax
	mov rax, QWORD PTR [rdi+616]
	mov QWORD PTR [rdi+520], rax
	mov rax, QWORD PTR [rdi+624]
	mov QWORD PTR [rdi+528], rax
	mov rax, QWORD PTR [rdi+632]
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [rdi+552], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [rdi+560], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [rdi+568], rax
	mov rax, QWORD PTR [rdi+672]
	mov QWORD PTR [rdi+576], rax
	mov rax, QWORD PTR [rdi+680]
	mov QWORD PTR [rdi+584], rax
	mov rax, QWORD PTR [rdi+688]
	mov QWORD PTR [rdi+592], rax
	mov rax, QWORD PTR [rdi+696]
	mov QWORD PTR [rdi+600], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+792], rax
	call {vg_p192_add_complete}
	movzx eax, BYTE PTR [rdi+rbx*1+1504]
	xor ecx, ecx
	sub rcx, rax
	mov rax, QWORD PTR [rdi+512]
	mov rdx, QWORD PTR [rdi+608]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+512], rax
	mov rax, QWORD PTR [rdi+520]
	mov rdx, QWORD PTR [rdi+616]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+520], rax
	mov rax, QWORD PTR [rdi+528]
	mov rdx, QWORD PTR [rdi+624]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+528], rax
	mov rax, QWORD PTR [rdi+536]
	mov rdx, QWORD PTR [rdi+632]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+536], rax
	mov rax, QWORD PTR [rdi+544]
	mov rdx, QWORD PTR [rdi+640]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rdi+552]
	mov rdx, QWORD PTR [rdi+648]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+552], rax
	mov rax, QWORD PTR [rdi+560]
	mov rdx, QWORD PTR [rdi+656]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+560], rax
	mov rax, QWORD PTR [rdi+568]
	mov rdx, QWORD PTR [rdi+664]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+568], rax
	mov rax, QWORD PTR [rdi+576]
	mov rdx, QWORD PTR [rdi+672]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+576], rax
	mov rax, QWORD PTR [rdi+584]
	mov rdx, QWORD PTR [rdi+680]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+584], rax
	mov rax, QWORD PTR [rdi+592]
	mov rdx, QWORD PTR [rdi+688]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+592], rax
	mov rax, QWORD PTR [rdi+600]
	mov rdx, QWORD PTR [rdi+696]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+600], rax
	test rbx, rbx
	jne 21b
	movq rbx, xmm0
	movq rbp, xmm1
	movq r12, xmm2
	movq r13, xmm3
	movq r14, xmm4
	movq r15, xmm5
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+608], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+616], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+576]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+584]
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+592]
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+600]
	mov QWORD PTR [rdi+664], rax
	mov eax, 1
	mov QWORD PTR [rdi+128], rax
	movabs rax, 2251799813685248
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 3377699720527872
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 2251799813685248
	mov QWORD PTR [rdi+1040], rax
	xor eax, eax
	mov QWORD PTR [rdi+1048], rax
	call {vg_inv4}
	call {vg_p192_affine_x}
	mov r8, QWORD PTR [rdi+1184]
	mov r9, QWORD PTR [rdi+1192]
	mov r10, QWORD PTR [rdi+1200]
	mov r11, QWORD PTR [rdi+1208]
	xor r12d, r12d
	add r8, QWORD PTR [rdi+160]
	adc r9, QWORD PTR [rdi+168]
	adc r10, QWORD PTR [rdi+176]
	adc r11, QWORD PTR [rdi+184]
	adc r12, 0
	mov rax, r8
	sub rax, QWORD PTR [rdi+96]
	mov rcx, r9
	sbb rcx, QWORD PTR [rdi+104]
	mov rdx, r10
	sbb rdx, QWORD PTR [rdi+112]
	mov rbp, r11
	sbb rbp, QWORD PTR [rdi+120]
	sbb r12, 0
	cmovae r8, rax
	cmovae r9, rcx
	cmovae r10, rdx
	cmovae r11, rbp
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov r14, 1056
	mov r15, 384
	call {vg_p192_mul_n}
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov rdx, QWORD PTR [rdi+1088]
	sub rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1096]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1104]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1112]
	sbb rdx, QWORD PTR [rdi+120]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1088]
	or rdx, QWORD PTR [rdi+1096]
	or rdx, QWORD PTR [rdi+1104]
	or rdx, QWORD PTR [rdi+1112]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rdx, QWORD PTR [rdi+1056]
	sub rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1064]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1072]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1080]
	sbb rdx, QWORD PTR [rdi+120]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1056]
	or rdx, QWORD PTR [rdi+1064]
	or rdx, QWORD PTR [rdi+1072]
	or rdx, QWORD PTR [rdi+1080]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rdx, QWORD PTR [rdi+1216]
	or rdx, QWORD PTR [rdi+1224]
	or rdx, QWORD PTR [rdi+1232]
	or rdx, QWORD PTR [rdi+1240]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+608], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+616], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+664], rax
	movabs rax, -8636089860813500625
	mov QWORD PTR [rdi+128], rax
	movabs rax, -6681966944811617319
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 3713995993262972888
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 7140275178374121500
	mov QWORD PTR [rdi+1040], rax
	xor eax, eax
	mov QWORD PTR [rdi+1048], rax
	call {vg_inv4}
	mov r14, 1216
	mov r15, 384
	call {vg_p192_mul_n}
	mov QWORD PTR [rdi+1280], r12
	mov QWORD PTR [rdi+1288], r13
	mov QWORD PTR [rdi+1296], r8
	mov QWORD PTR [rdi+1304], r9
	mov r14, 1088
	mov r15, 384
	call {vg_p192_mul_n}
	mov QWORD PTR [rdi+1312], r12
	mov QWORD PTR [rdi+1320], r13
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov r14, 1120
	mov r15, 384
	call {vg_p192_mul_n}
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov r14, 1280
	mov r15, 1312
	call {vg_p192_mul_n}
	mov QWORD PTR [rdi+1376], r12
	mov QWORD PTR [rdi+1384], r13
	mov QWORD PTR [rdi+1392], r8
	mov QWORD PTR [rdi+1400], r9
	mov r8, QWORD PTR [rdi+1376]
	mov r9, QWORD PTR [rdi+1384]
	mov r10, QWORD PTR [rdi+1392]
	mov r11, QWORD PTR [rdi+1400]
	xor r12d, r12d
	add r8, QWORD PTR [rdi+1344]
	adc r9, QWORD PTR [rdi+1352]
	adc r10, QWORD PTR [rdi+1360]
	adc r11, QWORD PTR [rdi+1368]
	adc r12, 0
	mov rax, r8
	sub rax, QWORD PTR [rdi+96]
	mov rcx, r9
	sbb rcx, QWORD PTR [rdi+104]
	mov rdx, r10
	sbb rdx, QWORD PTR [rdi+112]
	mov rbp, r11
	sbb rbp, QWORD PTR [rdi+120]
	sbb r12, 0
	cmovae r8, rax
	cmovae r9, rcx
	cmovae r10, rdx
	cmovae r11, rbp
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
	mov r14, 992
	mov r15, 1376
	call {vg_p192_mul_n}
	mov QWORD PTR [rdi+1408], r12
	mov QWORD PTR [rdi+1416], r13
	mov QWORD PTR [rdi+1424], r8
	mov QWORD PTR [rdi+1432], r9
	mov r14, 1408
	mov r15, 192
	call {vg_p192_mul_n}
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r8
	mov QWORD PTR [rdi+1464], r9
	mov rdx, QWORD PTR [rdi+1440]
	or rdx, QWORD PTR [rdi+1448]
	or rdx, QWORD PTR [rdi+1456]
	or rdx, QWORD PTR [rdi+1464]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rcx, QWORD PTR [rdi+1472]
	mov rax, QWORD PTR [rdi+1216]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1224]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1232]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+1240]
	and rax, rcx
	mov rax, QWORD PTR [rdi+1440]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+1448]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1456]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1464]
	and rax, rcx
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.p2align 6
