// The functions of `src/ecdsa_brainpoolp256r1.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp256r1_verify:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 88
	.cfi_def_cfa_offset 104
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 104
	mov r9, rsp
	add r9, 8
	cmp rdx, 32
	jb 20f
	mov r11, r9
	mov edx, 32
22:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 22b
	jmp 21f
20:
	xor r10d, r10d
	mov r11d, 72
23:
	sub r11, 1
	mov BYTE PTR [r9+r11*1], r10b
	jne 23b
	mov r11, r9
	add r11, 32
	sub r11, rdx
	test rdx, rdx
	je 24f
25:
	movzx r10d, BYTE PTR [rsi]
	mov BYTE PTR [r11], r10b
	add rsi, 1
	add r11, 1
	sub rdx, 1
	jne 25b
24:
21:
	mov rsi, r9
	mov rdx, rcx
	mov rcx, r8
	mov r8, rcx
	mov r9, rdi
	mov rcx, rdx
	mov r10, rdx
	add r10, 32
	mov rdx, rdi
	add rdx, 1
	call {vg_brainpoolp256r1_setup}
	mov rax, QWORD PTR [r10+24]
	bswap rax
	mov QWORD PTR [rdi+1024], rax
	mov rax, QWORD PTR [r10+16]
	bswap rax
	mov QWORD PTR [rdi+1032], rax
	mov rax, QWORD PTR [r10+8]
	bswap rax
	mov QWORD PTR [rdi+1040], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	mov QWORD PTR [rdi+1048], rax
	call {vg_brainpoolp256r1_peer}
	call {vg_brainpoolp256r1_check_point}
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
	mov rdx, QWORD PTR [rdi+1024]
	sub rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1032]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1040]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1048]
	sbb rdx, QWORD PTR [rdi+120]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1024]
	or rdx, QWORD PTR [rdi+1032]
	or rdx, QWORD PTR [rdi+1040]
	or rdx, QWORD PTR [rdi+1048]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov r14, 1024
	mov r15, 384
	call {vg_brainpoolp256r1_mul_n}
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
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
	movabs rax, -288302128752750871
	mov QWORD PTR [rdi+128], rax
	movabs rax, -3696441421637789492
	mov QWORD PTR [rdi+1024], rax
	movabs rax, -3879777635803225214
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 137698852385229165
	mov QWORD PTR [rdi+1040], rax
	movabs rax, 1064853867851369304
	mov QWORD PTR [rdi+1048], rax
	call {vg_inv4}
	mov r14, 1088
	mov r15, 384
	call {vg_brainpoolp256r1_mul_n}
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov r14, 1056
	mov r15, 384
	call {vg_brainpoolp256r1_mul_n}
	mov QWORD PTR [rdi+1312], r12
	mov QWORD PTR [rdi+1320], r13
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov r14, 1344
	mov r15, 992
	call {vg_brainpoolp256r1_mul_n}
	mov QWORD PTR [rdi+1376], r12
	mov QWORD PTR [rdi+1384], r13
	mov QWORD PTR [rdi+1392], r8
	mov QWORD PTR [rdi+1400], r9
	mov r14, 1312
	mov r15, 992
	call {vg_brainpoolp256r1_mul_n}
	mov QWORD PTR [rdi+1408], r12
	mov QWORD PTR [rdi+1416], r13
	mov QWORD PTR [rdi+1424], r8
	mov QWORD PTR [rdi+1432], r9
	mov r14, 1376
	mov r15, 192
	call {vg_brainpoolp256r1_mul_n}
	mov QWORD PTR [rdi+1152], r12
	mov QWORD PTR [rdi+1160], r13
	mov QWORD PTR [rdi+1168], r8
	mov QWORD PTR [rdi+1176], r9
	mov r14, 1408
	mov r15, 192
	call {vg_brainpoolp256r1_mul_n}
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r8
	mov QWORD PTR [rdi+1208], r9
	movabs rax, 4030995164449985708
	mov QWORD PTR [rdi+2336], rax
	movabs rax, 4171250995592899716
	mov QWORD PTR [rdi+2344], rax
	movabs rax, -2248146447105115833
	mov QWORD PTR [rdi+2352], rax
	movabs rax, 3099131930659564321
	mov QWORD PTR [rdi+2360], rax
	xor eax, eax
	mov QWORD PTR [rdi+2368], rax
	mov r8, QWORD PTR [rdi+2336]
	add r8, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+2336], r8
	mov r8, QWORD PTR [rdi+2344]
	adc r8, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+2344], r8
	mov r8, QWORD PTR [rdi+2352]
	adc r8, QWORD PTR [rdi+1168]
	mov QWORD PTR [rdi+2352], r8
	mov r8, QWORD PTR [rdi+2360]
	adc r8, QWORD PTR [rdi+1176]
	mov QWORD PTR [rdi+2360], r8
	mov r8, QWORD PTR [rdi+2368]
	adc r8, 0
	mov QWORD PTR [rdi+2368], r8
	xor ebx, ebx
26:
	movzx eax, BYTE PTR [rdi+rbx*1+2336]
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
	cmp rbx, 40
	jne 26b
	call {vg_brainpoolp256r1_comb_g}
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+544]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+552]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+560]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+568]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+576]
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+584]
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+592]
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+600]
	mov QWORD PTR [rdi+1272], rax
	xor eax, eax
	mov QWORD PTR [rdi+512], rax
	mov QWORD PTR [rdi+520], rax
	mov QWORD PTR [rdi+528], rax
	mov QWORD PTR [rdi+536], rax
	movabs rax, -2311270323689771895
	mov QWORD PTR [rdi+544], rax
	movabs rax, -7943213001558335529
	mov QWORD PTR [rdi+552], rax
	movabs rax, -4496292894210231667
	mov QWORD PTR [rdi+560], rax
	movabs rax, 6198263861319128643
	mov QWORD PTR [rdi+568], rax
	xor eax, eax
	mov QWORD PTR [rdi+576], rax
	mov QWORD PTR [rdi+584], rax
	mov QWORD PTR [rdi+592], rax
	mov QWORD PTR [rdi+600], rax
	movabs rax, -8608480567731124088
	mov QWORD PTR [rdi+2336], rax
	mov QWORD PTR [rdi+2344], rax
	mov QWORD PTR [rdi+2352], rax
	mov QWORD PTR [rdi+2360], rax
	mov eax, 8
	mov QWORD PTR [rdi+2368], rax
	mov r8, QWORD PTR [rdi+2336]
	add r8, QWORD PTR [rdi+1184]
	mov QWORD PTR [rdi+2336], r8
	mov r8, QWORD PTR [rdi+2344]
	adc r8, QWORD PTR [rdi+1192]
	mov QWORD PTR [rdi+2344], r8
	mov r8, QWORD PTR [rdi+2352]
	adc r8, QWORD PTR [rdi+1200]
	mov QWORD PTR [rdi+2352], r8
	mov r8, QWORD PTR [rdi+2360]
	adc r8, QWORD PTR [rdi+1208]
	mov QWORD PTR [rdi+2360], r8
	mov r8, QWORD PTR [rdi+2368]
	adc r8, 0
	mov QWORD PTR [rdi+2368], r8
	xor ebx, ebx
27:
	movzx eax, BYTE PTR [rdi+rbx*1+2336]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2400], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2401], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2402], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2403], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2404], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2405], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2406], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2407], dl
	add rbx, 1
	cmp rbx, 40
	jne 27b
	call {vg_brainpoolp256r1_window}
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+792], rax
	movabs rax, 1258448611663075917
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 2326635724976504331
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 3341611249364942219
	mov QWORD PTR [rdi+1040], rax
	movabs rax, 4800520967890361275
	mov QWORD PTR [rdi+1048], rax
	call {vg_brainpoolp256r1_add_complete}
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
	movabs rax, -4132240052652766791
	mov QWORD PTR [rdi+128], rax
	movabs rax, -4161823605906349129
	mov QWORD PTR [rdi+1024], rax
	movabs rax, -6381386978957365564
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 1888426209243862047
	mov QWORD PTR [rdi+1040], rax
	movabs rax, 6907815856143100873
	mov QWORD PTR [rdi+1048], rax
	call {vg_inv4}
	mov r14, 512
	mov r15, 992
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+1152], r12
	mov QWORD PTR [rdi+1160], r13
	mov QWORD PTR [rdi+1168], r8
	mov QWORD PTR [rdi+1176], r9
	mov r14, 1152
	mov r15, 192
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r8
	mov QWORD PTR [rdi+1208], r9
	mov r14, 1184
	mov r15, 384
	call {vg_brainpoolp256r1_mul_n}
	mov QWORD PTR [rdi+1280], r12
	mov QWORD PTR [rdi+1288], r13
	mov QWORD PTR [rdi+1296], r8
	mov QWORD PTR [rdi+1304], r9
	mov r8, QWORD PTR [rdi+1280]
	mov r9, QWORD PTR [rdi+1288]
	mov r10, QWORD PTR [rdi+1296]
	mov r11, QWORD PTR [rdi+1304]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+128], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+120]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	add r8, QWORD PTR [rdi+128]
	adc r9, QWORD PTR [rdi+136]
	adc r10, QWORD PTR [rdi+144]
	adc r11, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+1344], r8
	mov QWORD PTR [rdi+1352], r9
	mov QWORD PTR [rdi+1360], r10
	mov QWORD PTR [rdi+1368], r11
	mov rdx, QWORD PTR [rdi+576]
	or rdx, QWORD PTR [rdi+584]
	or rdx, QWORD PTR [rdi+592]
	or rdx, QWORD PTR [rdi+600]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rdx, QWORD PTR [rdi+1344]
	or rdx, QWORD PTR [rdi+1352]
	or rdx, QWORD PTR [rdi+1360]
	or rdx, QWORD PTR [rdi+1368]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1472]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	add rsp, 88
	.cfi_def_cfa_offset 16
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
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 104
	.cfi_def_cfa_offset 128
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 128
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 104
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_ecdsa_brainpoolp256r1_sign:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 48
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	lea rax, {vg_ecdsa_brainpoolp256r1_sign_k}
	mov QWORD PTR [rsp], rax
	mov eax, 128
	mov QWORD PTR [rsp+8], rax
	movabs rax, -8061990328899971417
	mov QWORD PTR [rsp+16], rax
	movabs rax, -8342501991185799433
	mov QWORD PTR [rsp+24], rax
	movabs rax, 4496292894210231665
	mov QWORD PTR [rsp+32], rax
	movabs rax, -6198263861319128644
	mov QWORD PTR [rsp+40], rax
	call {vg_ecdsa_rfc6979_sign_q32}
	add rsp, 48
	.cfi_def_cfa_offset 16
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
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 688
	.cfi_def_cfa_offset 712
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 712
	movdqu XMMWORD PTR [rsp+672], xmm0
	movdqu XMMWORD PTR [rsp+656], xmm0
	movdqu XMMWORD PTR [rsp+640], xmm0
	movdqu XMMWORD PTR [rsp+624], xmm0
	movdqu XMMWORD PTR [rsp+608], xmm0
	movdqu XMMWORD PTR [rsp+592], xmm0
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 688
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
