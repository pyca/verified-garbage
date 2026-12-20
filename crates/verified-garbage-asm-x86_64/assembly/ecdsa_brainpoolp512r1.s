// The functions of `src/ecdsa_brainpoolp512r1.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_verify:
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
	cmp rdx, 64
	jb 20f
	mov r11, r9
	mov edx, 64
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
	add r11, 64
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
	add r10, 64
	mov rdx, rdi
	add rdx, 1
	call {vg_brainpoolp512r1_setup}
	mov rax, QWORD PTR [r10+56]
	bswap rax
	mov QWORD PTR [rdi+1984], rax
	mov rax, QWORD PTR [r10+48]
	bswap rax
	mov QWORD PTR [rdi+1992], rax
	mov rax, QWORD PTR [r10+40]
	bswap rax
	mov QWORD PTR [rdi+2000], rax
	mov rax, QWORD PTR [r10+32]
	bswap rax
	mov QWORD PTR [rdi+2008], rax
	mov rax, QWORD PTR [r10+24]
	bswap rax
	mov QWORD PTR [rdi+2016], rax
	mov rax, QWORD PTR [r10+16]
	bswap rax
	mov QWORD PTR [rdi+2024], rax
	mov rax, QWORD PTR [r10+8]
	bswap rax
	mov QWORD PTR [rdi+2032], rax
	mov rax, QWORD PTR [r10]
	bswap rax
	mov QWORD PTR [rdi+2040], rax
	call {vg_brainpoolp512r1_peer}
	call {vg_brainpoolp512r1_check_point}
	mov rdx, QWORD PTR [rdi+2048]
	sub rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+2056]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2064]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2072]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2080]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2088]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2096]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2104]
	sbb rdx, QWORD PTR [rdi+184]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+2048]
	or rdx, QWORD PTR [rdi+2056]
	or rdx, QWORD PTR [rdi+2064]
	or rdx, QWORD PTR [rdi+2072]
	or rdx, QWORD PTR [rdi+2080]
	or rdx, QWORD PTR [rdi+2088]
	or rdx, QWORD PTR [rdi+2096]
	or rdx, QWORD PTR [rdi+2104]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rdx, QWORD PTR [rdi+1984]
	sub rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1992]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2000]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2008]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2016]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2024]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2032]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2040]
	sbb rdx, QWORD PTR [rdi+184]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1984]
	or rdx, QWORD PTR [rdi+1992]
	or rdx, QWORD PTR [rdi+2000]
	or rdx, QWORD PTR [rdi+2008]
	or rdx, QWORD PTR [rdi+2016]
	or rdx, QWORD PTR [rdi+2024]
	or rdx, QWORD PTR [rdi+2032]
	or rdx, QWORD PTR [rdi+2040]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov r12, 1984
	mov r13, 704
	mov r14, 2432
	call {vg_brainpoolp512r1_mul_n}
	call {vg_brainpoolp512r1_inv_mod_n}
	mov r12, 2112
	mov r13, 704
	mov r14, 2624
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2048
	mov r13, 704
	mov r14, 2560
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2624
	mov r13, 1920
	mov r14, 2688
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2560
	mov r13, 1920
	mov r14, 2752
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2688
	mov r13, 320
	mov r14, 2240
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2752
	mov r13, 320
	mov r14, 2304
	call {vg_brainpoolp512r1_mul_n}
	movabs rax, 2683077471635210187
	mov QWORD PTR [rdi+4608], rax
	movabs rax, 8153510112293622417
	mov QWORD PTR [rdi+4616], rax
	movabs rax, 6862588026110474204
	mov QWORD PTR [rdi+4624], rax
	movabs rax, -3071224188654359309
	mov QWORD PTR [rdi+4632], rax
	movabs rax, -7724181770045326393
	mov QWORD PTR [rdi+4640], rax
	movabs rax, 1902692941086529272
	mov QWORD PTR [rdi+4648], rax
	movabs rax, 6923594659194929660
	mov QWORD PTR [rdi+4656], rax
	movabs rax, 3067286850059836858
	mov QWORD PTR [rdi+4664], rax
	xor eax, eax
	mov QWORD PTR [rdi+4672], rax
	mov r8, QWORD PTR [rdi+4608]
	add r8, QWORD PTR [rdi+2240]
	mov QWORD PTR [rdi+4608], r8
	mov r8, QWORD PTR [rdi+4616]
	adc r8, QWORD PTR [rdi+2248]
	mov QWORD PTR [rdi+4616], r8
	mov r8, QWORD PTR [rdi+4624]
	adc r8, QWORD PTR [rdi+2256]
	mov QWORD PTR [rdi+4624], r8
	mov r8, QWORD PTR [rdi+4632]
	adc r8, QWORD PTR [rdi+2264]
	mov QWORD PTR [rdi+4632], r8
	mov r8, QWORD PTR [rdi+4640]
	adc r8, QWORD PTR [rdi+2272]
	mov QWORD PTR [rdi+4640], r8
	mov r8, QWORD PTR [rdi+4648]
	adc r8, QWORD PTR [rdi+2280]
	mov QWORD PTR [rdi+4648], r8
	mov r8, QWORD PTR [rdi+4656]
	adc r8, QWORD PTR [rdi+2288]
	mov QWORD PTR [rdi+4656], r8
	mov r8, QWORD PTR [rdi+4664]
	adc r8, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+4664], r8
	mov r8, QWORD PTR [rdi+4672]
	adc r8, 0
	mov QWORD PTR [rdi+4672], r8
	xor ebx, ebx
26:
	movzx eax, BYTE PTR [rdi+rbx*1+4608]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2944], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2945], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2946], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2947], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2948], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2949], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2950], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2951], dl
	add rbx, 1
	cmp rbx, 72
	jne 26b
	call {vg_brainpoolp512r1_comb_g}
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+2688], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+2696], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [rdi+2704], rax
	mov rax, QWORD PTR [rdi+984]
	mov QWORD PTR [rdi+2712], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [rdi+2720], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [rdi+2728], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [rdi+2736], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [rdi+2744], rax
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+2752], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+2760], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+2768], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+2776], rax
	mov rax, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+2784], rax
	mov rax, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+2792], rax
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+2800], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+2808], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+2432], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+2440], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+2448], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+2456], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+2464], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+2472], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+2480], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+2488], rax
	xor eax, eax
	mov QWORD PTR [rdi+960], rax
	mov QWORD PTR [rdi+968], rax
	mov QWORD PTR [rdi+976], rax
	mov QWORD PTR [rdi+984], rax
	mov QWORD PTR [rdi+992], rax
	mov QWORD PTR [rdi+1000], rax
	mov QWORD PTR [rdi+1008], rax
	mov QWORD PTR [rdi+1016], rax
	movabs rax, -2930260431521597683
	mov QWORD PTR [rdi+1024], rax
	movabs rax, -2918894611604883078
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 5850843135254232857
	mov QWORD PTR [rdi+1040], rax
	movabs rax, -9029043254863489091
	mov QWORD PTR [rdi+1048], rax
	movabs rax, 2998380533618898830
	mov QWORD PTR [rdi+1056], rax
	movabs rax, 3805385882173058545
	mov QWORD PTR [rdi+1064], rax
	movabs rax, -4599554755319692296
	mov QWORD PTR [rdi+1072], rax
	movabs rax, 6134573700119673716
	mov QWORD PTR [rdi+1080], rax
	xor eax, eax
	mov QWORD PTR [rdi+1088], rax
	mov QWORD PTR [rdi+1096], rax
	mov QWORD PTR [rdi+1104], rax
	mov QWORD PTR [rdi+1112], rax
	mov QWORD PTR [rdi+1120], rax
	mov QWORD PTR [rdi+1128], rax
	mov QWORD PTR [rdi+1136], rax
	mov QWORD PTR [rdi+1144], rax
	movabs rax, -8608480567731124088
	mov QWORD PTR [rdi+4608], rax
	mov QWORD PTR [rdi+4616], rax
	mov QWORD PTR [rdi+4624], rax
	mov QWORD PTR [rdi+4632], rax
	mov QWORD PTR [rdi+4640], rax
	mov QWORD PTR [rdi+4648], rax
	mov QWORD PTR [rdi+4656], rax
	mov QWORD PTR [rdi+4664], rax
	mov eax, 8
	mov QWORD PTR [rdi+4672], rax
	mov r8, QWORD PTR [rdi+4608]
	add r8, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+4608], r8
	mov r8, QWORD PTR [rdi+4616]
	adc r8, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+4616], r8
	mov r8, QWORD PTR [rdi+4624]
	adc r8, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+4624], r8
	mov r8, QWORD PTR [rdi+4632]
	adc r8, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+4632], r8
	mov r8, QWORD PTR [rdi+4640]
	adc r8, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+4640], r8
	mov r8, QWORD PTR [rdi+4648]
	adc r8, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+4648], r8
	mov r8, QWORD PTR [rdi+4656]
	adc r8, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+4656], r8
	mov r8, QWORD PTR [rdi+4664]
	adc r8, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+4664], r8
	mov r8, QWORD PTR [rdi+4672]
	adc r8, 0
	mov QWORD PTR [rdi+4672], r8
	xor ebx, ebx
27:
	movzx eax, BYTE PTR [rdi+rbx*1+4608]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+4736], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+4737], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+4738], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+4739], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+4740], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+4741], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+4742], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+4743], dl
	add rbx, 1
	cmp rbx, 72
	jne 27b
	call {vg_brainpoolp512r1_window}
	mov rax, QWORD PTR [rdi+2688]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+2696]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+2704]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+2712]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+2720]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+2728]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+2736]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+2744]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+2752]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+2760]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+2768]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+2776]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+2784]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+2792]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+2800]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+2808]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+2432]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+2440]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+2448]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+2456]
	mov QWORD PTR [rdi+1496], rax
	mov rax, QWORD PTR [rdi+2464]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+2472]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+2480]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+2488]
	mov QWORD PTR [rdi+1528], rax
	movabs rax, -3976350352470362711
	mov QWORD PTR [rdi+1984], rax
	movabs rax, -2787679616831567849
	mov QWORD PTR [rdi+1992], rax
	movabs rax, -759617572635022057
	mov QWORD PTR [rdi+2000], rax
	movabs rax, -2851632089325841979
	mov QWORD PTR [rdi+2008], rax
	movabs rax, -1063825459454450647
	mov QWORD PTR [rdi+2016], rax
	movabs rax, -7467397740859902391
	mov QWORD PTR [rdi+2024], rax
	movabs rax, -1399404244870167584
	mov QWORD PTR [rdi+2032], rax
	movabs rax, -7781545726081636502
	mov QWORD PTR [rdi+2040], rax
	call {vg_brainpoolp512r1_add_complete}
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+1168]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+1176]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+1184]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+1192]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+1200]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+1208]
	mov QWORD PTR [rdi+1016], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdi+1024], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+1032], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+1040], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+1048], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+1056], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+1064], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+1144], rax
	call {vg_brainpoolp512r1_inv_mod_p}
	mov r12, 960
	mov r13, 1920
	mov r14, 2240
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 2240
	mov r13, 320
	mov r14, 2304
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 2304
	mov r13, 704
	mov r14, 2496
	call {vg_brainpoolp512r1_mul_n}
	mov r8, QWORD PTR [rdi+2496]
	mov r9, QWORD PTR [rdi+2504]
	mov r10, QWORD PTR [rdi+2512]
	mov r11, QWORD PTR [rdi+2520]
	mov r12, QWORD PTR [rdi+2528]
	mov r13, QWORD PTR [rdi+2536]
	mov r14, QWORD PTR [rdi+2544]
	mov r15, QWORD PTR [rdi+2552]
	sub r8, QWORD PTR [rdi+2560]
	sbb r9, QWORD PTR [rdi+2568]
	sbb r10, QWORD PTR [rdi+2576]
	sbb r11, QWORD PTR [rdi+2584]
	sbb r12, QWORD PTR [rdi+2592]
	sbb r13, QWORD PTR [rdi+2600]
	sbb r14, QWORD PTR [rdi+2608]
	sbb r15, QWORD PTR [rdi+2616]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+128]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+136]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+144]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+152]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+160]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+168]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+176]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+184]
	and rdx, rax
	mov QWORD PTR [rdi+248], rdx
	add r8, QWORD PTR [rdi+192]
	adc r9, QWORD PTR [rdi+200]
	adc r10, QWORD PTR [rdi+208]
	adc r11, QWORD PTR [rdi+216]
	adc r12, QWORD PTR [rdi+224]
	adc r13, QWORD PTR [rdi+232]
	adc r14, QWORD PTR [rdi+240]
	adc r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+2624], r8
	mov QWORD PTR [rdi+2632], r9
	mov QWORD PTR [rdi+2640], r10
	mov QWORD PTR [rdi+2648], r11
	mov QWORD PTR [rdi+2656], r12
	mov QWORD PTR [rdi+2664], r13
	mov QWORD PTR [rdi+2672], r14
	mov QWORD PTR [rdi+2680], r15
	mov rdx, QWORD PTR [rdi+1088]
	or rdx, QWORD PTR [rdi+1096]
	or rdx, QWORD PTR [rdi+1104]
	or rdx, QWORD PTR [rdi+1112]
	or rdx, QWORD PTR [rdi+1120]
	or rdx, QWORD PTR [rdi+1128]
	or rdx, QWORD PTR [rdi+1136]
	or rdx, QWORD PTR [rdi+1144]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rdx, QWORD PTR [rdi+2624]
	or rdx, QWORD PTR [rdi+2632]
	or rdx, QWORD PTR [rdi+2640]
	or rdx, QWORD PTR [rdi+2648]
	or rdx, QWORD PTR [rdi+2656]
	or rdx, QWORD PTR [rdi+2664]
	or rdx, QWORD PTR [rdi+2672]
	or rdx, QWORD PTR [rdi+2680]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rax, QWORD PTR [rdi+2880]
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

vg_ecdsa_brainpoolp512r1_sign:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 80
	.cfi_def_cfa_offset 96
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 96
	lea rax, {vg_ecdsa_brainpoolp512r1_sign_k}
	mov QWORD PTR [rsp], rax
	mov eax, 128
	mov QWORD PTR [rsp+8], rax
	movabs rax, -5366154943270420375
	mov QWORD PTR [rsp+16], rax
	movabs rax, 2139723849122306781
	mov QWORD PTR [rsp+24], rax
	movabs rax, 4721568021488603207
	mov QWORD PTR [rsp+32], rax
	movabs rax, 6142448377308718617
	mov QWORD PTR [rsp+40], rax
	movabs rax, -2998380533618898832
	mov QWORD PTR [rsp+48], rax
	movabs rax, -3805385882173058546
	mov QWORD PTR [rsp+56], rax
	movabs rax, 4599554755319692295
	mov QWORD PTR [rsp+64], rax
	movabs rax, -6134573700119673717
	mov QWORD PTR [rsp+72], rax
	call {vg_ecdsa_rfc6979_sign_q64}
	add rsp, 80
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
	sub rsp, 720
	.cfi_def_cfa_offset 744
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 744
	movdqu XMMWORD PTR [rsp+704], xmm0
	movdqu XMMWORD PTR [rsp+688], xmm0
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
	add rsp, 720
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
