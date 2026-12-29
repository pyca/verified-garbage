// The functions of `src/internal/vg_brainpoolp384r1_comb_g.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_comb_g:
	mov eax, 1
	movq xmm8, rax
20:
	movq rax, xmm8
	cmp rax, 1
	je 21f
	mov edx, 784
	movabs rsi, -8069324632341085424
	call {vg_brainpoolp384r1_add_at}
	mov r8, 1168
	mov r9, 1168
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1216], r14
	mov QWORD PTR [rdi+1224], r15
	mov QWORD PTR [rdi+1232], r8
	mov QWORD PTR [rdi+1240], r9
	mov QWORD PTR [rdi+1248], r10
	mov QWORD PTR [rdi+1256], r11
	mov r8, 1168
	mov r9, 1216
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	mov r8, 736
	mov r9, 1216
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov r8, 736
	mov r9, 736
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
	mov edx, 1360
	movabs rsi, 8071294957178062160
	call {vg_brainpoolp384r1_add_at}
	mov edx, 1360
	movabs rsi, 5766014897917789040
	call {vg_brainpoolp384r1_add_at}
	mov r8, 832
	mov r9, 832
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+928], r14
	mov QWORD PTR [rdi+936], r15
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov QWORD PTR [rdi+960], r10
	mov QWORD PTR [rdi+968], r11
	mov r8, 352
	mov r9, 928
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+928], r14
	mov QWORD PTR [rdi+936], r15
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov QWORD PTR [rdi+960], r10
	mov QWORD PTR [rdi+968], r11
	mov edx, 928
	movabs rsi, 5766014897917789520
	call {vg_brainpoolp384r1_add_at}
	mov r8, 1216
	mov r9, 832
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov QWORD PTR [rdi+992], r8
	mov QWORD PTR [rdi+1000], r9
	mov QWORD PTR [rdi+1008], r10
	mov QWORD PTR [rdi+1016], r11
	mov r8, 1264
	mov r9, 1408
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1504], r14
	mov QWORD PTR [rdi+1512], r15
	mov QWORD PTR [rdi+1520], r8
	mov QWORD PTR [rdi+1528], r9
	mov QWORD PTR [rdi+1536], r10
	mov QWORD PTR [rdi+1544], r11
	mov r8, 1360
	mov r9, 1360
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+880], r14
	mov QWORD PTR [rdi+888], r15
	mov QWORD PTR [rdi+896], r8
	mov QWORD PTR [rdi+904], r9
	mov QWORD PTR [rdi+912], r10
	mov QWORD PTR [rdi+920], r11
	mov edx, 1312
	movabs rsi, 8071294957178061680
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 1312
	movabs rsi, 8071294957178061680
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 880
	movabs rsi, 2307250384097248544
	call {vg_brainpoolp384r1_sub_at}
	mov r8, 1360
	mov r9, 1312
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov r8, 1264
	mov r9, 784
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	mov edx, 1264
	movabs rsi, -6916684602710948576
	call {vg_brainpoolp384r1_sub_at}
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+984]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [rdi+872], rax
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+1448], rax
21:
	mov ebx, 0
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movq rdx, xmm8
	add rcx, rdx
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2604]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2602]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2600]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2598]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2596]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+2606]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 3072
	mul rcx
	lea rdx, {VG_BRAINPOOLP384R1_COMB_TOP}
	add rdx, rax
	movq xmm13, r8
	pshufd xmm13, xmm13, 0
	mov ecx, 1
	movq xmm12, rcx
	pshufd xmm12, xmm12, 0
	movdqa xmm11, xmm12
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	mov ecx, 32
22:
	movdqa xmm15, xmm11
	pcmpeqd xmm15, xmm13
	paddd xmm11, xmm12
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
	add rdx, 96
	sub rcx, 1
	jne 22b
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu XMMWORD PTR [rdi+1104], xmm5
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, 8698984072815842221
	and rax, rcx
	or rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+1072], rax
	movabs rax, 5993262882146674062
	and rax, rcx
	or rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+1080], rax
	movabs rax, -1347097566612230436
	and rax, rcx
	or rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+1088], rax
	movabs rax, -1526563086152259253
	and rax, rcx
	or rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+1096], rax
	movabs rax, -1107163671716839904
	and rax, rcx
	or rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+1104], rax
	movabs rax, 8306574491275203287
	and rax, rcx
	or rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+1112], rax
	xor rcx, -1
	movabs rax, 8698984072815842221
	and rax, rcx
	mov QWORD PTR [rdi+1120], rax
	movabs rax, 5993262882146674062
	and rax, rcx
	mov QWORD PTR [rdi+1128], rax
	movabs rax, -1347097566612230436
	and rax, rcx
	mov QWORD PTR [rdi+1136], rax
	movabs rax, -1526563086152259253
	and rax, rcx
	mov QWORD PTR [rdi+1144], rax
	movabs rax, -1107163671716839904
	and rax, rcx
	mov QWORD PTR [rdi+1152], rax
	movabs rax, 8306574491275203287
	and rax, rcx
	mov QWORD PTR [rdi+1160], rax
	mov edx, 1072
	movabs rsi, -2304435634330140464
	call {vg_brainpoolp384r1_sub_at}
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movq rdx, xmm8
	add rcx, rdx
	movzx eax, BYTE PTR [rdi+rcx*1+2606]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+1072]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1080]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1088]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1096]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1104]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1112]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1112], rax
	movq rax, xmm8
	cmp rax, 1
	je 23f
	mov r8, 1024
	mov r9, 832
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1168], r14
	mov QWORD PTR [rdi+1176], r15
	mov QWORD PTR [rdi+1184], r8
	mov QWORD PTR [rdi+1192], r9
	mov QWORD PTR [rdi+1200], r10
	mov QWORD PTR [rdi+1208], r11
	mov r8, 1072
	mov r9, 1408
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1216], r14
	mov QWORD PTR [rdi+1224], r15
	mov QWORD PTR [rdi+1232], r8
	mov QWORD PTR [rdi+1240], r9
	mov QWORD PTR [rdi+1248], r10
	mov QWORD PTR [rdi+1256], r11
	mov edx, 736
	movabs rsi, -8069324632341085040
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 784
	movabs rsi, -4610560118520544064
	call {vg_brainpoolp384r1_sub_at}
	mov r8, 1168
	mov r9, 1168
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	mov r8, 1168
	mov r9, 1264
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov r8, 736
	mov r9, 1264
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
	mov r8, 832
	mov r9, 1264
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov QWORD PTR [rdi+992], r8
	mov QWORD PTR [rdi+1000], r9
	mov QWORD PTR [rdi+1008], r10
	mov QWORD PTR [rdi+1016], r11
	mov r8, 1408
	mov r9, 1312
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1504], r14
	mov QWORD PTR [rdi+1512], r15
	mov QWORD PTR [rdi+1520], r8
	mov QWORD PTR [rdi+1528], r9
	mov QWORD PTR [rdi+1536], r10
	mov QWORD PTR [rdi+1544], r11
	mov r8, 1216
	mov r9, 1216
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+880], r14
	mov QWORD PTR [rdi+888], r15
	mov QWORD PTR [rdi+896], r8
	mov QWORD PTR [rdi+904], r9
	mov QWORD PTR [rdi+912], r10
	mov QWORD PTR [rdi+920], r11
	mov edx, 1312
	movabs rsi, 8071294957178061680
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 1360
	movabs rsi, 8071294957178061680
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 1360
	movabs rsi, 8071294957178061680
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 880
	movabs rsi, 5766014897917789520
	call {vg_brainpoolp384r1_sub_at}
	mov r8, 1216
	mov r9, 1360
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
	mov r8, 784
	mov r9, 1312
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov edx, 1312
	movabs rsi, -6916684602710948528
	call {vg_brainpoolp384r1_sub_at}
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+984]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [rdi+872], rax
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+1448], rax
	jmp 24f
23:
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+872], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+1448], rax
24:
	mov ebx, 31
25:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movq rdx, xmm8
	add rcx, rdx
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2232]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2230]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2228]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2226]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2224]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+2234]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 3072
	mul rcx
	lea rdx, {VG_BRAINPOOLP384R1_COMB}
	add rdx, rax
	movq xmm13, r8
	pshufd xmm13, xmm13, 0
	mov ecx, 1
	movq xmm12, rcx
	pshufd xmm12, xmm12, 0
	movdqa xmm11, xmm12
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	mov ecx, 32
26:
	movdqa xmm15, xmm11
	pcmpeqd xmm15, xmm13
	paddd xmm11, xmm12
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
	add rdx, 96
	sub rcx, 1
	jne 26b
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu XMMWORD PTR [rdi+1104], xmm5
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, 8698984072815842221
	and rax, rcx
	or rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+1072], rax
	movabs rax, 5993262882146674062
	and rax, rcx
	or rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+1080], rax
	movabs rax, -1347097566612230436
	and rax, rcx
	or rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+1088], rax
	movabs rax, -1526563086152259253
	and rax, rcx
	or rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+1096], rax
	movabs rax, -1107163671716839904
	and rax, rcx
	or rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+1104], rax
	movabs rax, 8306574491275203287
	and rax, rcx
	or rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+1112], rax
	xor rcx, -1
	movabs rax, 8698984072815842221
	and rax, rcx
	mov QWORD PTR [rdi+1120], rax
	movabs rax, 5993262882146674062
	and rax, rcx
	mov QWORD PTR [rdi+1128], rax
	movabs rax, -1347097566612230436
	and rax, rcx
	mov QWORD PTR [rdi+1136], rax
	movabs rax, -1526563086152259253
	and rax, rcx
	mov QWORD PTR [rdi+1144], rax
	movabs rax, -1107163671716839904
	and rax, rcx
	mov QWORD PTR [rdi+1152], rax
	movabs rax, 8306574491275203287
	and rax, rcx
	mov QWORD PTR [rdi+1160], rax
	mov edx, 1072
	movabs rsi, -2304435634330140464
	call {vg_brainpoolp384r1_sub_at}
	mov rax, rbx
	mov ecx, 12
	mul rcx
	mov rcx, rax
	movq rdx, xmm8
	add rcx, rdx
	movzx eax, BYTE PTR [rdi+rcx*1+2234]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+1072]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1080]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1088]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1096]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1104]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1112]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1112], rax
	mov r8, 1024
	mov r9, 832
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1168], r14
	mov QWORD PTR [rdi+1176], r15
	mov QWORD PTR [rdi+1184], r8
	mov QWORD PTR [rdi+1192], r9
	mov QWORD PTR [rdi+1200], r10
	mov QWORD PTR [rdi+1208], r11
	mov r8, 1072
	mov r9, 1408
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1216], r14
	mov QWORD PTR [rdi+1224], r15
	mov QWORD PTR [rdi+1232], r8
	mov QWORD PTR [rdi+1240], r9
	mov QWORD PTR [rdi+1248], r10
	mov QWORD PTR [rdi+1256], r11
	mov edx, 736
	movabs rsi, -8069324632341085040
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 784
	movabs rsi, -4610560118520544064
	call {vg_brainpoolp384r1_sub_at}
	mov r8, 1168
	mov r9, 1168
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	mov r8, 1168
	mov r9, 1264
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov r8, 736
	mov r9, 1264
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
	mov r8, 832
	mov r9, 1264
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+976], r14
	mov QWORD PTR [rdi+984], r15
	mov QWORD PTR [rdi+992], r8
	mov QWORD PTR [rdi+1000], r9
	mov QWORD PTR [rdi+1008], r10
	mov QWORD PTR [rdi+1016], r11
	mov r8, 1408
	mov r9, 1312
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1504], r14
	mov QWORD PTR [rdi+1512], r15
	mov QWORD PTR [rdi+1520], r8
	mov QWORD PTR [rdi+1528], r9
	mov QWORD PTR [rdi+1536], r10
	mov QWORD PTR [rdi+1544], r11
	mov r8, 1216
	mov r9, 1216
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+880], r14
	mov QWORD PTR [rdi+888], r15
	mov QWORD PTR [rdi+896], r8
	mov QWORD PTR [rdi+904], r9
	mov QWORD PTR [rdi+912], r10
	mov QWORD PTR [rdi+920], r11
	mov edx, 1312
	movabs rsi, 8071294957178061680
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 1360
	movabs rsi, 8071294957178061680
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 1360
	movabs rsi, 8071294957178061680
	call {vg_brainpoolp384r1_sub_at}
	mov edx, 880
	movabs rsi, 5766014897917789520
	call {vg_brainpoolp384r1_sub_at}
	mov r8, 1216
	mov r9, 1360
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1360], r14
	mov QWORD PTR [rdi+1368], r15
	mov QWORD PTR [rdi+1376], r8
	mov QWORD PTR [rdi+1384], r9
	mov QWORD PTR [rdi+1392], r10
	mov QWORD PTR [rdi+1400], r11
	mov r8, 784
	mov r9, 1312
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1312], r14
	mov QWORD PTR [rdi+1320], r15
	mov QWORD PTR [rdi+1328], r8
	mov QWORD PTR [rdi+1336], r9
	mov QWORD PTR [rdi+1344], r10
	mov QWORD PTR [rdi+1352], r11
	mov edx, 1312
	movabs rsi, -6916684602710948528
	call {vg_brainpoolp384r1_sub_at}
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+984]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [rdi+872], rax
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+1448], rax
	test rbx, rbx
	jne 25b
	movq rax, xmm8
	sub rax, 1
	movq xmm8, rax
	jae 20b
	mov r8, 736
	mov r9, 1408
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+736], r14
	mov QWORD PTR [rdi+744], r15
	mov QWORD PTR [rdi+752], r8
	mov QWORD PTR [rdi+760], r9
	mov QWORD PTR [rdi+768], r10
	mov QWORD PTR [rdi+776], r11
	mov r8, 784
	mov r9, 832
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+784], r14
	mov QWORD PTR [rdi+792], r15
	mov QWORD PTR [rdi+800], r8
	mov QWORD PTR [rdi+808], r9
	mov QWORD PTR [rdi+816], r10
	mov QWORD PTR [rdi+824], r11
	mov r8, 832
	mov r9, 1408
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+832], r14
	mov QWORD PTR [rdi+840], r15
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	mov QWORD PTR [rdi+864], r10
	mov QWORD PTR [rdi+872], r11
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
	movabs rax, 8698984072815842221
	and rax, rcx
	or rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+784], rax
	movabs rax, 5993262882146674062
	and rax, rcx
	or rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+792], rax
	movabs rax, -1347097566612230436
	and rax, rcx
	or rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+800], rax
	movabs rax, -1526563086152259253
	and rax, rcx
	or rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+808], rax
	movabs rax, -1107163671716839904
	and rax, rcx
	or rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+816], rax
	movabs rax, 8306574491275203287
	and rax, rcx
	or rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+824], rax
	ret
	.p2align 6
