// The functions of `src/internal/vg_brainpoolp512r1_window.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_window:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rdi+2496]
	mov QWORD PTR [rdi+5440], rax
	mov rax, QWORD PTR [rdi+2504]
	mov QWORD PTR [rdi+5448], rax
	mov rax, QWORD PTR [rdi+2512]
	mov QWORD PTR [rdi+5456], rax
	mov rax, QWORD PTR [rdi+2520]
	mov QWORD PTR [rdi+5464], rax
	mov rax, QWORD PTR [rdi+2528]
	mov QWORD PTR [rdi+5472], rax
	mov rax, QWORD PTR [rdi+2536]
	mov QWORD PTR [rdi+5480], rax
	mov rax, QWORD PTR [rdi+2544]
	mov QWORD PTR [rdi+5488], rax
	mov rax, QWORD PTR [rdi+2552]
	mov QWORD PTR [rdi+5496], rax
	mov rax, QWORD PTR [rdi+2816]
	mov QWORD PTR [rdi+5504], rax
	mov rax, QWORD PTR [rdi+2824]
	mov QWORD PTR [rdi+5512], rax
	mov rax, QWORD PTR [rdi+2832]
	mov QWORD PTR [rdi+5520], rax
	mov rax, QWORD PTR [rdi+2840]
	mov QWORD PTR [rdi+5528], rax
	mov rax, QWORD PTR [rdi+2848]
	mov QWORD PTR [rdi+5536], rax
	mov rax, QWORD PTR [rdi+2856]
	mov QWORD PTR [rdi+5544], rax
	mov rax, QWORD PTR [rdi+2864]
	mov QWORD PTR [rdi+5552], rax
	mov rax, QWORD PTR [rdi+2872]
	mov QWORD PTR [rdi+5560], rax
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [rdi+5568], rax
	mov rax, QWORD PTR [rdi+392]
	mov QWORD PTR [rdi+5576], rax
	mov rax, QWORD PTR [rdi+400]
	mov QWORD PTR [rdi+5584], rax
	mov rax, QWORD PTR [rdi+408]
	mov QWORD PTR [rdi+5592], rax
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [rdi+5600], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [rdi+5608], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [rdi+5616], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [rdi+5624], rax
	mov rax, QWORD PTR [rdi+2496]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+2504]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+2512]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+2520]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+2528]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+2536]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+2544]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+2552]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+2816]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+2824]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+2832]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+2840]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+2848]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+2856]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+2864]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+2872]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+392]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+400]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+408]
	mov QWORD PTR [rdi+1496], rax
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [rdi+1528], rax
	mov ebx, 7
20:
	sub rbx, 1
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
	mov rax, QWORD PTR [rdi+2496]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+2504]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+2512]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+2520]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+2528]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+2536]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+2544]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+2552]
	mov QWORD PTR [rdi+1016], rax
	mov rax, QWORD PTR [rdi+2816]
	mov QWORD PTR [rdi+1024], rax
	mov rax, QWORD PTR [rdi+2824]
	mov QWORD PTR [rdi+1032], rax
	mov rax, QWORD PTR [rdi+2832]
	mov QWORD PTR [rdi+1040], rax
	mov rax, QWORD PTR [rdi+2840]
	mov QWORD PTR [rdi+1048], rax
	mov rax, QWORD PTR [rdi+2848]
	mov QWORD PTR [rdi+1056], rax
	mov rax, QWORD PTR [rdi+2856]
	mov QWORD PTR [rdi+1064], rax
	mov rax, QWORD PTR [rdi+2864]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+2872]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+392]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+400]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+408]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [rdi+1144], rax
	call {vg_brainpoolp512r1_add_complete}
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1168]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1176]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1184]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1192]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1200]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1208]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+1496], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+1528], rax
	mov eax, 7
	sub rax, rbx
	mov ecx, 192
	mul rcx
	mov rdx, rdi
	add rdx, 5440
	add rdx, rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+1168]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+1176]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+1184]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+1192]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+1200]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+1208]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdx+88], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdx+96], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdx+104], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [rdx+112], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [rdx+120], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [rdx+128], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdx+136], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdx+144], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdx+152], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdx+160], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdx+168], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdx+176], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdx+184], rax
	test rbx, rbx
	jne 20b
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
	mov ebx, 129
21:
	sub rbx, 1
	mov r12, 960
	mov r13, 1088
	mov r14, 1344
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1088
	mov r13, 1088
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1024
	mov r13, 1536
	mov r14, 1408
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1088]
	mov r9, QWORD PTR [rdi+1096]
	mov r10, QWORD PTR [rdi+1104]
	mov r11, QWORD PTR [rdi+1112]
	mov r12, QWORD PTR [rdi+1120]
	mov r13, QWORD PTR [rdi+1128]
	mov r14, QWORD PTR [rdi+1136]
	mov r15, QWORD PTR [rdi+1144]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+256]
	adc r9, QWORD PTR [rdi+264]
	adc r10, QWORD PTR [rdi+272]
	adc r11, QWORD PTR [rdi+280]
	adc r12, QWORD PTR [rdi+288]
	adc r13, QWORD PTR [rdi+296]
	adc r14, QWORD PTR [rdi+304]
	adc r15, QWORD PTR [rdi+312]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1472], r8
	mov QWORD PTR [rdi+1480], r9
	mov QWORD PTR [rdi+1488], r10
	mov QWORD PTR [rdi+1496], r11
	mov QWORD PTR [rdi+1504], r12
	mov QWORD PTR [rdi+1512], r13
	mov QWORD PTR [rdi+1520], r14
	mov QWORD PTR [rdi+1528], r15
	add rbx, 8192
22:
	mov r12, 1344
	mov r13, 1344
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1408
	mov r13, 1408
	mov r14, 1600
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1600
	mov r13, 1600
	mov r14, 1664
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1344]
	mov r9, QWORD PTR [rdi+1352]
	mov r10, QWORD PTR [rdi+1360]
	mov r11, QWORD PTR [rdi+1368]
	mov r12, QWORD PTR [rdi+1376]
	mov r13, QWORD PTR [rdi+1384]
	mov r14, QWORD PTR [rdi+1392]
	mov r15, QWORD PTR [rdi+1400]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1600]
	adc r9, QWORD PTR [rdi+1608]
	adc r10, QWORD PTR [rdi+1616]
	adc r11, QWORD PTR [rdi+1624]
	adc r12, QWORD PTR [rdi+1632]
	adc r13, QWORD PTR [rdi+1640]
	adc r14, QWORD PTR [rdi+1648]
	adc r15, QWORD PTR [rdi+1656]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	mov r12, 1728
	mov r13, 1728
	mov r14, 1728
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	sub r8, QWORD PTR [rdi+1536]
	sbb r9, QWORD PTR [rdi+1544]
	sbb r10, QWORD PTR [rdi+1552]
	sbb r11, QWORD PTR [rdi+1560]
	sbb r12, QWORD PTR [rdi+1568]
	sbb r13, QWORD PTR [rdi+1576]
	sbb r14, QWORD PTR [rdi+1584]
	sbb r15, QWORD PTR [rdi+1592]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	sub r8, QWORD PTR [rdi+1664]
	sbb r9, QWORD PTR [rdi+1672]
	sbb r10, QWORD PTR [rdi+1680]
	sbb r11, QWORD PTR [rdi+1688]
	sbb r12, QWORD PTR [rdi+1696]
	sbb r13, QWORD PTR [rdi+1704]
	sbb r14, QWORD PTR [rdi+1712]
	sbb r15, QWORD PTR [rdi+1720]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1728]
	adc r9, QWORD PTR [rdi+1736]
	adc r10, QWORD PTR [rdi+1744]
	adc r11, QWORD PTR [rdi+1752]
	adc r12, QWORD PTR [rdi+1760]
	adc r13, QWORD PTR [rdi+1768]
	adc r14, QWORD PTR [rdi+1776]
	adc r15, QWORD PTR [rdi+1784]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	mov r12, 1472
	mov r13, 1472
	mov r14, 1792
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1792
	mov r13, 1792
	mov r14, 1792
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 448
	mov r13, 1792
	mov r14, 1792
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1536]
	mov r9, QWORD PTR [rdi+1544]
	mov r10, QWORD PTR [rdi+1552]
	mov r11, QWORD PTR [rdi+1560]
	mov r12, QWORD PTR [rdi+1568]
	mov r13, QWORD PTR [rdi+1576]
	mov r14, QWORD PTR [rdi+1584]
	mov r15, QWORD PTR [rdi+1592]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1536]
	adc r9, QWORD PTR [rdi+1544]
	adc r10, QWORD PTR [rdi+1552]
	adc r11, QWORD PTR [rdi+1560]
	adc r12, QWORD PTR [rdi+1568]
	adc r13, QWORD PTR [rdi+1576]
	adc r14, QWORD PTR [rdi+1584]
	adc r15, QWORD PTR [rdi+1592]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1856], r8
	mov QWORD PTR [rdi+1864], r9
	mov QWORD PTR [rdi+1872], r10
	mov QWORD PTR [rdi+1880], r11
	mov QWORD PTR [rdi+1888], r12
	mov QWORD PTR [rdi+1896], r13
	mov QWORD PTR [rdi+1904], r14
	mov QWORD PTR [rdi+1912], r15
	mov r8, QWORD PTR [rdi+1856]
	mov r9, QWORD PTR [rdi+1864]
	mov r10, QWORD PTR [rdi+1872]
	mov r11, QWORD PTR [rdi+1880]
	mov r12, QWORD PTR [rdi+1888]
	mov r13, QWORD PTR [rdi+1896]
	mov r14, QWORD PTR [rdi+1904]
	mov r15, QWORD PTR [rdi+1912]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1536]
	adc r9, QWORD PTR [rdi+1544]
	adc r10, QWORD PTR [rdi+1552]
	adc r11, QWORD PTR [rdi+1560]
	adc r12, QWORD PTR [rdi+1568]
	adc r13, QWORD PTR [rdi+1576]
	adc r14, QWORD PTR [rdi+1584]
	adc r15, QWORD PTR [rdi+1592]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1856], r8
	mov QWORD PTR [rdi+1864], r9
	mov QWORD PTR [rdi+1872], r10
	mov QWORD PTR [rdi+1880], r11
	mov QWORD PTR [rdi+1888], r12
	mov QWORD PTR [rdi+1896], r13
	mov QWORD PTR [rdi+1904], r14
	mov QWORD PTR [rdi+1912], r15
	mov r8, QWORD PTR [rdi+1792]
	mov r9, QWORD PTR [rdi+1800]
	mov r10, QWORD PTR [rdi+1808]
	mov r11, QWORD PTR [rdi+1816]
	mov r12, QWORD PTR [rdi+1824]
	mov r13, QWORD PTR [rdi+1832]
	mov r14, QWORD PTR [rdi+1840]
	mov r15, QWORD PTR [rdi+1848]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1856]
	adc r9, QWORD PTR [rdi+1864]
	adc r10, QWORD PTR [rdi+1872]
	adc r11, QWORD PTR [rdi+1880]
	adc r12, QWORD PTR [rdi+1888]
	adc r13, QWORD PTR [rdi+1896]
	adc r14, QWORD PTR [rdi+1904]
	adc r15, QWORD PTR [rdi+1912]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1792], r8
	mov QWORD PTR [rdi+1800], r9
	mov QWORD PTR [rdi+1808], r10
	mov QWORD PTR [rdi+1816], r11
	mov QWORD PTR [rdi+1824], r12
	mov QWORD PTR [rdi+1832], r13
	mov QWORD PTR [rdi+1840], r14
	mov QWORD PTR [rdi+1848], r15
	mov r12, 1408
	mov r13, 1472
	mov r14, 1280
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1280]
	mov r9, QWORD PTR [rdi+1288]
	mov r10, QWORD PTR [rdi+1296]
	mov r11, QWORD PTR [rdi+1304]
	mov r12, QWORD PTR [rdi+1312]
	mov r13, QWORD PTR [rdi+1320]
	mov r14, QWORD PTR [rdi+1328]
	mov r15, QWORD PTR [rdi+1336]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1280]
	adc r9, QWORD PTR [rdi+1288]
	adc r10, QWORD PTR [rdi+1296]
	adc r11, QWORD PTR [rdi+1304]
	adc r12, QWORD PTR [rdi+1312]
	adc r13, QWORD PTR [rdi+1320]
	adc r14, QWORD PTR [rdi+1328]
	adc r15, QWORD PTR [rdi+1336]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	mov QWORD PTR [rdi+1312], r12
	mov QWORD PTR [rdi+1320], r13
	mov QWORD PTR [rdi+1328], r14
	mov QWORD PTR [rdi+1336], r15
	mov r12, 1792
	mov r13, 1792
	mov r14, 1152
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1152]
	mov r9, QWORD PTR [rdi+1160]
	mov r10, QWORD PTR [rdi+1168]
	mov r11, QWORD PTR [rdi+1176]
	mov r12, QWORD PTR [rdi+1184]
	mov r13, QWORD PTR [rdi+1192]
	mov r14, QWORD PTR [rdi+1200]
	mov r15, QWORD PTR [rdi+1208]
	sub r8, QWORD PTR [rdi+1728]
	sbb r9, QWORD PTR [rdi+1736]
	sbb r10, QWORD PTR [rdi+1744]
	sbb r11, QWORD PTR [rdi+1752]
	sbb r12, QWORD PTR [rdi+1760]
	sbb r13, QWORD PTR [rdi+1768]
	sbb r14, QWORD PTR [rdi+1776]
	sbb r15, QWORD PTR [rdi+1784]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1152], r8
	mov QWORD PTR [rdi+1160], r9
	mov QWORD PTR [rdi+1168], r10
	mov QWORD PTR [rdi+1176], r11
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	mov r8, QWORD PTR [rdi+1152]
	mov r9, QWORD PTR [rdi+1160]
	mov r10, QWORD PTR [rdi+1168]
	mov r11, QWORD PTR [rdi+1176]
	mov r12, QWORD PTR [rdi+1184]
	mov r13, QWORD PTR [rdi+1192]
	mov r14, QWORD PTR [rdi+1200]
	mov r15, QWORD PTR [rdi+1208]
	sub r8, QWORD PTR [rdi+1728]
	sbb r9, QWORD PTR [rdi+1736]
	sbb r10, QWORD PTR [rdi+1744]
	sbb r11, QWORD PTR [rdi+1752]
	sbb r12, QWORD PTR [rdi+1760]
	sbb r13, QWORD PTR [rdi+1768]
	sbb r14, QWORD PTR [rdi+1776]
	sbb r15, QWORD PTR [rdi+1784]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1152], r8
	mov QWORD PTR [rdi+1160], r9
	mov QWORD PTR [rdi+1168], r10
	mov QWORD PTR [rdi+1176], r11
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	sub r8, QWORD PTR [rdi+1152]
	sbb r9, QWORD PTR [rdi+1160]
	sbb r10, QWORD PTR [rdi+1168]
	sbb r11, QWORD PTR [rdi+1176]
	sbb r12, QWORD PTR [rdi+1184]
	sbb r13, QWORD PTR [rdi+1192]
	sbb r14, QWORD PTR [rdi+1200]
	sbb r15, QWORD PTR [rdi+1208]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov r12, 1792
	mov r13, 1216
	mov r14, 1216
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1664]
	mov r9, QWORD PTR [rdi+1672]
	mov r10, QWORD PTR [rdi+1680]
	mov r11, QWORD PTR [rdi+1688]
	mov r12, QWORD PTR [rdi+1696]
	mov r13, QWORD PTR [rdi+1704]
	mov r14, QWORD PTR [rdi+1712]
	mov r15, QWORD PTR [rdi+1720]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1664]
	adc r9, QWORD PTR [rdi+1672]
	adc r10, QWORD PTR [rdi+1680]
	adc r11, QWORD PTR [rdi+1688]
	adc r12, QWORD PTR [rdi+1696]
	adc r13, QWORD PTR [rdi+1704]
	adc r14, QWORD PTR [rdi+1712]
	adc r15, QWORD PTR [rdi+1720]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1664], r8
	mov QWORD PTR [rdi+1672], r9
	mov QWORD PTR [rdi+1680], r10
	mov QWORD PTR [rdi+1688], r11
	mov QWORD PTR [rdi+1696], r12
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r15
	mov r8, QWORD PTR [rdi+1664]
	mov r9, QWORD PTR [rdi+1672]
	mov r10, QWORD PTR [rdi+1680]
	mov r11, QWORD PTR [rdi+1688]
	mov r12, QWORD PTR [rdi+1696]
	mov r13, QWORD PTR [rdi+1704]
	mov r14, QWORD PTR [rdi+1712]
	mov r15, QWORD PTR [rdi+1720]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1664]
	adc r9, QWORD PTR [rdi+1672]
	adc r10, QWORD PTR [rdi+1680]
	adc r11, QWORD PTR [rdi+1688]
	adc r12, QWORD PTR [rdi+1696]
	adc r13, QWORD PTR [rdi+1704]
	adc r14, QWORD PTR [rdi+1712]
	adc r15, QWORD PTR [rdi+1720]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1664], r8
	mov QWORD PTR [rdi+1672], r9
	mov QWORD PTR [rdi+1680], r10
	mov QWORD PTR [rdi+1688], r11
	mov QWORD PTR [rdi+1696], r12
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r15
	mov r8, QWORD PTR [rdi+1664]
	mov r9, QWORD PTR [rdi+1672]
	mov r10, QWORD PTR [rdi+1680]
	mov r11, QWORD PTR [rdi+1688]
	mov r12, QWORD PTR [rdi+1696]
	mov r13, QWORD PTR [rdi+1704]
	mov r14, QWORD PTR [rdi+1712]
	mov r15, QWORD PTR [rdi+1720]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1664]
	adc r9, QWORD PTR [rdi+1672]
	adc r10, QWORD PTR [rdi+1680]
	adc r11, QWORD PTR [rdi+1688]
	adc r12, QWORD PTR [rdi+1696]
	adc r13, QWORD PTR [rdi+1704]
	adc r14, QWORD PTR [rdi+1712]
	adc r15, QWORD PTR [rdi+1720]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1664], r8
	mov QWORD PTR [rdi+1672], r9
	mov QWORD PTR [rdi+1680], r10
	mov QWORD PTR [rdi+1688], r11
	mov QWORD PTR [rdi+1696], r12
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r15
	mov r8, QWORD PTR [rdi+1216]
	mov r9, QWORD PTR [rdi+1224]
	mov r10, QWORD PTR [rdi+1232]
	mov r11, QWORD PTR [rdi+1240]
	mov r12, QWORD PTR [rdi+1248]
	mov r13, QWORD PTR [rdi+1256]
	mov r14, QWORD PTR [rdi+1264]
	mov r15, QWORD PTR [rdi+1272]
	sub r8, QWORD PTR [rdi+1664]
	sbb r9, QWORD PTR [rdi+1672]
	sbb r10, QWORD PTR [rdi+1680]
	sbb r11, QWORD PTR [rdi+1688]
	sbb r12, QWORD PTR [rdi+1696]
	sbb r13, QWORD PTR [rdi+1704]
	sbb r14, QWORD PTR [rdi+1712]
	sbb r15, QWORD PTR [rdi+1720]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov r12, 1152
	mov r13, 1152
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1216
	mov r13, 1216
	mov r14, 1600
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1600
	mov r13, 1600
	mov r14, 1664
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1152]
	mov r9, QWORD PTR [rdi+1160]
	mov r10, QWORD PTR [rdi+1168]
	mov r11, QWORD PTR [rdi+1176]
	mov r12, QWORD PTR [rdi+1184]
	mov r13, QWORD PTR [rdi+1192]
	mov r14, QWORD PTR [rdi+1200]
	mov r15, QWORD PTR [rdi+1208]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1600]
	adc r9, QWORD PTR [rdi+1608]
	adc r10, QWORD PTR [rdi+1616]
	adc r11, QWORD PTR [rdi+1624]
	adc r12, QWORD PTR [rdi+1632]
	adc r13, QWORD PTR [rdi+1640]
	adc r14, QWORD PTR [rdi+1648]
	adc r15, QWORD PTR [rdi+1656]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	mov r12, 1728
	mov r13, 1728
	mov r14, 1728
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	sub r8, QWORD PTR [rdi+1536]
	sbb r9, QWORD PTR [rdi+1544]
	sbb r10, QWORD PTR [rdi+1552]
	sbb r11, QWORD PTR [rdi+1560]
	sbb r12, QWORD PTR [rdi+1568]
	sbb r13, QWORD PTR [rdi+1576]
	sbb r14, QWORD PTR [rdi+1584]
	sbb r15, QWORD PTR [rdi+1592]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	sub r8, QWORD PTR [rdi+1664]
	sbb r9, QWORD PTR [rdi+1672]
	sbb r10, QWORD PTR [rdi+1680]
	sbb r11, QWORD PTR [rdi+1688]
	sbb r12, QWORD PTR [rdi+1696]
	sbb r13, QWORD PTR [rdi+1704]
	sbb r14, QWORD PTR [rdi+1712]
	sbb r15, QWORD PTR [rdi+1720]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1728]
	adc r9, QWORD PTR [rdi+1736]
	adc r10, QWORD PTR [rdi+1744]
	adc r11, QWORD PTR [rdi+1752]
	adc r12, QWORD PTR [rdi+1760]
	adc r13, QWORD PTR [rdi+1768]
	adc r14, QWORD PTR [rdi+1776]
	adc r15, QWORD PTR [rdi+1784]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	mov r12, 1280
	mov r13, 1280
	mov r14, 1792
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1792
	mov r13, 1792
	mov r14, 1792
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 448
	mov r13, 1792
	mov r14, 1792
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1536]
	mov r9, QWORD PTR [rdi+1544]
	mov r10, QWORD PTR [rdi+1552]
	mov r11, QWORD PTR [rdi+1560]
	mov r12, QWORD PTR [rdi+1568]
	mov r13, QWORD PTR [rdi+1576]
	mov r14, QWORD PTR [rdi+1584]
	mov r15, QWORD PTR [rdi+1592]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1536]
	adc r9, QWORD PTR [rdi+1544]
	adc r10, QWORD PTR [rdi+1552]
	adc r11, QWORD PTR [rdi+1560]
	adc r12, QWORD PTR [rdi+1568]
	adc r13, QWORD PTR [rdi+1576]
	adc r14, QWORD PTR [rdi+1584]
	adc r15, QWORD PTR [rdi+1592]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1856], r8
	mov QWORD PTR [rdi+1864], r9
	mov QWORD PTR [rdi+1872], r10
	mov QWORD PTR [rdi+1880], r11
	mov QWORD PTR [rdi+1888], r12
	mov QWORD PTR [rdi+1896], r13
	mov QWORD PTR [rdi+1904], r14
	mov QWORD PTR [rdi+1912], r15
	mov r8, QWORD PTR [rdi+1856]
	mov r9, QWORD PTR [rdi+1864]
	mov r10, QWORD PTR [rdi+1872]
	mov r11, QWORD PTR [rdi+1880]
	mov r12, QWORD PTR [rdi+1888]
	mov r13, QWORD PTR [rdi+1896]
	mov r14, QWORD PTR [rdi+1904]
	mov r15, QWORD PTR [rdi+1912]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1536]
	adc r9, QWORD PTR [rdi+1544]
	adc r10, QWORD PTR [rdi+1552]
	adc r11, QWORD PTR [rdi+1560]
	adc r12, QWORD PTR [rdi+1568]
	adc r13, QWORD PTR [rdi+1576]
	adc r14, QWORD PTR [rdi+1584]
	adc r15, QWORD PTR [rdi+1592]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1856], r8
	mov QWORD PTR [rdi+1864], r9
	mov QWORD PTR [rdi+1872], r10
	mov QWORD PTR [rdi+1880], r11
	mov QWORD PTR [rdi+1888], r12
	mov QWORD PTR [rdi+1896], r13
	mov QWORD PTR [rdi+1904], r14
	mov QWORD PTR [rdi+1912], r15
	mov r8, QWORD PTR [rdi+1792]
	mov r9, QWORD PTR [rdi+1800]
	mov r10, QWORD PTR [rdi+1808]
	mov r11, QWORD PTR [rdi+1816]
	mov r12, QWORD PTR [rdi+1824]
	mov r13, QWORD PTR [rdi+1832]
	mov r14, QWORD PTR [rdi+1840]
	mov r15, QWORD PTR [rdi+1848]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1856]
	adc r9, QWORD PTR [rdi+1864]
	adc r10, QWORD PTR [rdi+1872]
	adc r11, QWORD PTR [rdi+1880]
	adc r12, QWORD PTR [rdi+1888]
	adc r13, QWORD PTR [rdi+1896]
	adc r14, QWORD PTR [rdi+1904]
	adc r15, QWORD PTR [rdi+1912]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1792], r8
	mov QWORD PTR [rdi+1800], r9
	mov QWORD PTR [rdi+1808], r10
	mov QWORD PTR [rdi+1816], r11
	mov QWORD PTR [rdi+1824], r12
	mov QWORD PTR [rdi+1832], r13
	mov QWORD PTR [rdi+1840], r14
	mov QWORD PTR [rdi+1848], r15
	mov r12, 1216
	mov r13, 1280
	mov r14, 1472
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1472]
	mov r9, QWORD PTR [rdi+1480]
	mov r10, QWORD PTR [rdi+1488]
	mov r11, QWORD PTR [rdi+1496]
	mov r12, QWORD PTR [rdi+1504]
	mov r13, QWORD PTR [rdi+1512]
	mov r14, QWORD PTR [rdi+1520]
	mov r15, QWORD PTR [rdi+1528]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1472]
	adc r9, QWORD PTR [rdi+1480]
	adc r10, QWORD PTR [rdi+1488]
	adc r11, QWORD PTR [rdi+1496]
	adc r12, QWORD PTR [rdi+1504]
	adc r13, QWORD PTR [rdi+1512]
	adc r14, QWORD PTR [rdi+1520]
	adc r15, QWORD PTR [rdi+1528]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1472], r8
	mov QWORD PTR [rdi+1480], r9
	mov QWORD PTR [rdi+1488], r10
	mov QWORD PTR [rdi+1496], r11
	mov QWORD PTR [rdi+1504], r12
	mov QWORD PTR [rdi+1512], r13
	mov QWORD PTR [rdi+1520], r14
	mov QWORD PTR [rdi+1528], r15
	mov r12, 1792
	mov r13, 1792
	mov r14, 1344
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1344]
	mov r9, QWORD PTR [rdi+1352]
	mov r10, QWORD PTR [rdi+1360]
	mov r11, QWORD PTR [rdi+1368]
	mov r12, QWORD PTR [rdi+1376]
	mov r13, QWORD PTR [rdi+1384]
	mov r14, QWORD PTR [rdi+1392]
	mov r15, QWORD PTR [rdi+1400]
	sub r8, QWORD PTR [rdi+1728]
	sbb r9, QWORD PTR [rdi+1736]
	sbb r10, QWORD PTR [rdi+1744]
	sbb r11, QWORD PTR [rdi+1752]
	sbb r12, QWORD PTR [rdi+1760]
	sbb r13, QWORD PTR [rdi+1768]
	sbb r14, QWORD PTR [rdi+1776]
	sbb r15, QWORD PTR [rdi+1784]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1344], r8
	mov QWORD PTR [rdi+1352], r9
	mov QWORD PTR [rdi+1360], r10
	mov QWORD PTR [rdi+1368], r11
	mov QWORD PTR [rdi+1376], r12
	mov QWORD PTR [rdi+1384], r13
	mov QWORD PTR [rdi+1392], r14
	mov QWORD PTR [rdi+1400], r15
	mov r8, QWORD PTR [rdi+1344]
	mov r9, QWORD PTR [rdi+1352]
	mov r10, QWORD PTR [rdi+1360]
	mov r11, QWORD PTR [rdi+1368]
	mov r12, QWORD PTR [rdi+1376]
	mov r13, QWORD PTR [rdi+1384]
	mov r14, QWORD PTR [rdi+1392]
	mov r15, QWORD PTR [rdi+1400]
	sub r8, QWORD PTR [rdi+1728]
	sbb r9, QWORD PTR [rdi+1736]
	sbb r10, QWORD PTR [rdi+1744]
	sbb r11, QWORD PTR [rdi+1752]
	sbb r12, QWORD PTR [rdi+1760]
	sbb r13, QWORD PTR [rdi+1768]
	sbb r14, QWORD PTR [rdi+1776]
	sbb r15, QWORD PTR [rdi+1784]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1344], r8
	mov QWORD PTR [rdi+1352], r9
	mov QWORD PTR [rdi+1360], r10
	mov QWORD PTR [rdi+1368], r11
	mov QWORD PTR [rdi+1376], r12
	mov QWORD PTR [rdi+1384], r13
	mov QWORD PTR [rdi+1392], r14
	mov QWORD PTR [rdi+1400], r15
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	sub r8, QWORD PTR [rdi+1344]
	sbb r9, QWORD PTR [rdi+1352]
	sbb r10, QWORD PTR [rdi+1360]
	sbb r11, QWORD PTR [rdi+1368]
	sbb r12, QWORD PTR [rdi+1376]
	sbb r13, QWORD PTR [rdi+1384]
	sbb r14, QWORD PTR [rdi+1392]
	sbb r15, QWORD PTR [rdi+1400]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r14
	mov QWORD PTR [rdi+1464], r15
	mov r12, 1792
	mov r13, 1408
	mov r14, 1408
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1664]
	mov r9, QWORD PTR [rdi+1672]
	mov r10, QWORD PTR [rdi+1680]
	mov r11, QWORD PTR [rdi+1688]
	mov r12, QWORD PTR [rdi+1696]
	mov r13, QWORD PTR [rdi+1704]
	mov r14, QWORD PTR [rdi+1712]
	mov r15, QWORD PTR [rdi+1720]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1664]
	adc r9, QWORD PTR [rdi+1672]
	adc r10, QWORD PTR [rdi+1680]
	adc r11, QWORD PTR [rdi+1688]
	adc r12, QWORD PTR [rdi+1696]
	adc r13, QWORD PTR [rdi+1704]
	adc r14, QWORD PTR [rdi+1712]
	adc r15, QWORD PTR [rdi+1720]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1664], r8
	mov QWORD PTR [rdi+1672], r9
	mov QWORD PTR [rdi+1680], r10
	mov QWORD PTR [rdi+1688], r11
	mov QWORD PTR [rdi+1696], r12
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r15
	mov r8, QWORD PTR [rdi+1664]
	mov r9, QWORD PTR [rdi+1672]
	mov r10, QWORD PTR [rdi+1680]
	mov r11, QWORD PTR [rdi+1688]
	mov r12, QWORD PTR [rdi+1696]
	mov r13, QWORD PTR [rdi+1704]
	mov r14, QWORD PTR [rdi+1712]
	mov r15, QWORD PTR [rdi+1720]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1664]
	adc r9, QWORD PTR [rdi+1672]
	adc r10, QWORD PTR [rdi+1680]
	adc r11, QWORD PTR [rdi+1688]
	adc r12, QWORD PTR [rdi+1696]
	adc r13, QWORD PTR [rdi+1704]
	adc r14, QWORD PTR [rdi+1712]
	adc r15, QWORD PTR [rdi+1720]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1664], r8
	mov QWORD PTR [rdi+1672], r9
	mov QWORD PTR [rdi+1680], r10
	mov QWORD PTR [rdi+1688], r11
	mov QWORD PTR [rdi+1696], r12
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r15
	mov r8, QWORD PTR [rdi+1664]
	mov r9, QWORD PTR [rdi+1672]
	mov r10, QWORD PTR [rdi+1680]
	mov r11, QWORD PTR [rdi+1688]
	mov r12, QWORD PTR [rdi+1696]
	mov r13, QWORD PTR [rdi+1704]
	mov r14, QWORD PTR [rdi+1712]
	mov r15, QWORD PTR [rdi+1720]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1664]
	adc r9, QWORD PTR [rdi+1672]
	adc r10, QWORD PTR [rdi+1680]
	adc r11, QWORD PTR [rdi+1688]
	adc r12, QWORD PTR [rdi+1696]
	adc r13, QWORD PTR [rdi+1704]
	adc r14, QWORD PTR [rdi+1712]
	adc r15, QWORD PTR [rdi+1720]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1664], r8
	mov QWORD PTR [rdi+1672], r9
	mov QWORD PTR [rdi+1680], r10
	mov QWORD PTR [rdi+1688], r11
	mov QWORD PTR [rdi+1696], r12
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r15
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	mov r14, QWORD PTR [rdi+1456]
	mov r15, QWORD PTR [rdi+1464]
	sub r8, QWORD PTR [rdi+1664]
	sbb r9, QWORD PTR [rdi+1672]
	sbb r10, QWORD PTR [rdi+1680]
	sbb r11, QWORD PTR [rdi+1688]
	sbb r12, QWORD PTR [rdi+1696]
	sbb r13, QWORD PTR [rdi+1704]
	sbb r14, QWORD PTR [rdi+1712]
	sbb r15, QWORD PTR [rdi+1720]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r14
	mov QWORD PTR [rdi+1464], r15
	sub rbx, 4096
	cmp rbx, 4096
	jae 22b
	mov r12, 1344
	mov r13, 1472
	mov r14, 960
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1472
	mov r13, 1472
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1536
	mov r13, 1472
	mov r14, 1088
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	mov r14, QWORD PTR [rdi+1456]
	mov r15, QWORD PTR [rdi+1464]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+256]
	adc r9, QWORD PTR [rdi+264]
	adc r10, QWORD PTR [rdi+272]
	adc r11, QWORD PTR [rdi+280]
	adc r12, QWORD PTR [rdi+288]
	adc r13, QWORD PTR [rdi+296]
	adc r14, QWORD PTR [rdi+304]
	adc r15, QWORD PTR [rdi+312]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+1024], r8
	mov QWORD PTR [rdi+1032], r9
	mov QWORD PTR [rdi+1040], r10
	mov QWORD PTR [rdi+1048], r11
	mov QWORD PTR [rdi+1056], r12
	mov QWORD PTR [rdi+1064], r13
	mov QWORD PTR [rdi+1072], r14
	mov QWORD PTR [rdi+1080], r15
	mov rdx, QWORD PTR [rdi+1472]
	or rdx, QWORD PTR [rdi+1480]
	or rdx, QWORD PTR [rdi+1488]
	or rdx, QWORD PTR [rdi+1496]
	or rdx, QWORD PTR [rdi+1504]
	or rdx, QWORD PTR [rdi+1512]
	or rdx, QWORD PTR [rdi+1520]
	or rdx, QWORD PTR [rdi+1528]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1024]
	movabs r8, -2930260431521597683
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1024], rax
	mov rax, QWORD PTR [rdi+1032]
	movabs r8, -2918894611604883078
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1032], rax
	mov rax, QWORD PTR [rdi+1040]
	movabs r8, 5850843135254232857
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1040], rax
	mov rax, QWORD PTR [rdi+1048]
	movabs r8, -9029043254863489091
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1048], rax
	mov rax, QWORD PTR [rdi+1056]
	movabs r8, 2998380533618898830
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1056], rax
	mov rax, QWORD PTR [rdi+1064]
	movabs r8, 3805385882173058545
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1064], rax
	mov rax, QWORD PTR [rdi+1072]
	movabs r8, -4599554755319692296
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1080]
	movabs r8, 6134573700119673716
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1080], rax
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+4739]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+4738]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+4737]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+4736]
	add rax, rdx
	sub rax, 8
	mov rdx, rax
	shr rdx, 63
	xor r8d, r8d
	sub r8, rdx
	xor rax, r8
	sub rax, r8
	mov r8, rax
	mov rdx, rdi
	add rdx, 5440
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
	pxor xmm11, xmm11
	pxor xmm12, xmm12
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
	movdqu xmm14, XMMWORD PTR [rdx+96]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+112]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+128]
	pand xmm14, xmm15
	por xmm8, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+144]
	pand xmm14, xmm15
	por xmm9, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+160]
	pand xmm14, xmm15
	por xmm11, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+176]
	pand xmm14, xmm15
	por xmm12, xmm14
	mov ecx, 2
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+192]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+208]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+224]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+240]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+256]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+272]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+288]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+304]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+320]
	pand xmm14, xmm15
	por xmm8, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+336]
	pand xmm14, xmm15
	por xmm9, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+352]
	pand xmm14, xmm15
	por xmm11, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+368]
	pand xmm14, xmm15
	por xmm12, xmm14
	mov ecx, 3
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+384]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+400]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+416]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+432]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+448]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+464]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+480]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+496]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+512]
	pand xmm14, xmm15
	por xmm8, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+528]
	pand xmm14, xmm15
	por xmm9, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+544]
	pand xmm14, xmm15
	por xmm11, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+560]
	pand xmm14, xmm15
	por xmm12, xmm14
	mov ecx, 4
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+576]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+592]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+608]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+624]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+640]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+656]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+672]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+688]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+704]
	pand xmm14, xmm15
	por xmm8, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+720]
	pand xmm14, xmm15
	por xmm9, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+736]
	pand xmm14, xmm15
	por xmm11, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+752]
	pand xmm14, xmm15
	por xmm12, xmm14
	mov ecx, 5
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+768]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+784]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+800]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+816]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+832]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+848]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+864]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+880]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+896]
	pand xmm14, xmm15
	por xmm8, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+912]
	pand xmm14, xmm15
	por xmm9, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+928]
	pand xmm14, xmm15
	por xmm11, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+944]
	pand xmm14, xmm15
	por xmm12, xmm14
	mov ecx, 6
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
	movdqu xmm14, XMMWORD PTR [rdx+1056]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1072]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1088]
	pand xmm14, xmm15
	por xmm8, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1104]
	pand xmm14, xmm15
	por xmm9, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1120]
	pand xmm14, xmm15
	por xmm11, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1136]
	pand xmm14, xmm15
	por xmm12, xmm14
	mov ecx, 7
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1152]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1168]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1184]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1200]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1216]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1232]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1248]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1264]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1280]
	pand xmm14, xmm15
	por xmm8, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1296]
	pand xmm14, xmm15
	por xmm9, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1312]
	pand xmm14, xmm15
	por xmm11, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1328]
	pand xmm14, xmm15
	por xmm12, xmm14
	mov ecx, 8
	xor rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movq xmm15, rcx
	punpcklqdq xmm15, xmm15
	movdqu xmm14, XMMWORD PTR [rdx+1344]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1360]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1376]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1392]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1408]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1424]
	pand xmm14, xmm15
	por xmm5, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1440]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1456]
	pand xmm14, xmm15
	por xmm7, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1472]
	pand xmm14, xmm15
	por xmm8, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1488]
	pand xmm14, xmm15
	por xmm9, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1504]
	pand xmm14, xmm15
	por xmm11, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1520]
	pand xmm14, xmm15
	por xmm12, xmm14
	movdqu XMMWORD PTR [rdi+1344], xmm0
	movdqu XMMWORD PTR [rdi+1360], xmm1
	movdqu XMMWORD PTR [rdi+1376], xmm2
	movdqu XMMWORD PTR [rdi+1392], xmm3
	movdqu XMMWORD PTR [rdi+1408], xmm4
	movdqu XMMWORD PTR [rdi+1424], xmm5
	movdqu XMMWORD PTR [rdi+1440], xmm6
	movdqu XMMWORD PTR [rdi+1456], xmm7
	movdqu XMMWORD PTR [rdi+1472], xmm8
	movdqu XMMWORD PTR [rdi+1488], xmm9
	movdqu XMMWORD PTR [rdi+1504], xmm11
	movdqu XMMWORD PTR [rdi+1520], xmm12
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, -2930260431521597683
	and rax, rcx
	or rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+1408], rax
	movabs rax, -2918894611604883078
	and rax, rcx
	or rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+1416], rax
	movabs rax, 5850843135254232857
	and rax, rcx
	or rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+1424], rax
	movabs rax, -9029043254863489091
	and rax, rcx
	or rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+1432], rax
	movabs rax, 2998380533618898830
	and rax, rcx
	or rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+1440], rax
	movabs rax, 3805385882173058545
	and rax, rcx
	or rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+1448], rax
	movabs rax, -4599554755319692296
	and rax, rcx
	or rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1456], rax
	movabs rax, 6134573700119673716
	and rax, rcx
	or rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1464], rax
	mov r8, QWORD PTR [rdi+256]
	mov r9, QWORD PTR [rdi+264]
	mov r10, QWORD PTR [rdi+272]
	mov r11, QWORD PTR [rdi+280]
	mov r12, QWORD PTR [rdi+288]
	mov r13, QWORD PTR [rdi+296]
	mov r14, QWORD PTR [rdi+304]
	mov r15, QWORD PTR [rdi+312]
	sub r8, QWORD PTR [rdi+1408]
	sbb r9, QWORD PTR [rdi+1416]
	sbb r10, QWORD PTR [rdi+1424]
	sbb r11, QWORD PTR [rdi+1432]
	sbb r12, QWORD PTR [rdi+1440]
	sbb r13, QWORD PTR [rdi+1448]
	sbb r14, QWORD PTR [rdi+1456]
	sbb r15, QWORD PTR [rdi+1464]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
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
	mov QWORD PTR [rdi+1984], r8
	mov QWORD PTR [rdi+1992], r9
	mov QWORD PTR [rdi+2000], r10
	mov QWORD PTR [rdi+2008], r11
	mov QWORD PTR [rdi+2016], r12
	mov QWORD PTR [rdi+2024], r13
	mov QWORD PTR [rdi+2032], r14
	mov QWORD PTR [rdi+2040], r15
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+4739]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+1408]
	mov rdx, QWORD PTR [rdi+1984]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1416]
	mov rdx, QWORD PTR [rdi+1992]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1424]
	mov rdx, QWORD PTR [rdi+2000]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1432]
	mov rdx, QWORD PTR [rdi+2008]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1440]
	mov rdx, QWORD PTR [rdi+2016]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1448]
	mov rdx, QWORD PTR [rdi+2024]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+1456]
	mov rdx, QWORD PTR [rdi+2032]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1464]
	mov rdx, QWORD PTR [rdi+2040]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1464], rax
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
	test rbx, rbx
	jne 21b
	ret
	.cfi_endproc
	.p2align 6
