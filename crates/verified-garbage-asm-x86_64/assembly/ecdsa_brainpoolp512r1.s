// The functions of `src/ecdsa_brainpoolp512r1.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_verify:
	sub rsp, 88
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
	movabs rax, -6156085186794938950
	mov QWORD PTR [rdi+4664], rax
	mov eax, 31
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
	movabs rax, 5800218050920262196
	mov QWORD PTR [rdi+2624], rax
	movabs rax, 43738331591105076
	mov QWORD PTR [rdi+2632], rax
	movabs rax, -2203486902629751638
	mov QWORD PTR [rdi+2640], rax
	movabs rax, -4089777636057301502
	mov QWORD PTR [rdi+2648], rax
	movabs rax, -7502983355594300365
	mov QWORD PTR [rdi+2656], rax
	movabs rax, -3757594541010986979
	mov QWORD PTR [rdi+2664], rax
	movabs rax, 7215631528053025442
	mov QWORD PTR [rdi+2672], rax
	movabs rax, 7659122907072597671
	mov QWORD PTR [rdi+2680], rax
	mov ebx, 36
	mov rax, rbx
	mov ecx, 14
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2955]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2953]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2951]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2949]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2947]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2945]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+2957]
	sub rdx, 1
	and rdx, 63
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 8192
	mul rcx
	lea rdx, {VG_BRAINPOOLP512R1_COMB}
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
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov ecx, 64
27:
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
	movdqu xmm14, XMMWORD PTR [rdx+96]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+112]
	pand xmm14, xmm15
	por xmm7, xmm14
	add rdx, 128
	sub rcx, 1
	jne 27b
	movdqu XMMWORD PTR [rdi+1344], xmm0
	movdqu XMMWORD PTR [rdi+1360], xmm1
	movdqu XMMWORD PTR [rdi+1376], xmm2
	movdqu XMMWORD PTR [rdi+1392], xmm3
	movdqu XMMWORD PTR [rdi+1408], xmm4
	movdqu XMMWORD PTR [rdi+1424], xmm5
	movdqu XMMWORD PTR [rdi+1440], xmm6
	movdqu XMMWORD PTR [rdi+1456], xmm7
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
	xor rcx, -1
	movabs rax, -2930260431521597683
	and rax, rcx
	mov QWORD PTR [rdi+1472], rax
	movabs rax, -2918894611604883078
	and rax, rcx
	mov QWORD PTR [rdi+1480], rax
	movabs rax, 5850843135254232857
	and rax, rcx
	mov QWORD PTR [rdi+1488], rax
	movabs rax, -9029043254863489091
	and rax, rcx
	mov QWORD PTR [rdi+1496], rax
	movabs rax, 2998380533618898830
	and rax, rcx
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 3805385882173058545
	and rax, rcx
	mov QWORD PTR [rdi+1512], rax
	movabs rax, -4599554755319692296
	and rax, rcx
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 6134573700119673716
	and rax, rcx
	mov QWORD PTR [rdi+1528], rax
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
	mov ecx, 14
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+2957]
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
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+1016], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+1024], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+1032], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+1040], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+1048], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+1056], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+1064], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+1144], rax
28:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 14
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2955]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2953]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2951]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2949]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2947]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2945]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+2957]
	sub rdx, 1
	and rdx, 63
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 8192
	mul rcx
	lea rdx, {VG_BRAINPOOLP512R1_COMB}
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
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov ecx, 64
29:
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
	movdqu xmm14, XMMWORD PTR [rdx+96]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+112]
	pand xmm14, xmm15
	por xmm7, xmm14
	add rdx, 128
	sub rcx, 1
	jne 29b
	movdqu XMMWORD PTR [rdi+1344], xmm0
	movdqu XMMWORD PTR [rdi+1360], xmm1
	movdqu XMMWORD PTR [rdi+1376], xmm2
	movdqu XMMWORD PTR [rdi+1392], xmm3
	movdqu XMMWORD PTR [rdi+1408], xmm4
	movdqu XMMWORD PTR [rdi+1424], xmm5
	movdqu XMMWORD PTR [rdi+1440], xmm6
	movdqu XMMWORD PTR [rdi+1456], xmm7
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
	xor rcx, -1
	movabs rax, -2930260431521597683
	and rax, rcx
	mov QWORD PTR [rdi+1472], rax
	movabs rax, -2918894611604883078
	and rax, rcx
	mov QWORD PTR [rdi+1480], rax
	movabs rax, 5850843135254232857
	and rax, rcx
	mov QWORD PTR [rdi+1488], rax
	movabs rax, -9029043254863489091
	and rax, rcx
	mov QWORD PTR [rdi+1496], rax
	movabs rax, 2998380533618898830
	and rax, rcx
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 3805385882173058545
	and rax, rcx
	mov QWORD PTR [rdi+1512], rax
	movabs rax, -4599554755319692296
	and rax, rcx
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 6134573700119673716
	and rax, rcx
	mov QWORD PTR [rdi+1528], rax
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
	mov ecx, 14
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+2957]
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
	jne 28b
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+984]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+1496], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+1144]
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
	mov ebx, 37
210:
	sub rbx, 1
	mov rax, rbx
	mov ecx, 14
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2954]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2952]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2950]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2948]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2946]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2944]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+2956]
	sub rdx, 1
	and rdx, 63
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	mov ecx, 8192
	mul rcx
	lea rdx, {VG_BRAINPOOLP512R1_COMB}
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
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov ecx, 64
211:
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
	movdqu xmm14, XMMWORD PTR [rdx+96]
	pand xmm14, xmm15
	por xmm6, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+112]
	pand xmm14, xmm15
	por xmm7, xmm14
	add rdx, 128
	sub rcx, 1
	jne 211b
	movdqu XMMWORD PTR [rdi+1344], xmm0
	movdqu XMMWORD PTR [rdi+1360], xmm1
	movdqu XMMWORD PTR [rdi+1376], xmm2
	movdqu XMMWORD PTR [rdi+1392], xmm3
	movdqu XMMWORD PTR [rdi+1408], xmm4
	movdqu XMMWORD PTR [rdi+1424], xmm5
	movdqu XMMWORD PTR [rdi+1440], xmm6
	movdqu XMMWORD PTR [rdi+1456], xmm7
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
	xor rcx, -1
	movabs rax, -2930260431521597683
	and rax, rcx
	mov QWORD PTR [rdi+1472], rax
	movabs rax, -2918894611604883078
	and rax, rcx
	mov QWORD PTR [rdi+1480], rax
	movabs rax, 5850843135254232857
	and rax, rcx
	mov QWORD PTR [rdi+1488], rax
	movabs rax, -9029043254863489091
	and rax, rcx
	mov QWORD PTR [rdi+1496], rax
	movabs rax, 2998380533618898830
	and rax, rcx
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 3805385882173058545
	and rax, rcx
	mov QWORD PTR [rdi+1512], rax
	movabs rax, -4599554755319692296
	and rax, rcx
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 6134573700119673716
	and rax, rcx
	mov QWORD PTR [rdi+1528], rax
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
	mov ecx, 14
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+2956]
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
	jne 210b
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
212:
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
	jne 212b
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
213:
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
	jne 213b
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
214:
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
215:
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
	jae 215b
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
	pxor xmm10, xmm10
	pxor xmm11, xmm11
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
	por xmm10, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+176]
	pand xmm14, xmm15
	por xmm11, xmm14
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
	por xmm10, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+368]
	pand xmm14, xmm15
	por xmm11, xmm14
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
	por xmm10, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+560]
	pand xmm14, xmm15
	por xmm11, xmm14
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
	por xmm10, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+752]
	pand xmm14, xmm15
	por xmm11, xmm14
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
	por xmm10, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+944]
	pand xmm14, xmm15
	por xmm11, xmm14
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
	por xmm10, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1136]
	pand xmm14, xmm15
	por xmm11, xmm14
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
	por xmm10, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1328]
	pand xmm14, xmm15
	por xmm11, xmm14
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
	por xmm10, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+1520]
	pand xmm14, xmm15
	por xmm11, xmm14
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
	movdqu XMMWORD PTR [rdi+1504], xmm10
	movdqu XMMWORD PTR [rdi+1520], xmm11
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
	jne 214b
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
	mov QWORD PTR [rsp], r11
	sub rsp, 96
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 96
	add rsp, 8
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

vg_ecdsa_brainpoolp512r1_sign:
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
	mov eax, 64
	cmp rcx, rax
	cmovae rcx, rax
	mov rdi, rsp
	add rdi, 384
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
	mov rax, QWORD PTR [rsi+56]
	bswap rax
	mov QWORD PTR [rsp+64], rax
	movabs rdx, -5366154943270420375
	sub rax, rdx
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsi+48]
	bswap rax
	mov QWORD PTR [rsp+72], rax
	movabs rdx, 2139723849122306781
	sbb rax, rdx
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsi+40]
	bswap rax
	mov QWORD PTR [rsp+80], rax
	movabs rdx, 4721568021488603207
	sbb rax, rdx
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsi+32]
	bswap rax
	mov QWORD PTR [rsp+88], rax
	movabs rdx, 6142448377308718617
	sbb rax, rdx
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsi+24]
	bswap rax
	mov QWORD PTR [rsp+96], rax
	movabs rdx, -2998380533618898832
	sbb rax, rdx
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsi+16]
	bswap rax
	mov QWORD PTR [rsp+104], rax
	movabs rdx, -3805385882173058546
	sbb rax, rdx
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsi+8]
	bswap rax
	mov QWORD PTR [rsp+112], rax
	movabs rdx, 4599554755319692295
	sbb rax, rdx
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov QWORD PTR [rsp+120], rax
	movabs rdx, -6134573700119673717
	sbb rax, rdx
	mov QWORD PTR [rsp+56], rax
	sbb rdx, rdx
	mov rax, QWORD PTR [rsp+64]
	mov rcx, QWORD PTR [rsp]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+304], rax
	mov rax, QWORD PTR [rsp+72]
	mov rcx, QWORD PTR [rsp+8]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+296], rax
	mov rax, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+16]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+288], rax
	mov rax, QWORD PTR [rsp+88]
	mov rcx, QWORD PTR [rsp+24]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+96]
	mov rcx, QWORD PTR [rsp+32]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+272], rax
	mov rax, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+40]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+264], rax
	mov rax, QWORD PTR [rsp+112]
	mov rcx, QWORD PTR [rsp+48]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+256], rax
	mov rax, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+56]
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
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rdi+3553], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rdi+3561], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rdi+3569], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rdi+3577], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rdi+3585], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rdi+3593], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rdi+3601], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rdi+3609], rax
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
	mov ecx, 129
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
	add rdx, 129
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
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rdi+3553], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rdi+3561], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rdi+3569], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rdi+3577], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rdi+3585], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rdi+3593], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rdi+3601], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rdi+3609], rax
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
	mov ecx, 129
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
	add rdx, 129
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
	mov eax, 128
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
	cmp rax, 64
	jb 22b
	mov rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+200]
	mov rdx, rsp
	add rdx, 320
	mov rcx, rsp
	add rcx, 464
	mov r8, QWORD PTR [rsp+184]
	call {vg_ecdsa_brainpoolp512r1_sign_k}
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
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 632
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
	add rsp, 632
	add rsp, 8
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
