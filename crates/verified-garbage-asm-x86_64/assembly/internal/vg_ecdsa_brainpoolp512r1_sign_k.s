// The functions of `src/internal/vg_ecdsa_brainpoolp512r1_sign_k.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_sign_k:
	call {vg_brainpoolp512r1_setup}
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
	add r8, QWORD PTR [rdi+2048]
	mov QWORD PTR [rdi+4608], r8
	mov r8, QWORD PTR [rdi+4616]
	adc r8, QWORD PTR [rdi+2056]
	mov QWORD PTR [rdi+4616], r8
	mov r8, QWORD PTR [rdi+4624]
	adc r8, QWORD PTR [rdi+2064]
	mov QWORD PTR [rdi+4624], r8
	mov r8, QWORD PTR [rdi+4632]
	adc r8, QWORD PTR [rdi+2072]
	mov QWORD PTR [rdi+4632], r8
	mov r8, QWORD PTR [rdi+4640]
	adc r8, QWORD PTR [rdi+2080]
	mov QWORD PTR [rdi+4640], r8
	mov r8, QWORD PTR [rdi+4648]
	adc r8, QWORD PTR [rdi+2088]
	mov QWORD PTR [rdi+4648], r8
	mov r8, QWORD PTR [rdi+4656]
	adc r8, QWORD PTR [rdi+2096]
	mov QWORD PTR [rdi+4656], r8
	mov r8, QWORD PTR [rdi+4664]
	adc r8, QWORD PTR [rdi+2104]
	mov QWORD PTR [rdi+4664], r8
	mov r8, QWORD PTR [rdi+4672]
	adc r8, 0
	mov QWORD PTR [rdi+4672], r8
	xor ebx, ebx
20:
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
	jne 20b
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
21:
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
	jne 21b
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
22:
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
23:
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
	jne 23b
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
	jne 22b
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
24:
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
25:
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
	jne 25b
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
	jne 24b
	call {vg_brainpoolp512r1_inv_mod_p}
	call {vg_brainpoolp512r1_affine_x}
	mov r8, QWORD PTR [rdi+2304]
	mov r9, QWORD PTR [rdi+2312]
	mov r10, QWORD PTR [rdi+2320]
	mov r11, QWORD PTR [rdi+2328]
	mov r12, QWORD PTR [rdi+2336]
	mov r13, QWORD PTR [rdi+2344]
	mov r14, QWORD PTR [rdi+2352]
	mov r15, QWORD PTR [rdi+2360]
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
	sub r8, QWORD PTR [rdi+128]
	sbb r9, QWORD PTR [rdi+136]
	sbb r10, QWORD PTR [rdi+144]
	sbb r11, QWORD PTR [rdi+152]
	sbb r12, QWORD PTR [rdi+160]
	sbb r13, QWORD PTR [rdi+168]
	sbb r14, QWORD PTR [rdi+176]
	sbb r15, QWORD PTR [rdi+184]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+2368], r8
	mov QWORD PTR [rdi+2376], r9
	mov QWORD PTR [rdi+2384], r10
	mov QWORD PTR [rdi+2392], r11
	mov QWORD PTR [rdi+2400], r12
	mov QWORD PTR [rdi+2408], r13
	mov QWORD PTR [rdi+2416], r14
	mov QWORD PTR [rdi+2424], r15
	mov r12, 2048
	mov r13, 704
	mov r14, 2432
	call {vg_brainpoolp512r1_mul_n}
	mov rdx, QWORD PTR [rdi+2112]
	sub rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+2120]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+2128]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+2136]
	sbb rdx, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+2144]
	sbb rdx, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+2152]
	sbb rdx, QWORD PTR [rdi+168]
	mov rdx, QWORD PTR [rdi+2160]
	sbb rdx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+2168]
	sbb rdx, QWORD PTR [rdi+184]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+2112]
	or rdx, QWORD PTR [rdi+2120]
	or rdx, QWORD PTR [rdi+2128]
	or rdx, QWORD PTR [rdi+2136]
	or rdx, QWORD PTR [rdi+2144]
	or rdx, QWORD PTR [rdi+2152]
	or rdx, QWORD PTR [rdi+2160]
	or rdx, QWORD PTR [rdi+2168]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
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
	mov rdx, QWORD PTR [rdi+2368]
	or rdx, QWORD PTR [rdi+2376]
	or rdx, QWORD PTR [rdi+2384]
	or rdx, QWORD PTR [rdi+2392]
	or rdx, QWORD PTR [rdi+2400]
	or rdx, QWORD PTR [rdi+2408]
	or rdx, QWORD PTR [rdi+2416]
	or rdx, QWORD PTR [rdi+2424]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	call {vg_brainpoolp512r1_inv_mod_n}
	mov r12, 2368
	mov r13, 704
	mov r14, 2496
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2112
	mov r13, 704
	mov r14, 2560
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2176
	mov r13, 704
	mov r14, 2624
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2496
	mov r13, 2560
	mov r14, 2688
	call {vg_brainpoolp512r1_mul_n}
	mov r8, QWORD PTR [rdi+2688]
	mov r9, QWORD PTR [rdi+2696]
	mov r10, QWORD PTR [rdi+2704]
	mov r11, QWORD PTR [rdi+2712]
	mov r12, QWORD PTR [rdi+2720]
	mov r13, QWORD PTR [rdi+2728]
	mov r14, QWORD PTR [rdi+2736]
	mov r15, QWORD PTR [rdi+2744]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+2624]
	adc r9, QWORD PTR [rdi+2632]
	adc r10, QWORD PTR [rdi+2640]
	adc r11, QWORD PTR [rdi+2648]
	adc r12, QWORD PTR [rdi+2656]
	adc r13, QWORD PTR [rdi+2664]
	adc r14, QWORD PTR [rdi+2672]
	adc r15, QWORD PTR [rdi+2680]
	adc rcx, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	mov QWORD PTR [rdi+248], r15
	sub r8, QWORD PTR [rdi+128]
	sbb r9, QWORD PTR [rdi+136]
	sbb r10, QWORD PTR [rdi+144]
	sbb r11, QWORD PTR [rdi+152]
	sbb r12, QWORD PTR [rdi+160]
	sbb r13, QWORD PTR [rdi+168]
	sbb r14, QWORD PTR [rdi+176]
	sbb r15, QWORD PTR [rdi+184]
	sbb rcx, 0
	cmovb r8, QWORD PTR [rdi+192]
	cmovb r9, QWORD PTR [rdi+200]
	cmovb r10, QWORD PTR [rdi+208]
	cmovb r11, QWORD PTR [rdi+216]
	cmovb r12, QWORD PTR [rdi+224]
	cmovb r13, QWORD PTR [rdi+232]
	cmovb r14, QWORD PTR [rdi+240]
	cmovb r15, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+2688], r8
	mov QWORD PTR [rdi+2696], r9
	mov QWORD PTR [rdi+2704], r10
	mov QWORD PTR [rdi+2712], r11
	mov QWORD PTR [rdi+2720], r12
	mov QWORD PTR [rdi+2728], r13
	mov QWORD PTR [rdi+2736], r14
	mov QWORD PTR [rdi+2744], r15
	mov r12, 1920
	mov r13, 2688
	mov r14, 2752
	call {vg_brainpoolp512r1_mul_n}
	mov r12, 2752
	mov r13, 320
	mov r14, 2816
	call {vg_brainpoolp512r1_mul_n}
	mov rdx, QWORD PTR [rdi+2816]
	or rdx, QWORD PTR [rdi+2824]
	or rdx, QWORD PTR [rdi+2832]
	or rdx, QWORD PTR [rdi+2840]
	or rdx, QWORD PTR [rdi+2848]
	or rdx, QWORD PTR [rdi+2856]
	or rdx, QWORD PTR [rdi+2864]
	or rdx, QWORD PTR [rdi+2872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rcx, QWORD PTR [rdi+2880]
	mov rax, QWORD PTR [rdi+2368]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [rdi+2376]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+48], rax
	mov rax, QWORD PTR [rdi+2384]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+2392]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+2400]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+2408]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+2416]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+2424]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+2816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+120], rax
	mov rax, QWORD PTR [rdi+2824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+112], rax
	mov rax, QWORD PTR [rdi+2832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+104], rax
	mov rax, QWORD PTR [rdi+2840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+96], rax
	mov rax, QWORD PTR [rdi+2848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+88], rax
	mov rax, QWORD PTR [rdi+2856]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+80], rax
	mov rax, QWORD PTR [rdi+2864]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+72], rax
	mov rax, QWORD PTR [rdi+2872]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+64], rax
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
