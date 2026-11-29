// The functions of `src/ec_brainpoolp384r1.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp384r1_public_key:
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_brainpoolp384r1_setup}
	call {vg_brainpoolp384r1_bits_p}
	call {vg_brainpoolp384r1_bits_n}
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+456]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+464]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+472]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+488]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+496]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+504]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [rdi+824], rax
	movq xmm0, rbx
	movq xmm1, rbp
	movq xmm2, r12
	movq xmm3, r13
	movq xmm4, r14
	movq xmm5, r15
	mov ebx, 0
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
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+1496], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+1984], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+1992], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+2000], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+2008], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+2016], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+2024], rax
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
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+344]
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
	movabs rax, -3041344086283733004
	mov QWORD PTR [rdi+1504], rax
	movabs rax, -740490093907602121
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 6227117305712425834
	mov QWORD PTR [rdi+1520], rax
	movabs rax, 3500483756195816918
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 8231616977324551736
	mov QWORD PTR [rdi+1536], rax
	movabs rax, 4827945035257030358
	mov QWORD PTR [rdi+1544], rax
	mov ebx, 384
21:
	sub rbx, 1
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+1024], rax
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+1032], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+1040], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+1048], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+1056], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+1064], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+1160], rax
	call {vg_brainpoolp384r1_add_complete}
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
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1024], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1032], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+1040], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+1048], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+1056], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+1064], rax
	mov rax, QWORD PTR [rdi+1984]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1992]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+2000]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+2008]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+2016]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+2024]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+1160], rax
	call {vg_brainpoolp384r1_add_complete}
	movzx eax, BYTE PTR [rdi+rbx*1+2224]
	mov ecx, 0
	sub rcx, rax
	mov rax, QWORD PTR [rdi+736]
	mov rdx, QWORD PTR [rdi+880]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+744]
	mov rdx, QWORD PTR [rdi+888]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+752]
	mov rdx, QWORD PTR [rdi+896]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+760]
	mov rdx, QWORD PTR [rdi+904]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+768]
	mov rdx, QWORD PTR [rdi+912]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+776]
	mov rdx, QWORD PTR [rdi+920]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+784]
	mov rdx, QWORD PTR [rdi+928]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+792]
	mov rdx, QWORD PTR [rdi+936]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+800]
	mov rdx, QWORD PTR [rdi+944]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+808]
	mov rdx, QWORD PTR [rdi+952]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+816]
	mov rdx, QWORD PTR [rdi+960]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+824]
	mov rdx, QWORD PTR [rdi+968]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+832]
	mov rdx, QWORD PTR [rdi+976]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+840]
	mov rdx, QWORD PTR [rdi+984]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+848]
	mov rdx, QWORD PTR [rdi+992]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+856]
	mov rdx, QWORD PTR [rdi+1000]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+864]
	mov rdx, QWORD PTR [rdi+1008]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+872]
	mov rdx, QWORD PTR [rdi+1016]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+872], rax
	test rbx, rbx
	jne 21b
	movq rbx, xmm0
	movq rbp, xmm1
	movq r12, xmm2
	movq r13, xmm3
	movq r14, xmm4
	movq r15, xmm5
	movabs rax, -7318726059172640731
	mov QWORD PTR [rdi+4048], rax
	movabs rax, -586486571486804605
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 6766638456415795339
	mov QWORD PTR [rdi+1512], rax
	movabs rax, -9107168007822609589
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -5576894098435515955
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 2869498983058621141
	mov QWORD PTR [rdi+1536], rax
	movabs rax, 2037418597637894101
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6_mod_p}
	call {vg_brainpoolp384r1_affine_x}
	mov r8, 784
	mov r9, 1456
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1888], r14
	mov QWORD PTR [rdi+1896], r15
	mov QWORD PTR [rdi+1904], r8
	mov QWORD PTR [rdi+1912], r9
	mov QWORD PTR [rdi+1920], r10
	mov QWORD PTR [rdi+1928], r11
	mov r8, 1888
	mov r9, 256
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+2128], r14
	mov QWORD PTR [rdi+2136], r15
	mov QWORD PTR [rdi+2144], r8
	mov QWORD PTR [rdi+2152], r9
	mov QWORD PTR [rdi+2160], r10
	mov QWORD PTR [rdi+2168], r11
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
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	mov ecx, 0
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	mov ecx, 0
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rcx, QWORD PTR [rdi+2176]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+1744]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1752]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1760]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+1768]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+1776]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
	mov rax, QWORD PTR [rdi+2128]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+89], rax
	mov rax, QWORD PTR [rdi+2136]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+81], rax
	mov rax, QWORD PTR [rdi+2144]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+73], rax
	mov rax, QWORD PTR [rdi+2152]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+65], rax
	mov rax, QWORD PTR [rdi+2160]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+57], rax
	mov rax, QWORD PTR [rdi+2168]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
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
