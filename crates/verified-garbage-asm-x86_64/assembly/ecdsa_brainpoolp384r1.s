// The functions of `src/ecdsa_brainpoolp384r1.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp384r1_verify:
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
	mov r9, rsp
	add r9, 8
	cmp rdx, 48
	jb 20f
	mov r11, r9
	mov edx, 48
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
	add r11, 48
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
	add r10, 48
	mov rdx, rdi
	add rdx, 1
	call {vg_brainpoolp384r1_setup}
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
	call {vg_brainpoolp384r1_peer}
	call {vg_brainpoolp384r1_check_point}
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
	mov r8, 1504
	mov r9, 544
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1840], r14
	mov QWORD PTR [rdi+1848], r15
	mov QWORD PTR [rdi+1856], r8
	mov QWORD PTR [rdi+1864], r9
	mov QWORD PTR [rdi+1872], r10
	mov QWORD PTR [rdi+1880], r11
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
	movabs rax, 6701036469587655571
	mov QWORD PTR [rdi+4048], rax
	movabs rax, 5042850204774317244
	mov QWORD PTR [rdi+1504], rax
	movabs rax, 522565147160571141
	mov QWORD PTR [rdi+1512], rax
	movabs rax, 5603606694623445263
	mov QWORD PTR [rdi+1520], rax
	movabs rax, -6375911027410219804
	mov QWORD PTR [rdi+1528], rax
	movabs rax, 5015423739959458085
	mov QWORD PTR [rdi+1536], rax
	movabs rax, -8939912497501168851
	mov QWORD PTR [rdi+1544], rax
	call {vg_inv6}
	mov r8, 1600
	mov r9, 544
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1984], r14
	mov QWORD PTR [rdi+1992], r15
	mov QWORD PTR [rdi+2000], r8
	mov QWORD PTR [rdi+2008], r9
	mov QWORD PTR [rdi+2016], r10
	mov QWORD PTR [rdi+2024], r11
	mov r8, 1552
	mov r9, 544
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1936], r14
	mov QWORD PTR [rdi+1944], r15
	mov QWORD PTR [rdi+1952], r8
	mov QWORD PTR [rdi+1960], r9
	mov QWORD PTR [rdi+1968], r10
	mov QWORD PTR [rdi+1976], r11
	mov r8, 1984
	mov r9, 1456
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+2032], r14
	mov QWORD PTR [rdi+2040], r15
	mov QWORD PTR [rdi+2048], r8
	mov QWORD PTR [rdi+2056], r9
	mov QWORD PTR [rdi+2064], r10
	mov QWORD PTR [rdi+2072], r11
	mov r8, 1936
	mov r9, 1456
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+2080], r14
	mov QWORD PTR [rdi+2088], r15
	mov QWORD PTR [rdi+2096], r8
	mov QWORD PTR [rdi+2104], r9
	mov QWORD PTR [rdi+2112], r10
	mov QWORD PTR [rdi+2120], r11
	mov r8, 2032
	mov r9, 256
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1696], r14
	mov QWORD PTR [rdi+1704], r15
	mov QWORD PTR [rdi+1712], r8
	mov QWORD PTR [rdi+1720], r9
	mov QWORD PTR [rdi+1728], r10
	mov QWORD PTR [rdi+1736], r11
	mov r8, 2080
	mov r9, 256
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1744], r14
	mov QWORD PTR [rdi+1752], r15
	mov QWORD PTR [rdi+1760], r8
	mov QWORD PTR [rdi+1768], r9
	mov QWORD PTR [rdi+1776], r10
	mov QWORD PTR [rdi+1784], r11
	movabs rax, -2144866816575550131
	mov QWORD PTR [rdi+3472], rax
	movabs rax, 1757147847335091831
	mov QWORD PTR [rdi+3480], rax
	movabs rax, 8103322398012337452
	mov QWORD PTR [rdi+3488], rax
	movabs rax, 8460090493778646182
	mov QWORD PTR [rdi+3496], rax
	movabs rax, -553581835858419952
	mov QWORD PTR [rdi+3504], rax
	movabs rax, 4153287245637601643
	mov QWORD PTR [rdi+3512], rax
	xor eax, eax
	mov QWORD PTR [rdi+3520], rax
	mov r8, QWORD PTR [rdi+3472]
	add r8, QWORD PTR [rdi+1696]
	mov QWORD PTR [rdi+3472], r8
	mov r8, QWORD PTR [rdi+3480]
	adc r8, QWORD PTR [rdi+1704]
	mov QWORD PTR [rdi+3480], r8
	mov r8, QWORD PTR [rdi+3488]
	adc r8, QWORD PTR [rdi+1712]
	mov QWORD PTR [rdi+3488], r8
	mov r8, QWORD PTR [rdi+3496]
	adc r8, QWORD PTR [rdi+1720]
	mov QWORD PTR [rdi+3496], r8
	mov r8, QWORD PTR [rdi+3504]
	adc r8, QWORD PTR [rdi+1728]
	mov QWORD PTR [rdi+3504], r8
	mov r8, QWORD PTR [rdi+3512]
	adc r8, QWORD PTR [rdi+1736]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, 0
	mov QWORD PTR [rdi+3520], r8
	xor ebx, ebx
26:
	movzx eax, BYTE PTR [rdi+rbx*1+3472]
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
	cmp rbx, 56
	jne 26b
	call {vg_brainpoolp384r1_comb_g}
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+2032], rax
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+2040], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+2048], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+2056], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+2064], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+2072], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+2080], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+2088], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+2096], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+2104], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+2112], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+2120], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+1840], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+1848], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+1856], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+1864], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+1872], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+1880], rax
	xor eax, eax
	mov QWORD PTR [rdi+736], rax
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], rax
	mov QWORD PTR [rdi+760], rax
	mov QWORD PTR [rdi+768], rax
	mov QWORD PTR [rdi+776], rax
	movabs rax, 8698984072815842221
	mov QWORD PTR [rdi+784], rax
	movabs rax, 5993262882146674062
	mov QWORD PTR [rdi+792], rax
	movabs rax, -1347097566612230436
	mov QWORD PTR [rdi+800], rax
	movabs rax, -1526563086152259253
	mov QWORD PTR [rdi+808], rax
	movabs rax, -1107163671716839904
	mov QWORD PTR [rdi+816], rax
	movabs rax, 8306574491275203287
	mov QWORD PTR [rdi+824], rax
	xor eax, eax
	mov QWORD PTR [rdi+832], rax
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], rax
	mov QWORD PTR [rdi+856], rax
	mov QWORD PTR [rdi+864], rax
	mov QWORD PTR [rdi+872], rax
	movabs rax, -8608480567731124088
	mov QWORD PTR [rdi+3472], rax
	mov QWORD PTR [rdi+3480], rax
	mov QWORD PTR [rdi+3488], rax
	mov QWORD PTR [rdi+3496], rax
	mov QWORD PTR [rdi+3504], rax
	mov QWORD PTR [rdi+3512], rax
	mov eax, 8
	mov QWORD PTR [rdi+3520], rax
	mov r8, QWORD PTR [rdi+3472]
	add r8, QWORD PTR [rdi+1744]
	mov QWORD PTR [rdi+3472], r8
	mov r8, QWORD PTR [rdi+3480]
	adc r8, QWORD PTR [rdi+1752]
	mov QWORD PTR [rdi+3480], r8
	mov r8, QWORD PTR [rdi+3488]
	adc r8, QWORD PTR [rdi+1760]
	mov QWORD PTR [rdi+3488], r8
	mov r8, QWORD PTR [rdi+3496]
	adc r8, QWORD PTR [rdi+1768]
	mov QWORD PTR [rdi+3496], r8
	mov r8, QWORD PTR [rdi+3504]
	adc r8, QWORD PTR [rdi+1776]
	mov QWORD PTR [rdi+3504], r8
	mov r8, QWORD PTR [rdi+3512]
	adc r8, QWORD PTR [rdi+1784]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, 0
	mov QWORD PTR [rdi+3520], r8
	xor ebx, ebx
27:
	movzx eax, BYTE PTR [rdi+rbx*1+3472]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3568], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3569], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3570], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3571], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3572], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3573], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3574], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3575], dl
	add rbx, 1
	cmp rbx, 56
	jne 27b
	call {vg_brainpoolp384r1_window}
	mov rax, QWORD PTR [rdi+2032]
	mov QWORD PTR [rdi+1024], rax
	mov rax, QWORD PTR [rdi+2040]
	mov QWORD PTR [rdi+1032], rax
	mov rax, QWORD PTR [rdi+2048]
	mov QWORD PTR [rdi+1040], rax
	mov rax, QWORD PTR [rdi+2056]
	mov QWORD PTR [rdi+1048], rax
	mov rax, QWORD PTR [rdi+2064]
	mov QWORD PTR [rdi+1056], rax
	mov rax, QWORD PTR [rdi+2072]
	mov QWORD PTR [rdi+1064], rax
	mov rax, QWORD PTR [rdi+2080]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+2088]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+2096]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+2104]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+2112]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+2120]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1840]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1848]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1856]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1864]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1872]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1880]
	mov QWORD PTR [rdi+1160], rax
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
	call {vg_inv6}
	mov r8, 736
	mov r9, 1456
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1696], r14
	mov QWORD PTR [rdi+1704], r15
	mov QWORD PTR [rdi+1712], r8
	mov QWORD PTR [rdi+1720], r9
	mov QWORD PTR [rdi+1728], r10
	mov QWORD PTR [rdi+1736], r11
	mov r8, 1696
	mov r9, 256
	call {vg_brainpoolp384r1_mul_p}
	mov QWORD PTR [rdi+1744], r14
	mov QWORD PTR [rdi+1752], r15
	mov QWORD PTR [rdi+1760], r8
	mov QWORD PTR [rdi+1768], r9
	mov QWORD PTR [rdi+1776], r10
	mov QWORD PTR [rdi+1784], r11
	mov r8, 1744
	mov r9, 544
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1888], r14
	mov QWORD PTR [rdi+1896], r15
	mov QWORD PTR [rdi+1904], r8
	mov QWORD PTR [rdi+1912], r9
	mov QWORD PTR [rdi+1920], r10
	mov QWORD PTR [rdi+1928], r11
	mov r8, QWORD PTR [rdi+1888]
	mov r9, QWORD PTR [rdi+1896]
	mov r10, QWORD PTR [rdi+1904]
	mov r11, QWORD PTR [rdi+1912]
	mov r12, QWORD PTR [rdi+1920]
	mov r13, QWORD PTR [rdi+1928]
	sub r8, QWORD PTR [rdi+1936]
	sbb r9, QWORD PTR [rdi+1944]
	sbb r10, QWORD PTR [rdi+1952]
	sbb r11, QWORD PTR [rdi+1960]
	sbb r12, QWORD PTR [rdi+1968]
	sbb r13, QWORD PTR [rdi+1976]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+4048], rdx
	mov rdx, QWORD PTR [rdi+120]
	and rdx, rax
	mov QWORD PTR [rdi+4056], rdx
	mov rdx, QWORD PTR [rdi+128]
	and rdx, rax
	mov QWORD PTR [rdi+4064], rdx
	mov rdx, QWORD PTR [rdi+136]
	and rdx, rax
	mov QWORD PTR [rdi+4072], rdx
	mov rdx, QWORD PTR [rdi+144]
	and rdx, rax
	mov QWORD PTR [rdi+4080], rdx
	mov rdx, QWORD PTR [rdi+152]
	and rdx, rax
	mov QWORD PTR [rdi+4088], rdx
	add r8, QWORD PTR [rdi+4048]
	adc r9, QWORD PTR [rdi+4056]
	adc r10, QWORD PTR [rdi+4064]
	adc r11, QWORD PTR [rdi+4072]
	adc r12, QWORD PTR [rdi+4080]
	adc r13, QWORD PTR [rdi+4088]
	mov QWORD PTR [rdi+1984], r8
	mov QWORD PTR [rdi+1992], r9
	mov QWORD PTR [rdi+2000], r10
	mov QWORD PTR [rdi+2008], r11
	mov QWORD PTR [rdi+2016], r12
	mov QWORD PTR [rdi+2024], r13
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
	mov rdx, QWORD PTR [rdi+1984]
	or rdx, QWORD PTR [rdi+1992]
	or rdx, QWORD PTR [rdi+2000]
	or rdx, QWORD PTR [rdi+2008]
	or rdx, QWORD PTR [rdi+2016]
	or rdx, QWORD PTR [rdi+2024]
	cmp rdx, 1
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
	mov QWORD PTR [rsp], r11
	sub rsp, 104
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

vg_ecdsa_brainpoolp384r1_sign:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	mov rcx, r8
	mov r10, QWORD PTR [r9+32]
	mov r11, QWORD PTR [r9+40]
	push r9
	.cfi_def_cfa_offset 24
	push rax
	.cfi_def_cfa_offset 32
	push rax
	.cfi_def_cfa_offset 40
	push rax
	.cfi_def_cfa_offset 48
	push rax
	.cfi_def_cfa_offset 56
	push rax
	.cfi_def_cfa_offset 64
	push rax
	.cfi_def_cfa_offset 72
	push rax
	.cfi_def_cfa_offset 80
	push rax
	.cfi_def_cfa_offset 88
	push rax
	.cfi_def_cfa_offset 96
	push rax
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	push rax
	.cfi_def_cfa_offset 120
	push rax
	.cfi_def_cfa_offset 128
	push rax
	.cfi_def_cfa_offset 136
	push rax
	.cfi_def_cfa_offset 144
	push rax
	.cfi_def_cfa_offset 152
	push rax
	.cfi_def_cfa_offset 160
	push rax
	.cfi_def_cfa_offset 168
	push rax
	.cfi_def_cfa_offset 176
	push rax
	.cfi_def_cfa_offset 184
	push rax
	.cfi_def_cfa_offset 192
	push rax
	.cfi_def_cfa_offset 200
	push rax
	.cfi_def_cfa_offset 208
	push rax
	.cfi_def_cfa_offset 216
	push rax
	.cfi_def_cfa_offset 224
	push rax
	.cfi_def_cfa_offset 232
	push rax
	.cfi_def_cfa_offset 240
	push rax
	.cfi_def_cfa_offset 248
	push rax
	.cfi_def_cfa_offset 256
	push rax
	.cfi_def_cfa_offset 264
	push rax
	.cfi_def_cfa_offset 272
	push rax
	.cfi_def_cfa_offset 280
	push rax
	.cfi_def_cfa_offset 288
	push rax
	.cfi_def_cfa_offset 296
	push rax
	.cfi_def_cfa_offset 304
	push rax
	.cfi_def_cfa_offset 312
	push rax
	.cfi_def_cfa_offset 320
	push rax
	.cfi_def_cfa_offset 328
	push rax
	.cfi_def_cfa_offset 336
	push rax
	.cfi_def_cfa_offset 344
	push rax
	.cfi_def_cfa_offset 352
	push rax
	.cfi_def_cfa_offset 360
	push rax
	.cfi_def_cfa_offset 368
	push rax
	.cfi_def_cfa_offset 376
	push rax
	.cfi_def_cfa_offset 384
	push rax
	.cfi_def_cfa_offset 392
	push r11
	.cfi_def_cfa_offset 400
	push r10
	.cfi_def_cfa_offset 408
	push rdi
	.cfi_def_cfa_offset 416
	push rsi
	.cfi_def_cfa_offset 424
	push rdx
	.cfi_def_cfa_offset 432
	push rcx
	.cfi_def_cfa_offset 440
	push rax
	.cfi_def_cfa_offset 448
	push rax
	.cfi_def_cfa_offset 456
	push rax
	.cfi_def_cfa_offset 464
	push rax
	.cfi_def_cfa_offset 472
	push rax
	.cfi_def_cfa_offset 480
	push rax
	.cfi_def_cfa_offset 488
	push rax
	.cfi_def_cfa_offset 496
	push rax
	.cfi_def_cfa_offset 504
	push rax
	.cfi_def_cfa_offset 512
	push rax
	.cfi_def_cfa_offset 520
	push rax
	.cfi_def_cfa_offset 528
	push rax
	.cfi_def_cfa_offset 536
	push rax
	.cfi_def_cfa_offset 544
	push rax
	.cfi_def_cfa_offset 552
	push rax
	.cfi_def_cfa_offset 560
	push rax
	.cfi_def_cfa_offset 568
	push rax
	.cfi_def_cfa_offset 576
	push rax
	.cfi_def_cfa_offset 584
	push rax
	.cfi_def_cfa_offset 592
	push rax
	.cfi_def_cfa_offset 600
	push rax
	.cfi_def_cfa_offset 608
	push rax
	.cfi_def_cfa_offset 616
	push rax
	.cfi_def_cfa_offset 624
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
	movabs rdx, 4289733633151100261
	sub rax, rdx
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsi+32]
	bswap rax
	mov QWORD PTR [rsp+72], rax
	movabs rdx, -3514295694670183664
	sbb rax, rdx
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsi+24]
	bswap rax
	mov QWORD PTR [rsp+80], rax
	movabs rdx, 2240099277684876711
	sbb rax, rdx
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsi+16]
	bswap rax
	mov QWORD PTR [rsp+88], rax
	movabs rdx, 1526563086152259251
	sbb rax, rdx
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsi+8]
	bswap rax
	mov QWORD PTR [rsp+96], rax
	movabs rdx, 1107163671716839903
	sbb rax, rdx
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov QWORD PTR [rsp+104], rax
	movabs rdx, -8306574491275203288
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
	cmp rax, 48
	jb 22b
	mov rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+200]
	mov rdx, rsp
	add rdx, 320
	mov rcx, rsp
	add rcx, 464
	mov r8, QWORD PTR [rsp+184]
	call {vg_ecdsa_brainpoolp384r1_sign_k}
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
	.cfi_def_cfa_offset 616
	pop rcx
	.cfi_def_cfa_offset 608
	pop rcx
	.cfi_def_cfa_offset 600
	pop rcx
	.cfi_def_cfa_offset 592
	pop rcx
	.cfi_def_cfa_offset 584
	pop rcx
	.cfi_def_cfa_offset 576
	pop rcx
	.cfi_def_cfa_offset 568
	pop rcx
	.cfi_def_cfa_offset 560
	pop rcx
	.cfi_def_cfa_offset 552
	pop rcx
	.cfi_def_cfa_offset 544
	pop rcx
	.cfi_def_cfa_offset 536
	pop rcx
	.cfi_def_cfa_offset 528
	pop rcx
	.cfi_def_cfa_offset 520
	pop rcx
	.cfi_def_cfa_offset 512
	pop rcx
	.cfi_def_cfa_offset 504
	pop rcx
	.cfi_def_cfa_offset 496
	pop rcx
	.cfi_def_cfa_offset 488
	pop rcx
	.cfi_def_cfa_offset 480
	pop rcx
	.cfi_def_cfa_offset 472
	pop rcx
	.cfi_def_cfa_offset 464
	pop rcx
	.cfi_def_cfa_offset 456
	pop rcx
	.cfi_def_cfa_offset 448
	pop rcx
	.cfi_def_cfa_offset 440
	pop rcx
	.cfi_def_cfa_offset 432
	pop rcx
	.cfi_def_cfa_offset 424
	pop rcx
	.cfi_def_cfa_offset 416
	pop rcx
	.cfi_def_cfa_offset 408
	pop rcx
	.cfi_def_cfa_offset 400
	pop rcx
	.cfi_def_cfa_offset 392
	pop rcx
	.cfi_def_cfa_offset 384
	pop rcx
	.cfi_def_cfa_offset 376
	pop rcx
	.cfi_def_cfa_offset 368
	pop rcx
	.cfi_def_cfa_offset 360
	pop rcx
	.cfi_def_cfa_offset 352
	pop rcx
	.cfi_def_cfa_offset 344
	pop rcx
	.cfi_def_cfa_offset 336
	pop rcx
	.cfi_def_cfa_offset 328
	pop rcx
	.cfi_def_cfa_offset 320
	pop rcx
	.cfi_def_cfa_offset 312
	pop rcx
	.cfi_def_cfa_offset 304
	pop rcx
	.cfi_def_cfa_offset 296
	pop rcx
	.cfi_def_cfa_offset 288
	pop rcx
	.cfi_def_cfa_offset 280
	pop rcx
	.cfi_def_cfa_offset 272
	pop rcx
	.cfi_def_cfa_offset 264
	pop rcx
	.cfi_def_cfa_offset 256
	pop rcx
	.cfi_def_cfa_offset 248
	pop rcx
	.cfi_def_cfa_offset 240
	pop rcx
	.cfi_def_cfa_offset 232
	pop rcx
	.cfi_def_cfa_offset 224
	pop rcx
	.cfi_def_cfa_offset 216
	pop rcx
	.cfi_def_cfa_offset 208
	pop rcx
	.cfi_def_cfa_offset 200
	pop rcx
	.cfi_def_cfa_offset 192
	pop rcx
	.cfi_def_cfa_offset 184
	pop rcx
	.cfi_def_cfa_offset 176
	pop rcx
	.cfi_def_cfa_offset 168
	pop rcx
	.cfi_def_cfa_offset 160
	pop rcx
	.cfi_def_cfa_offset 152
	pop rcx
	.cfi_def_cfa_offset 144
	pop rcx
	.cfi_def_cfa_offset 136
	pop rcx
	.cfi_def_cfa_offset 128
	pop rcx
	.cfi_def_cfa_offset 120
	pop rcx
	.cfi_def_cfa_offset 112
	pop rcx
	.cfi_def_cfa_offset 104
	pop rcx
	.cfi_def_cfa_offset 96
	pop rcx
	.cfi_def_cfa_offset 88
	pop rcx
	.cfi_def_cfa_offset 80
	pop rcx
	.cfi_def_cfa_offset 72
	pop rcx
	.cfi_def_cfa_offset 64
	pop rcx
	.cfi_def_cfa_offset 56
	pop rcx
	.cfi_def_cfa_offset 48
	pop rcx
	.cfi_def_cfa_offset 40
	pop rcx
	.cfi_def_cfa_offset 32
	pop rcx
	.cfi_def_cfa_offset 24
	pop rcx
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
	mov QWORD PTR [rsp], r11
	sub rsp, 632
	.cfi_def_cfa_offset 656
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
