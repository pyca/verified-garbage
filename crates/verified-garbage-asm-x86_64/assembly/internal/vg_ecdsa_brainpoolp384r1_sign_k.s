// The functions of `src/internal/vg_ecdsa_brainpoolp384r1_sign_k.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp384r1_sign_k:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	call {vg_brainpoolp384r1_setup}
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
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3472], r8
	mov r8, QWORD PTR [rdi+3480]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3480], r8
	mov r8, QWORD PTR [rdi+3488]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3488], r8
	mov r8, QWORD PTR [rdi+3496]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3496], r8
	mov r8, QWORD PTR [rdi+3504]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+3504], r8
	mov r8, QWORD PTR [rdi+3512]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, 0
	mov QWORD PTR [rdi+3520], r8
	xor ebx, ebx
20:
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
	jne 20b
	call {vg_brainpoolp384r1_comb_g}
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
	call {vg_brainpoolp384r1_affine_x}
	mov r8, QWORD PTR [rdi+1744]
	mov r9, QWORD PTR [rdi+1752]
	mov r10, QWORD PTR [rdi+1760]
	mov r11, QWORD PTR [rdi+1768]
	mov r12, QWORD PTR [rdi+1776]
	mov r13, QWORD PTR [rdi+1784]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+208]
	adc r9, QWORD PTR [rdi+216]
	adc r10, QWORD PTR [rdi+224]
	adc r11, QWORD PTR [rdi+232]
	adc r12, QWORD PTR [rdi+240]
	adc r13, QWORD PTR [rdi+248]
	adc r14, 0
	mov QWORD PTR [rdi+4048], r8
	mov QWORD PTR [rdi+4056], r9
	mov QWORD PTR [rdi+4064], r10
	mov QWORD PTR [rdi+4072], r11
	mov QWORD PTR [rdi+4080], r12
	mov QWORD PTR [rdi+4088], r13
	sub r8, QWORD PTR [rdi+112]
	sbb r9, QWORD PTR [rdi+120]
	sbb r10, QWORD PTR [rdi+128]
	sbb r11, QWORD PTR [rdi+136]
	sbb r12, QWORD PTR [rdi+144]
	sbb r13, QWORD PTR [rdi+152]
	sbb r14, 0
	cmovb r8, QWORD PTR [rdi+4048]
	cmovb r9, QWORD PTR [rdi+4056]
	cmovb r10, QWORD PTR [rdi+4064]
	cmovb r11, QWORD PTR [rdi+4072]
	cmovb r12, QWORD PTR [rdi+4080]
	cmovb r13, QWORD PTR [rdi+4088]
	mov QWORD PTR [rdi+1792], r8
	mov QWORD PTR [rdi+1800], r9
	mov QWORD PTR [rdi+1808], r10
	mov QWORD PTR [rdi+1816], r11
	mov QWORD PTR [rdi+1824], r12
	mov QWORD PTR [rdi+1832], r13
	mov r8, 1552
	mov r9, 544
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1840], r14
	mov QWORD PTR [rdi+1848], r15
	mov QWORD PTR [rdi+1856], r8
	mov QWORD PTR [rdi+1864], r9
	mov QWORD PTR [rdi+1872], r10
	mov QWORD PTR [rdi+1880], r11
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
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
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
	mov rdx, QWORD PTR [rdi+1792]
	or rdx, QWORD PTR [rdi+1800]
	or rdx, QWORD PTR [rdi+1808]
	or rdx, QWORD PTR [rdi+1816]
	or rdx, QWORD PTR [rdi+1824]
	or rdx, QWORD PTR [rdi+1832]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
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
	mov r8, 1792
	mov r9, 544
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1888], r14
	mov QWORD PTR [rdi+1896], r15
	mov QWORD PTR [rdi+1904], r8
	mov QWORD PTR [rdi+1912], r9
	mov QWORD PTR [rdi+1920], r10
	mov QWORD PTR [rdi+1928], r11
	mov r8, 1600
	mov r9, 544
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1936], r14
	mov QWORD PTR [rdi+1944], r15
	mov QWORD PTR [rdi+1952], r8
	mov QWORD PTR [rdi+1960], r9
	mov QWORD PTR [rdi+1968], r10
	mov QWORD PTR [rdi+1976], r11
	mov r8, 1648
	mov r9, 544
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+1984], r14
	mov QWORD PTR [rdi+1992], r15
	mov QWORD PTR [rdi+2000], r8
	mov QWORD PTR [rdi+2008], r9
	mov QWORD PTR [rdi+2016], r10
	mov QWORD PTR [rdi+2024], r11
	mov r8, 1888
	mov r9, 1936
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+2032], r14
	mov QWORD PTR [rdi+2040], r15
	mov QWORD PTR [rdi+2048], r8
	mov QWORD PTR [rdi+2056], r9
	mov QWORD PTR [rdi+2064], r10
	mov QWORD PTR [rdi+2072], r11
	mov r8, QWORD PTR [rdi+2032]
	mov r9, QWORD PTR [rdi+2040]
	mov r10, QWORD PTR [rdi+2048]
	mov r11, QWORD PTR [rdi+2056]
	mov r12, QWORD PTR [rdi+2064]
	mov r13, QWORD PTR [rdi+2072]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1984]
	adc r9, QWORD PTR [rdi+1992]
	adc r10, QWORD PTR [rdi+2000]
	adc r11, QWORD PTR [rdi+2008]
	adc r12, QWORD PTR [rdi+2016]
	adc r13, QWORD PTR [rdi+2024]
	adc r14, 0
	mov QWORD PTR [rdi+4048], r8
	mov QWORD PTR [rdi+4056], r9
	mov QWORD PTR [rdi+4064], r10
	mov QWORD PTR [rdi+4072], r11
	mov QWORD PTR [rdi+4080], r12
	mov QWORD PTR [rdi+4088], r13
	sub r8, QWORD PTR [rdi+112]
	sbb r9, QWORD PTR [rdi+120]
	sbb r10, QWORD PTR [rdi+128]
	sbb r11, QWORD PTR [rdi+136]
	sbb r12, QWORD PTR [rdi+144]
	sbb r13, QWORD PTR [rdi+152]
	sbb r14, 0
	cmovb r8, QWORD PTR [rdi+4048]
	cmovb r9, QWORD PTR [rdi+4056]
	cmovb r10, QWORD PTR [rdi+4064]
	cmovb r11, QWORD PTR [rdi+4072]
	cmovb r12, QWORD PTR [rdi+4080]
	cmovb r13, QWORD PTR [rdi+4088]
	mov QWORD PTR [rdi+2032], r8
	mov QWORD PTR [rdi+2040], r9
	mov QWORD PTR [rdi+2048], r10
	mov QWORD PTR [rdi+2056], r11
	mov QWORD PTR [rdi+2064], r12
	mov QWORD PTR [rdi+2072], r13
	mov r8, 1456
	mov r9, 2032
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+2080], r14
	mov QWORD PTR [rdi+2088], r15
	mov QWORD PTR [rdi+2096], r8
	mov QWORD PTR [rdi+2104], r9
	mov QWORD PTR [rdi+2112], r10
	mov QWORD PTR [rdi+2120], r11
	mov r8, 2080
	mov r9, 256
	call {vg_brainpoolp384r1_mul_n}
	mov QWORD PTR [rdi+2128], r14
	mov QWORD PTR [rdi+2136], r15
	mov QWORD PTR [rdi+2144], r8
	mov QWORD PTR [rdi+2152], r9
	mov QWORD PTR [rdi+2160], r10
	mov QWORD PTR [rdi+2168], r11
	mov rdx, QWORD PTR [rdi+2128]
	or rdx, QWORD PTR [rdi+2136]
	or rdx, QWORD PTR [rdi+2144]
	or rdx, QWORD PTR [rdi+2152]
	or rdx, QWORD PTR [rdi+2160]
	or rdx, QWORD PTR [rdi+2168]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rcx, QWORD PTR [rdi+2176]
	mov rax, QWORD PTR [rdi+1792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+1800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+2128]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+88], rax
	mov rax, QWORD PTR [rdi+2136]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+80], rax
	mov rax, QWORD PTR [rdi+2144]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+72], rax
	mov rax, QWORD PTR [rdi+2152]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+64], rax
	mov rax, QWORD PTR [rdi+2160]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [rdi+2168]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+48], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.cfi_endproc
	.p2align 6
