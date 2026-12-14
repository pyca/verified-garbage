// The functions of `src/internal/vg_ecdsa_brainpoolp320r1_sign_k.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp320r1_sign_k:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	call {vg_brainpoolp320r1_setup}
	movabs rax, 4375059375259989623
	mov QWORD PTR [rdi+2904], rax
	movabs rax, 7591917353722237835
	mov QWORD PTR [rdi+2912], rax
	movabs rax, 231961962978244270
	mov QWORD PTR [rdi+2920], rax
	movabs rax, 1108382283963764685
	mov QWORD PTR [rdi+2928], rax
	movabs rax, 1608027440106559524
	mov QWORD PTR [rdi+2936], rax
	xor eax, eax
	mov QWORD PTR [rdi+2944], rax
	mov r8, QWORD PTR [rdi+2904]
	add r8, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+2904], r8
	mov r8, QWORD PTR [rdi+2912]
	adc r8, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+2912], r8
	mov r8, QWORD PTR [rdi+2920]
	adc r8, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+2920], r8
	mov r8, QWORD PTR [rdi+2928]
	adc r8, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+2928], r8
	mov r8, QWORD PTR [rdi+2936]
	adc r8, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+2936], r8
	mov r8, QWORD PTR [rdi+2944]
	adc r8, 0
	mov QWORD PTR [rdi+2944], r8
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+2904]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1864], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1865], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1866], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1867], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1868], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1869], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1870], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1871], dl
	add rbx, 1
	cmp rbx, 48
	jne 20b
	call {vg_brainpoolp320r1_comb_g}
	call {vg_brainpoolp320r1_inv_mod_p}
	call {vg_brainpoolp320r1_affine_x}
	mov r8, QWORD PTR [rdi+1464]
	mov r9, QWORD PTR [rdi+1472]
	mov r10, QWORD PTR [rdi+1480]
	mov r11, QWORD PTR [rdi+1488]
	mov r12, QWORD PTR [rdi+1496]
	xor r13d, r13d
	add r8, QWORD PTR [rdi+184]
	adc r9, QWORD PTR [rdi+192]
	adc r10, QWORD PTR [rdi+200]
	adc r11, QWORD PTR [rdi+208]
	adc r12, QWORD PTR [rdi+216]
	adc r13, 0
	mov QWORD PTR [rdi+144], r8
	mov QWORD PTR [rdi+152], r9
	mov QWORD PTR [rdi+160], r10
	mov QWORD PTR [rdi+168], r11
	mov QWORD PTR [rdi+176], r12
	sub r8, QWORD PTR [rdi+104]
	sbb r9, QWORD PTR [rdi+112]
	sbb r10, QWORD PTR [rdi+120]
	sbb r11, QWORD PTR [rdi+128]
	sbb r12, QWORD PTR [rdi+136]
	sbb r13, 0
	cmovb r8, QWORD PTR [rdi+144]
	cmovb r9, QWORD PTR [rdi+152]
	cmovb r10, QWORD PTR [rdi+160]
	cmovb r11, QWORD PTR [rdi+168]
	cmovb r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1504], r8
	mov QWORD PTR [rdi+1512], r9
	mov QWORD PTR [rdi+1520], r10
	mov QWORD PTR [rdi+1528], r11
	mov QWORD PTR [rdi+1536], r12
	mov r8, 1304
	mov r9, 464
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1544], r13
	mov QWORD PTR [rdi+1552], r14
	mov QWORD PTR [rdi+1560], r8
	mov QWORD PTR [rdi+1568], r9
	mov QWORD PTR [rdi+1576], r10
	mov rdx, QWORD PTR [rdi+1344]
	sub rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1352]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1360]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1368]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1376]
	sbb rdx, QWORD PTR [rdi+136]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1344]
	or rdx, QWORD PTR [rdi+1352]
	or rdx, QWORD PTR [rdi+1360]
	or rdx, QWORD PTR [rdi+1368]
	or rdx, QWORD PTR [rdi+1376]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rdx, QWORD PTR [rdi+1304]
	sub rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1312]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1320]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1328]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1336]
	sbb rdx, QWORD PTR [rdi+136]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1304]
	or rdx, QWORD PTR [rdi+1312]
	or rdx, QWORD PTR [rdi+1320]
	or rdx, QWORD PTR [rdi+1328]
	or rdx, QWORD PTR [rdi+1336]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rdx, QWORD PTR [rdi+1504]
	or rdx, QWORD PTR [rdi+1512]
	or rdx, QWORD PTR [rdi+1520]
	or rdx, QWORD PTR [rdi+1528]
	or rdx, QWORD PTR [rdi+1536]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	call {vg_brainpoolp320r1_inv_mod_n}
	mov r8, 1504
	mov r9, 464
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1584], r13
	mov QWORD PTR [rdi+1592], r14
	mov QWORD PTR [rdi+1600], r8
	mov QWORD PTR [rdi+1608], r9
	mov QWORD PTR [rdi+1616], r10
	mov r8, 1344
	mov r9, 464
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1624], r13
	mov QWORD PTR [rdi+1632], r14
	mov QWORD PTR [rdi+1640], r8
	mov QWORD PTR [rdi+1648], r9
	mov QWORD PTR [rdi+1656], r10
	mov r8, 1384
	mov r9, 464
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1664], r13
	mov QWORD PTR [rdi+1672], r14
	mov QWORD PTR [rdi+1680], r8
	mov QWORD PTR [rdi+1688], r9
	mov QWORD PTR [rdi+1696], r10
	mov r8, 1584
	mov r9, 1624
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r8
	mov QWORD PTR [rdi+1728], r9
	mov QWORD PTR [rdi+1736], r10
	mov r8, QWORD PTR [rdi+1704]
	mov r9, QWORD PTR [rdi+1712]
	mov r10, QWORD PTR [rdi+1720]
	mov r11, QWORD PTR [rdi+1728]
	mov r12, QWORD PTR [rdi+1736]
	xor r13d, r13d
	add r8, QWORD PTR [rdi+1664]
	adc r9, QWORD PTR [rdi+1672]
	adc r10, QWORD PTR [rdi+1680]
	adc r11, QWORD PTR [rdi+1688]
	adc r12, QWORD PTR [rdi+1696]
	adc r13, 0
	mov QWORD PTR [rdi+144], r8
	mov QWORD PTR [rdi+152], r9
	mov QWORD PTR [rdi+160], r10
	mov QWORD PTR [rdi+168], r11
	mov QWORD PTR [rdi+176], r12
	sub r8, QWORD PTR [rdi+104]
	sbb r9, QWORD PTR [rdi+112]
	sbb r10, QWORD PTR [rdi+120]
	sbb r11, QWORD PTR [rdi+128]
	sbb r12, QWORD PTR [rdi+136]
	sbb r13, 0
	cmovb r8, QWORD PTR [rdi+144]
	cmovb r9, QWORD PTR [rdi+152]
	cmovb r10, QWORD PTR [rdi+160]
	cmovb r11, QWORD PTR [rdi+168]
	cmovb r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1704], r8
	mov QWORD PTR [rdi+1712], r9
	mov QWORD PTR [rdi+1720], r10
	mov QWORD PTR [rdi+1728], r11
	mov QWORD PTR [rdi+1736], r12
	mov r8, 1224
	mov r9, 1704
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1744], r13
	mov QWORD PTR [rdi+1752], r14
	mov QWORD PTR [rdi+1760], r8
	mov QWORD PTR [rdi+1768], r9
	mov QWORD PTR [rdi+1776], r10
	mov r8, 1744
	mov r9, 224
	call {vg_brainpoolp320r1_mul_n}
	mov QWORD PTR [rdi+1784], r13
	mov QWORD PTR [rdi+1792], r14
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov rdx, QWORD PTR [rdi+1784]
	or rdx, QWORD PTR [rdi+1792]
	or rdx, QWORD PTR [rdi+1800]
	or rdx, QWORD PTR [rdi+1808]
	or rdx, QWORD PTR [rdi+1816]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rcx, QWORD PTR [rdi+1824]
	mov rax, QWORD PTR [rdi+1504]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1512]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1520]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1528]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1536]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+72], rax
	mov rax, QWORD PTR [rdi+1792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+64], rax
	mov rax, QWORD PTR [rdi+1800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [rdi+1808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+48], rax
	mov rax, QWORD PTR [rdi+1816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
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
