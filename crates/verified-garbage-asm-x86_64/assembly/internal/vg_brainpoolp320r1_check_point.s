// The functions of `src/internal/vg_brainpoolp320r1_check_point.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_check_point:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	movq xmm0, rbx
	movq xmm1, rbp
	movq xmm2, r12
	movq xmm3, r13
	movq xmm4, r14
	movq xmm5, r15
	mov rdx, QWORD PTR [rdi+1384]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1392]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1400]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1408]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+1416]
	sbb rdx, QWORD PTR [rdi+96]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rdx, QWORD PTR [rdi+1504]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1512]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1520]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1528]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+1536]
	sbb rdx, QWORD PTR [rdi+96]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov r8, 1384
	mov r9, 1624
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1424], r13
	mov QWORD PTR [rdi+1432], r14
	mov QWORD PTR [rdi+1440], r8
	mov QWORD PTR [rdi+1448], r9
	mov QWORD PTR [rdi+1456], r10
	mov r8, 1504
	mov r9, 1624
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1464], r13
	mov QWORD PTR [rdi+1472], r14
	mov QWORD PTR [rdi+1480], r8
	mov QWORD PTR [rdi+1488], r9
	mov QWORD PTR [rdi+1496], r10
	mov r8, 1464
	mov r9, 1464
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1544], r13
	mov QWORD PTR [rdi+1552], r14
	mov QWORD PTR [rdi+1560], r8
	mov QWORD PTR [rdi+1568], r9
	mov QWORD PTR [rdi+1576], r10
	mov r8, 1424
	mov r9, 1424
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r8
	mov QWORD PTR [rdi+1728], r9
	mov QWORD PTR [rdi+1736], r10
	mov r8, 1704
	mov r9, 1424
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1744], r13
	mov QWORD PTR [rdi+1752], r14
	mov QWORD PTR [rdi+1760], r8
	mov QWORD PTR [rdi+1768], r9
	mov QWORD PTR [rdi+1776], r10
	mov r8, 304
	mov r9, 1424
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r8
	mov QWORD PTR [rdi+1728], r9
	mov QWORD PTR [rdi+1736], r10
	mov r8, QWORD PTR [rdi+1744]
	mov r9, QWORD PTR [rdi+1752]
	mov r10, QWORD PTR [rdi+1760]
	mov r11, QWORD PTR [rdi+1768]
	mov r12, QWORD PTR [rdi+1776]
	xor r13d, r13d
	add r8, QWORD PTR [rdi+1704]
	adc r9, QWORD PTR [rdi+1712]
	adc r10, QWORD PTR [rdi+1720]
	adc r11, QWORD PTR [rdi+1728]
	adc r12, QWORD PTR [rdi+1736]
	adc r13, 0
	mov QWORD PTR [rdi+144], r8
	mov QWORD PTR [rdi+152], r9
	mov QWORD PTR [rdi+160], r10
	mov QWORD PTR [rdi+168], r11
	mov QWORD PTR [rdi+176], r12
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, 0
	cmovb r8, QWORD PTR [rdi+144]
	cmovb r9, QWORD PTR [rdi+152]
	cmovb r10, QWORD PTR [rdi+160]
	cmovb r11, QWORD PTR [rdi+168]
	cmovb r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1584], r8
	mov QWORD PTR [rdi+1592], r9
	mov QWORD PTR [rdi+1600], r10
	mov QWORD PTR [rdi+1608], r11
	mov QWORD PTR [rdi+1616], r12
	mov r8, QWORD PTR [rdi+1584]
	mov r9, QWORD PTR [rdi+1592]
	mov r10, QWORD PTR [rdi+1600]
	mov r11, QWORD PTR [rdi+1608]
	mov r12, QWORD PTR [rdi+1616]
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
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, 0
	cmovb r8, QWORD PTR [rdi+144]
	cmovb r9, QWORD PTR [rdi+152]
	cmovb r10, QWORD PTR [rdi+160]
	cmovb r11, QWORD PTR [rdi+168]
	cmovb r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1744], r8
	mov QWORD PTR [rdi+1752], r9
	mov QWORD PTR [rdi+1760], r10
	mov QWORD PTR [rdi+1768], r11
	mov QWORD PTR [rdi+1776], r12
	mov r8, QWORD PTR [rdi+1544]
	mov r9, QWORD PTR [rdi+1552]
	mov r10, QWORD PTR [rdi+1560]
	mov r11, QWORD PTR [rdi+1568]
	mov r12, QWORD PTR [rdi+1576]
	sub r8, QWORD PTR [rdi+1744]
	sbb r9, QWORD PTR [rdi+1752]
	sbb r10, QWORD PTR [rdi+1760]
	sbb r11, QWORD PTR [rdi+1768]
	sbb r12, QWORD PTR [rdi+1776]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+168], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+176], rdx
	add r8, QWORD PTR [rdi+144]
	adc r9, QWORD PTR [rdi+152]
	adc r10, QWORD PTR [rdi+160]
	adc r11, QWORD PTR [rdi+168]
	adc r12, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1704], r8
	mov QWORD PTR [rdi+1712], r9
	mov QWORD PTR [rdi+1720], r10
	mov QWORD PTR [rdi+1728], r11
	mov QWORD PTR [rdi+1736], r12
	mov rdx, QWORD PTR [rdi+1704]
	or rdx, QWORD PTR [rdi+1712]
	or rdx, QWORD PTR [rdi+1720]
	or rdx, QWORD PTR [rdi+1728]
	or rdx, QWORD PTR [rdi+1736]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rcx, QWORD PTR [rdi+1824]
	mov rax, QWORD PTR [rdi+384]
	mov rdx, QWORD PTR [rdi+1424]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+392]
	mov rdx, QWORD PTR [rdi+1432]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1592], rax
	mov rax, QWORD PTR [rdi+400]
	mov rdx, QWORD PTR [rdi+1440]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1600], rax
	mov rax, QWORD PTR [rdi+408]
	mov rdx, QWORD PTR [rdi+1448]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1608], rax
	mov rax, QWORD PTR [rdi+416]
	mov rdx, QWORD PTR [rdi+1456]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1616], rax
	mov rax, QWORD PTR [rdi+424]
	mov rdx, QWORD PTR [rdi+1464]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1784], rax
	mov rax, QWORD PTR [rdi+432]
	mov rdx, QWORD PTR [rdi+1472]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1792], rax
	mov rax, QWORD PTR [rdi+440]
	mov rdx, QWORD PTR [rdi+1480]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1800], rax
	mov rax, QWORD PTR [rdi+448]
	mov rdx, QWORD PTR [rdi+1488]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1808], rax
	mov rax, QWORD PTR [rdi+456]
	mov rdx, QWORD PTR [rdi+1496]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1816], rax
	movq rbx, xmm0
	movq rbp, xmm1
	movq r12, xmm2
	movq r13, xmm3
	movq r14, xmm4
	movq r15, xmm5
	ret
	.cfi_endproc
	.p2align 6
