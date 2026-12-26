// The functions of `src/internal/vg_brainpoolp512r1_add_complete.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_add_complete:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r12, 960
	mov r13, 1344
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1024
	mov r13, 1408
	mov r14, 1600
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1088
	mov r13, 1472
	mov r14, 1664
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+960]
	mov r9, QWORD PTR [rdi+968]
	mov r10, QWORD PTR [rdi+976]
	mov r11, QWORD PTR [rdi+984]
	mov r12, QWORD PTR [rdi+992]
	mov r13, QWORD PTR [rdi+1000]
	mov r14, QWORD PTR [rdi+1008]
	mov r15, QWORD PTR [rdi+1016]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1024]
	adc r9, QWORD PTR [rdi+1032]
	adc r10, QWORD PTR [rdi+1040]
	adc r11, QWORD PTR [rdi+1048]
	adc r12, QWORD PTR [rdi+1056]
	adc r13, QWORD PTR [rdi+1064]
	adc r14, QWORD PTR [rdi+1072]
	adc r15, QWORD PTR [rdi+1080]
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
	mov r8, QWORD PTR [rdi+1344]
	mov r9, QWORD PTR [rdi+1352]
	mov r10, QWORD PTR [rdi+1360]
	mov r11, QWORD PTR [rdi+1368]
	mov r12, QWORD PTR [rdi+1376]
	mov r13, QWORD PTR [rdi+1384]
	mov r14, QWORD PTR [rdi+1392]
	mov r15, QWORD PTR [rdi+1400]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1408]
	adc r9, QWORD PTR [rdi+1416]
	adc r10, QWORD PTR [rdi+1424]
	adc r11, QWORD PTR [rdi+1432]
	adc r12, QWORD PTR [rdi+1440]
	adc r13, QWORD PTR [rdi+1448]
	adc r14, QWORD PTR [rdi+1456]
	adc r15, QWORD PTR [rdi+1464]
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
	mov r12, 1728
	mov r13, 1792
	mov r14, 1728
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
	mov QWORD PTR [rdi+1792], r8
	mov QWORD PTR [rdi+1800], r9
	mov QWORD PTR [rdi+1808], r10
	mov QWORD PTR [rdi+1816], r11
	mov QWORD PTR [rdi+1824], r12
	mov QWORD PTR [rdi+1832], r13
	mov QWORD PTR [rdi+1840], r14
	mov QWORD PTR [rdi+1848], r15
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	sub r8, QWORD PTR [rdi+1792]
	sbb r9, QWORD PTR [rdi+1800]
	sbb r10, QWORD PTR [rdi+1808]
	sbb r11, QWORD PTR [rdi+1816]
	sbb r12, QWORD PTR [rdi+1824]
	sbb r13, QWORD PTR [rdi+1832]
	sbb r14, QWORD PTR [rdi+1840]
	sbb r15, QWORD PTR [rdi+1848]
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
	mov r8, QWORD PTR [rdi+960]
	mov r9, QWORD PTR [rdi+968]
	mov r10, QWORD PTR [rdi+976]
	mov r11, QWORD PTR [rdi+984]
	mov r12, QWORD PTR [rdi+992]
	mov r13, QWORD PTR [rdi+1000]
	mov r14, QWORD PTR [rdi+1008]
	mov r15, QWORD PTR [rdi+1016]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1088]
	adc r9, QWORD PTR [rdi+1096]
	adc r10, QWORD PTR [rdi+1104]
	adc r11, QWORD PTR [rdi+1112]
	adc r12, QWORD PTR [rdi+1120]
	adc r13, QWORD PTR [rdi+1128]
	adc r14, QWORD PTR [rdi+1136]
	adc r15, QWORD PTR [rdi+1144]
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
	mov r8, QWORD PTR [rdi+1344]
	mov r9, QWORD PTR [rdi+1352]
	mov r10, QWORD PTR [rdi+1360]
	mov r11, QWORD PTR [rdi+1368]
	mov r12, QWORD PTR [rdi+1376]
	mov r13, QWORD PTR [rdi+1384]
	mov r14, QWORD PTR [rdi+1392]
	mov r15, QWORD PTR [rdi+1400]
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
	mov QWORD PTR [rdi+1856], r8
	mov QWORD PTR [rdi+1864], r9
	mov QWORD PTR [rdi+1872], r10
	mov QWORD PTR [rdi+1880], r11
	mov QWORD PTR [rdi+1888], r12
	mov QWORD PTR [rdi+1896], r13
	mov QWORD PTR [rdi+1904], r14
	mov QWORD PTR [rdi+1912], r15
	mov r12, 1792
	mov r13, 1856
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
	sub r8, QWORD PTR [rdi+1856]
	sbb r9, QWORD PTR [rdi+1864]
	sbb r10, QWORD PTR [rdi+1872]
	sbb r11, QWORD PTR [rdi+1880]
	sbb r12, QWORD PTR [rdi+1888]
	sbb r13, QWORD PTR [rdi+1896]
	sbb r14, QWORD PTR [rdi+1904]
	sbb r15, QWORD PTR [rdi+1912]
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
	mov QWORD PTR [rdi+1792], r8
	mov QWORD PTR [rdi+1800], r9
	mov QWORD PTR [rdi+1808], r10
	mov QWORD PTR [rdi+1816], r11
	mov QWORD PTR [rdi+1824], r12
	mov QWORD PTR [rdi+1832], r13
	mov QWORD PTR [rdi+1840], r14
	mov QWORD PTR [rdi+1848], r15
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
	mov r14, QWORD PTR [rdi+1072]
	mov r15, QWORD PTR [rdi+1080]
	xor ecx, ecx
	add r8, QWORD PTR [rdi+1088]
	adc r9, QWORD PTR [rdi+1096]
	adc r10, QWORD PTR [rdi+1104]
	adc r11, QWORD PTR [rdi+1112]
	adc r12, QWORD PTR [rdi+1120]
	adc r13, QWORD PTR [rdi+1128]
	adc r14, QWORD PTR [rdi+1136]
	adc r15, QWORD PTR [rdi+1144]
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
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	mov r14, QWORD PTR [rdi+1456]
	mov r15, QWORD PTR [rdi+1464]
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
	mov QWORD PTR [rdi+1152], r8
	mov QWORD PTR [rdi+1160], r9
	mov QWORD PTR [rdi+1168], r10
	mov QWORD PTR [rdi+1176], r11
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	mov r12, 1856
	mov r13, 1152
	mov r14, 1856
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1600]
	mov r9, QWORD PTR [rdi+1608]
	mov r10, QWORD PTR [rdi+1616]
	mov r11, QWORD PTR [rdi+1624]
	mov r12, QWORD PTR [rdi+1632]
	mov r13, QWORD PTR [rdi+1640]
	mov r14, QWORD PTR [rdi+1648]
	mov r15, QWORD PTR [rdi+1656]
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
	mov QWORD PTR [rdi+1152], r8
	mov QWORD PTR [rdi+1160], r9
	mov QWORD PTR [rdi+1168], r10
	mov QWORD PTR [rdi+1176], r11
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	mov r8, QWORD PTR [rdi+1856]
	mov r9, QWORD PTR [rdi+1864]
	mov r10, QWORD PTR [rdi+1872]
	mov r11, QWORD PTR [rdi+1880]
	mov r12, QWORD PTR [rdi+1888]
	mov r13, QWORD PTR [rdi+1896]
	mov r14, QWORD PTR [rdi+1904]
	mov r15, QWORD PTR [rdi+1912]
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
	mov QWORD PTR [rdi+1856], r8
	mov QWORD PTR [rdi+1864], r9
	mov QWORD PTR [rdi+1872], r10
	mov QWORD PTR [rdi+1880], r11
	mov QWORD PTR [rdi+1888], r12
	mov QWORD PTR [rdi+1896], r13
	mov QWORD PTR [rdi+1904], r14
	mov QWORD PTR [rdi+1912], r15
	mov r12, 448
	mov r13, 1792
	mov r14, 1280
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1984
	mov r13, 1664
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
	mov r8, QWORD PTR [rdi+1600]
	mov r9, QWORD PTR [rdi+1608]
	mov r10, QWORD PTR [rdi+1616]
	mov r11, QWORD PTR [rdi+1624]
	mov r12, QWORD PTR [rdi+1632]
	mov r13, QWORD PTR [rdi+1640]
	mov r14, QWORD PTR [rdi+1648]
	mov r15, QWORD PTR [rdi+1656]
	sub r8, QWORD PTR [rdi+1280]
	sbb r9, QWORD PTR [rdi+1288]
	sbb r10, QWORD PTR [rdi+1296]
	sbb r11, QWORD PTR [rdi+1304]
	sbb r12, QWORD PTR [rdi+1312]
	sbb r13, QWORD PTR [rdi+1320]
	sbb r14, QWORD PTR [rdi+1328]
	sbb r15, QWORD PTR [rdi+1336]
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
	mov r8, QWORD PTR [rdi+1600]
	mov r9, QWORD PTR [rdi+1608]
	mov r10, QWORD PTR [rdi+1616]
	mov r11, QWORD PTR [rdi+1624]
	mov r12, QWORD PTR [rdi+1632]
	mov r13, QWORD PTR [rdi+1640]
	mov r14, QWORD PTR [rdi+1648]
	mov r15, QWORD PTR [rdi+1656]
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
	mov r12, 1152
	mov r13, 1280
	mov r14, 1216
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
	mov QWORD PTR [rdi+1600], r8
	mov QWORD PTR [rdi+1608], r9
	mov QWORD PTR [rdi+1616], r10
	mov QWORD PTR [rdi+1624], r11
	mov QWORD PTR [rdi+1632], r12
	mov QWORD PTR [rdi+1640], r13
	mov QWORD PTR [rdi+1648], r14
	mov QWORD PTR [rdi+1656], r15
	mov r8, QWORD PTR [rdi+1600]
	mov r9, QWORD PTR [rdi+1608]
	mov r10, QWORD PTR [rdi+1616]
	mov r11, QWORD PTR [rdi+1624]
	mov r12, QWORD PTR [rdi+1632]
	mov r13, QWORD PTR [rdi+1640]
	mov r14, QWORD PTR [rdi+1648]
	mov r15, QWORD PTR [rdi+1656]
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
	mov QWORD PTR [rdi+1600], r8
	mov QWORD PTR [rdi+1608], r9
	mov QWORD PTR [rdi+1616], r10
	mov QWORD PTR [rdi+1624], r11
	mov QWORD PTR [rdi+1632], r12
	mov QWORD PTR [rdi+1640], r13
	mov QWORD PTR [rdi+1648], r14
	mov QWORD PTR [rdi+1656], r15
	mov r12, 448
	mov r13, 1664
	mov r14, 1664
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1984
	mov r13, 1792
	mov r14, 1792
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1600]
	mov r9, QWORD PTR [rdi+1608]
	mov r10, QWORD PTR [rdi+1616]
	mov r11, QWORD PTR [rdi+1624]
	mov r12, QWORD PTR [rdi+1632]
	mov r13, QWORD PTR [rdi+1640]
	mov r14, QWORD PTR [rdi+1648]
	mov r15, QWORD PTR [rdi+1656]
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
	mov QWORD PTR [rdi+1600], r8
	mov QWORD PTR [rdi+1608], r9
	mov QWORD PTR [rdi+1616], r10
	mov QWORD PTR [rdi+1624], r11
	mov QWORD PTR [rdi+1632], r12
	mov QWORD PTR [rdi+1640], r13
	mov QWORD PTR [rdi+1648], r14
	mov QWORD PTR [rdi+1656], r15
	mov r8, QWORD PTR [rdi+1536]
	mov r9, QWORD PTR [rdi+1544]
	mov r10, QWORD PTR [rdi+1552]
	mov r11, QWORD PTR [rdi+1560]
	mov r12, QWORD PTR [rdi+1568]
	mov r13, QWORD PTR [rdi+1576]
	mov r14, QWORD PTR [rdi+1584]
	mov r15, QWORD PTR [rdi+1592]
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
	mov QWORD PTR [rdi+1664], r8
	mov QWORD PTR [rdi+1672], r9
	mov QWORD PTR [rdi+1680], r10
	mov QWORD PTR [rdi+1688], r11
	mov QWORD PTR [rdi+1696], r12
	mov QWORD PTR [rdi+1704], r13
	mov QWORD PTR [rdi+1712], r14
	mov QWORD PTR [rdi+1720], r15
	mov r12, 448
	mov r13, 1664
	mov r14, 1664
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1792]
	mov r9, QWORD PTR [rdi+1800]
	mov r10, QWORD PTR [rdi+1808]
	mov r11, QWORD PTR [rdi+1816]
	mov r12, QWORD PTR [rdi+1824]
	mov r13, QWORD PTR [rdi+1832]
	mov r14, QWORD PTR [rdi+1840]
	mov r15, QWORD PTR [rdi+1848]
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
	mov QWORD PTR [rdi+1792], r8
	mov QWORD PTR [rdi+1800], r9
	mov QWORD PTR [rdi+1808], r10
	mov QWORD PTR [rdi+1816], r11
	mov QWORD PTR [rdi+1824], r12
	mov QWORD PTR [rdi+1832], r13
	mov QWORD PTR [rdi+1840], r14
	mov QWORD PTR [rdi+1848], r15
	mov r12, 1600
	mov r13, 1792
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r8, QWORD PTR [rdi+1216]
	mov r9, QWORD PTR [rdi+1224]
	mov r10, QWORD PTR [rdi+1232]
	mov r11, QWORD PTR [rdi+1240]
	mov r12, QWORD PTR [rdi+1248]
	mov r13, QWORD PTR [rdi+1256]
	mov r14, QWORD PTR [rdi+1264]
	mov r15, QWORD PTR [rdi+1272]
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
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov QWORD PTR [rdi+1264], r14
	mov QWORD PTR [rdi+1272], r15
	mov r12, 1856
	mov r13, 1792
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1728
	mov r13, 1152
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
	mov QWORD PTR [rdi+1152], r8
	mov QWORD PTR [rdi+1160], r9
	mov QWORD PTR [rdi+1168], r10
	mov QWORD PTR [rdi+1176], r11
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	mov r12, 1728
	mov r13, 1600
	mov r14, 1536
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 1856
	mov r13, 1280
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
	mov QWORD PTR [rdi+1280], r8
	mov QWORD PTR [rdi+1288], r9
	mov QWORD PTR [rdi+1296], r10
	mov QWORD PTR [rdi+1304], r11
	mov QWORD PTR [rdi+1312], r12
	mov QWORD PTR [rdi+1320], r13
	mov QWORD PTR [rdi+1328], r14
	mov QWORD PTR [rdi+1336], r15
	ret
	.cfi_endproc
	.p2align 6
