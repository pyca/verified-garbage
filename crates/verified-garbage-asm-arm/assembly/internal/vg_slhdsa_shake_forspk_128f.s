// The functions of `src/internal/vg_slhdsa_shake_forspk_128f.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_forspk_128f:
	str r4, [r0, #1152]
	str r5, [r0, #1156]
	str r6, [r0, #1160]
	str r7, [r0, #1164]
	str r8, [r0, #1168]
	str r9, [r0, #1172]
	str r10, [r0, #1176]
	str lr, [r0, #1180]
	mov r4, r0
	mov r6, r1
	mov r5, r2
	ldrb r0, [r4, #1472]
	ldrb r1, [r4, #1473]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1474]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #26
	str r0, [r4, #1728]
	ldrb r0, [r4, #1472]
	ldrb r1, [r4, #1473]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1474]
	orr r0, r0, r1
	lsl r0, r0, #14
	lsr r0, r0, #26
	str r0, [r4, #1732]
	ldrb r0, [r4, #1473]
	ldrb r1, [r4, #1474]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1475]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #26
	str r0, [r4, #1736]
	ldrb r0, [r4, #1474]
	ldrb r1, [r4, #1475]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1476]
	orr r0, r0, r1
	lsl r0, r0, #10
	lsr r0, r0, #26
	str r0, [r4, #1740]
	ldrb r0, [r4, #1475]
	ldrb r1, [r4, #1476]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1477]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #26
	str r0, [r4, #1744]
	ldrb r0, [r4, #1475]
	ldrb r1, [r4, #1476]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1477]
	orr r0, r0, r1
	lsl r0, r0, #14
	lsr r0, r0, #26
	str r0, [r4, #1748]
	ldrb r0, [r4, #1476]
	ldrb r1, [r4, #1477]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1478]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #26
	str r0, [r4, #1752]
	ldrb r0, [r4, #1477]
	ldrb r1, [r4, #1478]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1479]
	orr r0, r0, r1
	lsl r0, r0, #10
	lsr r0, r0, #26
	str r0, [r4, #1756]
	ldrb r0, [r4, #1478]
	ldrb r1, [r4, #1479]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1480]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #26
	str r0, [r4, #1760]
	ldrb r0, [r4, #1478]
	ldrb r1, [r4, #1479]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1480]
	orr r0, r0, r1
	lsl r0, r0, #14
	lsr r0, r0, #26
	str r0, [r4, #1764]
	ldrb r0, [r4, #1479]
	ldrb r1, [r4, #1480]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1481]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #26
	str r0, [r4, #1768]
	ldrb r0, [r4, #1480]
	ldrb r1, [r4, #1481]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1482]
	orr r0, r0, r1
	lsl r0, r0, #10
	lsr r0, r0, #26
	str r0, [r4, #1772]
	ldrb r0, [r4, #1481]
	ldrb r1, [r4, #1482]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1483]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #26
	str r0, [r4, #1776]
	ldrb r0, [r4, #1481]
	ldrb r1, [r4, #1482]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1483]
	orr r0, r0, r1
	lsl r0, r0, #14
	lsr r0, r0, #26
	str r0, [r4, #1780]
	ldrb r0, [r4, #1482]
	ldrb r1, [r4, #1483]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1484]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #26
	str r0, [r4, #1784]
	ldrb r0, [r4, #1483]
	ldrb r1, [r4, #1484]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1485]
	orr r0, r0, r1
	lsl r0, r0, #10
	lsr r0, r0, #26
	str r0, [r4, #1788]
	ldrb r0, [r4, #1484]
	ldrb r1, [r4, #1485]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1486]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #26
	str r0, [r4, #1792]
	ldrb r0, [r4, #1484]
	ldrb r1, [r4, #1485]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1486]
	orr r0, r0, r1
	lsl r0, r0, #14
	lsr r0, r0, #26
	str r0, [r4, #1796]
	ldrb r0, [r4, #1485]
	ldrb r1, [r4, #1486]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1487]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #26
	str r0, [r4, #1800]
	ldrb r0, [r4, #1486]
	ldrb r1, [r4, #1487]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1488]
	orr r0, r0, r1
	lsl r0, r0, #10
	lsr r0, r0, #26
	str r0, [r4, #1804]
	ldrb r0, [r4, #1487]
	ldrb r1, [r4, #1488]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1489]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #26
	str r0, [r4, #1808]
	ldrb r0, [r4, #1487]
	ldrb r1, [r4, #1488]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1489]
	orr r0, r0, r1
	lsl r0, r0, #14
	lsr r0, r0, #26
	str r0, [r4, #1812]
	ldrb r0, [r4, #1488]
	ldrb r1, [r4, #1489]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1490]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #26
	str r0, [r4, #1816]
	ldrb r0, [r4, #1489]
	ldrb r1, [r4, #1490]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1491]
	orr r0, r0, r1
	lsl r0, r0, #10
	lsr r0, r0, #26
	str r0, [r4, #1820]
	ldrb r0, [r4, #1490]
	ldrb r1, [r4, #1491]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1492]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #26
	str r0, [r4, #1824]
	ldrb r0, [r4, #1490]
	ldrb r1, [r4, #1491]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1492]
	orr r0, r0, r1
	lsl r0, r0, #14
	lsr r0, r0, #26
	str r0, [r4, #1828]
	ldrb r0, [r4, #1491]
	ldrb r1, [r4, #1492]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1493]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #26
	str r0, [r4, #1832]
	ldrb r0, [r4, #1492]
	ldrb r1, [r4, #1493]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1494]
	orr r0, r0, r1
	lsl r0, r0, #10
	lsr r0, r0, #26
	str r0, [r4, #1836]
	ldrb r0, [r4, #1493]
	ldrb r1, [r4, #1494]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1495]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #26
	str r0, [r4, #1840]
	ldrb r0, [r4, #1493]
	ldrb r1, [r4, #1494]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1495]
	orr r0, r0, r1
	lsl r0, r0, #14
	lsr r0, r0, #26
	str r0, [r4, #1844]
	ldrb r0, [r4, #1494]
	ldrb r1, [r4, #1495]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1496]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #26
	str r0, [r4, #1848]
	ldrb r0, [r4, #1495]
	ldrb r1, [r4, #1496]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1497]
	orr r0, r0, r1
	lsl r0, r0, #10
	lsr r0, r0, #26
	str r0, [r4, #1852]
	ldrb r0, [r4, #1496]
	ldrb r1, [r4, #1497]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r4, #1498]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #26
	str r0, [r4, #1856]
	mov r7, #0
	mov r10, #0
20:
	add r0, r4, r7, lsl #2
	ldr r9, [r0, #1728]
	add r9, r9, r10
	mov r12, #50331648
	str r12, [r4, #2784]
	rev r12, r5
	str r12, [r4, #2788]
	mov r12, #0
	str r12, [r4, #2792]
	rev r12, r9
	str r12, [r4, #2796]
	ldr r12, [r6, #0]
	str r12, [r4, #2800]
	ldr r12, [r6, #4]
	str r12, [r4, #2804]
	ldr r12, [r6, #8]
	str r12, [r4, #2808]
	ldr r12, [r6, #12]
	str r12, [r4, #2812]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #64
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n16}
	mov r8, #0
21:
	mov r2, r8
	lsl r2, r2, #4
	add r2, r2, r6
	add r2, r2, #16
	and r0, r9, #1
	cmp r0, #0
	beq 22f
	ldr r12, [r4, #2800]
	str r12, [r4, #2816]
	ldr r12, [r4, #2804]
	str r12, [r4, #2820]
	ldr r12, [r4, #2808]
	str r12, [r4, #2824]
	ldr r12, [r4, #2812]
	str r12, [r4, #2828]
	ldr r12, [r2, #0]
	str r12, [r4, #2800]
	ldr r12, [r2, #4]
	str r12, [r4, #2804]
	ldr r12, [r2, #8]
	str r12, [r4, #2808]
	ldr r12, [r2, #12]
	str r12, [r4, #2812]
	b 23f
22:
	ldr r12, [r2, #0]
	str r12, [r4, #2816]
	ldr r12, [r2, #4]
	str r12, [r4, #2820]
	ldr r12, [r2, #8]
	str r12, [r4, #2824]
	ldr r12, [r2, #12]
	str r12, [r4, #2828]
23:
	lsr r9, r9, #1
	add r0, r8, #1
	rev r12, r0
	str r12, [r4, #2792]
	rev r12, r9
	str r12, [r4, #2796]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #80
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n16}
	add r8, r8, #1
	cmp r8, #6
	bne 21b
	mov r0, r7
	lsl r0, r0, #4
	add r0, r0, r4
	add r0, r0, #3312
	ldr r12, [r4, #2800]
	str r12, [r0, #0]
	ldr r12, [r4, #2804]
	str r12, [r0, #4]
	ldr r12, [r4, #2808]
	str r12, [r0, #8]
	ldr r12, [r4, #2812]
	str r12, [r0, #12]
	add r6, r6, #112
	add r10, r10, #64
	add r7, r7, #1
	cmp r7, #33
	bne 20b
	add r1, r4, #3264
	mov r12, #67108864
	str r12, [r1, #32]
	rev r12, r5
	str r12, [r1, #36]
	mov r12, #0
	str r12, [r1, #40]
	mov r12, #0
	str r12, [r1, #44]
	add r0, r4, #3264
	mov r1, #2208
	mov r2, #576
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n16}
	add r0, r4, #3312
	ldr r12, [r0, #0]
	str r12, [r4, #1664]
	ldr r12, [r0, #4]
	str r12, [r4, #1668]
	ldr r12, [r0, #8]
	str r12, [r4, #1672]
	ldr r12, [r0, #12]
	str r12, [r4, #1676]
	ldr r5, [r4, #1156]
	ldr r6, [r4, #1160]
	ldr r7, [r4, #1164]
	ldr r8, [r4, #1168]
	ldr r9, [r4, #1172]
	ldr r10, [r4, #1176]
	ldr lr, [r4, #1180]
	ldr r4, [r4, #1152]
	bx lr
	.p2align 6
