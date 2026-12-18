// The functions of `src/internal/vg_slhdsa_shake_fors_128f.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_fors_128f:
	str r4, [r0, #1152]
	str r5, [r0, #1156]
	str r6, [r0, #1160]
	str r7, [r0, #1164]
	str r8, [r0, #1168]
	str r9, [r0, #1172]
	str r10, [r0, #1176]
	str r11, [r0, #1180]
	str lr, [r0, #1184]
	mov r4, r0
	mov r8, r1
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
	mov r11, #0
20:
	add r0, r4, r7, lsl #2
	ldr r6, [r0, #1728]
	mov r12, #0
	str r12, [r8, #0]
	str r12, [r8, #4]
	str r12, [r8, #8]
	str r12, [r8, #12]
	str r12, [r8, #16]
	str r12, [r8, #20]
	str r12, [r8, #24]
	str r12, [r8, #28]
	str r12, [r8, #32]
	str r12, [r8, #36]
	str r12, [r8, #40]
	str r12, [r8, #44]
	str r12, [r8, #48]
	str r12, [r8, #52]
	str r12, [r8, #56]
	str r12, [r8, #60]
	str r12, [r8, #64]
	str r12, [r8, #68]
	str r12, [r8, #72]
	str r12, [r8, #76]
	str r12, [r8, #80]
	str r12, [r8, #84]
	str r12, [r8, #88]
	str r12, [r8, #92]
	str r12, [r8, #96]
	str r12, [r8, #100]
	str r12, [r8, #104]
	str r12, [r8, #108]
	mov r9, #0
21:
	mov r10, #0
22:
	add r0, r11, r9
	add r0, r0, r10
	mov r12, #100663296
	str r12, [r4, #2784]
	rev r12, r5
	str r12, [r4, #2788]
	mov r12, #0
	str r12, [r4, #2792]
	add r1, r0, #0
	rev r12, r1
	str r12, [r4, #2796]
	ldr r12, [r4, #1344]
	str r12, [r4, #2800]
	ldr r12, [r4, #1348]
	str r12, [r4, #2804]
	ldr r12, [r4, #1352]
	str r12, [r4, #2808]
	ldr r12, [r4, #1356]
	str r12, [r4, #2812]
	mov r12, #100663296
	str r12, [r4, #2912]
	rev r12, r5
	str r12, [r4, #2916]
	mov r12, #0
	str r12, [r4, #2920]
	add r1, r0, #1
	rev r12, r1
	str r12, [r4, #2924]
	ldr r12, [r4, #1344]
	str r12, [r4, #2928]
	ldr r12, [r4, #1348]
	str r12, [r4, #2932]
	ldr r12, [r4, #1352]
	str r12, [r4, #2936]
	ldr r12, [r4, #1356]
	str r12, [r4, #2940]
	mov r12, #100663296
	str r12, [r4, #3040]
	rev r12, r5
	str r12, [r4, #3044]
	mov r12, #0
	str r12, [r4, #3048]
	add r1, r0, #2
	rev r12, r1
	str r12, [r4, #3052]
	ldr r12, [r4, #1344]
	str r12, [r4, #3056]
	ldr r12, [r4, #1348]
	str r12, [r4, #3060]
	ldr r12, [r4, #1352]
	str r12, [r4, #3064]
	ldr r12, [r4, #1356]
	str r12, [r4, #3068]
	mov r12, #100663296
	str r12, [r4, #3168]
	rev r12, r5
	str r12, [r4, #3172]
	mov r12, #0
	str r12, [r4, #3176]
	add r1, r0, #3
	rev r12, r1
	str r12, [r4, #3180]
	ldr r12, [r4, #1344]
	str r12, [r4, #3184]
	ldr r12, [r4, #1348]
	str r12, [r4, #3188]
	ldr r12, [r4, #1352]
	str r12, [r4, #3192]
	ldr r12, [r4, #1356]
	str r12, [r4, #3196]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #64
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n16}
	add r1, r9, r10
	add r2, r1, #0
	eor r2, r2, r6
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r4, #2800]
	and r3, r3, r2
	ldr r12, [r8, #0]
	eor r12, r12, r3
	str r12, [r8, #0]
	ldr r3, [r4, #2804]
	and r3, r3, r2
	ldr r12, [r8, #4]
	eor r12, r12, r3
	str r12, [r8, #4]
	ldr r3, [r4, #2808]
	and r3, r3, r2
	ldr r12, [r8, #8]
	eor r12, r12, r3
	str r12, [r8, #8]
	ldr r3, [r4, #2812]
	and r3, r3, r2
	ldr r12, [r8, #12]
	eor r12, r12, r3
	str r12, [r8, #12]
	add r2, r1, #1
	eor r2, r2, r6
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r4, #2928]
	and r3, r3, r2
	ldr r12, [r8, #0]
	eor r12, r12, r3
	str r12, [r8, #0]
	ldr r3, [r4, #2932]
	and r3, r3, r2
	ldr r12, [r8, #4]
	eor r12, r12, r3
	str r12, [r8, #4]
	ldr r3, [r4, #2936]
	and r3, r3, r2
	ldr r12, [r8, #8]
	eor r12, r12, r3
	str r12, [r8, #8]
	ldr r3, [r4, #2940]
	and r3, r3, r2
	ldr r12, [r8, #12]
	eor r12, r12, r3
	str r12, [r8, #12]
	add r2, r1, #2
	eor r2, r2, r6
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r4, #3056]
	and r3, r3, r2
	ldr r12, [r8, #0]
	eor r12, r12, r3
	str r12, [r8, #0]
	ldr r3, [r4, #3060]
	and r3, r3, r2
	ldr r12, [r8, #4]
	eor r12, r12, r3
	str r12, [r8, #4]
	ldr r3, [r4, #3064]
	and r3, r3, r2
	ldr r12, [r8, #8]
	eor r12, r12, r3
	str r12, [r8, #8]
	ldr r3, [r4, #3068]
	and r3, r3, r2
	ldr r12, [r8, #12]
	eor r12, r12, r3
	str r12, [r8, #12]
	add r2, r1, #3
	eor r2, r2, r6
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r4, #3184]
	and r3, r3, r2
	ldr r12, [r8, #0]
	eor r12, r12, r3
	str r12, [r8, #0]
	ldr r3, [r4, #3188]
	and r3, r3, r2
	ldr r12, [r8, #4]
	eor r12, r12, r3
	str r12, [r8, #4]
	ldr r3, [r4, #3192]
	and r3, r3, r2
	ldr r12, [r8, #8]
	eor r12, r12, r3
	str r12, [r8, #8]
	ldr r3, [r4, #3196]
	and r3, r3, r2
	ldr r12, [r8, #12]
	eor r12, r12, r3
	str r12, [r8, #12]
	mov r12, #50331648
	str r12, [r4, #2784]
	mov r12, #50331648
	str r12, [r4, #2912]
	mov r12, #50331648
	str r12, [r4, #3040]
	mov r12, #50331648
	str r12, [r4, #3168]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #64
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n16}
	mov r0, r10
	lsl r0, r0, #4
	add r0, r0, r4
	add r0, r0, #12096
	ldr r12, [r4, #2800]
	str r12, [r0, #0]
	ldr r12, [r4, #2804]
	str r12, [r0, #4]
	ldr r12, [r4, #2808]
	str r12, [r0, #8]
	ldr r12, [r4, #2812]
	str r12, [r0, #12]
	ldr r12, [r4, #2928]
	str r12, [r0, #16]
	ldr r12, [r4, #2932]
	str r12, [r0, #20]
	ldr r12, [r4, #2936]
	str r12, [r0, #24]
	ldr r12, [r4, #2940]
	str r12, [r0, #28]
	ldr r12, [r4, #3056]
	str r12, [r0, #32]
	ldr r12, [r4, #3060]
	str r12, [r0, #36]
	ldr r12, [r4, #3064]
	str r12, [r0, #40]
	ldr r12, [r4, #3068]
	str r12, [r0, #44]
	ldr r12, [r4, #3184]
	str r12, [r0, #48]
	ldr r12, [r4, #3188]
	str r12, [r0, #52]
	ldr r12, [r4, #3192]
	str r12, [r0, #56]
	ldr r12, [r4, #3196]
	str r12, [r0, #60]
	add r10, r10, #4
	subs r1, r10, #64
	bne 22b
	add r3, r8, #16
	add r0, r11, r9
	str r9, [r4, #1256]
	str r0, [r4, #1260]
	mov r12, #3
	str r12, [r4, #1264]
	str r5, [r4, #1268]
	str r6, [r4, #1272]
	mov r0, r4
	mov r1, #64
	mov r2, #0
	bl {vg_slhdsa_shake_levels_n16}
	lsr r0, r9, #6
	lsl r0, r0, #4
	add r0, r0, r4
	movw r1, #28736
	add r0, r0, r1
	add r1, r4, #12096
	ldr r12, [r1, #0]
	str r12, [r0, #0]
	ldr r12, [r1, #4]
	str r12, [r0, #4]
	ldr r12, [r1, #8]
	str r12, [r0, #8]
	ldr r12, [r1, #12]
	str r12, [r0, #12]
	add r9, r9, #64
	subs r0, r9, #64
	bne 21b
	mov r0, r7
	lsl r0, r0, #4
	add r0, r0, r4
	add r0, r0, #3312
	movw r1, #28736
	add r1, r4, r1
	ldr r12, [r1, #0]
	str r12, [r0, #0]
	ldr r12, [r1, #4]
	str r12, [r0, #4]
	ldr r12, [r1, #8]
	str r12, [r0, #8]
	ldr r12, [r1, #12]
	str r12, [r0, #12]
	add r8, r8, #112
	add r11, r11, #64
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
	ldr r11, [r4, #1180]
	ldr lr, [r4, #1184]
	ldr r4, [r4, #1152]
	bx lr
	.p2align 6
