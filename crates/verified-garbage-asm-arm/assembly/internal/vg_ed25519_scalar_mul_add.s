// The functions of `src/internal/vg_ed25519_scalar_mul_add.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_scalar_mul_add:
	ldr r12, [sp, #0]
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str r0, [r12, #32]
	str r1, [r12, #36]
	str r2, [r12, #40]
	str r3, [r12, #44]
	mov r0, r12
	ldr r12, [r0, #36]
	ldrb r3, [r12, #0]
	ldrb r2, [r12, #1]
	add r3, r3, r2, lsl #8
	str r3, [r0, #64]
	ldrb r3, [r12, #2]
	ldrb r2, [r12, #3]
	add r3, r3, r2, lsl #8
	str r3, [r0, #68]
	ldrb r3, [r12, #4]
	ldrb r2, [r12, #5]
	add r3, r3, r2, lsl #8
	str r3, [r0, #72]
	ldrb r3, [r12, #6]
	ldrb r2, [r12, #7]
	add r3, r3, r2, lsl #8
	str r3, [r0, #76]
	ldrb r3, [r12, #8]
	ldrb r2, [r12, #9]
	add r3, r3, r2, lsl #8
	str r3, [r0, #80]
	ldrb r3, [r12, #10]
	ldrb r2, [r12, #11]
	add r3, r3, r2, lsl #8
	str r3, [r0, #84]
	ldrb r3, [r12, #12]
	ldrb r2, [r12, #13]
	add r3, r3, r2, lsl #8
	str r3, [r0, #88]
	ldrb r3, [r12, #14]
	ldrb r2, [r12, #15]
	add r3, r3, r2, lsl #8
	str r3, [r0, #92]
	ldrb r3, [r12, #16]
	ldrb r2, [r12, #17]
	add r3, r3, r2, lsl #8
	str r3, [r0, #96]
	ldrb r3, [r12, #18]
	ldrb r2, [r12, #19]
	add r3, r3, r2, lsl #8
	str r3, [r0, #100]
	ldrb r3, [r12, #20]
	ldrb r2, [r12, #21]
	add r3, r3, r2, lsl #8
	str r3, [r0, #104]
	ldrb r3, [r12, #22]
	ldrb r2, [r12, #23]
	add r3, r3, r2, lsl #8
	str r3, [r0, #108]
	ldrb r3, [r12, #24]
	ldrb r2, [r12, #25]
	add r3, r3, r2, lsl #8
	str r3, [r0, #112]
	ldrb r3, [r12, #26]
	ldrb r2, [r12, #27]
	add r3, r3, r2, lsl #8
	str r3, [r0, #116]
	ldrb r3, [r12, #28]
	ldrb r2, [r12, #29]
	add r3, r3, r2, lsl #8
	str r3, [r0, #120]
	ldrb r3, [r12, #30]
	ldrb r2, [r12, #31]
	add r3, r3, r2, lsl #8
	str r3, [r0, #124]
	ldr r12, [r0, #40]
	ldrb r3, [r12, #0]
	ldrb r2, [r12, #1]
	add r3, r3, r2, lsl #8
	str r3, [r0, #128]
	ldrb r3, [r12, #2]
	ldrb r2, [r12, #3]
	add r3, r3, r2, lsl #8
	str r3, [r0, #132]
	ldrb r3, [r12, #4]
	ldrb r2, [r12, #5]
	add r3, r3, r2, lsl #8
	str r3, [r0, #136]
	ldrb r3, [r12, #6]
	ldrb r2, [r12, #7]
	add r3, r3, r2, lsl #8
	str r3, [r0, #140]
	ldrb r3, [r12, #8]
	ldrb r2, [r12, #9]
	add r3, r3, r2, lsl #8
	str r3, [r0, #144]
	ldrb r3, [r12, #10]
	ldrb r2, [r12, #11]
	add r3, r3, r2, lsl #8
	str r3, [r0, #148]
	ldrb r3, [r12, #12]
	ldrb r2, [r12, #13]
	add r3, r3, r2, lsl #8
	str r3, [r0, #152]
	ldrb r3, [r12, #14]
	ldrb r2, [r12, #15]
	add r3, r3, r2, lsl #8
	str r3, [r0, #156]
	ldrb r3, [r12, #16]
	ldrb r2, [r12, #17]
	add r3, r3, r2, lsl #8
	str r3, [r0, #160]
	ldrb r3, [r12, #18]
	ldrb r2, [r12, #19]
	add r3, r3, r2, lsl #8
	str r3, [r0, #164]
	ldrb r3, [r12, #20]
	ldrb r2, [r12, #21]
	add r3, r3, r2, lsl #8
	str r3, [r0, #168]
	ldrb r3, [r12, #22]
	ldrb r2, [r12, #23]
	add r3, r3, r2, lsl #8
	str r3, [r0, #172]
	ldrb r3, [r12, #24]
	ldrb r2, [r12, #25]
	add r3, r3, r2, lsl #8
	str r3, [r0, #176]
	ldrb r3, [r12, #26]
	ldrb r2, [r12, #27]
	add r3, r3, r2, lsl #8
	str r3, [r0, #180]
	ldrb r3, [r12, #28]
	ldrb r2, [r12, #29]
	add r3, r3, r2, lsl #8
	str r3, [r0, #184]
	ldrb r3, [r12, #30]
	ldrb r2, [r12, #31]
	add r3, r3, r2, lsl #8
	str r3, [r0, #188]
	ldr r12, [r0, #44]
	ldrb r3, [r12, #0]
	ldrb r2, [r12, #1]
	add r3, r3, r2, lsl #8
	str r3, [r0, #192]
	ldrb r3, [r12, #2]
	ldrb r2, [r12, #3]
	add r3, r3, r2, lsl #8
	str r3, [r0, #196]
	ldrb r3, [r12, #4]
	ldrb r2, [r12, #5]
	add r3, r3, r2, lsl #8
	str r3, [r0, #200]
	ldrb r3, [r12, #6]
	ldrb r2, [r12, #7]
	add r3, r3, r2, lsl #8
	str r3, [r0, #204]
	ldrb r3, [r12, #8]
	ldrb r2, [r12, #9]
	add r3, r3, r2, lsl #8
	str r3, [r0, #208]
	ldrb r3, [r12, #10]
	ldrb r2, [r12, #11]
	add r3, r3, r2, lsl #8
	str r3, [r0, #212]
	ldrb r3, [r12, #12]
	ldrb r2, [r12, #13]
	add r3, r3, r2, lsl #8
	str r3, [r0, #216]
	ldrb r3, [r12, #14]
	ldrb r2, [r12, #15]
	add r3, r3, r2, lsl #8
	str r3, [r0, #220]
	ldrb r3, [r12, #16]
	ldrb r2, [r12, #17]
	add r3, r3, r2, lsl #8
	str r3, [r0, #224]
	ldrb r3, [r12, #18]
	ldrb r2, [r12, #19]
	add r3, r3, r2, lsl #8
	str r3, [r0, #228]
	ldrb r3, [r12, #20]
	ldrb r2, [r12, #21]
	add r3, r3, r2, lsl #8
	str r3, [r0, #232]
	ldrb r3, [r12, #22]
	ldrb r2, [r12, #23]
	add r3, r3, r2, lsl #8
	str r3, [r0, #236]
	ldrb r3, [r12, #24]
	ldrb r2, [r12, #25]
	add r3, r3, r2, lsl #8
	str r3, [r0, #240]
	ldrb r3, [r12, #26]
	ldrb r2, [r12, #27]
	add r3, r3, r2, lsl #8
	str r3, [r0, #244]
	ldrb r3, [r12, #28]
	ldrb r2, [r12, #29]
	add r3, r3, r2, lsl #8
	str r3, [r0, #248]
	ldrb r3, [r12, #30]
	ldrb r2, [r12, #31]
	add r3, r3, r2, lsl #8
	str r3, [r0, #252]
	ldr r10, [r0, #32]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	mov r3, #0
	str r3, [r0, #1472]
	str r3, [r0, #1476]
	str r3, [r0, #1480]
	str r3, [r0, #1484]
	str r3, [r0, #1488]
	str r3, [r0, #1492]
	str r3, [r0, #1496]
	str r3, [r0, #1500]
	str r3, [r0, #1504]
	str r3, [r0, #1508]
	str r3, [r0, #1512]
	str r3, [r0, #1516]
	str r3, [r0, #1520]
	str r3, [r0, #1524]
	str r3, [r0, #1528]
	str r3, [r0, #1532]
	mov r7, r0
	mov r9, #16
20:
	ldr r1, [r7, #128]
	mov r5, #0
	ldr r2, [r0, #192]
	mul r2, r1, r2
	ldr r3, [r7, #1472]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1472]
	lsr r5, r3, #16
	ldr r2, [r0, #196]
	mul r2, r1, r2
	ldr r3, [r7, #1476]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1476]
	lsr r5, r3, #16
	ldr r2, [r0, #200]
	mul r2, r1, r2
	ldr r3, [r7, #1480]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1480]
	lsr r5, r3, #16
	ldr r2, [r0, #204]
	mul r2, r1, r2
	ldr r3, [r7, #1484]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1484]
	lsr r5, r3, #16
	ldr r2, [r0, #208]
	mul r2, r1, r2
	ldr r3, [r7, #1488]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1488]
	lsr r5, r3, #16
	ldr r2, [r0, #212]
	mul r2, r1, r2
	ldr r3, [r7, #1492]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1492]
	lsr r5, r3, #16
	ldr r2, [r0, #216]
	mul r2, r1, r2
	ldr r3, [r7, #1496]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1496]
	lsr r5, r3, #16
	ldr r2, [r0, #220]
	mul r2, r1, r2
	ldr r3, [r7, #1500]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1500]
	lsr r5, r3, #16
	ldr r2, [r0, #224]
	mul r2, r1, r2
	ldr r3, [r7, #1504]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1504]
	lsr r5, r3, #16
	ldr r2, [r0, #228]
	mul r2, r1, r2
	ldr r3, [r7, #1508]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1508]
	lsr r5, r3, #16
	ldr r2, [r0, #232]
	mul r2, r1, r2
	ldr r3, [r7, #1512]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1512]
	lsr r5, r3, #16
	ldr r2, [r0, #236]
	mul r2, r1, r2
	ldr r3, [r7, #1516]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1516]
	lsr r5, r3, #16
	ldr r2, [r0, #240]
	mul r2, r1, r2
	ldr r3, [r7, #1520]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1520]
	lsr r5, r3, #16
	ldr r2, [r0, #244]
	mul r2, r1, r2
	ldr r3, [r7, #1524]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1524]
	lsr r5, r3, #16
	ldr r2, [r0, #248]
	mul r2, r1, r2
	ldr r3, [r7, #1528]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1528]
	lsr r5, r3, #16
	ldr r2, [r0, #252]
	mul r2, r1, r2
	ldr r3, [r7, #1532]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1532]
	lsr r5, r3, #16
	str r5, [r7, #1536]
	add r7, r7, #4
	subs r9, r9, #1
	bne 20b
	movw r6, #65535
	mov r5, #0
	ldr r3, [r0, #1472]
	ldr r2, [r0, #64]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1472]
	lsr r5, r3, #16
	ldr r3, [r0, #1476]
	ldr r2, [r0, #68]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1476]
	lsr r5, r3, #16
	ldr r3, [r0, #1480]
	ldr r2, [r0, #72]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1480]
	lsr r5, r3, #16
	ldr r3, [r0, #1484]
	ldr r2, [r0, #76]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1484]
	lsr r5, r3, #16
	ldr r3, [r0, #1488]
	ldr r2, [r0, #80]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1488]
	lsr r5, r3, #16
	ldr r3, [r0, #1492]
	ldr r2, [r0, #84]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1492]
	lsr r5, r3, #16
	ldr r3, [r0, #1496]
	ldr r2, [r0, #88]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1496]
	lsr r5, r3, #16
	ldr r3, [r0, #1500]
	ldr r2, [r0, #92]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1500]
	lsr r5, r3, #16
	ldr r3, [r0, #1504]
	ldr r2, [r0, #96]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1504]
	lsr r5, r3, #16
	ldr r3, [r0, #1508]
	ldr r2, [r0, #100]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1508]
	lsr r5, r3, #16
	ldr r3, [r0, #1512]
	ldr r2, [r0, #104]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1512]
	lsr r5, r3, #16
	ldr r3, [r0, #1516]
	ldr r2, [r0, #108]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1516]
	lsr r5, r3, #16
	ldr r3, [r0, #1520]
	ldr r2, [r0, #112]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1520]
	lsr r5, r3, #16
	ldr r3, [r0, #1524]
	ldr r2, [r0, #116]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1524]
	lsr r5, r3, #16
	ldr r3, [r0, #1528]
	ldr r2, [r0, #120]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1528]
	lsr r5, r3, #16
	ldr r3, [r0, #1532]
	ldr r2, [r0, #124]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1532]
	lsr r5, r3, #16
	ldr r3, [r0, #1536]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1536]
	lsr r5, r3, #16
	ldr r3, [r0, #1540]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1540]
	lsr r5, r3, #16
	ldr r3, [r0, #1544]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1544]
	lsr r5, r3, #16
	ldr r3, [r0, #1548]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1548]
	lsr r5, r3, #16
	ldr r3, [r0, #1552]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1552]
	lsr r5, r3, #16
	ldr r3, [r0, #1556]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1556]
	lsr r5, r3, #16
	ldr r3, [r0, #1560]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1560]
	lsr r5, r3, #16
	ldr r3, [r0, #1564]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1564]
	lsr r5, r3, #16
	ldr r3, [r0, #1568]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1568]
	lsr r5, r3, #16
	ldr r3, [r0, #1572]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1572]
	lsr r5, r3, #16
	ldr r3, [r0, #1576]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1576]
	lsr r5, r3, #16
	ldr r3, [r0, #1580]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1580]
	lsr r5, r3, #16
	ldr r3, [r0, #1584]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1584]
	lsr r5, r3, #16
	ldr r3, [r0, #1588]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1588]
	lsr r5, r3, #16
	ldr r3, [r0, #1592]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1592]
	lsr r5, r3, #16
	ldr r3, [r0, #1596]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1596]
	lsr r5, r3, #16
	mov r8, r10
	mov r11, lr
	bl {vg_ed25519_scalar_reduce_tail}
	mov lr, r11
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr r11, [r0, #28]
	bx lr
	.p2align 6
