// The functions of `src/internal/vg_ed25519_scalar_reduce.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_scalar_reduce:
	str r4, [r2, #0]
	str r5, [r2, #4]
	str r6, [r2, #8]
	str r7, [r2, #12]
	str r8, [r2, #16]
	str r9, [r2, #20]
	str r10, [r2, #24]
	str r11, [r2, #28]
	mov r8, r0
	mov r0, r2
	mov r12, r1
	ldrb r3, [r12, #0]
	ldrb r2, [r12, #1]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1472]
	ldrb r3, [r12, #2]
	ldrb r2, [r12, #3]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1476]
	ldrb r3, [r12, #4]
	ldrb r2, [r12, #5]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1480]
	ldrb r3, [r12, #6]
	ldrb r2, [r12, #7]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1484]
	ldrb r3, [r12, #8]
	ldrb r2, [r12, #9]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1488]
	ldrb r3, [r12, #10]
	ldrb r2, [r12, #11]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1492]
	ldrb r3, [r12, #12]
	ldrb r2, [r12, #13]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1496]
	ldrb r3, [r12, #14]
	ldrb r2, [r12, #15]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1500]
	ldrb r3, [r12, #16]
	ldrb r2, [r12, #17]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1504]
	ldrb r3, [r12, #18]
	ldrb r2, [r12, #19]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1508]
	ldrb r3, [r12, #20]
	ldrb r2, [r12, #21]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1512]
	ldrb r3, [r12, #22]
	ldrb r2, [r12, #23]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1516]
	ldrb r3, [r12, #24]
	ldrb r2, [r12, #25]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1520]
	ldrb r3, [r12, #26]
	ldrb r2, [r12, #27]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1524]
	ldrb r3, [r12, #28]
	ldrb r2, [r12, #29]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1528]
	ldrb r3, [r12, #30]
	ldrb r2, [r12, #31]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1532]
	ldrb r3, [r12, #32]
	ldrb r2, [r12, #33]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1536]
	ldrb r3, [r12, #34]
	ldrb r2, [r12, #35]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1540]
	ldrb r3, [r12, #36]
	ldrb r2, [r12, #37]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1544]
	ldrb r3, [r12, #38]
	ldrb r2, [r12, #39]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1548]
	ldrb r3, [r12, #40]
	ldrb r2, [r12, #41]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1552]
	ldrb r3, [r12, #42]
	ldrb r2, [r12, #43]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1556]
	ldrb r3, [r12, #44]
	ldrb r2, [r12, #45]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1560]
	ldrb r3, [r12, #46]
	ldrb r2, [r12, #47]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1564]
	ldrb r3, [r12, #48]
	ldrb r2, [r12, #49]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1568]
	ldrb r3, [r12, #50]
	ldrb r2, [r12, #51]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1572]
	ldrb r3, [r12, #52]
	ldrb r2, [r12, #53]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1576]
	ldrb r3, [r12, #54]
	ldrb r2, [r12, #55]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1580]
	ldrb r3, [r12, #56]
	ldrb r2, [r12, #57]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1584]
	ldrb r3, [r12, #58]
	ldrb r2, [r12, #59]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1588]
	ldrb r3, [r12, #60]
	ldrb r2, [r12, #61]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1592]
	ldrb r3, [r12, #62]
	ldrb r2, [r12, #63]
	add r3, r3, r2, lsl #8
	str r3, [r0, #1596]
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
