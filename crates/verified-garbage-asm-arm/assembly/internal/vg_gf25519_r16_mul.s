// The functions of `src/internal/vg_gf25519_r16_mul.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf25519_r16_mul:
	str r4, [r0, #1600]
	str r5, [r0, #1604]
	str r6, [r0, #1608]
	str r7, [r0, #1612]
	str r8, [r0, #1616]
	str r9, [r0, #1620]
	str lr, [r0, #1624]
	add r8, r0, r1
	add lr, r0, r2
	add r12, r0, r3
	movw r6, #65535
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
	ldr r1, [lr, #0]
	mov r5, #0
	ldr r2, [r12, #0]
	ldr r3, [r7, #1472]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1472]
	lsr r5, r3, #16
	ldr r2, [r12, #4]
	ldr r3, [r7, #1476]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1476]
	lsr r5, r3, #16
	ldr r2, [r12, #8]
	ldr r3, [r7, #1480]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1480]
	lsr r5, r3, #16
	ldr r2, [r12, #12]
	ldr r3, [r7, #1484]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1484]
	lsr r5, r3, #16
	ldr r2, [r12, #16]
	ldr r3, [r7, #1488]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1488]
	lsr r5, r3, #16
	ldr r2, [r12, #20]
	ldr r3, [r7, #1492]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1492]
	lsr r5, r3, #16
	ldr r2, [r12, #24]
	ldr r3, [r7, #1496]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1496]
	lsr r5, r3, #16
	ldr r2, [r12, #28]
	ldr r3, [r7, #1500]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1500]
	lsr r5, r3, #16
	ldr r2, [r12, #32]
	ldr r3, [r7, #1504]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1504]
	lsr r5, r3, #16
	ldr r2, [r12, #36]
	ldr r3, [r7, #1508]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1508]
	lsr r5, r3, #16
	ldr r2, [r12, #40]
	ldr r3, [r7, #1512]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1512]
	lsr r5, r3, #16
	ldr r2, [r12, #44]
	ldr r3, [r7, #1516]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1516]
	lsr r5, r3, #16
	ldr r2, [r12, #48]
	ldr r3, [r7, #1520]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1520]
	lsr r5, r3, #16
	ldr r2, [r12, #52]
	ldr r3, [r7, #1524]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1524]
	lsr r5, r3, #16
	ldr r2, [r12, #56]
	ldr r3, [r7, #1528]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1528]
	lsr r5, r3, #16
	ldr r2, [r12, #60]
	ldr r3, [r7, #1532]
	mla r3, r1, r2, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r7, #1532]
	lsr r5, r3, #16
	str r5, [r7, #1536]
	add r7, r7, #4
	add lr, lr, #4
	subs r9, r9, #1
	bne 20b
	mov r9, r8
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #1472]
	ldr r2, [r0, #1536]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #0]
	lsr r5, r3, #16
	ldr r3, [r0, #1476]
	ldr r2, [r0, #1540]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #4]
	lsr r5, r3, #16
	ldr r3, [r0, #1480]
	ldr r2, [r0, #1544]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #8]
	lsr r5, r3, #16
	ldr r3, [r0, #1484]
	ldr r2, [r0, #1548]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #12]
	lsr r5, r3, #16
	ldr r3, [r0, #1488]
	ldr r2, [r0, #1552]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #16]
	lsr r5, r3, #16
	ldr r3, [r0, #1492]
	ldr r2, [r0, #1556]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #20]
	lsr r5, r3, #16
	ldr r3, [r0, #1496]
	ldr r2, [r0, #1560]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #24]
	lsr r5, r3, #16
	ldr r3, [r0, #1500]
	ldr r2, [r0, #1564]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #28]
	lsr r5, r3, #16
	ldr r3, [r0, #1504]
	ldr r2, [r0, #1568]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #32]
	lsr r5, r3, #16
	ldr r3, [r0, #1508]
	ldr r2, [r0, #1572]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #36]
	lsr r5, r3, #16
	ldr r3, [r0, #1512]
	ldr r2, [r0, #1576]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #40]
	lsr r5, r3, #16
	ldr r3, [r0, #1516]
	ldr r2, [r0, #1580]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #44]
	lsr r5, r3, #16
	ldr r3, [r0, #1520]
	ldr r2, [r0, #1584]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #48]
	lsr r5, r3, #16
	ldr r3, [r0, #1524]
	ldr r2, [r0, #1588]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #52]
	lsr r5, r3, #16
	ldr r3, [r0, #1528]
	ldr r2, [r0, #1592]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #56]
	lsr r5, r3, #16
	ldr r3, [r0, #1532]
	ldr r2, [r0, #1596]
	mla r3, r2, r8, r3
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #60]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r9, #0]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #0]
	lsr r5, r3, #16
	ldr r3, [r9, #4]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #4]
	lsr r5, r3, #16
	ldr r3, [r9, #8]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #8]
	lsr r5, r3, #16
	ldr r3, [r9, #12]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #12]
	lsr r5, r3, #16
	ldr r3, [r9, #16]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #16]
	lsr r5, r3, #16
	ldr r3, [r9, #20]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #20]
	lsr r5, r3, #16
	ldr r3, [r9, #24]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #24]
	lsr r5, r3, #16
	ldr r3, [r9, #28]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #28]
	lsr r5, r3, #16
	ldr r3, [r9, #32]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #32]
	lsr r5, r3, #16
	ldr r3, [r9, #36]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #36]
	lsr r5, r3, #16
	ldr r3, [r9, #40]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #40]
	lsr r5, r3, #16
	ldr r3, [r9, #44]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #44]
	lsr r5, r3, #16
	ldr r3, [r9, #48]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #48]
	lsr r5, r3, #16
	ldr r3, [r9, #52]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #52]
	lsr r5, r3, #16
	ldr r3, [r9, #56]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #56]
	lsr r5, r3, #16
	ldr r3, [r9, #60]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r9, #60]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r9, #0]
	add r3, r3, r5
	str r3, [r9, #0]
	ldr r4, [r0, #1600]
	ldr r5, [r0, #1604]
	ldr r6, [r0, #1608]
	ldr r7, [r0, #1612]
	ldr r8, [r0, #1616]
	ldr r9, [r0, #1620]
	ldr lr, [r0, #1624]
	bx lr
	.p2align 6
