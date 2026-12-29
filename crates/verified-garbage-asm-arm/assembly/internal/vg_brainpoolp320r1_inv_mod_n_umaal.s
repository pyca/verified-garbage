// The functions of `src/internal/vg_brainpoolp320r1_inv_mod_n_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_inv_mod_n_umaal:
	mov r12, r0
	str lr, [r12, #1184]
	str r10, [r12, #1188]
	ldr r4, [r12, #504]
	str r4, [r12, #1224]
	ldr r4, [r12, #508]
	str r4, [r12, #1228]
	ldr r4, [r12, #512]
	str r4, [r12, #1232]
	ldr r4, [r12, #516]
	str r4, [r12, #1236]
	ldr r4, [r12, #520]
	str r4, [r12, #1240]
	ldr r4, [r12, #524]
	str r4, [r12, #1244]
	ldr r4, [r12, #528]
	str r4, [r12, #1248]
	ldr r4, [r12, #532]
	str r4, [r12, #1252]
	ldr r4, [r12, #536]
	str r4, [r12, #1256]
	ldr r4, [r12, #540]
	str r4, [r12, #1260]
	mov r10, #320
20:
	sub r10, r10, #1
	mov r0, r12
	movw r1, #1224
	movw r2, #1224
	movw r3, #1224
	bl {vg_brainpoolp320r1_mul_mod_n_umaal}
	mov r0, r12
	movw r1, #1264
	movw r2, #1224
	movw r3, #1544
	bl {vg_brainpoolp320r1_mul_mod_n_umaal}
	add r4, r12, r10
	add r4, r4, #4096
	ldrb r4, [r4, #640]
	mov r5, #0
	sub lr, r5, r4
	ldr r4, [r12, #1224]
	ldr r5, [r12, #1264]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #1224]
	ldr r4, [r12, #1228]
	ldr r5, [r12, #1268]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #1228]
	ldr r4, [r12, #1232]
	ldr r5, [r12, #1272]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #1232]
	ldr r4, [r12, #1236]
	ldr r5, [r12, #1276]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #1236]
	ldr r4, [r12, #1240]
	ldr r5, [r12, #1280]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #1240]
	ldr r4, [r12, #1244]
	ldr r5, [r12, #1284]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #1244]
	ldr r4, [r12, #1248]
	ldr r5, [r12, #1288]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #1248]
	ldr r4, [r12, #1252]
	ldr r5, [r12, #1292]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #1252]
	ldr r4, [r12, #1256]
	ldr r5, [r12, #1296]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #1256]
	ldr r4, [r12, #1260]
	ldr r5, [r12, #1300]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #1260]
	cmp r10, #0
	bne 20b
	ldr lr, [r12, #1184]
	ldr r10, [r12, #1188]
	bx lr
	.p2align 6
