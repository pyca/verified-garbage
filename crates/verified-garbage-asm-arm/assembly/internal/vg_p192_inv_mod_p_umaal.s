// The functions of `src/internal/vg_p192_inv_mod_p_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_inv_mod_p_umaal:
	mov r12, r0
	str lr, [r12, #736]
	str r10, [r12, #740]
	ldr r4, [r12, #184]
	str r4, [r12, #760]
	ldr r4, [r12, #188]
	str r4, [r12, #764]
	ldr r4, [r12, #192]
	str r4, [r12, #768]
	ldr r4, [r12, #196]
	str r4, [r12, #772]
	ldr r4, [r12, #200]
	str r4, [r12, #776]
	ldr r4, [r12, #204]
	str r4, [r12, #780]
	mov r10, #192
20:
	sub r10, r10, #1
	mov r0, r12
	movw r1, #760
	movw r2, #760
	movw r3, #760
	bl {vg_p192_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #784
	movw r2, #760
	movw r3, #448
	bl {vg_p192_mul_mod_p_umaal}
	add r4, r12, r10
	add r4, r4, #4096
	ldrb r4, [r4, #192]
	mov r5, #0
	sub lr, r5, r4
	ldr r4, [r12, #760]
	ldr r5, [r12, #784]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #788]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #764]
	ldr r4, [r12, #768]
	ldr r5, [r12, #792]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #768]
	ldr r4, [r12, #772]
	ldr r5, [r12, #796]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #772]
	ldr r4, [r12, #776]
	ldr r5, [r12, #800]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #776]
	ldr r4, [r12, #780]
	ldr r5, [r12, #804]
	eor r5, r5, r4
	and r5, r5, lr
	eor r4, r4, r5
	str r4, [r12, #780]
	cmp r10, #0
	bne 20b
	ldr lr, [r12, #736]
	ldr r10, [r12, #740]
	bx lr
	.p2align 6
