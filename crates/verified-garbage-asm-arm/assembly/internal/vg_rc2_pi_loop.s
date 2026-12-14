// The functions of `src/internal/vg_rc2_pi_loop.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_pi_loop:
	ldrb r3, [r0, #0]
20:
	add r0, r0, r1
	add r12, r0, r4
	ldrb r12, [r12, #0]
	cmp r1, #1
	beq 21f
	eor r3, r3, r12
	b 22f
21:
	add r3, r3, r12
22:
	lsl r3, r3, #24
	lsr r3, r3, #24
	movw r2, #:lower16:({VG_RC2_PITABLE}
	movt r2, #:upper16:({VG_RC2_PITABLE}
2:
	add r2, pc
3:
	movw r9, #0
	movw r10, #0
	eor r12, r3, #0
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #0]
	mla r9, r11, r12, r9
	ldr r11, [r2, #4]
	mla r10, r11, r12, r10
	eor r12, r3, #8
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #8]
	mla r9, r11, r12, r9
	ldr r11, [r2, #12]
	mla r10, r11, r12, r10
	eor r12, r3, #16
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #16]
	mla r9, r11, r12, r9
	ldr r11, [r2, #20]
	mla r10, r11, r12, r10
	eor r12, r3, #24
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #24]
	mla r9, r11, r12, r9
	ldr r11, [r2, #28]
	mla r10, r11, r12, r10
	eor r12, r3, #32
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #32]
	mla r9, r11, r12, r9
	ldr r11, [r2, #36]
	mla r10, r11, r12, r10
	eor r12, r3, #40
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #40]
	mla r9, r11, r12, r9
	ldr r11, [r2, #44]
	mla r10, r11, r12, r10
	eor r12, r3, #48
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #48]
	mla r9, r11, r12, r9
	ldr r11, [r2, #52]
	mla r10, r11, r12, r10
	eor r12, r3, #56
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #56]
	mla r9, r11, r12, r9
	ldr r11, [r2, #60]
	mla r10, r11, r12, r10
	eor r12, r3, #64
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #64]
	mla r9, r11, r12, r9
	ldr r11, [r2, #68]
	mla r10, r11, r12, r10
	eor r12, r3, #72
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #72]
	mla r9, r11, r12, r9
	ldr r11, [r2, #76]
	mla r10, r11, r12, r10
	eor r12, r3, #80
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #80]
	mla r9, r11, r12, r9
	ldr r11, [r2, #84]
	mla r10, r11, r12, r10
	eor r12, r3, #88
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #88]
	mla r9, r11, r12, r9
	ldr r11, [r2, #92]
	mla r10, r11, r12, r10
	eor r12, r3, #96
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #96]
	mla r9, r11, r12, r9
	ldr r11, [r2, #100]
	mla r10, r11, r12, r10
	eor r12, r3, #104
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #104]
	mla r9, r11, r12, r9
	ldr r11, [r2, #108]
	mla r10, r11, r12, r10
	eor r12, r3, #112
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #112]
	mla r9, r11, r12, r9
	ldr r11, [r2, #116]
	mla r10, r11, r12, r10
	eor r12, r3, #120
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #120]
	mla r9, r11, r12, r9
	ldr r11, [r2, #124]
	mla r10, r11, r12, r10
	eor r12, r3, #128
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #128]
	mla r9, r11, r12, r9
	ldr r11, [r2, #132]
	mla r10, r11, r12, r10
	eor r12, r3, #136
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #136]
	mla r9, r11, r12, r9
	ldr r11, [r2, #140]
	mla r10, r11, r12, r10
	eor r12, r3, #144
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #144]
	mla r9, r11, r12, r9
	ldr r11, [r2, #148]
	mla r10, r11, r12, r10
	eor r12, r3, #152
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #152]
	mla r9, r11, r12, r9
	ldr r11, [r2, #156]
	mla r10, r11, r12, r10
	eor r12, r3, #160
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #160]
	mla r9, r11, r12, r9
	ldr r11, [r2, #164]
	mla r10, r11, r12, r10
	eor r12, r3, #168
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #168]
	mla r9, r11, r12, r9
	ldr r11, [r2, #172]
	mla r10, r11, r12, r10
	eor r12, r3, #176
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #176]
	mla r9, r11, r12, r9
	ldr r11, [r2, #180]
	mla r10, r11, r12, r10
	eor r12, r3, #184
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #184]
	mla r9, r11, r12, r9
	ldr r11, [r2, #188]
	mla r10, r11, r12, r10
	eor r12, r3, #192
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #192]
	mla r9, r11, r12, r9
	ldr r11, [r2, #196]
	mla r10, r11, r12, r10
	eor r12, r3, #200
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #200]
	mla r9, r11, r12, r9
	ldr r11, [r2, #204]
	mla r10, r11, r12, r10
	eor r12, r3, #208
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #208]
	mla r9, r11, r12, r9
	ldr r11, [r2, #212]
	mla r10, r11, r12, r10
	eor r12, r3, #216
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #216]
	mla r9, r11, r12, r9
	ldr r11, [r2, #220]
	mla r10, r11, r12, r10
	eor r12, r3, #224
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #224]
	mla r9, r11, r12, r9
	ldr r11, [r2, #228]
	mla r10, r11, r12, r10
	eor r12, r3, #232
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #232]
	mla r9, r11, r12, r9
	ldr r11, [r2, #236]
	mla r10, r11, r12, r10
	eor r12, r3, #240
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #240]
	mla r9, r11, r12, r9
	ldr r11, [r2, #244]
	mla r10, r11, r12, r10
	eor r12, r3, #248
	sub r12, r12, #8
	lsr r12, r12, #31
	ldr r11, [r2, #248]
	mla r9, r11, r12, r9
	ldr r11, [r2, #252]
	mla r10, r11, r12, r10
	lsl r12, r3, #29
	lsr r12, r12, #31
	sub r10, r10, r9
	mla r9, r10, r12, r9
	and r12, r3, #1
	lsr r10, r9, #8
	sub r10, r10, r9
	mla r9, r10, r12, r9
	lsl r12, r3, #30
	lsr r12, r12, #31
	lsr r10, r9, #16
	sub r10, r10, r9
	mla r9, r10, r12, r9
	and r3, r9, #255
	strb r3, [r0, #0]
	cmp r0, r5
	bne 20b
	bx lr
	.p2align 6
