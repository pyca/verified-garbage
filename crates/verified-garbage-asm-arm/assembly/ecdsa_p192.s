// The functions of `src/ecdsa_p192.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p192_verify:
	sub sp, sp, #96
	add r12, sp, #0
	str lr, [r12, #8]
	ldr lr, [sp, #96]
	str lr, [r12, #0]
	add lr, sp, #12
	str lr, [r12, #4]
	ldr lr, [sp, #8]
	ldr r12, [sp, #4]
	str r3, [r12, #76]
	cmp r2, #24
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 20f
	ldrb r3, [r1, #0]
	strb r3, [r12, #0]
	ldrb r3, [r1, #1]
	strb r3, [r12, #1]
	ldrb r3, [r1, #2]
	strb r3, [r12, #2]
	ldrb r3, [r1, #3]
	strb r3, [r12, #3]
	ldrb r3, [r1, #4]
	strb r3, [r12, #4]
	ldrb r3, [r1, #5]
	strb r3, [r12, #5]
	ldrb r3, [r1, #6]
	strb r3, [r12, #6]
	ldrb r3, [r1, #7]
	strb r3, [r12, #7]
	ldrb r3, [r1, #8]
	strb r3, [r12, #8]
	ldrb r3, [r1, #9]
	strb r3, [r12, #9]
	ldrb r3, [r1, #10]
	strb r3, [r12, #10]
	ldrb r3, [r1, #11]
	strb r3, [r12, #11]
	ldrb r3, [r1, #12]
	strb r3, [r12, #12]
	ldrb r3, [r1, #13]
	strb r3, [r12, #13]
	ldrb r3, [r1, #14]
	strb r3, [r12, #14]
	ldrb r3, [r1, #15]
	strb r3, [r12, #15]
	ldrb r3, [r1, #16]
	strb r3, [r12, #16]
	ldrb r3, [r1, #17]
	strb r3, [r12, #17]
	ldrb r3, [r1, #18]
	strb r3, [r12, #18]
	ldrb r3, [r1, #19]
	strb r3, [r12, #19]
	ldrb r3, [r1, #20]
	strb r3, [r12, #20]
	ldrb r3, [r1, #21]
	strb r3, [r12, #21]
	ldrb r3, [r1, #22]
	strb r3, [r12, #22]
	ldrb r3, [r1, #23]
	strb r3, [r12, #23]
	b 21f
20:
	mov r3, #0
	strb r3, [r12, #0]
	strb r3, [r12, #1]
	strb r3, [r12, #2]
	strb r3, [r12, #3]
	strb r3, [r12, #4]
	strb r3, [r12, #5]
	strb r3, [r12, #6]
	strb r3, [r12, #7]
	strb r3, [r12, #8]
	strb r3, [r12, #9]
	strb r3, [r12, #10]
	strb r3, [r12, #11]
	strb r3, [r12, #12]
	strb r3, [r12, #13]
	strb r3, [r12, #14]
	strb r3, [r12, #15]
	strb r3, [r12, #16]
	strb r3, [r12, #17]
	strb r3, [r12, #18]
	strb r3, [r12, #19]
	strb r3, [r12, #20]
	strb r3, [r12, #21]
	strb r3, [r12, #22]
	strb r3, [r12, #23]
	strb r3, [r12, #24]
	strb r3, [r12, #25]
	strb r3, [r12, #26]
	strb r3, [r12, #27]
	strb r3, [r12, #28]
	strb r3, [r12, #29]
	strb r3, [r12, #30]
	strb r3, [r12, #31]
	strb r3, [r12, #32]
	strb r3, [r12, #33]
	strb r3, [r12, #34]
	strb r3, [r12, #35]
	strb r3, [r12, #36]
	strb r3, [r12, #37]
	strb r3, [r12, #38]
	strb r3, [r12, #39]
	strb r3, [r12, #40]
	strb r3, [r12, #41]
	strb r3, [r12, #42]
	strb r3, [r12, #43]
	strb r3, [r12, #44]
	strb r3, [r12, #45]
	strb r3, [r12, #46]
	strb r3, [r12, #47]
	strb r3, [r12, #48]
	strb r3, [r12, #49]
	strb r3, [r12, #50]
	strb r3, [r12, #51]
	strb r3, [r12, #52]
	strb r3, [r12, #53]
	strb r3, [r12, #54]
	strb r3, [r12, #55]
	strb r3, [r12, #56]
	strb r3, [r12, #57]
	strb r3, [r12, #58]
	strb r3, [r12, #59]
	strb r3, [r12, #60]
	strb r3, [r12, #61]
	strb r3, [r12, #62]
	strb r3, [r12, #63]
	strb r3, [r12, #64]
	strb r3, [r12, #65]
	strb r3, [r12, #66]
	strb r3, [r12, #67]
	strb r3, [r12, #68]
	strb r3, [r12, #69]
	strb r3, [r12, #70]
	strb r3, [r12, #71]
	mov r3, r2
	add r2, r12, #24
	sub r2, r2, r3
	cmp r3, #0
	beq 22f
23:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 23b
22:
21:
	ldr r1, [sp, #4]
	ldr r2, [r1, #76]
	ldr r3, [sp, #0]
	mov r12, r3
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov lr, r0
	ldr r4, [r2, #20]
	rev r4, r4
	str r4, [r12, #808]
	ldr r4, [r2, #16]
	rev r4, r4
	str r4, [r12, #812]
	ldr r4, [r2, #12]
	rev r4, r4
	str r4, [r12, #816]
	ldr r4, [r2, #8]
	rev r4, r4
	str r4, [r12, #820]
	ldr r4, [r2, #4]
	rev r4, r4
	str r4, [r12, #824]
	ldr r4, [r2, #0]
	rev r4, r4
	str r4, [r12, #828]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #832]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #836]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #840]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #844]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #848]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #852]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #856]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #860]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #864]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #868]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #872]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #876]
	movw r10, #:lower16:({VG_P192_FRAME_CONSTS}
	movt r10, #:upper16:({VG_P192_FRAME_CONSTS}
2:
	add r10, pc
3:
	mov r9, r12
	mov r11, #17
24:
	sub r11, r11, #1
	ldr r4, [r10, #0]
	ldr r5, [r10, #4]
	str r4, [r9, #64]
	str r5, [r9, #68]
	ldr r4, [r10, #8]
	ldr r5, [r10, #12]
	str r4, [r9, #72]
	str r5, [r9, #76]
	ldr r4, [r10, #16]
	ldr r5, [r10, #20]
	str r4, [r9, #80]
	str r5, [r9, #84]
	add r10, r10, #24
	add r9, r9, #24
	cmp r11, #0
	bne 24b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #1120]
	mov r11, #24
25:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #808]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #0]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #2]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #3]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #4]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #5]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #6]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #7]
	cmp r11, #0
	bne 25b
	mov r11, #24
26:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #352]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #192]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #193]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #194]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #195]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #196]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #197]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #198]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #199]
	cmp r11, #0
	bne 26b
	mov r11, #24
27:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #376]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #384]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #385]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #386]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #387]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #388]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #389]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #390]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #391]
	cmp r11, #0
	bne 27b
	add r6, r2, #24
	ldr r4, [r6, #20]
	rev r4, r4
	str r4, [r12, #784]
	ldr r4, [r6, #16]
	rev r4, r4
	str r4, [r12, #788]
	ldr r4, [r6, #12]
	rev r4, r4
	str r4, [r12, #792]
	ldr r4, [r6, #8]
	rev r4, r4
	str r4, [r12, #796]
	ldr r4, [r6, #4]
	rev r4, r4
	str r4, [r12, #800]
	ldr r4, [r6, #0]
	rev r4, r4
	str r4, [r12, #804]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1000]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1004]
	movw r4, #2
	movt r4, #0
	str r4, [r12, #1008]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1012]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1016]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1020]
	movw r4, #15000
	movt r4, #42723
	str r4, [r12, #1024]
	movw r4, #58374
	movt r4, #25305
	str r4, [r12, #1028]
	movw r4, #27362
	movt r4, #6407
	str r4, [r12, #1032]
	movw r4, #52658
	movt r4, #29313
	str r4, [r12, #1036]
	movw r4, #45361
	movt r4, #22464
	str r4, [r12, #1040]
	movw r4, #61125
	movt r4, #29640
	str r4, [r12, #1044]
	add r6, r0, #1
	ldr r4, [r6, #20]
	rev r4, r4
	str r4, [r12, #856]
	ldr r4, [r6, #16]
	rev r4, r4
	str r4, [r12, #860]
	ldr r4, [r6, #12]
	rev r4, r4
	str r4, [r12, #864]
	ldr r4, [r6, #8]
	rev r4, r4
	str r4, [r12, #868]
	ldr r4, [r6, #4]
	rev r4, r4
	str r4, [r12, #872]
	ldr r4, [r6, #0]
	rev r4, r4
	str r4, [r12, #876]
	add r6, r6, #24
	ldr r4, [r6, #20]
	rev r4, r4
	str r4, [r12, #928]
	ldr r4, [r6, #16]
	rev r4, r4
	str r4, [r12, #932]
	ldr r4, [r6, #12]
	rev r4, r4
	str r4, [r12, #936]
	ldr r4, [r6, #8]
	rev r4, r4
	str r4, [r12, #940]
	ldr r4, [r6, #4]
	rev r4, r4
	str r4, [r12, #944]
	ldr r4, [r6, #0]
	rev r4, r4
	str r4, [r12, #948]
	ldrb r4, [r0, #0]
	eor r4, r4, #4
	sub r4, r4, #1
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #856]
	ldr r8, [r12, #64]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #860]
	ldr r8, [r12, #68]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #864]
	ldr r8, [r12, #72]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #868]
	ldr r8, [r12, #76]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #872]
	ldr r8, [r12, #80]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #876]
	ldr r8, [r12, #84]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #928]
	ldr r8, [r12, #64]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #932]
	ldr r8, [r12, #68]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #936]
	ldr r8, [r12, #72]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #940]
	ldr r8, [r12, #76]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #944]
	ldr r8, [r12, #80]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #948]
	ldr r8, [r12, #84]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	mov r10, lr
	mov r0, r12
	movw r1, #880
	movw r2, #856
	movw r3, #1000
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #904
	movw r2, #928
	movw r3, #1000
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #952
	movw r2, #904
	movw r3, #904
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1048
	movw r2, #880
	movw r3, #880
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1048
	movw r3, #880
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1048
	movw r2, #208
	movw r3, #880
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #976
	movw r2, #1072
	movw r3, #1048
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #976
	movw r3, #1024
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1048
	movw r2, #952
	movw r3, #1072
	bl {vg_p192_sub_mod_p}
	mov lr, r10
	ldr r5, [r12, #1048]
	ldr r4, [r12, #1052]
	orr r5, r5, r4
	ldr r4, [r12, #1056]
	orr r5, r5, r4
	ldr r4, [r12, #1060]
	orr r5, r5, r4
	ldr r4, [r12, #1064]
	orr r5, r5, r4
	ldr r4, [r12, #1068]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r4, #0
	sub r5, r4, r5
	sub r5, r5, #1
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	ldr r10, [r12, #1120]
	ldr r4, [r12, #256]
	ldr r5, [r12, #880]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #976]
	ldr r4, [r12, #260]
	ldr r5, [r12, #884]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #980]
	ldr r4, [r12, #264]
	ldr r5, [r12, #888]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #984]
	ldr r4, [r12, #268]
	ldr r5, [r12, #892]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #988]
	ldr r4, [r12, #272]
	ldr r5, [r12, #896]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #992]
	ldr r4, [r12, #276]
	ldr r5, [r12, #900]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #996]
	ldr r4, [r12, #280]
	ldr r5, [r12, #904]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1096]
	ldr r4, [r12, #284]
	ldr r5, [r12, #908]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1100]
	ldr r4, [r12, #288]
	ldr r5, [r12, #912]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1104]
	ldr r4, [r12, #292]
	ldr r5, [r12, #916]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1108]
	ldr r4, [r12, #296]
	ldr r5, [r12, #920]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1112]
	ldr r4, [r12, #300]
	ldr r5, [r12, #924]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1116]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #808]
	ldr r8, [r12, #88]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #812]
	ldr r8, [r12, #92]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #816]
	ldr r8, [r12, #96]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #820]
	ldr r8, [r12, #100]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #824]
	ldr r8, [r12, #104]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #828]
	ldr r8, [r12, #108]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	mov r9, r5
	ldr r5, [r12, #808]
	ldr r4, [r12, #812]
	orr r5, r5, r4
	ldr r4, [r12, #816]
	orr r5, r5, r4
	ldr r4, [r12, #820]
	orr r5, r5, r4
	ldr r4, [r12, #824]
	orr r5, r5, r4
	ldr r4, [r12, #828]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #784]
	ldr r8, [r12, #88]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #788]
	ldr r8, [r12, #92]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #792]
	ldr r8, [r12, #96]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #796]
	ldr r8, [r12, #100]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #800]
	ldr r8, [r12, #104]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #804]
	ldr r8, [r12, #108]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	mov r9, r5
	ldr r5, [r12, #784]
	ldr r4, [r12, #788]
	orr r5, r5, r4
	ldr r4, [r12, #792]
	orr r5, r5, r4
	ldr r4, [r12, #796]
	orr r5, r5, r4
	ldr r4, [r12, #800]
	orr r5, r5, r4
	ldr r4, [r12, #804]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	mov r10, lr
	mov r0, r12
	movw r1, #952
	movw r2, #784
	movw r3, #304
	bl {vg_p192_mul_mod_n}
	mov lr, r10
	ldr r4, [r12, #328]
	str r4, [r12, #760]
	ldr r4, [r12, #332]
	str r4, [r12, #764]
	ldr r4, [r12, #336]
	str r4, [r12, #768]
	ldr r4, [r12, #340]
	str r4, [r12, #772]
	ldr r4, [r12, #344]
	str r4, [r12, #776]
	ldr r4, [r12, #348]
	str r4, [r12, #780]
	mov r11, #192
28:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #760
	movw r2, #760
	movw r3, #760
	bl {vg_p192_mul_mod_n}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #784
	movw r2, #760
	movw r3, #952
	bl {vg_p192_mul_mod_n}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #384]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #760]
	ldr r5, [r12, #784]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #788]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #764]
	ldr r4, [r12, #768]
	ldr r5, [r12, #792]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #768]
	ldr r4, [r12, #772]
	ldr r5, [r12, #796]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #772]
	ldr r4, [r12, #776]
	ldr r5, [r12, #800]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #776]
	ldr r4, [r12, #780]
	ldr r5, [r12, #804]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #780]
	cmp r11, #0
	bne 28b
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #832
	movw r3, #304
	bl {vg_p192_mul_mod_n}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1000
	movw r2, #808
	movw r3, #304
	bl {vg_p192_mul_mod_n}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1048
	movw r2, #1024
	movw r3, #760
	bl {vg_p192_mul_mod_n}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1000
	movw r3, #760
	bl {vg_p192_mul_mod_n}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #880
	movw r2, #1048
	movw r3, #160
	bl {vg_p192_mul_mod_n}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #904
	movw r2, #1072
	movw r3, #160
	bl {vg_p192_mul_mod_n}
	mov lr, r10
	ldr r4, [r12, #880]
	str r4, [r12, #808]
	ldr r4, [r12, #884]
	str r4, [r12, #812]
	ldr r4, [r12, #888]
	str r4, [r12, #816]
	ldr r4, [r12, #892]
	str r4, [r12, #820]
	ldr r4, [r12, #896]
	str r4, [r12, #824]
	ldr r4, [r12, #900]
	str r4, [r12, #828]
	mov r10, lr
	mov r0, r12
	bl {vg_p192_mul_g}
	mov lr, r10
	ldr r4, [r12, #400]
	str r4, [r12, #1048]
	ldr r4, [r12, #404]
	str r4, [r12, #1052]
	ldr r4, [r12, #408]
	str r4, [r12, #1056]
	ldr r4, [r12, #412]
	str r4, [r12, #1060]
	ldr r4, [r12, #416]
	str r4, [r12, #1064]
	ldr r4, [r12, #420]
	str r4, [r12, #1068]
	ldr r4, [r12, #424]
	str r4, [r12, #1072]
	ldr r4, [r12, #428]
	str r4, [r12, #1076]
	ldr r4, [r12, #432]
	str r4, [r12, #1080]
	ldr r4, [r12, #436]
	str r4, [r12, #1084]
	ldr r4, [r12, #440]
	str r4, [r12, #1088]
	ldr r4, [r12, #444]
	str r4, [r12, #1092]
	ldr r4, [r12, #448]
	str r4, [r12, #952]
	ldr r4, [r12, #452]
	str r4, [r12, #956]
	ldr r4, [r12, #456]
	str r4, [r12, #960]
	ldr r4, [r12, #460]
	str r4, [r12, #964]
	ldr r4, [r12, #464]
	str r4, [r12, #968]
	ldr r4, [r12, #468]
	str r4, [r12, #972]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #400]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #404]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #408]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #412]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #416]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #420]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #424]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #428]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #432]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #436]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #440]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #444]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #448]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #452]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #456]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #460]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #464]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #468]
	ldr r4, [r12, #904]
	str r4, [r12, #808]
	ldr r4, [r12, #908]
	str r4, [r12, #812]
	ldr r4, [r12, #912]
	str r4, [r12, #816]
	ldr r4, [r12, #916]
	str r4, [r12, #820]
	ldr r4, [r12, #920]
	str r4, [r12, #824]
	ldr r4, [r12, #924]
	str r4, [r12, #828]
	ldr r4, [r12, #976]
	str r4, [r12, #400]
	ldr r4, [r12, #980]
	str r4, [r12, #404]
	ldr r4, [r12, #984]
	str r4, [r12, #408]
	ldr r4, [r12, #988]
	str r4, [r12, #412]
	ldr r4, [r12, #992]
	str r4, [r12, #416]
	ldr r4, [r12, #996]
	str r4, [r12, #420]
	ldr r4, [r12, #1096]
	str r4, [r12, #424]
	ldr r4, [r12, #1100]
	str r4, [r12, #428]
	ldr r4, [r12, #1104]
	str r4, [r12, #432]
	ldr r4, [r12, #1108]
	str r4, [r12, #436]
	ldr r4, [r12, #1112]
	str r4, [r12, #440]
	ldr r4, [r12, #1116]
	str r4, [r12, #444]
	mov r10, lr
	mov r0, r12
	bl {vg_p192_mul_public}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #1048
	movw r3, #400
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #1072
	movw r3, #424
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #952
	movw r3, #448
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #1048
	movw r3, #1072
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #400
	movw r3, #424
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #688
	movw r3, #712
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #616
	movw r3, #640
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #688
	movw r3, #712
	bl {vg_p192_sub_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #1048
	movw r3, #952
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #400
	movw r3, #448
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #736
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #616
	movw r3, #664
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #736
	bl {vg_p192_sub_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #1072
	movw r3, #952
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #424
	movw r3, #448
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #472
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #640
	movw r3, #664
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #472
	bl {vg_p192_sub_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #208
	movw r3, #712
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #232
	movw r3, #664
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #472
	movw r3, #520
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #640
	movw r3, #520
	bl {vg_p192_sub_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #640
	movw r3, #520
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #496
	movw r2, #472
	movw r3, #520
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #616
	movw r3, #616
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #640
	movw r3, #616
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #208
	movw r3, #664
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #232
	movw r3, #712
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #640
	movw r3, #664
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #616
	movw r3, #664
	bl {vg_p192_sub_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #208
	movw r3, #664
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #664
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #640
	movw r3, #712
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #496
	movw r2, #496
	movw r3, #616
	bl {vg_p192_add_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #736
	movw r3, #712
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #688
	movw r3, #472
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #472
	movw r3, #616
	bl {vg_p192_sub_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #688
	movw r3, #640
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #736
	movw r3, #520
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #520
	movw r3, #616
	bl {vg_p192_add_mod_p}
	mov lr, r10
	ldr r4, [r12, #472]
	str r4, [r12, #400]
	ldr r4, [r12, #476]
	str r4, [r12, #404]
	ldr r4, [r12, #480]
	str r4, [r12, #408]
	ldr r4, [r12, #484]
	str r4, [r12, #412]
	ldr r4, [r12, #488]
	str r4, [r12, #416]
	ldr r4, [r12, #492]
	str r4, [r12, #420]
	ldr r4, [r12, #496]
	str r4, [r12, #424]
	ldr r4, [r12, #500]
	str r4, [r12, #428]
	ldr r4, [r12, #504]
	str r4, [r12, #432]
	ldr r4, [r12, #508]
	str r4, [r12, #436]
	ldr r4, [r12, #512]
	str r4, [r12, #440]
	ldr r4, [r12, #516]
	str r4, [r12, #444]
	ldr r4, [r12, #520]
	str r4, [r12, #448]
	ldr r4, [r12, #524]
	str r4, [r12, #452]
	ldr r4, [r12, #528]
	str r4, [r12, #456]
	ldr r4, [r12, #532]
	str r4, [r12, #460]
	ldr r4, [r12, #536]
	str r4, [r12, #464]
	ldr r4, [r12, #540]
	str r4, [r12, #468]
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
	mov r11, #192
29:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #760
	movw r2, #760
	movw r3, #760
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #784
	movw r2, #760
	movw r3, #448
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #192]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #760]
	ldr r5, [r12, #784]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #788]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #764]
	ldr r4, [r12, #768]
	ldr r5, [r12, #792]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #768]
	ldr r4, [r12, #772]
	ldr r5, [r12, #796]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #772]
	ldr r4, [r12, #776]
	ldr r5, [r12, #800]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #776]
	ldr r4, [r12, #780]
	ldr r5, [r12, #804]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #780]
	cmp r11, #0
	bne 29b
	mov r10, lr
	mov r0, r12
	movw r1, #880
	movw r2, #400
	movw r3, #760
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #904
	movw r2, #880
	movw r3, #160
	bl {vg_p192_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #976
	movw r2, #904
	movw r3, #304
	bl {vg_p192_mul_mod_n}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #976
	movw r3, #1000
	bl {vg_p192_sub_mod_n}
	mov lr, r10
	ldr r5, [r12, #448]
	ldr r4, [r12, #452]
	orr r5, r5, r4
	ldr r4, [r12, #456]
	orr r5, r5, r4
	ldr r4, [r12, #460]
	orr r5, r5, r4
	ldr r4, [r12, #464]
	orr r5, r5, r4
	ldr r4, [r12, #468]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	ldr r5, [r12, #1024]
	ldr r4, [r12, #1028]
	orr r5, r5, r4
	ldr r4, [r12, #1032]
	orr r5, r5, r4
	ldr r4, [r12, #1036]
	orr r5, r5, r4
	ldr r4, [r12, #1040]
	orr r5, r5, r4
	ldr r4, [r12, #1044]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r4, #0
	sub r5, r4, r5
	sub r5, r5, #1
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	ldr r10, [r12, #1120]
	and r0, r10, #1
	ldr r4, [r12, #0]
	ldr r5, [r12, #4]
	ldr r6, [r12, #8]
	ldr r7, [r12, #12]
	ldr r8, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr r11, [r12, #28]
	ldr lr, [r12, #32]
	add sp, sp, #96
	sub sp, sp, #96
	add r12, sp, #0
	mov r2, #0
	mov r3, #3
210:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 210b
	add sp, sp, #96
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_ecdsa_p192_verify_umaal:
	sub sp, sp, #96
	add r12, sp, #0
	str lr, [r12, #8]
	ldr lr, [sp, #96]
	str lr, [r12, #0]
	add lr, sp, #12
	str lr, [r12, #4]
	ldr lr, [sp, #8]
	ldr r12, [sp, #4]
	str r3, [r12, #76]
	cmp r2, #24
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 20f
	ldrb r3, [r1, #0]
	strb r3, [r12, #0]
	ldrb r3, [r1, #1]
	strb r3, [r12, #1]
	ldrb r3, [r1, #2]
	strb r3, [r12, #2]
	ldrb r3, [r1, #3]
	strb r3, [r12, #3]
	ldrb r3, [r1, #4]
	strb r3, [r12, #4]
	ldrb r3, [r1, #5]
	strb r3, [r12, #5]
	ldrb r3, [r1, #6]
	strb r3, [r12, #6]
	ldrb r3, [r1, #7]
	strb r3, [r12, #7]
	ldrb r3, [r1, #8]
	strb r3, [r12, #8]
	ldrb r3, [r1, #9]
	strb r3, [r12, #9]
	ldrb r3, [r1, #10]
	strb r3, [r12, #10]
	ldrb r3, [r1, #11]
	strb r3, [r12, #11]
	ldrb r3, [r1, #12]
	strb r3, [r12, #12]
	ldrb r3, [r1, #13]
	strb r3, [r12, #13]
	ldrb r3, [r1, #14]
	strb r3, [r12, #14]
	ldrb r3, [r1, #15]
	strb r3, [r12, #15]
	ldrb r3, [r1, #16]
	strb r3, [r12, #16]
	ldrb r3, [r1, #17]
	strb r3, [r12, #17]
	ldrb r3, [r1, #18]
	strb r3, [r12, #18]
	ldrb r3, [r1, #19]
	strb r3, [r12, #19]
	ldrb r3, [r1, #20]
	strb r3, [r12, #20]
	ldrb r3, [r1, #21]
	strb r3, [r12, #21]
	ldrb r3, [r1, #22]
	strb r3, [r12, #22]
	ldrb r3, [r1, #23]
	strb r3, [r12, #23]
	b 21f
20:
	mov r3, #0
	strb r3, [r12, #0]
	strb r3, [r12, #1]
	strb r3, [r12, #2]
	strb r3, [r12, #3]
	strb r3, [r12, #4]
	strb r3, [r12, #5]
	strb r3, [r12, #6]
	strb r3, [r12, #7]
	strb r3, [r12, #8]
	strb r3, [r12, #9]
	strb r3, [r12, #10]
	strb r3, [r12, #11]
	strb r3, [r12, #12]
	strb r3, [r12, #13]
	strb r3, [r12, #14]
	strb r3, [r12, #15]
	strb r3, [r12, #16]
	strb r3, [r12, #17]
	strb r3, [r12, #18]
	strb r3, [r12, #19]
	strb r3, [r12, #20]
	strb r3, [r12, #21]
	strb r3, [r12, #22]
	strb r3, [r12, #23]
	strb r3, [r12, #24]
	strb r3, [r12, #25]
	strb r3, [r12, #26]
	strb r3, [r12, #27]
	strb r3, [r12, #28]
	strb r3, [r12, #29]
	strb r3, [r12, #30]
	strb r3, [r12, #31]
	strb r3, [r12, #32]
	strb r3, [r12, #33]
	strb r3, [r12, #34]
	strb r3, [r12, #35]
	strb r3, [r12, #36]
	strb r3, [r12, #37]
	strb r3, [r12, #38]
	strb r3, [r12, #39]
	strb r3, [r12, #40]
	strb r3, [r12, #41]
	strb r3, [r12, #42]
	strb r3, [r12, #43]
	strb r3, [r12, #44]
	strb r3, [r12, #45]
	strb r3, [r12, #46]
	strb r3, [r12, #47]
	strb r3, [r12, #48]
	strb r3, [r12, #49]
	strb r3, [r12, #50]
	strb r3, [r12, #51]
	strb r3, [r12, #52]
	strb r3, [r12, #53]
	strb r3, [r12, #54]
	strb r3, [r12, #55]
	strb r3, [r12, #56]
	strb r3, [r12, #57]
	strb r3, [r12, #58]
	strb r3, [r12, #59]
	strb r3, [r12, #60]
	strb r3, [r12, #61]
	strb r3, [r12, #62]
	strb r3, [r12, #63]
	strb r3, [r12, #64]
	strb r3, [r12, #65]
	strb r3, [r12, #66]
	strb r3, [r12, #67]
	strb r3, [r12, #68]
	strb r3, [r12, #69]
	strb r3, [r12, #70]
	strb r3, [r12, #71]
	mov r3, r2
	add r2, r12, #24
	sub r2, r2, r3
	cmp r3, #0
	beq 22f
23:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 23b
22:
21:
	ldr r1, [sp, #4]
	ldr r2, [r1, #76]
	ldr r3, [sp, #0]
	mov r12, r3
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov lr, r0
	ldr r4, [r2, #20]
	rev r4, r4
	str r4, [r12, #808]
	ldr r4, [r2, #16]
	rev r4, r4
	str r4, [r12, #812]
	ldr r4, [r2, #12]
	rev r4, r4
	str r4, [r12, #816]
	ldr r4, [r2, #8]
	rev r4, r4
	str r4, [r12, #820]
	ldr r4, [r2, #4]
	rev r4, r4
	str r4, [r12, #824]
	ldr r4, [r2, #0]
	rev r4, r4
	str r4, [r12, #828]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #832]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #836]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #840]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #844]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #848]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #852]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #856]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #860]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #864]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #868]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #872]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #876]
	movw r10, #:lower16:({VG_P192_FRAME_CONSTS}
	movt r10, #:upper16:({VG_P192_FRAME_CONSTS}
2:
	add r10, pc
3:
	mov r9, r12
	mov r11, #17
24:
	sub r11, r11, #1
	ldr r4, [r10, #0]
	ldr r5, [r10, #4]
	str r4, [r9, #64]
	str r5, [r9, #68]
	ldr r4, [r10, #8]
	ldr r5, [r10, #12]
	str r4, [r9, #72]
	str r5, [r9, #76]
	ldr r4, [r10, #16]
	ldr r5, [r10, #20]
	str r4, [r9, #80]
	str r5, [r9, #84]
	add r10, r10, #24
	add r9, r9, #24
	cmp r11, #0
	bne 24b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #1120]
	mov r11, #24
25:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #808]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #0]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #2]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #3]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #4]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #5]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #6]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #7]
	cmp r11, #0
	bne 25b
	mov r11, #24
26:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #352]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #192]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #193]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #194]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #195]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #196]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #197]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #198]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #199]
	cmp r11, #0
	bne 26b
	mov r11, #24
27:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #376]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #384]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #385]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #386]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #387]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #388]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #389]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #390]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #391]
	cmp r11, #0
	bne 27b
	add r6, r2, #24
	ldr r4, [r6, #20]
	rev r4, r4
	str r4, [r12, #784]
	ldr r4, [r6, #16]
	rev r4, r4
	str r4, [r12, #788]
	ldr r4, [r6, #12]
	rev r4, r4
	str r4, [r12, #792]
	ldr r4, [r6, #8]
	rev r4, r4
	str r4, [r12, #796]
	ldr r4, [r6, #4]
	rev r4, r4
	str r4, [r12, #800]
	ldr r4, [r6, #0]
	rev r4, r4
	str r4, [r12, #804]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1000]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1004]
	movw r4, #2
	movt r4, #0
	str r4, [r12, #1008]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1012]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1016]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1020]
	movw r4, #15000
	movt r4, #42723
	str r4, [r12, #1024]
	movw r4, #58374
	movt r4, #25305
	str r4, [r12, #1028]
	movw r4, #27362
	movt r4, #6407
	str r4, [r12, #1032]
	movw r4, #52658
	movt r4, #29313
	str r4, [r12, #1036]
	movw r4, #45361
	movt r4, #22464
	str r4, [r12, #1040]
	movw r4, #61125
	movt r4, #29640
	str r4, [r12, #1044]
	add r6, r0, #1
	ldr r4, [r6, #20]
	rev r4, r4
	str r4, [r12, #856]
	ldr r4, [r6, #16]
	rev r4, r4
	str r4, [r12, #860]
	ldr r4, [r6, #12]
	rev r4, r4
	str r4, [r12, #864]
	ldr r4, [r6, #8]
	rev r4, r4
	str r4, [r12, #868]
	ldr r4, [r6, #4]
	rev r4, r4
	str r4, [r12, #872]
	ldr r4, [r6, #0]
	rev r4, r4
	str r4, [r12, #876]
	add r6, r6, #24
	ldr r4, [r6, #20]
	rev r4, r4
	str r4, [r12, #928]
	ldr r4, [r6, #16]
	rev r4, r4
	str r4, [r12, #932]
	ldr r4, [r6, #12]
	rev r4, r4
	str r4, [r12, #936]
	ldr r4, [r6, #8]
	rev r4, r4
	str r4, [r12, #940]
	ldr r4, [r6, #4]
	rev r4, r4
	str r4, [r12, #944]
	ldr r4, [r6, #0]
	rev r4, r4
	str r4, [r12, #948]
	ldrb r4, [r0, #0]
	eor r4, r4, #4
	sub r4, r4, #1
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #856]
	ldr r8, [r12, #64]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #860]
	ldr r8, [r12, #68]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #864]
	ldr r8, [r12, #72]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #868]
	ldr r8, [r12, #76]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #872]
	ldr r8, [r12, #80]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #876]
	ldr r8, [r12, #84]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #928]
	ldr r8, [r12, #64]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #932]
	ldr r8, [r12, #68]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #936]
	ldr r8, [r12, #72]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #940]
	ldr r8, [r12, #76]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #944]
	ldr r8, [r12, #80]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #948]
	ldr r8, [r12, #84]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	mov r10, lr
	mov r0, r12
	movw r1, #880
	movw r2, #856
	movw r3, #1000
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #904
	movw r2, #928
	movw r3, #1000
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #952
	movw r2, #904
	movw r3, #904
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1048
	movw r2, #880
	movw r3, #880
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1048
	movw r3, #880
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1048
	movw r2, #208
	movw r3, #880
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #976
	movw r2, #1072
	movw r3, #1048
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #976
	movw r3, #1024
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1048
	movw r2, #952
	movw r3, #1072
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #1048]
	ldr r4, [r12, #1052]
	orr r5, r5, r4
	ldr r4, [r12, #1056]
	orr r5, r5, r4
	ldr r4, [r12, #1060]
	orr r5, r5, r4
	ldr r4, [r12, #1064]
	orr r5, r5, r4
	ldr r4, [r12, #1068]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r4, #0
	sub r5, r4, r5
	sub r5, r5, #1
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	ldr r10, [r12, #1120]
	ldr r4, [r12, #256]
	ldr r5, [r12, #880]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #976]
	ldr r4, [r12, #260]
	ldr r5, [r12, #884]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #980]
	ldr r4, [r12, #264]
	ldr r5, [r12, #888]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #984]
	ldr r4, [r12, #268]
	ldr r5, [r12, #892]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #988]
	ldr r4, [r12, #272]
	ldr r5, [r12, #896]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #992]
	ldr r4, [r12, #276]
	ldr r5, [r12, #900]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #996]
	ldr r4, [r12, #280]
	ldr r5, [r12, #904]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1096]
	ldr r4, [r12, #284]
	ldr r5, [r12, #908]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1100]
	ldr r4, [r12, #288]
	ldr r5, [r12, #912]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1104]
	ldr r4, [r12, #292]
	ldr r5, [r12, #916]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1108]
	ldr r4, [r12, #296]
	ldr r5, [r12, #920]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1112]
	ldr r4, [r12, #300]
	ldr r5, [r12, #924]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1116]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #808]
	ldr r8, [r12, #88]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #812]
	ldr r8, [r12, #92]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #816]
	ldr r8, [r12, #96]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #820]
	ldr r8, [r12, #100]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #824]
	ldr r8, [r12, #104]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #828]
	ldr r8, [r12, #108]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	mov r9, r5
	ldr r5, [r12, #808]
	ldr r4, [r12, #812]
	orr r5, r5, r4
	ldr r4, [r12, #816]
	orr r5, r5, r4
	ldr r4, [r12, #820]
	orr r5, r5, r4
	ldr r4, [r12, #824]
	orr r5, r5, r4
	ldr r4, [r12, #828]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #784]
	ldr r8, [r12, #88]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #788]
	ldr r8, [r12, #92]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #792]
	ldr r8, [r12, #96]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #796]
	ldr r8, [r12, #100]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #800]
	ldr r8, [r12, #104]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #804]
	ldr r8, [r12, #108]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	mov r9, r5
	ldr r5, [r12, #784]
	ldr r4, [r12, #788]
	orr r5, r5, r4
	ldr r4, [r12, #792]
	orr r5, r5, r4
	ldr r4, [r12, #796]
	orr r5, r5, r4
	ldr r4, [r12, #800]
	orr r5, r5, r4
	ldr r4, [r12, #804]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	mov r10, lr
	mov r0, r12
	movw r1, #952
	movw r2, #784
	movw r3, #304
	bl {vg_p192_mul_mod_n_umaal}
	mov lr, r10
	ldr r4, [r12, #328]
	str r4, [r12, #760]
	ldr r4, [r12, #332]
	str r4, [r12, #764]
	ldr r4, [r12, #336]
	str r4, [r12, #768]
	ldr r4, [r12, #340]
	str r4, [r12, #772]
	ldr r4, [r12, #344]
	str r4, [r12, #776]
	ldr r4, [r12, #348]
	str r4, [r12, #780]
	mov r11, #192
28:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #760
	movw r2, #760
	movw r3, #760
	bl {vg_p192_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #784
	movw r2, #760
	movw r3, #952
	bl {vg_p192_mul_mod_n_umaal}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #384]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #760]
	ldr r5, [r12, #784]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #788]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #764]
	ldr r4, [r12, #768]
	ldr r5, [r12, #792]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #768]
	ldr r4, [r12, #772]
	ldr r5, [r12, #796]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #772]
	ldr r4, [r12, #776]
	ldr r5, [r12, #800]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #776]
	ldr r4, [r12, #780]
	ldr r5, [r12, #804]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #780]
	cmp r11, #0
	bne 28b
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #832
	movw r3, #304
	bl {vg_p192_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1000
	movw r2, #808
	movw r3, #304
	bl {vg_p192_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1048
	movw r2, #1024
	movw r3, #760
	bl {vg_p192_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1072
	movw r2, #1000
	movw r3, #760
	bl {vg_p192_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #880
	movw r2, #1048
	movw r3, #160
	bl {vg_p192_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #904
	movw r2, #1072
	movw r3, #160
	bl {vg_p192_mul_mod_n_umaal}
	mov lr, r10
	ldr r4, [r12, #880]
	str r4, [r12, #808]
	ldr r4, [r12, #884]
	str r4, [r12, #812]
	ldr r4, [r12, #888]
	str r4, [r12, #816]
	ldr r4, [r12, #892]
	str r4, [r12, #820]
	ldr r4, [r12, #896]
	str r4, [r12, #824]
	ldr r4, [r12, #900]
	str r4, [r12, #828]
	mov r10, lr
	mov r0, r12
	bl {vg_p192_mul_g_umaal}
	mov lr, r10
	ldr r4, [r12, #400]
	str r4, [r12, #1048]
	ldr r4, [r12, #404]
	str r4, [r12, #1052]
	ldr r4, [r12, #408]
	str r4, [r12, #1056]
	ldr r4, [r12, #412]
	str r4, [r12, #1060]
	ldr r4, [r12, #416]
	str r4, [r12, #1064]
	ldr r4, [r12, #420]
	str r4, [r12, #1068]
	ldr r4, [r12, #424]
	str r4, [r12, #1072]
	ldr r4, [r12, #428]
	str r4, [r12, #1076]
	ldr r4, [r12, #432]
	str r4, [r12, #1080]
	ldr r4, [r12, #436]
	str r4, [r12, #1084]
	ldr r4, [r12, #440]
	str r4, [r12, #1088]
	ldr r4, [r12, #444]
	str r4, [r12, #1092]
	ldr r4, [r12, #448]
	str r4, [r12, #952]
	ldr r4, [r12, #452]
	str r4, [r12, #956]
	ldr r4, [r12, #456]
	str r4, [r12, #960]
	ldr r4, [r12, #460]
	str r4, [r12, #964]
	ldr r4, [r12, #464]
	str r4, [r12, #968]
	ldr r4, [r12, #468]
	str r4, [r12, #972]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #400]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #404]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #408]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #412]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #416]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #420]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #424]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #428]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #432]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #436]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #440]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #444]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #448]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #452]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #456]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #460]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #464]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #468]
	ldr r4, [r12, #904]
	str r4, [r12, #808]
	ldr r4, [r12, #908]
	str r4, [r12, #812]
	ldr r4, [r12, #912]
	str r4, [r12, #816]
	ldr r4, [r12, #916]
	str r4, [r12, #820]
	ldr r4, [r12, #920]
	str r4, [r12, #824]
	ldr r4, [r12, #924]
	str r4, [r12, #828]
	ldr r4, [r12, #976]
	str r4, [r12, #400]
	ldr r4, [r12, #980]
	str r4, [r12, #404]
	ldr r4, [r12, #984]
	str r4, [r12, #408]
	ldr r4, [r12, #988]
	str r4, [r12, #412]
	ldr r4, [r12, #992]
	str r4, [r12, #416]
	ldr r4, [r12, #996]
	str r4, [r12, #420]
	ldr r4, [r12, #1096]
	str r4, [r12, #424]
	ldr r4, [r12, #1100]
	str r4, [r12, #428]
	ldr r4, [r12, #1104]
	str r4, [r12, #432]
	ldr r4, [r12, #1108]
	str r4, [r12, #436]
	ldr r4, [r12, #1112]
	str r4, [r12, #440]
	ldr r4, [r12, #1116]
	str r4, [r12, #444]
	mov r10, lr
	mov r0, r12
	bl {vg_p192_mul_public_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #1048
	movw r3, #400
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #1072
	movw r3, #424
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #952
	movw r3, #448
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #1048
	movw r3, #1072
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #400
	movw r3, #424
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #688
	movw r3, #712
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #616
	movw r3, #640
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #688
	movw r3, #712
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #1048
	movw r3, #952
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #400
	movw r3, #448
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #736
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #616
	movw r3, #664
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #736
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #1072
	movw r3, #952
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #424
	movw r3, #448
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #472
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #640
	movw r3, #664
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #472
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #208
	movw r3, #712
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #232
	movw r3, #664
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #472
	movw r3, #520
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #640
	movw r3, #520
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #640
	movw r3, #520
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #496
	movw r2, #472
	movw r3, #520
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #616
	movw r3, #616
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #640
	movw r3, #616
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #208
	movw r3, #664
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #232
	movw r3, #712
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #640
	movw r3, #664
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #616
	movw r3, #664
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #208
	movw r3, #664
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #664
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #640
	movw r3, #712
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #496
	movw r2, #496
	movw r3, #616
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #736
	movw r3, #712
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #688
	movw r3, #472
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #472
	movw r3, #616
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #688
	movw r3, #640
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #736
	movw r3, #520
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #520
	movw r3, #616
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	ldr r4, [r12, #472]
	str r4, [r12, #400]
	ldr r4, [r12, #476]
	str r4, [r12, #404]
	ldr r4, [r12, #480]
	str r4, [r12, #408]
	ldr r4, [r12, #484]
	str r4, [r12, #412]
	ldr r4, [r12, #488]
	str r4, [r12, #416]
	ldr r4, [r12, #492]
	str r4, [r12, #420]
	ldr r4, [r12, #496]
	str r4, [r12, #424]
	ldr r4, [r12, #500]
	str r4, [r12, #428]
	ldr r4, [r12, #504]
	str r4, [r12, #432]
	ldr r4, [r12, #508]
	str r4, [r12, #436]
	ldr r4, [r12, #512]
	str r4, [r12, #440]
	ldr r4, [r12, #516]
	str r4, [r12, #444]
	ldr r4, [r12, #520]
	str r4, [r12, #448]
	ldr r4, [r12, #524]
	str r4, [r12, #452]
	ldr r4, [r12, #528]
	str r4, [r12, #456]
	ldr r4, [r12, #532]
	str r4, [r12, #460]
	ldr r4, [r12, #536]
	str r4, [r12, #464]
	ldr r4, [r12, #540]
	str r4, [r12, #468]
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
	mov r11, #192
29:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #760
	movw r2, #760
	movw r3, #760
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #784
	movw r2, #760
	movw r3, #448
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #192]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #760]
	ldr r5, [r12, #784]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #788]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #764]
	ldr r4, [r12, #768]
	ldr r5, [r12, #792]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #768]
	ldr r4, [r12, #772]
	ldr r5, [r12, #796]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #772]
	ldr r4, [r12, #776]
	ldr r5, [r12, #800]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #776]
	ldr r4, [r12, #780]
	ldr r5, [r12, #804]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #780]
	cmp r11, #0
	bne 29b
	mov r10, lr
	mov r0, r12
	movw r1, #880
	movw r2, #400
	movw r3, #760
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #904
	movw r2, #880
	movw r3, #160
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #976
	movw r2, #904
	movw r3, #304
	bl {vg_p192_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #976
	movw r3, #1000
	bl {vg_p192_sub_mod_n_umaal}
	mov lr, r10
	ldr r5, [r12, #448]
	ldr r4, [r12, #452]
	orr r5, r5, r4
	ldr r4, [r12, #456]
	orr r5, r5, r4
	ldr r4, [r12, #460]
	orr r5, r5, r4
	ldr r4, [r12, #464]
	orr r5, r5, r4
	ldr r4, [r12, #468]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	ldr r5, [r12, #1024]
	ldr r4, [r12, #1028]
	orr r5, r5, r4
	ldr r4, [r12, #1032]
	orr r5, r5, r4
	ldr r4, [r12, #1036]
	orr r5, r5, r4
	ldr r4, [r12, #1040]
	orr r5, r5, r4
	ldr r4, [r12, #1044]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r4, #0
	sub r5, r4, r5
	sub r5, r5, #1
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	ldr r10, [r12, #1120]
	and r0, r10, #1
	ldr r4, [r12, #0]
	ldr r5, [r12, #4]
	ldr r6, [r12, #8]
	ldr r7, [r12, #12]
	ldr r8, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr r11, [r12, #28]
	ldr lr, [r12, #32]
	add sp, sp, #96
	sub sp, sp, #96
	add r12, sp, #0
	mov r2, #0
	mov r3, #3
210:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 210b
	add sp, sp, #96
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_ecdsa_p192_sign:
	push {r12, lr}
	ldr r12, [sp, #8]
	ldr lr, [sp, #12]
	movw r3, #:lower16:({vg_ecdsa_p192_sign_k}
	movt r3, #:upper16:({vg_ecdsa_p192_sign_k}
2:
	add r3, pc
3:
	push {r12, lr}
	bl {vg_ecdsa_p192_sign_rfc6979}
	ldr r12, [sp], #8
	ldr lr, [sp, #4]
	ldr r12, [sp], #8
	sub sp, sp, #560
	add r12, sp, #0
	mov r2, #0
	mov r3, #17
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #560
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_ecdsa_p192_sign_umaal:
	push {r12, lr}
	ldr r12, [sp, #8]
	ldr lr, [sp, #12]
	movw r3, #:lower16:({vg_ecdsa_p192_sign_k_umaal}
	movt r3, #:upper16:({vg_ecdsa_p192_sign_k_umaal}
2:
	add r3, pc
3:
	push {r12, lr}
	bl {vg_ecdsa_p192_sign_rfc6979}
	ldr r12, [sp], #8
	ldr lr, [sp, #4]
	ldr r12, [sp], #8
	sub sp, sp, #560
	add r12, sp, #0
	mov r2, #0
	mov r3, #17
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #560
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5
