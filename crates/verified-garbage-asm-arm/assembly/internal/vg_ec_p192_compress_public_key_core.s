// The functions of `src/internal/vg_ec_p192_compress_public_key_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p192_compress_public_key_core:
	mov r12, r2
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str lr, [r12, #32]
	str r0, [r12, #36]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #808]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #812]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #816]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #820]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #824]
	ldr r4, [r1, #0]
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
	movw lr, #:lower16:({VG_P192_FRAME_CONSTS}
	movt lr, #:upper16:({VG_P192_FRAME_CONSTS}
2:
	add lr, pc
3:
	mov r9, r12
	mov r10, #17
20:
	sub r10, r10, #1
	ldr r4, [lr, #0]
	ldr r5, [lr, #4]
	str r4, [r9, #64]
	str r5, [r9, #68]
	ldr r4, [lr, #8]
	ldr r5, [lr, #12]
	str r4, [r9, #72]
	str r5, [r9, #76]
	ldr r4, [lr, #16]
	ldr r5, [lr, #20]
	str r4, [r9, #80]
	str r5, [r9, #84]
	add lr, lr, #24
	add r9, r9, #24
	cmp r10, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #1120]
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
	add r6, r1, #1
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
	ldrb r4, [r1, #0]
	eor r4, r4, #4
	sub r4, r4, #1
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	add r9, r12, #0
	mov r0, r12
	bl {vg_ec192_check_lt_p}
	add r9, r12, #72
	mov r0, r12
	bl {vg_ec192_check_lt_p}
	mov r0, r12
	movw r1, #880
	movw r2, #856
	movw r3, #1000
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #904
	movw r2, #928
	movw r3, #1000
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #952
	movw r2, #904
	movw r3, #904
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #1048
	movw r2, #880
	movw r3, #880
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #1072
	movw r2, #1048
	movw r3, #880
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #1048
	movw r2, #208
	movw r3, #880
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #976
	movw r2, #1072
	movw r3, #1048
	ldr r12, [sp, #12]
	blx r12
	mov r0, r12
	movw r1, #1072
	movw r2, #976
	movw r3, #1024
	ldr r12, [sp, #12]
	blx r12
	mov r0, r12
	movw r1, #1048
	movw r2, #952
	movw r3, #1072
	ldr r12, [sp, #16]
	blx r12
	mov r0, r12
	bl {vg_ec192_select_on_curve}
	ldr lr, [r12, #36]
	ldr r10, [r12, #1120]
	ldr r4, [r12, #928]
	and r4, r4, #1
	orr r4, r4, #2
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #856]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #860]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #864]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #868]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #872]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #876]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	and r0, r10, #1
	ldr r4, [r12, #0]
	ldr r5, [r12, #4]
	ldr r6, [r12, #8]
	ldr r7, [r12, #12]
	ldr r8, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr lr, [r12, #32]
	bx lr
	.p2align 6
