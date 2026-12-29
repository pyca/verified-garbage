// The functions of `src/cmac_triple_des.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cmac_triple_des_stream_init:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #640
	ldr r12, [sp]
	mov r12, #0
	add r3, sp, #0
	mov r12, #0
	str r12, [r0, #400]
	str r12, [r0, #404]
	mov r12, r0
	mov r0, r1
	mov r1, r2
	mov r2, r12
	str r4, [r3, #52]
	str r5, [r3, #56]
	str r6, [r3, #60]
	str r7, [r3, #64]
	str r8, [r3, #68]
	str r9, [r3, #72]
	str r11, [r3, #76]
	str lr, [r3, #80]
	str r10, [r3, #84]
	mov r10, r3
	ldr r4, [r0, #0]
	rev r4, r4
	str r4, [r10, #88]
	ldr r4, [r0, #4]
	rev r4, r4
	str r4, [r10, #92]
	ldr r4, [r0, #8]
	rev r4, r4
	str r4, [r10, #96]
	ldr r4, [r0, #12]
	rev r4, r4
	str r4, [r10, #100]
	cmp r1, #16
	beq 20f
	ldr r4, [r0, #16]
	ldr r5, [r0, #20]
	b 21f
20:
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
21:
	rev r4, r4
	rev r5, r5
	str r4, [r10, #104]
	str r5, [r10, #108]
	add r4, r10, #88
	mov r5, #3
22:
	ldr r0, [r4, #0]
	ldr r1, [r4, #4]
	movw r8, #1025
	and r6, r8, r0, ror #1
	movw r8, #0
	movt r8, #4096
	and r7, r8, r0, ror #3
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #128
	movt r8, #4
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #12
	eor r6, r6, r7
	movw r8, #16
	movt r8, #64
	and r7, r8, r0, ror #14
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #16
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r0, ror #18
	eor r6, r6, r7
	movw r8, #0
	movt r8, #128
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #0
	movt r8, #512
	and r7, r8, r0, ror #21
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #4
	movt r8, #2
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r1, ror #1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r1, ror #4
	eor r6, r6, r7
	movw r8, #2
	movt r8, #24584
	and r7, r8, r1, ror #8
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #14
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #17
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32768
	and r7, r8, r1, ror #21
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #24
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #25
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #0]
	movw r8, #1026
	and r6, r8, r0, ror #5
	movw r8, #32769
	and r7, r8, r0, ror #7
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r0, ror #8
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #17
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #4
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #17
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #24
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #16640
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #4]
	movw r8, #8192
	and r6, r8, r0, ror #4
	movw r8, #1025
	and r7, r8, r0, ror #9
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r0, ror #12
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #14
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8
	and r7, r8, r0, ror #16
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r0, ror #18
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #21
	eor r6, r6, r7
	movw r8, #16
	movt r8, #64
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #24
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #0
	movt r8, #128
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #0
	movt r8, #512
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r0, ror #31
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #1
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #5
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r1, ror #7
	eor r6, r6, r7
	movw r8, #4
	movt r8, #2
	and r7, r8, r1, ror #8
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4096
	and r7, r8, r1, ror #10
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r1, ror #15
	eor r6, r6, r7
	movw r8, #2
	movt r8, #24576
	and r7, r8, r1, ror #16
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32768
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r1, ror #30
	eor r6, r6, r7
	str r6, [r2, #8]
	movw r8, #4
	and r6, r8, r0, ror #3
	movw r8, #1026
	and r7, r8, r0, ror #13
	eor r6, r6, r7
	movw r8, #32769
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r0, ror #16
	eor r6, r6, r7
	movw r8, #8256
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #30
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #1
	eor r6, r6, r7
	movw r8, #16640
	and r7, r8, r1, ror #7
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #26
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #30
	eor r6, r6, r7
	str r6, [r2, #12]
	movw r8, #2
	movt r8, #8
	and r6, r8, r0
	movw r8, #0
	movt r8, #1024
	and r7, r8, r0, ror #3
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #5
	eor r6, r6, r7
	movw r8, #32
	movt r8, #64
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #520
	and r7, r8, r0, ror #9
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r0, ror #14
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r0, ror #21
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2
	and r7, r8, r0, ror #24
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #0
	movt r8, #24576
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #7
	eor r6, r6, r7
	movw r8, #0
	movt r8, #640
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #2048
	movt r8, #32768
	and r7, r8, r1, ror #16
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #17
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #21
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #24
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4096
	and r7, r8, r1, ror #26
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #16]
	movw r8, #8192
	and r6, r8, r0, ror #9
	movw r8, #16
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #14
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r0, ror #31
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #8
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #14
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #16
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #17
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r1, ror #30
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #20]
	movw r8, #6144
	and r6, r8, r0
	movw r8, #256
	and r7, r8, r0, ror #1
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r0, ror #5
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r0, ror #7
	eor r6, r6, r7
	movw r8, #4
	movt r8, #2
	and r7, r8, r0, ror #8
	eor r6, r6, r7
	movw r8, #1024
	movt r8, #4096
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r0, ror #12
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #2
	movt r8, #24576
	and r7, r8, r0, ror #16
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8
	and r7, r8, r0, ror #17
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r0, ror #30
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32768
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #5
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r1, ror #10
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r1, ror #13
	eor r6, r6, r7
	movw r8, #32768
	movt r8, #1024
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #128
	movt r8, #64
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #26
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #0
	movt r8, #640
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	str r6, [r2, #24]
	movw r8, #16640
	and r6, r8, r0, ror #7
	movw r8, #2048
	and r7, r8, r0, ror #12
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r0, ror #30
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #4
	eor r6, r6, r7
	movw r8, #1026
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #32769
	and r7, r8, r1, ror #14
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #15
	eor r6, r6, r7
	movw r8, #8256
	and r7, r8, r1, ror #24
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	str r6, [r2, #28]
	movw r8, #0
	movt r8, #24576
	and r6, r8, r0
	movw r8, #0
	movt r8, #8
	and r7, r8, r0, ror #1
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r0, ror #3
	eor r6, r6, r7
	movw r8, #48
	and r7, r8, r0, ror #7
	eor r6, r6, r7
	movw r8, #0
	movt r8, #640
	and r7, r8, r0, ror #12
	eor r6, r6, r7
	movw r8, #6144
	movt r8, #32768
	and r7, r8, r0, ror #16
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r0, ror #17
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r0, ror #21
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r0, ror #24
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4096
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r0, ror #31
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r1, ror #1
	eor r6, r6, r7
	movw r8, #32768
	movt r8, #1024
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #0
	movt r8, #64
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #6
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #10
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r1, ror #15
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2
	and r7, r8, r1, ror #25
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r1, ror #26
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	str r6, [r2, #32]
	movw r8, #64
	and r6, r8, r0, ror #8
	movw r8, #128
	and r7, r8, r0, ror #14
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #30
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #8
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #9
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #13
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #20
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r1, ror #30
	eor r6, r6, r7
	str r6, [r2, #36]
	movw r8, #0
	movt r8, #32768
	and r6, r8, r0
	movw r8, #2048
	and r7, r8, r0, ror #1
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r0, ror #5
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r0, ror #13
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #18
	eor r6, r6, r7
	movw r8, #128
	movt r8, #64
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #48
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #0
	movt r8, #640
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r1, ror #6
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r1, ror #7
	eor r6, r6, r7
	movw r8, #4
	movt r8, #4098
	and r7, r8, r1, ror #9
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8
	and r7, r8, r1, ror #14
	eor r6, r6, r7
	movw r8, #0
	movt r8, #24576
	and r7, r8, r1, ror #15
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r1, ror #16
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r1, ror #17
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r1, ror #21
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #40]
	movw r8, #4096
	and r6, r8, r0, ror #3
	movw r8, #8
	and r7, r8, r0, ror #4
	eor r6, r6, r7
	movw r8, #1026
	and r7, r8, r0, ror #12
	eor r6, r6, r7
	movw r8, #32769
	and r7, r8, r0, ror #14
	eor r6, r6, r7
	movw r8, #8256
	and r7, r8, r0, ror #24
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #5
	eor r6, r6, r7
	movw r8, #16640
	and r7, r8, r1, ror #6
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #25
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	str r6, [r2, #44]
	movw r8, #2
	and r6, r8, r0, ror #1
	movw r8, #32768
	and r7, r8, r0, ror #2
	eor r6, r6, r7
	movw r8, #0
	movt r8, #64
	and r7, r8, r0, ror #3
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r0, ror #8
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #128
	and r7, r8, r0, ror #13
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r0, ror #17
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #160
	and r7, r8, r1, ror #4
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r1, ror #5
	eor r6, r6, r7
	movw r8, #0
	movt r8, #512
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #13
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32768
	and r7, r8, r1, ror #15
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #4
	movt r8, #4096
	and r7, r8, r1, ror #25
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8
	and r7, r8, r1, ror #30
	eor r6, r6, r7
	movw r8, #0
	movt r8, #24576
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #48]
	movw r8, #32
	and r6, r8, r0, ror #2
	movw r8, #8192
	and r7, r8, r0, ror #8
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r0, ror #9
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #13
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #20
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r0, ror #30
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #7
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #13
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #21
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #25
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	str r6, [r2, #52]
	movw r8, #256
	and r6, r8, r0, ror #2
	movw r8, #0
	movt r8, #256
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r0, ror #7
	eor r6, r6, r7
	movw r8, #4
	movt r8, #4098
	and r7, r8, r0, ror #9
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8
	and r7, r8, r0, ror #14
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16384
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r0, ror #16
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r0, ror #17
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r0, ror #21
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r0, ror #24
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #4096
	movt r8, #128
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r0, ror #31
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #6
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r1, ror #14
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8192
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #160
	movt r8, #64
	and r7, r8, r1, ror #20
	eor r6, r6, r7
	movw r8, #0
	movt r8, #512
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #30
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32768
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #56]
	movw r8, #4
	and r6, r8, r0, ror #5
	movw r8, #256
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r0, ror #18
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #9
	eor r6, r6, r7
	movw r8, #1026
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #32769
	and r7, r8, r1, ror #13
	eor r6, r6, r7
	movw r8, #8256
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	str r6, [r2, #60]
	movw r8, #512
	and r6, r8, r0, ror #3
	movw r8, #0
	movt r8, #1
	and r7, r8, r0, ror #4
	eor r6, r6, r7
	movw r8, #4096
	movt r8, #128
	and r7, r8, r0, ror #5
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32784
	and r7, r8, r0, ror #7
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #4
	movt r8, #4096
	and r7, r8, r0, ror #17
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16384
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r0, ror #24
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #160
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #0
	movt r8, #512
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #6
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r1, ror #13
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #14
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #20
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8192
	and r7, r8, r1, ror #26
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #0
	movt r8, #64
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #64]
	movw r8, #4
	and r6, r8, r0, ror #13
	movw r8, #256
	and r7, r8, r0, ror #14
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #31
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #4
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #8
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #10
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #17
	eor r6, r6, r7
	movw r8, #1026
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r1, ror #21
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r1, ror #24
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #68]
	movw r8, #0
	movt r8, #4096
	and r6, r8, r0, ror #1
	movw r8, #4
	and r7, r8, r0, ror #2
	eor r6, r6, r7
	movw r8, #1
	movt r8, #2048
	and r7, r8, r0, ror #3
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #4
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r0, ror #8
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8192
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #160
	movt r8, #64
	and r7, r8, r0, ror #12
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32768
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r0, ror #24
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r0, ror #30
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16416
	and r7, r8, r1, ror #6
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r1, ror #10
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #13
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #15
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r1, ror #17
	eor r6, r6, r7
	movw r8, #0
	movt r8, #128
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #4096
	movt r8, #512
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	str r6, [r2, #72]
	movw r8, #16384
	and r6, r8, r0, ror #1
	movw r8, #1024
	and r7, r8, r0, ror #3
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r0, ror #5
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r1, ror #6
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r1, ror #8
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #9
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #15
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #16
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #20
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #24
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	str r6, [r2, #76]
	movw r8, #2048
	and r6, r8, r0, ror #6
	movw r8, #0
	movt r8, #16
	and r7, r8, r0, ror #8
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r0, ror #13
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r0, ror #14
	eor r6, r6, r7
	movw r8, #4
	movt r8, #2
	and r7, r8, r0, ror #18
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #20
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8192
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #0
	movt r8, #64
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #144
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #31
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r1, ror #1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #128
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #4096
	movt r8, #33280
	and r7, r8, r1, ror #6
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #1024
	movt r8, #4096
	and r7, r8, r1, ror #16
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16384
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r1, ror #25
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r1, ror #26
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	str r6, [r2, #80]
	movw r8, #512
	and r6, r8, r0, ror #4
	movw r8, #128
	and r7, r8, r0, ror #8
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r0, ror #17
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r0, ror #21
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #24
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #13
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #25
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #30
	eor r6, r6, r7
	str r6, [r2, #84]
	movw r8, #1024
	and r6, r8, r0
	movw r8, #0
	movt r8, #2
	and r7, r8, r0, ror #2
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r0, ror #4
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r0, ror #12
	eor r6, r6, r7
	movw r8, #144
	and r7, r8, r0, ror #13
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r0, ror #17
	eor r6, r6, r7
	movw r8, #0
	movt r8, #128
	and r7, r8, r0, ror #18
	eor r6, r6, r7
	movw r8, #4096
	movt r8, #512
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r0, ror #31
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4096
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #5
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8
	and r7, r8, r1, ror #7
	eor r6, r6, r7
	movw r8, #0
	movt r8, #24580
	and r7, r8, r1, ror #9
	eor r6, r6, r7
	movw r8, #32
	movt r8, #64
	and r7, r8, r1, ror #13
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #16
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r1, ror #21
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32768
	and r7, r8, r1, ror #22
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #88]
	movw r8, #2048
	and r6, r8, r0, ror #2
	movw r8, #2
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #8
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r0, ror #9
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #20
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r0, ror #24
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r1, ror #4
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #14
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #25
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	str r6, [r2, #92]
	movw r8, #512
	and r6, r8, r0
	movw r8, #0
	movt r8, #1
	and r7, r8, r0, ror #1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #128
	and r7, r8, r0, ror #2
	eor r6, r6, r7
	movw r8, #4096
	movt r8, #33280
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r0, ror #16
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2048
	and r7, r8, r0, ror #18
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r0, ror #20
	eor r6, r6, r7
	movw r8, #0
	movt r8, #40
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r1, ror #5
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #7
	eor r6, r6, r7
	movw r8, #16384
	movt r8, #256
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #15
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4096
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #21
	eor r6, r6, r7
	movw r8, #0
	movt r8, #24576
	and r7, r8, r1, ror #25
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #26
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	movw r8, #0
	movt r8, #64
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #30
	eor r6, r6, r7
	str r6, [r2, #96]
	movw r8, #8192
	and r6, r8, r0, ror #2
	movw r8, #16
	and r7, r8, r0, ror #3
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r0, ror #12
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r0, ror #13
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r0, ror #18
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #1
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #7
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #9
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #10
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #16
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r1, ror #20
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	str r6, [r2, #100]
	movw r8, #0
	movt r8, #2048
	and r6, r8, r0, ror #2
	movw r8, #0
	movt r8, #2
	and r7, r8, r0, ror #3
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #5
	eor r6, r6, r7
	movw r8, #0
	movt r8, #40
	and r7, r8, r0, ror #7
	eor r6, r6, r7
	movw r8, #0
	movt r8, #24580
	and r7, r8, r0, ror #9
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #32
	movt r8, #64
	and r7, r8, r0, ror #13
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r0, ror #16
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r0, ror #21
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32768
	and r7, r8, r0, ror #22
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #16640
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r0, ror #31
	eor r6, r6, r7
	movw r8, #1025
	and r7, r8, r1, ror #1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4096
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #10
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #14
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #16
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r1, ror #18
	eor r6, r6, r7
	movw r8, #0
	movt r8, #128
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #0
	movt r8, #512
	and r7, r8, r1, ror #21
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #8192
	movt r8, #256
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	str r6, [r2, #104]
	movw r8, #16384
	and r6, r8, r0
	movw r8, #8192
	and r7, r8, r0, ror #18
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #1
	eor r6, r6, r7
	movw r8, #1026
	and r7, r8, r1, ror #5
	eor r6, r6, r7
	movw r8, #32769
	and r7, r8, r1, ror #7
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #8
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r1, ror #17
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r1, ror #26
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	str r6, [r2, #108]
	movw r8, #8
	and r6, r8, r0
	movw r8, #0
	movt r8, #16
	and r7, r8, r0, ror #5
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r0, ror #7
	eor r6, r6, r7
	movw r8, #16640
	and r7, r8, r0, ror #12
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4096
	and r7, r8, r0, ror #19
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #21
	eor r6, r6, r7
	movw r8, #0
	movt r8, #24576
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #128
	movt r8, #4
	and r7, r8, r0, ror #26
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #28
	eor r6, r6, r7
	movw r8, #0
	movt r8, #64
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r0, ror #30
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #0
	movt r8, #128
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #0
	movt r8, #33280
	and r7, r8, r1, ror #5
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #7
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r1, ror #15
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2
	and r7, r8, r1, ror #16
	eor r6, r6, r7
	movw r8, #1025
	movt r8, #2048
	and r7, r8, r1, ror #17
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r1, ror #20
	eor r6, r6, r7
	movw r8, #0
	movt r8, #8
	and r7, r8, r1, ror #24
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r1, ror #27
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #30
	eor r6, r6, r7
	str r6, [r2, #112]
	movw r8, #64
	and r6, r8, r0, ror #1
	movw r8, #128
	and r7, r8, r0, ror #7
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r0, ror #9
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #10
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r0, ror #16
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #1
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #2
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #6
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #11
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #12
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #17
	eor r6, r6, r7
	movw r8, #1026
	and r7, r8, r1, ror #21
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #24
	eor r6, r6, r7
	str r6, [r2, #116]
	movw r8, #0
	movt r8, #24576
	and r6, r8, r0, ror #1
	movw r8, #128
	movt r8, #4
	and r7, r8, r0, ror #2
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #4
	eor r6, r6, r7
	movw r8, #0
	movt r8, #64
	and r7, r8, r0, ror #5
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r0, ror #6
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #8
	eor r6, r6, r7
	movw r8, #0
	movt r8, #128
	and r7, r8, r0, ror #11
	eor r6, r6, r7
	movw r8, #0
	movt r8, #512
	and r7, r8, r0, ror #13
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #8448
	and r7, r8, r0, ror #20
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r0, ror #23
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r0, ror #25
	eor r6, r6, r7
	movw r8, #0
	movt r8, #4096
	and r7, r8, r0, ror #27
	eor r6, r6, r7
	movw r8, #64
	and r7, r8, r0, ror #30
	eor r6, r6, r7
	movw r8, #2
	movt r8, #8
	and r7, r8, r1
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1024
	and r7, r8, r1, ror #3
	eor r6, r6, r7
	movw r8, #32
	and r7, r8, r1, ror #6
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #9
	eor r6, r6, r7
	movw r8, #0
	movt r8, #1
	and r7, r8, r1, ror #10
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32768
	and r7, r8, r1, ror #13
	eor r6, r6, r7
	movw r8, #0
	movt r8, #16
	and r7, r8, r1, ror #14
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r1, ror #15
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #21
	eor r6, r6, r7
	movw r8, #0
	movt r8, #256
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #0
	movt r8, #2
	and r7, r8, r1, ror #24
	eor r6, r6, r7
	movw r8, #1
	movt r8, #2048
	and r7, r8, r1, ror #25
	eor r6, r6, r7
	movw r8, #0
	movt r8, #32
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	str r6, [r2, #120]
	movw r8, #32
	and r6, r8, r0
	movw r8, #64
	and r7, r8, r0, ror #9
	eor r6, r6, r7
	movw r8, #128
	and r7, r8, r0, ror #15
	eor r6, r6, r7
	movw r8, #4096
	and r7, r8, r0, ror #17
	eor r6, r6, r7
	movw r8, #8
	and r7, r8, r0, ror #18
	eor r6, r6, r7
	movw r8, #1024
	and r7, r8, r0, ror #29
	eor r6, r6, r7
	movw r8, #32768
	and r7, r8, r0, ror #31
	eor r6, r6, r7
	movw r8, #8192
	and r7, r8, r1, ror #9
	eor r6, r6, r7
	movw r8, #16
	and r7, r8, r1, ror #10
	eor r6, r6, r7
	movw r8, #512
	and r7, r8, r1, ror #14
	eor r6, r6, r7
	movw r8, #4
	and r7, r8, r1, ror #19
	eor r6, r6, r7
	movw r8, #256
	and r7, r8, r1, ror #20
	eor r6, r6, r7
	movw r8, #16384
	and r7, r8, r1, ror #23
	eor r6, r6, r7
	movw r8, #2048
	and r7, r8, r1, ror #28
	eor r6, r6, r7
	movw r8, #2
	and r7, r8, r1, ror #29
	eor r6, r6, r7
	movw r8, #1
	and r7, r8, r1, ror #31
	eor r6, r6, r7
	str r6, [r2, #124]
	add r2, r2, #128
	add r4, r4, #8
	subs r5, r5, #1
	bne 22b
	str r2, [r10, #112]
	sub r9, r2, #384
	mov r0, #0
	mov r1, #0
	bl {vg_cmac_triple_des_block}
	ldr r2, [r10, #112]
	lsr r3, r0, #31
	mov r4, #0
	sub r3, r4, r3
	and r3, r3, #27
	lsr r4, r1, #31
	lsl r0, r0, #1
	orr r0, r0, r4
	lsl r1, r1, #1
	eor r1, r1, r3
	rev r3, r0
	str r3, [r2, #0]
	rev r3, r1
	str r3, [r2, #4]
	lsr r3, r0, #31
	mov r4, #0
	sub r3, r4, r3
	and r3, r3, #27
	lsr r4, r1, #31
	lsl r0, r0, #1
	orr r0, r0, r4
	lsl r1, r1, #1
	eor r1, r1, r3
	rev r3, r0
	str r3, [r2, #8]
	rev r3, r1
	str r3, [r2, #12]
	ldr r4, [r10, #52]
	ldr r5, [r10, #56]
	ldr r6, [r10, #60]
	ldr r7, [r10, #64]
	ldr r8, [r10, #68]
	ldr r9, [r10, #72]
	ldr r11, [r10, #76]
	ldr lr, [r10, #80]
	ldr r10, [r10, #84]
	add sp, sp, #640
	sub sp, sp, #640
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #20
23:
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
	bne 23b
	add sp, sp, #640
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_cmac_triple_des_absorb:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
	sub sp, sp, #704
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #12]
	ldr lr, [sp, #704]
	str lr, [r12, #0]
	ldr lr, [sp, #708]
	str lr, [r12, #4]
	add lr, sp, #16
	str lr, [r12, #8]
	ldr lr, [sp, #12]
	ldr r12, [sp, #8]
	str r4, [r12, #640]
	str r6, [r12, #644]
	str r7, [r12, #648]
	str r8, [r12, #652]
	str r10, [r12, #656]
	mov r4, r0
	ldr r6, [sp, #0]
	ldr r7, [sp, #4]
	mov r10, r12
	sub r0, r2, #1
	and r0, r0, #7
	add r0, r0, #1
	orr r12, r2, r3
	cmp r12, #0
	beq 20f
	b 21f
20:
	mov r0, #0
21:
	mov r1, #8
	sub r1, r1, r0
	lsr r12, r7, #3
	cmp r12, #0
	beq 22f
	b 23f
22:
	add r12, r7, r0
	lsr r12, r12, #3
	cmp r12, #0
	beq 24f
	b 25f
24:
	mov r1, r7
25:
23:
	add r2, r4, r0
	add r2, r2, #408
	sub r7, r7, r1
	cmp r1, #0
	beq 26f
27:
	ldrb r12, [r6, #0]
	strb r12, [r2, #0]
	add r6, r6, #1
	add r2, r2, #1
	subs r1, r1, #1
	bne 27b
26:
	mov r3, #0
	cmp r7, #0
	beq 28f
	mov r3, #1
28:
	mov r0, r4
	add r1, r4, #400
	add r2, r4, #408
	push {r10}
	ldr r12, [sp, #0]
	str r4, [r12, #52]
	str r5, [r12, #56]
	str r6, [r12, #60]
	str r7, [r12, #64]
	str r8, [r12, #68]
	str r9, [r12, #72]
	str r11, [r12, #76]
	str lr, [r12, #80]
	str r10, [r12, #84]
	mov r10, r12
	mov r9, r0
	str r1, [r10, #112]
	str r2, [r10, #116]
	str r3, [r10, #120]
	cmp r3, #0
	beq 29f
210:
	ldr r4, [r10, #112]
	ldr r5, [r10, #116]
	ldr r0, [r4, #0]
	ldr r1, [r4, #4]
	ldr r2, [r5, #0]
	ldr r3, [r5, #4]
	eor r0, r0, r2
	eor r1, r1, r3
	rev r0, r0
	rev r1, r1
	bl {vg_cmac_triple_des_block}
	ldr r4, [r10, #112]
	ldr r5, [r10, #116]
	ldr r6, [r10, #120]
	rev r0, r0
	rev r1, r1
	str r0, [r4, #0]
	str r1, [r4, #4]
	add r5, r5, #8
	sub r6, r6, #1
	str r4, [r10, #112]
	str r5, [r10, #116]
	str r6, [r10, #120]
	cmp r6, #0
	bne 210b
29:
	ldr r4, [r10, #52]
	ldr r5, [r10, #56]
	ldr r6, [r10, #60]
	ldr r7, [r10, #64]
	ldr r8, [r10, #68]
	ldr r9, [r10, #72]
	ldr r11, [r10, #76]
	ldr lr, [r10, #80]
	ldr r10, [r10, #84]
	ldr r10, [sp], #4
	cmp r7, #0
	beq 211f
	sub r3, r7, #1
	lsr r3, r3, #3
	lsl r8, r3, #3
	mov r2, r6
	b 212f
211:
	mov r3, #0
	mov r8, #0
	mov r2, r4
212:
	mov r0, r4
	add r1, r4, #400
	push {r10}
	ldr r12, [sp, #0]
	str r4, [r12, #52]
	str r5, [r12, #56]
	str r6, [r12, #60]
	str r7, [r12, #64]
	str r8, [r12, #68]
	str r9, [r12, #72]
	str r11, [r12, #76]
	str lr, [r12, #80]
	str r10, [r12, #84]
	mov r10, r12
	mov r9, r0
	str r1, [r10, #112]
	str r2, [r10, #116]
	str r3, [r10, #120]
	cmp r3, #0
	beq 213f
214:
	ldr r4, [r10, #112]
	ldr r5, [r10, #116]
	ldr r0, [r4, #0]
	ldr r1, [r4, #4]
	ldr r2, [r5, #0]
	ldr r3, [r5, #4]
	eor r0, r0, r2
	eor r1, r1, r3
	rev r0, r0
	rev r1, r1
	bl {vg_cmac_triple_des_block}
	ldr r4, [r10, #112]
	ldr r5, [r10, #116]
	ldr r6, [r10, #120]
	rev r0, r0
	rev r1, r1
	str r0, [r4, #0]
	str r1, [r4, #4]
	add r5, r5, #8
	sub r6, r6, #1
	str r4, [r10, #112]
	str r5, [r10, #116]
	str r6, [r10, #120]
	cmp r6, #0
	bne 214b
213:
	ldr r4, [r10, #52]
	ldr r5, [r10, #56]
	ldr r6, [r10, #60]
	ldr r7, [r10, #64]
	ldr r8, [r10, #68]
	ldr r9, [r10, #72]
	ldr r11, [r10, #76]
	ldr lr, [r10, #80]
	ldr r10, [r10, #84]
	ldr r10, [sp], #4
	add r6, r6, r8
	sub r7, r7, r8
	mov r1, r7
	add r2, r4, #408
	sub r7, r7, r1
	cmp r1, #0
	beq 215f
216:
	ldrb r12, [r6, #0]
	strb r12, [r2, #0]
	add r6, r6, #1
	add r2, r2, #1
	subs r1, r1, #1
	bne 216b
215:
	ldr r4, [r10, #640]
	ldr r6, [r10, #644]
	ldr r7, [r10, #648]
	ldr r8, [r10, #652]
	ldr r10, [r10, #656]
	add sp, sp, #704
	sub sp, sp, #712
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #22
217:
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
	bne 217b
	str r2, [r12, #0]
	str r2, [r12, #4]
	add sp, sp, #712
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_cmac_triple_des_finish:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #12]
	sub sp, sp, #656
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #8]
	ldr lr, [sp, #656]
	str lr, [r12, #0]
	add lr, sp, #12
	str lr, [r12, #4]
	ldr lr, [sp, #8]
	ldr r1, [sp, #0]
	ldr r12, [r0, #400]
	str r12, [r1, #0]
	ldr r12, [r0, #404]
	str r12, [r1, #4]
	orr r12, r2, r3
	sub r3, r2, #1
	and r3, r3, #7
	add r3, r3, #1
	add r2, r0, #408
	cmp r12, #0
	beq 20f
	b 21f
20:
	mov r3, #0
21:
	ldr r12, [sp, #4]
	push {r12}
	ldr r12, [sp, #0]
	str r4, [r12, #52]
	str r5, [r12, #56]
	str r6, [r12, #60]
	str r7, [r12, #64]
	str r8, [r12, #68]
	str r9, [r12, #72]
	str r11, [r12, #76]
	str lr, [r12, #80]
	str r10, [r12, #84]
	mov r10, r12
	mov r9, r0
	cmp r3, #8
	beq 22f
	mov r4, #0
	str r4, [r10, #124]
	str r4, [r10, #128]
	add r6, r10, #124
	mov r7, r2
	mov r8, r3
	cmp r3, #0
	beq 24f
25:
	ldrb r4, [r7, #0]
	strb r4, [r6, #0]
	add r7, r7, #1
	add r6, r6, #1
	subs r8, r8, #1
	bne 25b
24:
	mov r4, #128
	strb r4, [r6, #0]
	ldr r4, [r10, #124]
	ldr r5, [r10, #128]
	ldr r6, [r9, #392]
	ldr r7, [r9, #396]
	eor r4, r4, r6
	eor r5, r5, r7
	b 23f
22:
	ldr r4, [r2, #0]
	ldr r5, [r2, #4]
	ldr r6, [r9, #384]
	ldr r7, [r9, #388]
	eor r4, r4, r6
	eor r5, r5, r7
23:
	str r1, [r10, #112]
	ldr r6, [r1, #0]
	ldr r7, [r1, #4]
	eor r4, r4, r6
	eor r5, r5, r7
	rev r0, r4
	rev r1, r5
	bl {vg_cmac_triple_des_block}
	ldr r2, [r10, #112]
	rev r0, r0
	rev r1, r1
	str r0, [r2, #0]
	str r1, [r2, #4]
	ldr r4, [r10, #52]
	ldr r5, [r10, #56]
	ldr r6, [r10, #60]
	ldr r7, [r10, #64]
	ldr r8, [r10, #68]
	ldr r9, [r10, #72]
	ldr r11, [r10, #76]
	ldr lr, [r10, #80]
	ldr r10, [r10, #84]
	ldr r12, [sp], #4
	add sp, sp, #656
	sub sp, sp, #664
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #20
26:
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
	bne 26b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #664
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6
