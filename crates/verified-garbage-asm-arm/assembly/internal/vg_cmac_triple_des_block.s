// The functions of `src/internal/vg_cmac_triple_des_block.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cmac_triple_des_block:
	str r4, [r10, #132]
	str r5, [r10, #136]
	str r6, [r10, #140]
	str r7, [r10, #144]
	str r8, [r10, #148]
	str r11, [r10, #152]
	str lr, [r10, #156]
	movw r6, #1024
	and r7, r6, r0
	movw r6, #0
	movt r6, #2
	and r2, r6, r0, ror #3
	eor r7, r7, r2
	movw r6, #4
	movt r6, #256
	and r2, r6, r0, ror #6
	eor r7, r7, r2
	movw r6, #512
	and r2, r6, r0, ror #9
	eor r7, r7, r2
	movw r6, #0
	movt r6, #2048
	and r2, r6, r0, ror #11
	eor r7, r7, r2
	movw r6, #0
	movt r6, #1
	and r2, r6, r0, ror #12
	eor r7, r7, r2
	movw r6, #2
	and r2, r6, r0, ror #15
	eor r7, r7, r2
	movw r6, #0
	movt r6, #8
	and r2, r6, r0, ror #17
	eor r7, r7, r2
	movw r6, #256
	and r2, r6, r0, ror #18
	eor r7, r7, r2
	movw r6, #0
	movt r6, #1024
	and r2, r6, r0, ror #20
	eor r7, r7, r2
	movw r6, #2048
	and r2, r6, r0, ror #23
	eor r7, r7, r2
	movw r6, #1
	and r2, r6, r0, ror #24
	eor r7, r7, r2
	movw r6, #0
	movt r6, #4
	and r2, r6, r0, ror #26
	eor r7, r7, r2
	movw r6, #8
	movt r6, #512
	and r2, r6, r0, ror #29
	eor r7, r7, r2
	movw r6, #64
	movt r6, #4096
	and r2, r6, r1, ror #2
	eor r7, r7, r2
	movw r6, #8192
	and r2, r6, r1, ror #5
	eor r7, r7, r2
	movw r6, #0
	movt r6, #32768
	and r2, r6, r1, ror #7
	eor r7, r7, r2
	movw r6, #0
	movt r6, #16
	and r2, r6, r1, ror #8
	eor r7, r7, r2
	movw r6, #32
	and r2, r6, r1, ror #11
	eor r7, r7, r2
	movw r6, #0
	movt r6, #128
	and r2, r6, r1, ror #13
	eor r7, r7, r2
	movw r6, #4096
	and r2, r6, r1, ror #14
	eor r7, r7, r2
	movw r6, #0
	movt r6, #16384
	and r2, r6, r1, ror #16
	eor r7, r7, r2
	movw r6, #32768
	and r2, r6, r1, ror #19
	eor r7, r7, r2
	movw r6, #16
	and r2, r6, r1, ror #20
	eor r7, r7, r2
	movw r6, #0
	movt r6, #64
	and r2, r6, r1, ror #22
	eor r7, r7, r2
	movw r6, #128
	movt r6, #8192
	and r2, r6, r1, ror #25
	eor r7, r7, r2
	movw r6, #16384
	and r2, r6, r1, ror #28
	eor r7, r7, r2
	movw r6, #0
	movt r6, #32
	and r2, r6, r1, ror #31
	eor r7, r7, r2
	movw r6, #1024
	and r8, r6, r0, ror #1
	movw r6, #0
	movt r6, #2
	and r2, r6, r0, ror #4
	eor r8, r8, r2
	movw r6, #4
	movt r6, #256
	and r2, r6, r0, ror #7
	eor r8, r8, r2
	movw r6, #512
	and r2, r6, r0, ror #10
	eor r8, r8, r2
	movw r6, #0
	movt r6, #2048
	and r2, r6, r0, ror #12
	eor r8, r8, r2
	movw r6, #0
	movt r6, #1
	and r2, r6, r0, ror #13
	eor r8, r8, r2
	movw r6, #2
	and r2, r6, r0, ror #16
	eor r8, r8, r2
	movw r6, #0
	movt r6, #8
	and r2, r6, r0, ror #18
	eor r8, r8, r2
	movw r6, #256
	and r2, r6, r0, ror #19
	eor r8, r8, r2
	movw r6, #0
	movt r6, #1024
	and r2, r6, r0, ror #21
	eor r8, r8, r2
	movw r6, #2048
	and r2, r6, r0, ror #24
	eor r8, r8, r2
	movw r6, #1
	and r2, r6, r0, ror #25
	eor r8, r8, r2
	movw r6, #0
	movt r6, #4
	and r2, r6, r0, ror #27
	eor r8, r8, r2
	movw r6, #8
	movt r6, #512
	and r2, r6, r0, ror #30
	eor r8, r8, r2
	movw r6, #0
	movt r6, #32
	and r2, r6, r1
	eor r8, r8, r2
	movw r6, #64
	movt r6, #4096
	and r2, r6, r1, ror #3
	eor r8, r8, r2
	movw r6, #8192
	and r2, r6, r1, ror #6
	eor r8, r8, r2
	movw r6, #0
	movt r6, #32768
	and r2, r6, r1, ror #8
	eor r8, r8, r2
	movw r6, #0
	movt r6, #16
	and r2, r6, r1, ror #9
	eor r8, r8, r2
	movw r6, #32
	and r2, r6, r1, ror #12
	eor r8, r8, r2
	movw r6, #0
	movt r6, #128
	and r2, r6, r1, ror #14
	eor r8, r8, r2
	movw r6, #4096
	and r2, r6, r1, ror #15
	eor r8, r8, r2
	movw r6, #0
	movt r6, #16384
	and r2, r6, r1, ror #17
	eor r8, r8, r2
	movw r6, #32768
	and r2, r6, r1, ror #20
	eor r8, r8, r2
	movw r6, #16
	and r2, r6, r1, ror #21
	eor r8, r8, r2
	movw r6, #0
	movt r6, #64
	and r2, r6, r1, ror #23
	eor r8, r8, r2
	movw r6, #128
	movt r6, #8192
	and r2, r6, r1, ror #26
	eor r8, r8, r2
	movw r6, #16384
	and r2, r6, r1, ror #29
	eor r8, r8, r2
	mov r12, #48
	mov lr, #8
20:
21:
	movw r6, #0
	movt r6, #252
	and r0, r6, r8, ror #25
	movw r6, #61440
	movt r6, #3
	and r2, r6, r8, ror #27
	eor r0, r0, r2
	movw r6, #4032
	and r2, r6, r8, ror #29
	eor r0, r0, r2
	movw r6, #63
	and r2, r6, r8, ror #31
	eor r0, r0, r2
	movw r6, #0
	movt r6, #252
	and r1, r6, r8, ror #9
	movw r6, #61440
	movt r6, #3
	and r3, r6, r8, ror #11
	eor r1, r1, r3
	movw r6, #4032
	and r3, r6, r8, ror #13
	eor r1, r1, r3
	movw r6, #63
	and r3, r6, r8, ror #15
	eor r1, r1, r3
	ldr r2, [r9, #0]
	eor r0, r0, r2
	eor r1, r1, r2, lsr #24
	ldr r2, [r9, #4]
	movw r6, #65535
	and r2, r6, r2
	eor r1, r1, r2, ror #24
	movw r6, #4161
	movt r6, #4
	and r2, r6, r0
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #0]
	and r2, r6, r0, lsr #1
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #4]
	and r2, r6, r0, lsr #2
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #8]
	and r2, r6, r0, lsr #3
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #12]
	and r2, r6, r0, lsr #4
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #16]
	and r2, r6, r0, lsr #5
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #20]
	and r2, r6, r1
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #24]
	and r2, r6, r1, lsr #1
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #28]
	and r2, r6, r1, lsr #2
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #32]
	and r2, r6, r1, lsr #3
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #36]
	and r2, r6, r1, lsr #4
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #40]
	and r2, r6, r1, lsr #5
	eor r2, r2, r2, ror #31
	eor r2, r2, r2, ror #30
	str r2, [r10, #44]
	movw r0, #25221
	movt r0, #24
	ldr r6, [r10, #0]
	and r0, r0, r6
	movw r6, #20749
	movt r6, #4
	eor r0, r0, r6
	movw r1, #29389
	movt r1, #52
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #33474
	movt r6, #24
	eor r1, r1, r6
	eor r1, r1, r0
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r0, r0, r1
	movw r2, #29321
	movt r2, #20
	ldr r6, [r10, #0]
	and r2, r2, r6
	movw r6, #12356
	movt r6, #16
	eor r2, r2, r6
	movw r1, #53893
	movt r1, #56
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #61889
	movt r6, #32
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r0
	ldr r6, [r10, #8]
	and r2, r2, r6
	eor r0, r0, r2
	movw r3, #29381
	movt r3, #36
	ldr r6, [r10, #0]
	and r3, r3, r6
	movw r6, #37827
	movt r6, #52
	eor r3, r3, r6
	movw r1, #29317
	movt r1, #56
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #8207
	movt r6, #12
	eor r1, r1, r6
	eor r1, r1, r3
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r3, r3, r1
	movw r2, #62085
	movt r2, #20
	ldr r6, [r10, #0]
	and r2, r2, r6
	movw r6, #24718
	movt r6, #44
	eor r2, r2, r6
	movw r1, #54089
	movt r1, #52
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #5000
	movt r6, #20
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r3
	ldr r6, [r10, #8]
	and r2, r2, r6
	eor r3, r3, r2
	eor r3, r3, r0
	ldr r6, [r10, #12]
	and r3, r3, r6
	eor r0, r0, r3
	movw r4, #25475
	movt r4, #56
	ldr r6, [r10, #0]
	and r4, r4, r6
	movw r6, #582
	movt r6, #8
	eor r4, r4, r6
	movw r1, #21445
	movt r1, #48
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #53644
	movt r6, #48
	eor r1, r1, r6
	eor r1, r1, r4
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r4, r4, r1
	movw r2, #29065
	movt r2, #24
	ldr r6, [r10, #0]
	and r2, r2, r6
	movw r6, #41610
	movt r6, #36
	eor r2, r2, r6
	movw r1, #13001
	movt r1, #48
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #17223
	movt r6, #60
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r4
	ldr r6, [r10, #8]
	and r2, r2, r6
	eor r4, r4, r2
	movw r3, #29513
	movt r3, #28
	ldr r6, [r10, #0]
	and r3, r3, r6
	movw r6, #29449
	movt r6, #56
	eor r3, r3, r6
	movw r1, #21255
	movt r1, #40
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #57536
	eor r1, r1, r6
	eor r1, r1, r3
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r3, r3, r1
	movw r2, #25033
	movt r2, #20
	ldr r6, [r10, #0]
	and r2, r2, r6
	movw r6, #49477
	movt r6, #28
	eor r2, r2, r6
	movw r1, #41801
	movt r1, #60
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #45579
	movt r6, #40
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r3
	ldr r6, [r10, #8]
	and r2, r2, r6
	eor r3, r3, r2
	eor r3, r3, r4
	ldr r6, [r10, #12]
	and r3, r3, r6
	eor r4, r4, r3
	eor r4, r4, r0
	ldr r6, [r10, #16]
	and r4, r4, r6
	eor r0, r0, r4
	movw r5, #54089
	movt r5, #60
	ldr r6, [r10, #0]
	and r5, r5, r6
	movw r6, #37387
	movt r6, #16
	eor r5, r5, r6
	movw r1, #54214
	movt r1, #12
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #28942
	movt r6, #4
	eor r1, r1, r6
	eor r1, r1, r5
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r5, r5, r1
	movw r2, #53574
	movt r2, #56
	ldr r6, [r10, #0]
	and r2, r2, r6
	movw r6, #62145
	movt r6, #32
	eor r2, r2, r6
	movw r1, #37635
	movt r1, #24
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #50056
	movt r6, #44
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r5
	ldr r6, [r10, #8]
	and r2, r2, r6
	eor r5, r5, r2
	movw r3, #45965
	movt r3, #44
	ldr r6, [r10, #0]
	and r3, r3, r6
	movw r6, #8588
	movt r6, #12
	eor r3, r3, r6
	movw r1, #54083
	movt r1, #36
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #4677
	movt r6, #56
	eor r1, r1, r6
	eor r1, r1, r3
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r3, r3, r1
	movw r2, #41859
	movt r2, #48
	ldr r6, [r10, #0]
	and r2, r2, r6
	movw r6, #21319
	movt r6, #52
	eor r2, r2, r6
	movw r1, #37519
	movt r1, #48
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #41410
	movt r6, #8
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r3
	ldr r6, [r10, #8]
	and r2, r2, r6
	eor r3, r3, r2
	eor r3, r3, r5
	ldr r6, [r10, #12]
	and r3, r3, r6
	eor r5, r5, r3
	movw r4, #21071
	movt r4, #40
	ldr r6, [r10, #0]
	and r4, r4, r6
	movw r6, #57536
	movt r6, #60
	eor r4, r4, r6
	movw r1, #28870
	movt r1, #20
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #963
	movt r6, #40
	eor r1, r1, r6
	eor r1, r1, r4
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r4, r4, r1
	movw r2, #49482
	movt r2, #24
	ldr r6, [r10, #0]
	and r2, r2, r6
	movw r6, #16710
	movt r6, #24
	eor r2, r2, r6
	movw r1, #54093
	movt r1, #24
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #12429
	movt r6, #48
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r4
	ldr r6, [r10, #8]
	and r2, r2, r6
	eor r4, r4, r2
	movw r3, #57797
	movt r3, #24
	ldr r6, [r10, #0]
	and r3, r3, r6
	movw r6, #32783
	movt r6, #20
	eor r3, r3, r6
	movw r1, #54083
	movt r1, #52
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #54026
	movt r6, #36
	eor r1, r1, r6
	eor r1, r1, r3
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r3, r3, r1
	movw r2, #41162
	movt r2, #48
	ldr r6, [r10, #0]
	and r2, r2, r6
	movw r6, #45705
	eor r2, r2, r6
	movw r1, #45514
	movt r1, #56
	ldr r6, [r10, #0]
	and r1, r1, r6
	movw r6, #24644
	movt r6, #28
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #4]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r3
	ldr r6, [r10, #8]
	and r2, r2, r6
	eor r3, r3, r2
	eor r3, r3, r4
	ldr r6, [r10, #12]
	and r3, r3, r6
	eor r4, r4, r3
	eor r4, r4, r5
	ldr r6, [r10, #16]
	and r4, r4, r6
	eor r5, r5, r4
	eor r5, r5, r0
	ldr r6, [r10, #20]
	and r5, r5, r6
	eor r0, r0, r5
	str r0, [r10, #48]
	movw r0, #50051
	movt r0, #52
	ldr r6, [r10, #24]
	and r0, r0, r6
	movw r6, #61773
	movt r6, #52
	eor r0, r0, r6
	movw r1, #50060
	movt r1, #28
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #4110
	movt r6, #32
	eor r1, r1, r6
	eor r1, r1, r0
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r0, r0, r1
	movw r2, #49740
	movt r2, #20
	ldr r6, [r10, #24]
	and r2, r2, r6
	movw r6, #16971
	movt r6, #44
	eor r2, r2, r6
	movw r1, #21385
	movt r1, #40
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #57797
	movt r6, #8
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r0
	ldr r6, [r10, #32]
	and r2, r2, r6
	eor r0, r0, r2
	movw r3, #21129
	movt r3, #36
	ldr r6, [r10, #24]
	and r3, r3, r6
	movw r6, #41344
	movt r6, #16
	eor r3, r3, r6
	movw r1, #21382
	movt r1, #44
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #29449
	movt r6, #60
	eor r1, r1, r6
	eor r1, r1, r3
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r3, r3, r1
	movw r2, #29254
	movt r2, #48
	ldr r6, [r10, #24]
	and r2, r2, r6
	movw r6, #13254
	movt r6, #28
	eor r2, r2, r6
	movw r1, #25542
	movt r1, #12
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #33411
	movt r6, #4
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r3
	ldr r6, [r10, #32]
	and r2, r2, r6
	eor r3, r3, r2
	eor r3, r3, r0
	ldr r6, [r10, #36]
	and r3, r3, r6
	eor r0, r0, r3
	movw r4, #37644
	movt r4, #12
	ldr r6, [r10, #24]
	and r4, r4, r6
	movw r6, #20996
	movt r6, #24
	eor r4, r4, r6
	movw r1, #45708
	movt r1, #36
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #45761
	movt r6, #20
	eor r1, r1, r6
	eor r1, r1, r4
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r4, r4, r1
	movw r2, #12867
	movt r2, #20
	ldr r6, [r10, #24]
	and r2, r2, r6
	movw r6, #8386
	movt r6, #48
	eor r2, r2, r6
	movw r1, #45638
	movt r1, #56
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #54156
	movt r6, #36
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r4
	ldr r6, [r10, #32]
	and r2, r2, r6
	eor r4, r4, r2
	movw r3, #25475
	movt r3, #36
	ldr r6, [r10, #24]
	and r3, r3, r6
	movw r6, #49991
	movt r6, #40
	eor r3, r3, r6
	movw r1, #21449
	movt r1, #36
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #138
	movt r6, #12
	eor r1, r1, r6
	eor r1, r1, r3
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r3, r3, r1
	movw r2, #58051
	movt r2, #24
	ldr r6, [r10, #24]
	and r2, r2, r6
	movw r6, #37128
	eor r2, r2, r6
	movw r1, #62025
	movt r1, #60
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #24655
	movt r6, #56
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r3
	ldr r6, [r10, #32]
	and r2, r2, r6
	eor r3, r3, r2
	eor r3, r3, r4
	ldr r6, [r10, #36]
	and r3, r3, r6
	eor r4, r4, r3
	eor r4, r4, r0
	ldr r6, [r10, #40]
	and r4, r4, r6
	eor r0, r0, r4
	movw r5, #53446
	movt r5, #28
	ldr r6, [r10, #24]
	and r5, r5, r6
	movw r6, #707
	movt r6, #32
	eor r5, r5, r6
	movw r1, #41158
	movt r1, #44
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #57737
	movt r6, #8
	eor r1, r1, r6
	eor r1, r1, r5
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r5, r5, r1
	movw r2, #53830
	movt r2, #48
	ldr r6, [r10, #24]
	and r2, r2, r6
	movw r6, #45190
	movt r6, #52
	eor r2, r2, r6
	movw r1, #25161
	movt r1, #20
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #29248
	movt r6, #4
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r5
	ldr r6, [r10, #32]
	and r2, r2, r6
	eor r5, r5, r2
	movw r3, #20937
	movt r3, #12
	ldr r6, [r10, #24]
	and r3, r3, r6
	movw r6, #24650
	movt r6, #44
	eor r3, r3, r6
	movw r1, #29059
	movt r1, #60
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #33735
	movt r6, #48
	eor r1, r1, r6
	eor r1, r1, r3
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r3, r3, r1
	movw r2, #21315
	movt r2, #24
	ldr r6, [r10, #24]
	and r2, r2, r6
	movw r6, #54029
	movt r6, #16
	eor r2, r2, r6
	movw r1, #13196
	movt r1, #36
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #4110
	movt r6, #28
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r3
	ldr r6, [r10, #32]
	and r2, r2, r6
	eor r3, r3, r2
	eor r3, r3, r5
	ldr r6, [r10, #36]
	and r3, r3, r6
	eor r5, r5, r3
	movw r4, #58313
	movt r4, #20
	ldr r6, [r10, #24]
	and r4, r4, r6
	movw r6, #37711
	movt r6, #60
	eor r4, r4, r6
	movw r1, #57804
	movt r1, #56
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #16900
	movt r6, #36
	eor r1, r1, r6
	eor r1, r1, r4
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r4, r4, r1
	movw r2, #28873
	movt r2, #20
	ldr r6, [r10, #24]
	and r2, r2, r6
	movw r6, #49413
	movt r6, #12
	eor r2, r2, r6
	movw r1, #25548
	movt r1, #12
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #41163
	movt r6, #56
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r4
	ldr r6, [r10, #32]
	and r2, r2, r6
	eor r4, r4, r2
	movw r3, #20934
	movt r3, #12
	ldr r6, [r10, #24]
	and r3, r3, r6
	movw r6, #21132
	movt r6, #24
	eor r3, r3, r6
	movw r1, #41932
	movt r1, #20
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #12609
	movt r6, #20
	eor r1, r1, r6
	eor r1, r1, r3
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r3, r3, r1
	movw r2, #49347
	movt r2, #24
	ldr r6, [r10, #24]
	and r2, r2, r6
	movw r6, #8642
	movt r6, #40
	eor r2, r2, r6
	movw r1, #41795
	movt r1, #44
	ldr r6, [r10, #24]
	and r1, r1, r6
	movw r6, #62344
	eor r1, r1, r6
	eor r1, r1, r2
	ldr r6, [r10, #28]
	and r1, r1, r6
	eor r2, r2, r1
	eor r2, r2, r3
	ldr r6, [r10, #32]
	and r2, r2, r6
	eor r3, r3, r2
	eor r3, r3, r4
	ldr r6, [r10, #36]
	and r3, r3, r6
	eor r4, r4, r3
	eor r4, r4, r5
	ldr r6, [r10, #40]
	and r4, r4, r6
	eor r5, r5, r4
	eor r5, r5, r0
	ldr r6, [r10, #44]
	and r5, r5, r6
	eor r0, r0, r5
	ldr r1, [r10, #48]
	movw r6, #8192
	movt r6, #4
	and r2, r6, r1, ror #2
	eor r7, r7, r2
	movw r6, #1
	movt r6, #2048
	and r2, r6, r1, ror #7
	eor r7, r7, r2
	movw r6, #136
	and r2, r6, r1, ror #11
	eor r7, r7, r2
	movw r6, #0
	movt r6, #4610
	and r2, r6, r1, ror #16
	eor r7, r7, r2
	movw r6, #0
	movt r6, #16
	and r2, r6, r1, ror #20
	eor r7, r7, r2
	movw r6, #2048
	movt r6, #8224
	and r2, r6, r1, ror #24
	eor r7, r7, r2
	movw r6, #32
	movt r6, #256
	and r2, r6, r1, ror #27
	eor r7, r7, r2
	movw r6, #1024
	and r2, r6, r1, ror #28
	eor r7, r7, r2
	movw r6, #0
	movt r6, #32768
	and r2, r6, r0, ror #3
	eor r7, r7, r2
	movw r6, #32772
	and r2, r6, r0, ror #6
	eor r7, r7, r2
	movw r6, #0
	movt r6, #64
	and r2, r6, r0, ror #10
	eor r7, r7, r2
	movw r6, #528
	and r2, r6, r0, ror #11
	eor r7, r7, r2
	movw r6, #0
	movt r6, #17408
	and r2, r6, r0, ror #15
	eor r7, r7, r2
	movw r6, #2
	and r2, r6, r0, ror #18
	eor r7, r7, r2
	movw r6, #4096
	movt r6, #1
	and r2, r6, r0, ror #23
	eor r7, r7, r2
	movw r6, #64
	movt r6, #136
	and r2, r6, r0, ror #27
	eor r7, r7, r2
	movw r6, #16640
	and r2, r6, r0, ror #30
	eor r7, r7, r2
	mov r0, r8
	mov r8, r7
	mov r7, r0
	add r9, r9, lr
	sub r12, r12, #1
	lsl r0, r12, #28
	cmp r0, #0
	bne 21b
	mov r0, #128
	sub r0, r0, lr
	add r9, r9, r0
	mov r0, #0
	sub lr, r0, lr
	mov r0, r7
	mov r7, r8
	mov r8, r0
	cmp r12, #0
	bne 20b
	sub r9, r9, #504
	movw r6, #1024
	and r0, r6, r7
	movw r6, #1
	movt r6, #64
	and r2, r6, r7, ror #3
	eor r0, r0, r2
	movw r6, #4096
	and r2, r6, r7, ror #6
	eor r0, r0, r2
	movw r6, #0
	movt r6, #256
	and r2, r6, r7, ror #8
	eor r0, r0, r2
	movw r6, #4
	and r2, r6, r7, ror #9
	eor r0, r0, r2
	movw r6, #16384
	and r2, r6, r7, ror #12
	eor r0, r0, r2
	movw r6, #0
	movt r6, #1024
	and r2, r6, r7, ror #14
	eor r0, r0, r2
	movw r6, #16
	and r2, r6, r7, ror #15
	eor r0, r0, r2
	movw r6, #0
	movt r6, #1
	and r2, r6, r7, ror #17
	eor r0, r0, r2
	movw r6, #0
	movt r6, #4096
	and r2, r6, r7, ror #20
	eor r0, r0, r2
	movw r6, #64
	and r2, r6, r7, ror #21
	eor r0, r0, r2
	movw r6, #0
	movt r6, #4
	and r2, r6, r7, ror #23
	eor r0, r0, r2
	movw r6, #256
	movt r6, #16384
	and r2, r6, r7, ror #26
	eor r0, r0, r2
	movw r6, #0
	movt r6, #16
	and r2, r6, r7, ror #29
	eor r0, r0, r2
	movw r6, #2
	movt r6, #128
	and r2, r6, r8, ror #2
	eor r0, r0, r2
	movw r6, #8192
	and r2, r6, r8, ror #5
	eor r0, r0, r2
	movw r6, #0
	movt r6, #512
	and r2, r6, r8, ror #7
	eor r0, r0, r2
	movw r6, #8
	and r2, r6, r8, ror #8
	eor r0, r0, r2
	movw r6, #32768
	and r2, r6, r8, ror #11
	eor r0, r0, r2
	movw r6, #0
	movt r6, #2048
	and r2, r6, r8, ror #13
	eor r0, r0, r2
	movw r6, #32
	and r2, r6, r8, ror #14
	eor r0, r0, r2
	movw r6, #0
	movt r6, #2
	and r2, r6, r8, ror #16
	eor r0, r0, r2
	movw r6, #0
	movt r6, #8192
	and r2, r6, r8, ror #19
	eor r0, r0, r2
	movw r6, #128
	and r2, r6, r8, ror #20
	eor r0, r0, r2
	movw r6, #0
	movt r6, #8
	and r2, r6, r8, ror #22
	eor r0, r0, r2
	movw r6, #512
	movt r6, #32768
	and r2, r6, r8, ror #25
	eor r0, r0, r2
	movw r6, #0
	movt r6, #32
	and r2, r6, r8, ror #28
	eor r0, r0, r2
	movw r6, #2048
	and r2, r6, r8, ror #31
	eor r0, r0, r2
	movw r6, #0
	movt r6, #16
	and r1, r6, r7, ror #1
	movw r6, #1024
	and r2, r6, r7, ror #4
	eor r1, r1, r2
	movw r6, #1
	movt r6, #64
	and r2, r6, r7, ror #7
	eor r1, r1, r2
	movw r6, #4096
	and r2, r6, r7, ror #10
	eor r1, r1, r2
	movw r6, #0
	movt r6, #256
	and r2, r6, r7, ror #12
	eor r1, r1, r2
	movw r6, #4
	and r2, r6, r7, ror #13
	eor r1, r1, r2
	movw r6, #16384
	and r2, r6, r7, ror #16
	eor r1, r1, r2
	movw r6, #0
	movt r6, #1024
	and r2, r6, r7, ror #18
	eor r1, r1, r2
	movw r6, #16
	and r2, r6, r7, ror #19
	eor r1, r1, r2
	movw r6, #0
	movt r6, #1
	and r2, r6, r7, ror #21
	eor r1, r1, r2
	movw r6, #0
	movt r6, #4096
	and r2, r6, r7, ror #24
	eor r1, r1, r2
	movw r6, #64
	and r2, r6, r7, ror #25
	eor r1, r1, r2
	movw r6, #0
	movt r6, #4
	and r2, r6, r7, ror #27
	eor r1, r1, r2
	movw r6, #256
	movt r6, #16384
	and r2, r6, r7, ror #30
	eor r1, r1, r2
	movw r6, #0
	movt r6, #32
	and r2, r6, r8
	eor r1, r1, r2
	movw r6, #2048
	and r2, r6, r8, ror #3
	eor r1, r1, r2
	movw r6, #2
	movt r6, #128
	and r2, r6, r8, ror #6
	eor r1, r1, r2
	movw r6, #8192
	and r2, r6, r8, ror #9
	eor r1, r1, r2
	movw r6, #0
	movt r6, #512
	and r2, r6, r8, ror #11
	eor r1, r1, r2
	movw r6, #8
	and r2, r6, r8, ror #12
	eor r1, r1, r2
	movw r6, #32768
	and r2, r6, r8, ror #15
	eor r1, r1, r2
	movw r6, #0
	movt r6, #2048
	and r2, r6, r8, ror #17
	eor r1, r1, r2
	movw r6, #32
	and r2, r6, r8, ror #18
	eor r1, r1, r2
	movw r6, #0
	movt r6, #2
	and r2, r6, r8, ror #20
	eor r1, r1, r2
	movw r6, #0
	movt r6, #8192
	and r2, r6, r8, ror #23
	eor r1, r1, r2
	movw r6, #128
	and r2, r6, r8, ror #24
	eor r1, r1, r2
	movw r6, #0
	movt r6, #8
	and r2, r6, r8, ror #26
	eor r1, r1, r2
	movw r6, #512
	movt r6, #32768
	and r2, r6, r8, ror #29
	eor r1, r1, r2
	ldr r4, [r10, #132]
	ldr r5, [r10, #136]
	ldr r6, [r10, #140]
	ldr r7, [r10, #144]
	ldr r8, [r10, #148]
	ldr r11, [r10, #152]
	ldr lr, [r10, #156]
	bx lr
	.p2align 6
