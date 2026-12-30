// The functions of `src/internal/vg_ec_p521_compress_public_key_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p521_compress_public_key_core:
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
	ldr r4, [r1, #62]
	rev r4, r4
	str r4, [r12, #2296]
	ldr r4, [r1, #58]
	rev r4, r4
	str r4, [r12, #2300]
	ldr r4, [r1, #54]
	rev r4, r4
	str r4, [r12, #2304]
	ldr r4, [r1, #50]
	rev r4, r4
	str r4, [r12, #2308]
	ldr r4, [r1, #46]
	rev r4, r4
	str r4, [r12, #2312]
	ldr r4, [r1, #42]
	rev r4, r4
	str r4, [r12, #2316]
	ldr r4, [r1, #38]
	rev r4, r4
	str r4, [r12, #2320]
	ldr r4, [r1, #34]
	rev r4, r4
	str r4, [r12, #2324]
	ldr r4, [r1, #30]
	rev r4, r4
	str r4, [r12, #2328]
	ldr r4, [r1, #26]
	rev r4, r4
	str r4, [r12, #2332]
	ldr r4, [r1, #22]
	rev r4, r4
	str r4, [r12, #2336]
	ldr r4, [r1, #18]
	rev r4, r4
	str r4, [r12, #2340]
	ldr r4, [r1, #14]
	rev r4, r4
	str r4, [r12, #2344]
	ldr r4, [r1, #10]
	rev r4, r4
	str r4, [r12, #2348]
	ldr r4, [r1, #6]
	rev r4, r4
	str r4, [r12, #2352]
	ldr r4, [r1, #2]
	rev r4, r4
	str r4, [r12, #2356]
	ldr r4, [r1, #0]
	rev r4, r4
	lsr r4, r4, #16
	str r4, [r12, #2360]
	mov r4, #0
	str r4, [r12, #2364]
	ldr r4, [r1, #62]
	rev r4, r4
	str r4, [r12, #2368]
	ldr r4, [r1, #58]
	rev r4, r4
	str r4, [r12, #2372]
	ldr r4, [r1, #54]
	rev r4, r4
	str r4, [r12, #2376]
	ldr r4, [r1, #50]
	rev r4, r4
	str r4, [r12, #2380]
	ldr r4, [r1, #46]
	rev r4, r4
	str r4, [r12, #2384]
	ldr r4, [r1, #42]
	rev r4, r4
	str r4, [r12, #2388]
	ldr r4, [r1, #38]
	rev r4, r4
	str r4, [r12, #2392]
	ldr r4, [r1, #34]
	rev r4, r4
	str r4, [r12, #2396]
	ldr r4, [r1, #30]
	rev r4, r4
	str r4, [r12, #2400]
	ldr r4, [r1, #26]
	rev r4, r4
	str r4, [r12, #2404]
	ldr r4, [r1, #22]
	rev r4, r4
	str r4, [r12, #2408]
	ldr r4, [r1, #18]
	rev r4, r4
	str r4, [r12, #2412]
	ldr r4, [r1, #14]
	rev r4, r4
	str r4, [r12, #2416]
	ldr r4, [r1, #10]
	rev r4, r4
	str r4, [r12, #2420]
	ldr r4, [r1, #6]
	rev r4, r4
	str r4, [r12, #2424]
	ldr r4, [r1, #2]
	rev r4, r4
	str r4, [r12, #2428]
	ldr r4, [r1, #0]
	rev r4, r4
	lsr r4, r4, #16
	str r4, [r12, #2432]
	mov r4, #0
	str r4, [r12, #2436]
	ldr r4, [r1, #62]
	rev r4, r4
	str r4, [r12, #2440]
	ldr r4, [r1, #58]
	rev r4, r4
	str r4, [r12, #2444]
	ldr r4, [r1, #54]
	rev r4, r4
	str r4, [r12, #2448]
	ldr r4, [r1, #50]
	rev r4, r4
	str r4, [r12, #2452]
	ldr r4, [r1, #46]
	rev r4, r4
	str r4, [r12, #2456]
	ldr r4, [r1, #42]
	rev r4, r4
	str r4, [r12, #2460]
	ldr r4, [r1, #38]
	rev r4, r4
	str r4, [r12, #2464]
	ldr r4, [r1, #34]
	rev r4, r4
	str r4, [r12, #2468]
	ldr r4, [r1, #30]
	rev r4, r4
	str r4, [r12, #2472]
	ldr r4, [r1, #26]
	rev r4, r4
	str r4, [r12, #2476]
	ldr r4, [r1, #22]
	rev r4, r4
	str r4, [r12, #2480]
	ldr r4, [r1, #18]
	rev r4, r4
	str r4, [r12, #2484]
	ldr r4, [r1, #14]
	rev r4, r4
	str r4, [r12, #2488]
	ldr r4, [r1, #10]
	rev r4, r4
	str r4, [r12, #2492]
	ldr r4, [r1, #6]
	rev r4, r4
	str r4, [r12, #2496]
	ldr r4, [r1, #2]
	rev r4, r4
	str r4, [r12, #2500]
	ldr r4, [r1, #0]
	rev r4, r4
	lsr r4, r4, #16
	str r4, [r12, #2504]
	mov r4, #0
	str r4, [r12, #2508]
	movw lr, #:lower16:({VG_P521_FRAME_CONSTS}
	movt lr, #:upper16:({VG_P521_FRAME_CONSTS}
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
	ldr r4, [lr, #24]
	ldr r5, [lr, #28]
	str r4, [r9, #88]
	str r5, [r9, #92]
	ldr r4, [lr, #32]
	ldr r5, [lr, #36]
	str r4, [r9, #96]
	str r5, [r9, #100]
	ldr r4, [lr, #40]
	ldr r5, [lr, #44]
	str r4, [r9, #104]
	str r5, [r9, #108]
	ldr r4, [lr, #48]
	ldr r5, [lr, #52]
	str r4, [r9, #112]
	str r5, [r9, #116]
	ldr r4, [lr, #56]
	ldr r5, [lr, #60]
	str r4, [r9, #120]
	str r5, [r9, #124]
	ldr r4, [lr, #64]
	ldr r5, [lr, #68]
	str r4, [r9, #128]
	str r5, [r9, #132]
	add lr, lr, #72
	add r9, r9, #72
	cmp r10, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #3232]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2872]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2876]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2880]
	movw r4, #16384
	movt r4, #0
	str r4, [r12, #2884]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2888]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2892]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2896]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2900]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2904]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2908]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2912]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2916]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2920]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2924]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2928]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2932]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2936]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2940]
	movw r4, #25479
	movt r4, #44632
	str r4, [r12, #2944]
	movw r4, #25935
	movt r4, #32788
	str r4, [r12, #2948]
	movw r4, #43039
	movt r4, #59957
	str r4, [r12, #2952]
	movw r4, #41615
	movt r4, #30967
	str r4, [r12, #2956]
	movw r4, #38426
	movt r4, #50206
	str r4, [r12, #2960]
	movw r4, #47599
	movt r4, #33690
	str r4, [r12, #2964]
	movw r4, #55519
	movt r4, #24221
	str r4, [r12, #2968]
	movw r4, #10592
	movt r4, #48523
	str r4, [r12, #2972]
	movw r4, #16201
	movt r4, #43254
	str r4, [r12, #2976]
	movw r4, #3228
	movt r4, #61611
	str r4, [r12, #2980]
	movw r4, #30852
	movt r4, #51399
	str r4, [r12, #2984]
	movw r4, #23108
	movt r4, #63964
	str r4, [r12, #2988]
	movw r4, #55690
	movt r4, #11724
	str r4, [r12, #2992]
	movw r4, #27961
	movt r4, #30545
	str r4, [r12, #2996]
	movw r4, #17056
	movt r4, #53339
	str r4, [r12, #3000]
	movw r4, #19728
	movt r4, #4041
	str r4, [r12, #3004]
	movw r4, #77
	movt r4, #0
	str r4, [r12, #3008]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3012]
	add r6, r1, #1
	ldr r4, [r6, #62]
	rev r4, r4
	str r4, [r12, #2440]
	ldr r4, [r6, #58]
	rev r4, r4
	str r4, [r12, #2444]
	ldr r4, [r6, #54]
	rev r4, r4
	str r4, [r12, #2448]
	ldr r4, [r6, #50]
	rev r4, r4
	str r4, [r12, #2452]
	ldr r4, [r6, #46]
	rev r4, r4
	str r4, [r12, #2456]
	ldr r4, [r6, #42]
	rev r4, r4
	str r4, [r12, #2460]
	ldr r4, [r6, #38]
	rev r4, r4
	str r4, [r12, #2464]
	ldr r4, [r6, #34]
	rev r4, r4
	str r4, [r12, #2468]
	ldr r4, [r6, #30]
	rev r4, r4
	str r4, [r12, #2472]
	ldr r4, [r6, #26]
	rev r4, r4
	str r4, [r12, #2476]
	ldr r4, [r6, #22]
	rev r4, r4
	str r4, [r12, #2480]
	ldr r4, [r6, #18]
	rev r4, r4
	str r4, [r12, #2484]
	ldr r4, [r6, #14]
	rev r4, r4
	str r4, [r12, #2488]
	ldr r4, [r6, #10]
	rev r4, r4
	str r4, [r12, #2492]
	ldr r4, [r6, #6]
	rev r4, r4
	str r4, [r12, #2496]
	ldr r4, [r6, #2]
	rev r4, r4
	str r4, [r12, #2500]
	ldr r4, [r6, #0]
	rev r4, r4
	lsr r4, r4, #16
	str r4, [r12, #2504]
	mov r4, #0
	str r4, [r12, #2508]
	add r6, r6, #66
	ldr r4, [r6, #62]
	rev r4, r4
	str r4, [r12, #2656]
	ldr r4, [r6, #58]
	rev r4, r4
	str r4, [r12, #2660]
	ldr r4, [r6, #54]
	rev r4, r4
	str r4, [r12, #2664]
	ldr r4, [r6, #50]
	rev r4, r4
	str r4, [r12, #2668]
	ldr r4, [r6, #46]
	rev r4, r4
	str r4, [r12, #2672]
	ldr r4, [r6, #42]
	rev r4, r4
	str r4, [r12, #2676]
	ldr r4, [r6, #38]
	rev r4, r4
	str r4, [r12, #2680]
	ldr r4, [r6, #34]
	rev r4, r4
	str r4, [r12, #2684]
	ldr r4, [r6, #30]
	rev r4, r4
	str r4, [r12, #2688]
	ldr r4, [r6, #26]
	rev r4, r4
	str r4, [r12, #2692]
	ldr r4, [r6, #22]
	rev r4, r4
	str r4, [r12, #2696]
	ldr r4, [r6, #18]
	rev r4, r4
	str r4, [r12, #2700]
	ldr r4, [r6, #14]
	rev r4, r4
	str r4, [r12, #2704]
	ldr r4, [r6, #10]
	rev r4, r4
	str r4, [r12, #2708]
	ldr r4, [r6, #6]
	rev r4, r4
	str r4, [r12, #2712]
	ldr r4, [r6, #2]
	rev r4, r4
	str r4, [r12, #2716]
	ldr r4, [r6, #0]
	rev r4, r4
	lsr r4, r4, #16
	str r4, [r12, #2720]
	mov r4, #0
	str r4, [r12, #2724]
	ldrb r4, [r1, #0]
	eor r4, r4, #4
	sub r4, r4, #1
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #3232]
	and r4, r4, r5
	str r4, [r12, #3232]
	add r9, r12, #0
	mov r0, r12
	bl {vg_ec576_check_lt_p}
	add r9, r12, #216
	mov r0, r12
	bl {vg_ec576_check_lt_p}
	mov r0, r12
	movw r1, #2512
	movw r2, #2440
	movw r3, #2872
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #2584
	movw r2, #2656
	movw r3, #2872
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #2728
	movw r2, #2584
	movw r3, #2584
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #3016
	movw r2, #2512
	movw r3, #2512
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #3088
	movw r2, #3016
	movw r3, #2512
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #3016
	movw r2, #496
	movw r3, #2512
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #2800
	movw r2, #3088
	movw r3, #3016
	ldr r12, [sp, #12]
	blx r12
	mov r0, r12
	movw r1, #3088
	movw r2, #2800
	movw r3, #2944
	ldr r12, [sp, #12]
	blx r12
	mov r0, r12
	movw r1, #3016
	movw r2, #2728
	movw r3, #3088
	ldr r12, [sp, #16]
	blx r12
	mov r0, r12
	bl {vg_ec576_select_on_curve}
	ldr lr, [r12, #36]
	ldr r10, [r12, #3232]
	ldr r4, [r12, #2656]
	and r4, r4, #1
	orr r4, r4, #2
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #2440]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #63]
	ldr r4, [r12, #2444]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #59]
	ldr r4, [r12, #2448]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #55]
	ldr r4, [r12, #2452]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #51]
	ldr r4, [r12, #2456]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #47]
	ldr r4, [r12, #2460]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #43]
	ldr r4, [r12, #2464]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #39]
	ldr r4, [r12, #2468]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #35]
	ldr r4, [r12, #2472]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #31]
	ldr r4, [r12, #2476]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #27]
	ldr r4, [r12, #2480]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #23]
	ldr r4, [r12, #2484]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #19]
	ldr r4, [r12, #2488]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #15]
	ldr r4, [r12, #2492]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #11]
	ldr r4, [r12, #2496]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #7]
	ldr r4, [r12, #2500]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #3]
	ldr r4, [r12, #2504]
	and r4, r4, r10
	lsr r5, r4, #8
	strb r5, [lr, #1]
	strb r4, [lr, #2]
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
