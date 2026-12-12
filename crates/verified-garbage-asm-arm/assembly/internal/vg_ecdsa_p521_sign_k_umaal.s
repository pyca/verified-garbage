// The functions of `src/internal/vg_ecdsa_p521_sign_k_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p521_sign_k_umaal:
	ldr r12, [sp, #0]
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
	ldr r4, [r3, #62]
	rev r4, r4
	str r4, [r12, #2296]
	ldr r4, [r3, #58]
	rev r4, r4
	str r4, [r12, #2300]
	ldr r4, [r3, #54]
	rev r4, r4
	str r4, [r12, #2304]
	ldr r4, [r3, #50]
	rev r4, r4
	str r4, [r12, #2308]
	ldr r4, [r3, #46]
	rev r4, r4
	str r4, [r12, #2312]
	ldr r4, [r3, #42]
	rev r4, r4
	str r4, [r12, #2316]
	ldr r4, [r3, #38]
	rev r4, r4
	str r4, [r12, #2320]
	ldr r4, [r3, #34]
	rev r4, r4
	str r4, [r12, #2324]
	ldr r4, [r3, #30]
	rev r4, r4
	str r4, [r12, #2328]
	ldr r4, [r3, #26]
	rev r4, r4
	str r4, [r12, #2332]
	ldr r4, [r3, #22]
	rev r4, r4
	str r4, [r12, #2336]
	ldr r4, [r3, #18]
	rev r4, r4
	str r4, [r12, #2340]
	ldr r4, [r3, #14]
	rev r4, r4
	str r4, [r12, #2344]
	ldr r4, [r3, #10]
	rev r4, r4
	str r4, [r12, #2348]
	ldr r4, [r3, #6]
	rev r4, r4
	str r4, [r12, #2352]
	ldr r4, [r3, #2]
	rev r4, r4
	str r4, [r12, #2356]
	ldr r4, [r3, #0]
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
	ldr r4, [r2, #62]
	rev r4, r4
	str r4, [r12, #2440]
	ldr r4, [r2, #58]
	rev r4, r4
	str r4, [r12, #2444]
	ldr r4, [r2, #54]
	rev r4, r4
	str r4, [r12, #2448]
	ldr r4, [r2, #50]
	rev r4, r4
	str r4, [r12, #2452]
	ldr r4, [r2, #46]
	rev r4, r4
	str r4, [r12, #2456]
	ldr r4, [r2, #42]
	rev r4, r4
	str r4, [r12, #2460]
	ldr r4, [r2, #38]
	rev r4, r4
	str r4, [r12, #2464]
	ldr r4, [r2, #34]
	rev r4, r4
	str r4, [r12, #2468]
	ldr r4, [r2, #30]
	rev r4, r4
	str r4, [r12, #2472]
	ldr r4, [r2, #26]
	rev r4, r4
	str r4, [r12, #2476]
	ldr r4, [r2, #22]
	rev r4, r4
	str r4, [r12, #2480]
	ldr r4, [r2, #18]
	rev r4, r4
	str r4, [r12, #2484]
	ldr r4, [r2, #14]
	rev r4, r4
	str r4, [r12, #2488]
	ldr r4, [r2, #10]
	rev r4, r4
	str r4, [r12, #2492]
	ldr r4, [r2, #6]
	rev r4, r4
	str r4, [r12, #2496]
	ldr r4, [r2, #2]
	rev r4, r4
	str r4, [r12, #2500]
	ldr r4, [r2, #0]
	rev r4, r4
	lsr r4, r4, #16
	str r4, [r12, #2504]
	mov r4, #0
	str r4, [r12, #2508]
	ldr r4, [r12, #2440]
	lsr r4, r4, #7
	ldr r5, [r12, #2444]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2440]
	ldr r4, [r12, #2444]
	lsr r4, r4, #7
	ldr r5, [r12, #2448]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2444]
	ldr r4, [r12, #2448]
	lsr r4, r4, #7
	ldr r5, [r12, #2452]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2448]
	ldr r4, [r12, #2452]
	lsr r4, r4, #7
	ldr r5, [r12, #2456]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2452]
	ldr r4, [r12, #2456]
	lsr r4, r4, #7
	ldr r5, [r12, #2460]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2456]
	ldr r4, [r12, #2460]
	lsr r4, r4, #7
	ldr r5, [r12, #2464]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2460]
	ldr r4, [r12, #2464]
	lsr r4, r4, #7
	ldr r5, [r12, #2468]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2464]
	ldr r4, [r12, #2468]
	lsr r4, r4, #7
	ldr r5, [r12, #2472]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2468]
	ldr r4, [r12, #2472]
	lsr r4, r4, #7
	ldr r5, [r12, #2476]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2472]
	ldr r4, [r12, #2476]
	lsr r4, r4, #7
	ldr r5, [r12, #2480]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2476]
	ldr r4, [r12, #2480]
	lsr r4, r4, #7
	ldr r5, [r12, #2484]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2480]
	ldr r4, [r12, #2484]
	lsr r4, r4, #7
	ldr r5, [r12, #2488]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2484]
	ldr r4, [r12, #2488]
	lsr r4, r4, #7
	ldr r5, [r12, #2492]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2488]
	ldr r4, [r12, #2492]
	lsr r4, r4, #7
	ldr r5, [r12, #2496]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2492]
	ldr r4, [r12, #2496]
	lsr r4, r4, #7
	ldr r5, [r12, #2500]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2496]
	ldr r4, [r12, #2500]
	lsr r4, r4, #7
	ldr r5, [r12, #2504]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2500]
	ldr r4, [r12, #2504]
	lsr r4, r4, #7
	ldr r5, [r12, #2508]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #2504]
	ldr r4, [r12, #2508]
	lsr r4, r4, #7
	str r4, [r12, #2508]
	movw r10, #:lower16:({VG_P521_FRAME_CONSTS}
	movt r10, #:upper16:({VG_P521_FRAME_CONSTS}
2:
	add r10, pc
3:
	mov r9, r12
	mov r11, #17
20:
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
	ldr r4, [r10, #24]
	ldr r5, [r10, #28]
	str r4, [r9, #88]
	str r5, [r9, #92]
	ldr r4, [r10, #32]
	ldr r5, [r10, #36]
	str r4, [r9, #96]
	str r5, [r9, #100]
	ldr r4, [r10, #40]
	ldr r5, [r10, #44]
	str r4, [r9, #104]
	str r5, [r9, #108]
	ldr r4, [r10, #48]
	ldr r5, [r10, #52]
	str r4, [r9, #112]
	str r5, [r9, #116]
	ldr r4, [r10, #56]
	ldr r5, [r10, #60]
	str r4, [r9, #120]
	str r5, [r9, #124]
	ldr r4, [r10, #64]
	ldr r5, [r10, #68]
	str r4, [r9, #128]
	str r5, [r9, #132]
	add r10, r10, #72
	add r9, r9, #72
	cmp r11, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #3232]
	mov r11, #72
21:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #2296]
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
	bne 21b
	mov r11, #72
22:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #928]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #576]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #577]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #578]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #579]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #580]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #581]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #582]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #583]
	cmp r11, #0
	bne 22b
	mov r11, #72
23:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #1000]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #1152]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1153]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #1154]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #1155]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #1156]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #1157]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #1158]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #1159]
	cmp r11, #0
	bne 23b
	mov r10, lr
	mov r0, r12
	bl {vg_p521_mul_g_umaal}
	mov lr, r10
	ldr r4, [r12, #424]
	str r4, [r12, #2152]
	ldr r4, [r12, #428]
	str r4, [r12, #2156]
	ldr r4, [r12, #432]
	str r4, [r12, #2160]
	ldr r4, [r12, #436]
	str r4, [r12, #2164]
	ldr r4, [r12, #440]
	str r4, [r12, #2168]
	ldr r4, [r12, #444]
	str r4, [r12, #2172]
	ldr r4, [r12, #448]
	str r4, [r12, #2176]
	ldr r4, [r12, #452]
	str r4, [r12, #2180]
	ldr r4, [r12, #456]
	str r4, [r12, #2184]
	ldr r4, [r12, #460]
	str r4, [r12, #2188]
	ldr r4, [r12, #464]
	str r4, [r12, #2192]
	ldr r4, [r12, #468]
	str r4, [r12, #2196]
	ldr r4, [r12, #472]
	str r4, [r12, #2200]
	ldr r4, [r12, #476]
	str r4, [r12, #2204]
	ldr r4, [r12, #480]
	str r4, [r12, #2208]
	ldr r4, [r12, #484]
	str r4, [r12, #2212]
	ldr r4, [r12, #488]
	str r4, [r12, #2216]
	ldr r4, [r12, #492]
	str r4, [r12, #2220]
	mov r11, #576
24:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #2152
	movw r2, #2152
	movw r3, #2152
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2224
	movw r2, #2152
	movw r3, #1216
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #576]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #2152]
	ldr r5, [r12, #2224]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2152]
	ldr r4, [r12, #2156]
	ldr r5, [r12, #2228]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2156]
	ldr r4, [r12, #2160]
	ldr r5, [r12, #2232]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2160]
	ldr r4, [r12, #2164]
	ldr r5, [r12, #2236]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2164]
	ldr r4, [r12, #2168]
	ldr r5, [r12, #2240]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2168]
	ldr r4, [r12, #2172]
	ldr r5, [r12, #2244]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2172]
	ldr r4, [r12, #2176]
	ldr r5, [r12, #2248]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2176]
	ldr r4, [r12, #2180]
	ldr r5, [r12, #2252]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2180]
	ldr r4, [r12, #2184]
	ldr r5, [r12, #2256]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2184]
	ldr r4, [r12, #2188]
	ldr r5, [r12, #2260]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2188]
	ldr r4, [r12, #2192]
	ldr r5, [r12, #2264]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2192]
	ldr r4, [r12, #2196]
	ldr r5, [r12, #2268]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2196]
	ldr r4, [r12, #2200]
	ldr r5, [r12, #2272]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2200]
	ldr r4, [r12, #2204]
	ldr r5, [r12, #2276]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2204]
	ldr r4, [r12, #2208]
	ldr r5, [r12, #2280]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2208]
	ldr r4, [r12, #2212]
	ldr r5, [r12, #2284]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2212]
	ldr r4, [r12, #2216]
	ldr r5, [r12, #2288]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2216]
	ldr r4, [r12, #2220]
	ldr r5, [r12, #2292]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2220]
	cmp r11, #0
	bne 24b
	mov r10, lr
	mov r0, r12
	movw r1, #2512
	movw r2, #1072
	movw r3, #2152
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2584
	movw r2, #2512
	movw r3, #352
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2656
	movw r2, #2584
	movw r3, #280
	bl {vg_p521_add_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2728
	movw r2, #2296
	movw r3, #784
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #2368]
	ldr r8, [r12, #136]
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
	ldr r7, [r12, #2372]
	ldr r8, [r12, #140]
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
	ldr r7, [r12, #2376]
	ldr r8, [r12, #144]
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
	ldr r7, [r12, #2380]
	ldr r8, [r12, #148]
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
	ldr r7, [r12, #2384]
	ldr r8, [r12, #152]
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
	ldr r7, [r12, #2388]
	ldr r8, [r12, #156]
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
	ldr r7, [r12, #2392]
	ldr r8, [r12, #160]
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
	ldr r7, [r12, #2396]
	ldr r8, [r12, #164]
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
	ldr r7, [r12, #2400]
	ldr r8, [r12, #168]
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
	ldr r7, [r12, #2404]
	ldr r8, [r12, #172]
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
	ldr r7, [r12, #2408]
	ldr r8, [r12, #176]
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
	ldr r7, [r12, #2412]
	ldr r8, [r12, #180]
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
	ldr r7, [r12, #2416]
	ldr r8, [r12, #184]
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
	ldr r7, [r12, #2420]
	ldr r8, [r12, #188]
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
	ldr r7, [r12, #2424]
	ldr r8, [r12, #192]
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
	ldr r7, [r12, #2428]
	ldr r8, [r12, #196]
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
	ldr r7, [r12, #2432]
	ldr r8, [r12, #200]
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
	ldr r7, [r12, #2436]
	ldr r8, [r12, #204]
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
	ldr r5, [r12, #2368]
	ldr r4, [r12, #2372]
	orr r5, r5, r4
	ldr r4, [r12, #2376]
	orr r5, r5, r4
	ldr r4, [r12, #2380]
	orr r5, r5, r4
	ldr r4, [r12, #2384]
	orr r5, r5, r4
	ldr r4, [r12, #2388]
	orr r5, r5, r4
	ldr r4, [r12, #2392]
	orr r5, r5, r4
	ldr r4, [r12, #2396]
	orr r5, r5, r4
	ldr r4, [r12, #2400]
	orr r5, r5, r4
	ldr r4, [r12, #2404]
	orr r5, r5, r4
	ldr r4, [r12, #2408]
	orr r5, r5, r4
	ldr r4, [r12, #2412]
	orr r5, r5, r4
	ldr r4, [r12, #2416]
	orr r5, r5, r4
	ldr r4, [r12, #2420]
	orr r5, r5, r4
	ldr r4, [r12, #2424]
	orr r5, r5, r4
	ldr r4, [r12, #2428]
	orr r5, r5, r4
	ldr r4, [r12, #2432]
	orr r5, r5, r4
	ldr r4, [r12, #2436]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #3232]
	and r4, r4, r5
	str r4, [r12, #3232]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #2296]
	ldr r8, [r12, #136]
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
	ldr r7, [r12, #2300]
	ldr r8, [r12, #140]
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
	ldr r7, [r12, #2304]
	ldr r8, [r12, #144]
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
	ldr r7, [r12, #2308]
	ldr r8, [r12, #148]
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
	ldr r7, [r12, #2312]
	ldr r8, [r12, #152]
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
	ldr r7, [r12, #2316]
	ldr r8, [r12, #156]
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
	ldr r7, [r12, #2320]
	ldr r8, [r12, #160]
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
	ldr r7, [r12, #2324]
	ldr r8, [r12, #164]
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
	ldr r7, [r12, #2328]
	ldr r8, [r12, #168]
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
	ldr r7, [r12, #2332]
	ldr r8, [r12, #172]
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
	ldr r7, [r12, #2336]
	ldr r8, [r12, #176]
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
	ldr r7, [r12, #2340]
	ldr r8, [r12, #180]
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
	ldr r7, [r12, #2344]
	ldr r8, [r12, #184]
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
	ldr r7, [r12, #2348]
	ldr r8, [r12, #188]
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
	ldr r7, [r12, #2352]
	ldr r8, [r12, #192]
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
	ldr r7, [r12, #2356]
	ldr r8, [r12, #196]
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
	ldr r7, [r12, #2360]
	ldr r8, [r12, #200]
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
	ldr r7, [r12, #2364]
	ldr r8, [r12, #204]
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
	ldr r5, [r12, #2296]
	ldr r4, [r12, #2300]
	orr r5, r5, r4
	ldr r4, [r12, #2304]
	orr r5, r5, r4
	ldr r4, [r12, #2308]
	orr r5, r5, r4
	ldr r4, [r12, #2312]
	orr r5, r5, r4
	ldr r4, [r12, #2316]
	orr r5, r5, r4
	ldr r4, [r12, #2320]
	orr r5, r5, r4
	ldr r4, [r12, #2324]
	orr r5, r5, r4
	ldr r4, [r12, #2328]
	orr r5, r5, r4
	ldr r4, [r12, #2332]
	orr r5, r5, r4
	ldr r4, [r12, #2336]
	orr r5, r5, r4
	ldr r4, [r12, #2340]
	orr r5, r5, r4
	ldr r4, [r12, #2344]
	orr r5, r5, r4
	ldr r4, [r12, #2348]
	orr r5, r5, r4
	ldr r4, [r12, #2352]
	orr r5, r5, r4
	ldr r4, [r12, #2356]
	orr r5, r5, r4
	ldr r4, [r12, #2360]
	orr r5, r5, r4
	ldr r4, [r12, #2364]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #3232]
	and r4, r4, r5
	str r4, [r12, #3232]
	ldr r5, [r12, #2656]
	ldr r4, [r12, #2660]
	orr r5, r5, r4
	ldr r4, [r12, #2664]
	orr r5, r5, r4
	ldr r4, [r12, #2668]
	orr r5, r5, r4
	ldr r4, [r12, #2672]
	orr r5, r5, r4
	ldr r4, [r12, #2676]
	orr r5, r5, r4
	ldr r4, [r12, #2680]
	orr r5, r5, r4
	ldr r4, [r12, #2684]
	orr r5, r5, r4
	ldr r4, [r12, #2688]
	orr r5, r5, r4
	ldr r4, [r12, #2692]
	orr r5, r5, r4
	ldr r4, [r12, #2696]
	orr r5, r5, r4
	ldr r4, [r12, #2700]
	orr r5, r5, r4
	ldr r4, [r12, #2704]
	orr r5, r5, r4
	ldr r4, [r12, #2708]
	orr r5, r5, r4
	ldr r4, [r12, #2712]
	orr r5, r5, r4
	ldr r4, [r12, #2716]
	orr r5, r5, r4
	ldr r4, [r12, #2720]
	orr r5, r5, r4
	ldr r4, [r12, #2724]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #3232]
	and r4, r4, r5
	str r4, [r12, #3232]
	ldr r4, [r12, #856]
	str r4, [r12, #2152]
	ldr r4, [r12, #860]
	str r4, [r12, #2156]
	ldr r4, [r12, #864]
	str r4, [r12, #2160]
	ldr r4, [r12, #868]
	str r4, [r12, #2164]
	ldr r4, [r12, #872]
	str r4, [r12, #2168]
	ldr r4, [r12, #876]
	str r4, [r12, #2172]
	ldr r4, [r12, #880]
	str r4, [r12, #2176]
	ldr r4, [r12, #884]
	str r4, [r12, #2180]
	ldr r4, [r12, #888]
	str r4, [r12, #2184]
	ldr r4, [r12, #892]
	str r4, [r12, #2188]
	ldr r4, [r12, #896]
	str r4, [r12, #2192]
	ldr r4, [r12, #900]
	str r4, [r12, #2196]
	ldr r4, [r12, #904]
	str r4, [r12, #2200]
	ldr r4, [r12, #908]
	str r4, [r12, #2204]
	ldr r4, [r12, #912]
	str r4, [r12, #2208]
	ldr r4, [r12, #916]
	str r4, [r12, #2212]
	ldr r4, [r12, #920]
	str r4, [r12, #2216]
	ldr r4, [r12, #924]
	str r4, [r12, #2220]
	mov r11, #576
25:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #2152
	movw r2, #2152
	movw r3, #2152
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2224
	movw r2, #2152
	movw r3, #2728
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #1152]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #2152]
	ldr r5, [r12, #2224]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2152]
	ldr r4, [r12, #2156]
	ldr r5, [r12, #2228]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2156]
	ldr r4, [r12, #2160]
	ldr r5, [r12, #2232]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2160]
	ldr r4, [r12, #2164]
	ldr r5, [r12, #2236]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2164]
	ldr r4, [r12, #2168]
	ldr r5, [r12, #2240]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2168]
	ldr r4, [r12, #2172]
	ldr r5, [r12, #2244]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2172]
	ldr r4, [r12, #2176]
	ldr r5, [r12, #2248]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2176]
	ldr r4, [r12, #2180]
	ldr r5, [r12, #2252]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2180]
	ldr r4, [r12, #2184]
	ldr r5, [r12, #2256]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2184]
	ldr r4, [r12, #2188]
	ldr r5, [r12, #2260]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2188]
	ldr r4, [r12, #2192]
	ldr r5, [r12, #2264]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2192]
	ldr r4, [r12, #2196]
	ldr r5, [r12, #2268]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2196]
	ldr r4, [r12, #2200]
	ldr r5, [r12, #2272]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2200]
	ldr r4, [r12, #2204]
	ldr r5, [r12, #2276]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2204]
	ldr r4, [r12, #2208]
	ldr r5, [r12, #2280]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2208]
	ldr r4, [r12, #2212]
	ldr r5, [r12, #2284]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2212]
	ldr r4, [r12, #2216]
	ldr r5, [r12, #2288]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2216]
	ldr r4, [r12, #2220]
	ldr r5, [r12, #2292]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #2220]
	cmp r11, #0
	bne 25b
	mov r10, lr
	mov r0, r12
	movw r1, #2800
	movw r2, #2656
	movw r3, #784
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2872
	movw r2, #2368
	movw r3, #784
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #2440
	movw r3, #784
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3016
	movw r2, #2800
	movw r3, #2872
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3016
	movw r2, #3016
	movw r3, #2944
	bl {vg_p521_add_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3088
	movw r2, #2152
	movw r3, #3016
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3160
	movw r2, #3088
	movw r3, #352
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	ldr r5, [r12, #3160]
	ldr r4, [r12, #3164]
	orr r5, r5, r4
	ldr r4, [r12, #3168]
	orr r5, r5, r4
	ldr r4, [r12, #3172]
	orr r5, r5, r4
	ldr r4, [r12, #3176]
	orr r5, r5, r4
	ldr r4, [r12, #3180]
	orr r5, r5, r4
	ldr r4, [r12, #3184]
	orr r5, r5, r4
	ldr r4, [r12, #3188]
	orr r5, r5, r4
	ldr r4, [r12, #3192]
	orr r5, r5, r4
	ldr r4, [r12, #3196]
	orr r5, r5, r4
	ldr r4, [r12, #3200]
	orr r5, r5, r4
	ldr r4, [r12, #3204]
	orr r5, r5, r4
	ldr r4, [r12, #3208]
	orr r5, r5, r4
	ldr r4, [r12, #3212]
	orr r5, r5, r4
	ldr r4, [r12, #3216]
	orr r5, r5, r4
	ldr r4, [r12, #3220]
	orr r5, r5, r4
	ldr r4, [r12, #3224]
	orr r5, r5, r4
	ldr r4, [r12, #3228]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #3232]
	and r4, r4, r5
	str r4, [r12, #3232]
	ldr r10, [r12, #3232]
	ldr r4, [r12, #2656]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #62]
	ldr r4, [r12, #2660]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #58]
	ldr r4, [r12, #2664]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #54]
	ldr r4, [r12, #2668]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #50]
	ldr r4, [r12, #2672]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #46]
	ldr r4, [r12, #2676]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #42]
	ldr r4, [r12, #2680]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #38]
	ldr r4, [r12, #2684]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #34]
	ldr r4, [r12, #2688]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #30]
	ldr r4, [r12, #2692]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #26]
	ldr r4, [r12, #2696]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #22]
	ldr r4, [r12, #2700]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #18]
	ldr r4, [r12, #2704]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #14]
	ldr r4, [r12, #2708]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #10]
	ldr r4, [r12, #2712]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #6]
	ldr r4, [r12, #2716]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #2]
	ldr r4, [r12, #2720]
	and r4, r4, r10
	lsr r5, r4, #8
	strb r5, [lr, #0]
	strb r4, [lr, #1]
	ldr r4, [r12, #3160]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #128]
	ldr r4, [r12, #3164]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #124]
	ldr r4, [r12, #3168]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #120]
	ldr r4, [r12, #3172]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #116]
	ldr r4, [r12, #3176]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #112]
	ldr r4, [r12, #3180]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #108]
	ldr r4, [r12, #3184]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #104]
	ldr r4, [r12, #3188]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #100]
	ldr r4, [r12, #3192]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #96]
	ldr r4, [r12, #3196]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #92]
	ldr r4, [r12, #3200]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #88]
	ldr r4, [r12, #3204]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #84]
	ldr r4, [r12, #3208]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #80]
	ldr r4, [r12, #3212]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #76]
	ldr r4, [r12, #3216]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #72]
	ldr r4, [r12, #3220]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #68]
	ldr r4, [r12, #3224]
	and r4, r4, r10
	lsr r5, r4, #8
	strb r5, [lr, #66]
	strb r4, [lr, #67]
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
	bx lr
	.p2align 5
