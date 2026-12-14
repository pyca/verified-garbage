// The functions of `src/internal/vg_ecdsa_brainpoolp512r1_sign_k_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_sign_k_umaal:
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
	ldr r4, [r3, #60]
	rev r4, r4
	str r4, [r12, #2048]
	ldr r4, [r3, #56]
	rev r4, r4
	str r4, [r12, #2052]
	ldr r4, [r3, #52]
	rev r4, r4
	str r4, [r12, #2056]
	ldr r4, [r3, #48]
	rev r4, r4
	str r4, [r12, #2060]
	ldr r4, [r3, #44]
	rev r4, r4
	str r4, [r12, #2064]
	ldr r4, [r3, #40]
	rev r4, r4
	str r4, [r12, #2068]
	ldr r4, [r3, #36]
	rev r4, r4
	str r4, [r12, #2072]
	ldr r4, [r3, #32]
	rev r4, r4
	str r4, [r12, #2076]
	ldr r4, [r3, #28]
	rev r4, r4
	str r4, [r12, #2080]
	ldr r4, [r3, #24]
	rev r4, r4
	str r4, [r12, #2084]
	ldr r4, [r3, #20]
	rev r4, r4
	str r4, [r12, #2088]
	ldr r4, [r3, #16]
	rev r4, r4
	str r4, [r12, #2092]
	ldr r4, [r3, #12]
	rev r4, r4
	str r4, [r12, #2096]
	ldr r4, [r3, #8]
	rev r4, r4
	str r4, [r12, #2100]
	ldr r4, [r3, #4]
	rev r4, r4
	str r4, [r12, #2104]
	ldr r4, [r3, #0]
	rev r4, r4
	str r4, [r12, #2108]
	ldr r4, [r1, #60]
	rev r4, r4
	str r4, [r12, #2112]
	ldr r4, [r1, #56]
	rev r4, r4
	str r4, [r12, #2116]
	ldr r4, [r1, #52]
	rev r4, r4
	str r4, [r12, #2120]
	ldr r4, [r1, #48]
	rev r4, r4
	str r4, [r12, #2124]
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #2128]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #2132]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #2136]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #2140]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #2144]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #2148]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #2152]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #2156]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #2160]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #2164]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #2168]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #2172]
	ldr r4, [r2, #60]
	rev r4, r4
	str r4, [r12, #2176]
	ldr r4, [r2, #56]
	rev r4, r4
	str r4, [r12, #2180]
	ldr r4, [r2, #52]
	rev r4, r4
	str r4, [r12, #2184]
	ldr r4, [r2, #48]
	rev r4, r4
	str r4, [r12, #2188]
	ldr r4, [r2, #44]
	rev r4, r4
	str r4, [r12, #2192]
	ldr r4, [r2, #40]
	rev r4, r4
	str r4, [r12, #2196]
	ldr r4, [r2, #36]
	rev r4, r4
	str r4, [r12, #2200]
	ldr r4, [r2, #32]
	rev r4, r4
	str r4, [r12, #2204]
	ldr r4, [r2, #28]
	rev r4, r4
	str r4, [r12, #2208]
	ldr r4, [r2, #24]
	rev r4, r4
	str r4, [r12, #2212]
	ldr r4, [r2, #20]
	rev r4, r4
	str r4, [r12, #2216]
	ldr r4, [r2, #16]
	rev r4, r4
	str r4, [r12, #2220]
	ldr r4, [r2, #12]
	rev r4, r4
	str r4, [r12, #2224]
	ldr r4, [r2, #8]
	rev r4, r4
	str r4, [r12, #2228]
	ldr r4, [r2, #4]
	rev r4, r4
	str r4, [r12, #2232]
	ldr r4, [r2, #0]
	rev r4, r4
	str r4, [r12, #2236]
	movw r10, #:lower16:({VG_BRAINPOOLP512R1_FRAME_CONSTS}
	movt r10, #:upper16:({VG_BRAINPOOLP512R1_FRAME_CONSTS}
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
	add r10, r10, #64
	add r9, r9, #64
	cmp r11, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #2880]
	mov r6, lr
	mov r8, r12
	bl {vg_ec512_bit_tables}
	mov lr, r6
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp512r1_mul_g_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp512r1_inv_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2240
	movw r2, #960
	movw r3, #1920
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2304
	movw r2, #2240
	movw r3, #320
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2368
	movw r2, #2304
	movw r3, #256
	bl {vg_brainpoolp512r1_add_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2432
	movw r2, #2048
	movw r3, #704
	bl {vg_brainpoolp512r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	bl {vg_ec512_check_range_d}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	bl {vg_ec512_check_range_k}
	mov lr, r10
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
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #2880]
	and r4, r4, r5
	str r4, [r12, #2880]
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp512r1_inv_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2496
	movw r2, #2368
	movw r3, #704
	bl {vg_brainpoolp512r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2560
	movw r2, #2112
	movw r3, #704
	bl {vg_brainpoolp512r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2624
	movw r2, #2176
	movw r3, #704
	bl {vg_brainpoolp512r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2688
	movw r2, #2496
	movw r3, #2560
	bl {vg_brainpoolp512r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2688
	movw r2, #2688
	movw r3, #2624
	bl {vg_brainpoolp512r1_add_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2752
	movw r2, #1920
	movw r3, #2688
	bl {vg_brainpoolp512r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2816
	movw r2, #2752
	movw r3, #320
	bl {vg_brainpoolp512r1_mul_mod_n_umaal}
	mov lr, r10
	ldr r5, [r12, #2816]
	ldr r4, [r12, #2820]
	orr r5, r5, r4
	ldr r4, [r12, #2824]
	orr r5, r5, r4
	ldr r4, [r12, #2828]
	orr r5, r5, r4
	ldr r4, [r12, #2832]
	orr r5, r5, r4
	ldr r4, [r12, #2836]
	orr r5, r5, r4
	ldr r4, [r12, #2840]
	orr r5, r5, r4
	ldr r4, [r12, #2844]
	orr r5, r5, r4
	ldr r4, [r12, #2848]
	orr r5, r5, r4
	ldr r4, [r12, #2852]
	orr r5, r5, r4
	ldr r4, [r12, #2856]
	orr r5, r5, r4
	ldr r4, [r12, #2860]
	orr r5, r5, r4
	ldr r4, [r12, #2864]
	orr r5, r5, r4
	ldr r4, [r12, #2868]
	orr r5, r5, r4
	ldr r4, [r12, #2872]
	orr r5, r5, r4
	ldr r4, [r12, #2876]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #2880]
	and r4, r4, r5
	str r4, [r12, #2880]
	ldr r10, [r12, #2880]
	ldr r4, [r12, #2368]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #60]
	ldr r4, [r12, #2372]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #56]
	ldr r4, [r12, #2376]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #52]
	ldr r4, [r12, #2380]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #48]
	ldr r4, [r12, #2384]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #44]
	ldr r4, [r12, #2388]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #40]
	ldr r4, [r12, #2392]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #36]
	ldr r4, [r12, #2396]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #32]
	ldr r4, [r12, #2400]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #28]
	ldr r4, [r12, #2404]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #24]
	ldr r4, [r12, #2408]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #20]
	ldr r4, [r12, #2412]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #16]
	ldr r4, [r12, #2416]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #12]
	ldr r4, [r12, #2420]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #8]
	ldr r4, [r12, #2424]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #4]
	ldr r4, [r12, #2428]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #0]
	ldr r4, [r12, #2816]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #124]
	ldr r4, [r12, #2820]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #120]
	ldr r4, [r12, #2824]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #116]
	ldr r4, [r12, #2828]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #112]
	ldr r4, [r12, #2832]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #108]
	ldr r4, [r12, #2836]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #104]
	ldr r4, [r12, #2840]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #100]
	ldr r4, [r12, #2844]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #96]
	ldr r4, [r12, #2848]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #92]
	ldr r4, [r12, #2852]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #88]
	ldr r4, [r12, #2856]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #84]
	ldr r4, [r12, #2860]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #80]
	ldr r4, [r12, #2864]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #76]
	ldr r4, [r12, #2868]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #72]
	ldr r4, [r12, #2872]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #68]
	ldr r4, [r12, #2876]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #64]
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
	.p2align 6
