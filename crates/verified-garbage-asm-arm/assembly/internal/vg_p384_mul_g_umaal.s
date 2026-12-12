// The functions of `src/internal/vg_p384_mul_g_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_g_umaal:
	mov r12, r0
	str r4, [r12, #2224]
	str r5, [r12, #2228]
	str r6, [r12, #2232]
	str r7, [r12, #2236]
	str r8, [r12, #2240]
	str r9, [r12, #2244]
	str r11, [r12, #2252]
	str lr, [r12, #2256]
	mov lr, r10
	movw r4, #54925
	movt r4, #13114
	str r4, [r12, #880]
	movw r4, #59029
	movt r4, #4883
	str r4, [r12, #884]
	movw r4, #22661
	movt r4, #46927
	str r4, [r12, #888]
	movw r4, #62029
	movt r4, #42981
	str r4, [r12, #892]
	movw r4, #53792
	movt r4, #3016
	str r4, [r12, #896]
	movw r4, #45694
	movt r4, #14492
	str r4, [r12, #900]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #904]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #908]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #912]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #916]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #920]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #924]
	mov r6, #0
	ldr r4, [r12, #1552]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #880]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1024]
	ldr r4, [r12, #1556]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #884]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1028]
	ldr r4, [r12, #1560]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #888]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1032]
	ldr r4, [r12, #1564]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #892]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1036]
	ldr r4, [r12, #1568]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #896]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1040]
	ldr r4, [r12, #1572]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #900]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1044]
	ldr r4, [r12, #1576]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #904]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1048]
	ldr r4, [r12, #1580]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #908]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1052]
	ldr r4, [r12, #1584]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #912]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1056]
	ldr r4, [r12, #1588]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #916]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1060]
	ldr r4, [r12, #1592]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #920]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1064]
	ldr r4, [r12, #1596]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #924]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1068]
	mov r10, #0
	sub r10, r10, r6
	ldr r4, [r12, #1552]
	ldr r5, [r12, #1024]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1024]
	ldr r4, [r12, #1556]
	ldr r5, [r12, #1028]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1028]
	ldr r4, [r12, #1560]
	ldr r5, [r12, #1032]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1032]
	ldr r4, [r12, #1564]
	ldr r5, [r12, #1036]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1036]
	ldr r4, [r12, #1568]
	ldr r5, [r12, #1040]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1040]
	ldr r4, [r12, #1572]
	ldr r5, [r12, #1044]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1044]
	ldr r4, [r12, #1576]
	ldr r5, [r12, #1048]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1048]
	ldr r4, [r12, #1580]
	ldr r5, [r12, #1052]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1052]
	ldr r4, [r12, #1584]
	ldr r5, [r12, #1056]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1056]
	ldr r4, [r12, #1588]
	ldr r5, [r12, #1060]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1060]
	ldr r4, [r12, #1592]
	ldr r5, [r12, #1064]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1064]
	ldr r4, [r12, #1596]
	ldr r5, [r12, #1068]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1068]
	movw r4, #27462
	movt r4, #39325
	str r4, [r12, #880]
	movw r4, #62282
	movt r4, #35209
	str r4, [r12, #884]
	movw r4, #44098
	movt r4, #56231
	str r4, [r12, #888]
	movw r4, #63782
	movt r4, #21490
	str r4, [r12, #892]
	movw r4, #26896
	movt r4, #1508
	str r4, [r12, #896]
	movw r4, #22847
	movt r4, #7246
	str r4, [r12, #900]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #904]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #908]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #912]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #916]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #920]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #924]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #928]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #932]
	mov r6, #0
	ldr r4, [r12, #880]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1024]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1456]
	ldr r4, [r12, #884]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1028]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1460]
	ldr r4, [r12, #888]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1032]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1464]
	ldr r4, [r12, #892]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1036]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1468]
	ldr r4, [r12, #896]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1040]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1472]
	ldr r4, [r12, #900]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1044]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1476]
	ldr r4, [r12, #904]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1048]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1480]
	ldr r4, [r12, #908]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1052]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1484]
	ldr r4, [r12, #912]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1056]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1488]
	ldr r4, [r12, #916]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1060]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1492]
	ldr r4, [r12, #920]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1064]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1496]
	ldr r4, [r12, #924]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1068]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1500]
	ldr r4, [r12, #928]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #1504]
	ldr r4, [r12, #932]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #1508]
	mov r11, #56
20:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #1456]
	add r5, r12, r11, lsl #3
	and r7, r4, #1
	strb r7, [r5, #880]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #881]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #882]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #883]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #884]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #885]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #886]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #887]
	cmp r11, #0
	bne 20b
	ldr r4, [r12, #448]
	str r4, [r12, #3120]
	ldr r4, [r12, #452]
	str r4, [r12, #3124]
	ldr r4, [r12, #456]
	str r4, [r12, #3128]
	ldr r4, [r12, #460]
	str r4, [r12, #3132]
	ldr r4, [r12, #464]
	str r4, [r12, #3136]
	ldr r4, [r12, #468]
	str r4, [r12, #3140]
	ldr r4, [r12, #472]
	str r4, [r12, #3144]
	ldr r4, [r12, #476]
	str r4, [r12, #3148]
	ldr r4, [r12, #480]
	str r4, [r12, #3152]
	ldr r4, [r12, #484]
	str r4, [r12, #3156]
	ldr r4, [r12, #488]
	str r4, [r12, #3160]
	ldr r4, [r12, #492]
	str r4, [r12, #3164]
	ldr r4, [r12, #496]
	str r4, [r12, #3168]
	ldr r4, [r12, #500]
	str r4, [r12, #3172]
	ldr r4, [r12, #504]
	str r4, [r12, #3176]
	ldr r4, [r12, #508]
	str r4, [r12, #3180]
	ldr r4, [r12, #512]
	str r4, [r12, #3184]
	ldr r4, [r12, #516]
	str r4, [r12, #3188]
	ldr r4, [r12, #520]
	str r4, [r12, #3192]
	ldr r4, [r12, #524]
	str r4, [r12, #3196]
	ldr r4, [r12, #528]
	str r4, [r12, #3200]
	ldr r4, [r12, #532]
	str r4, [r12, #3204]
	ldr r4, [r12, #536]
	str r4, [r12, #3208]
	ldr r4, [r12, #540]
	str r4, [r12, #3212]
	ldr r4, [r12, #304]
	str r4, [r12, #3216]
	ldr r4, [r12, #308]
	str r4, [r12, #3220]
	ldr r4, [r12, #312]
	str r4, [r12, #3224]
	ldr r4, [r12, #316]
	str r4, [r12, #3228]
	ldr r4, [r12, #320]
	str r4, [r12, #3232]
	ldr r4, [r12, #324]
	str r4, [r12, #3236]
	ldr r4, [r12, #328]
	str r4, [r12, #3240]
	ldr r4, [r12, #332]
	str r4, [r12, #3244]
	ldr r4, [r12, #336]
	str r4, [r12, #3248]
	ldr r4, [r12, #340]
	str r4, [r12, #3252]
	ldr r4, [r12, #344]
	str r4, [r12, #3256]
	ldr r4, [r12, #348]
	str r4, [r12, #3260]
	ldr r4, [r12, #352]
	str r4, [r12, #3264]
	ldr r4, [r12, #356]
	str r4, [r12, #3268]
	ldr r4, [r12, #360]
	str r4, [r12, #3272]
	ldr r4, [r12, #364]
	str r4, [r12, #3276]
	ldr r4, [r12, #368]
	str r4, [r12, #3280]
	ldr r4, [r12, #372]
	str r4, [r12, #3284]
	ldr r4, [r12, #376]
	str r4, [r12, #3288]
	ldr r4, [r12, #380]
	str r4, [r12, #3292]
	ldr r4, [r12, #384]
	str r4, [r12, #3296]
	ldr r4, [r12, #388]
	str r4, [r12, #3300]
	ldr r4, [r12, #392]
	str r4, [r12, #3304]
	ldr r4, [r12, #396]
	str r4, [r12, #3308]
	ldr r4, [r12, #400]
	str r4, [r12, #3312]
	ldr r4, [r12, #404]
	str r4, [r12, #3316]
	ldr r4, [r12, #408]
	str r4, [r12, #3320]
	ldr r4, [r12, #412]
	str r4, [r12, #3324]
	ldr r4, [r12, #416]
	str r4, [r12, #3328]
	ldr r4, [r12, #420]
	str r4, [r12, #3332]
	ldr r4, [r12, #424]
	str r4, [r12, #3336]
	ldr r4, [r12, #428]
	str r4, [r12, #3340]
	ldr r4, [r12, #432]
	str r4, [r12, #3344]
	ldr r4, [r12, #436]
	str r4, [r12, #3348]
	ldr r4, [r12, #440]
	str r4, [r12, #3352]
	ldr r4, [r12, #444]
	str r4, [r12, #3356]
	movw r4, #11724
	movt r4, #40257
	str r4, [r12, #3312]
	movw r4, #34929
	movt r4, #2065
	str r4, [r12, #3316]
	movw r4, #13036
	movt r4, #31308
	str r4, [r12, #3320]
	movw r4, #44504
	movt r4, #63273
	str r4, [r12, #3324]
	movw r4, #558
	movt r4, #6432
	str r4, [r12, #3328]
	movw r4, #8347
	movt r4, #30706
	str r4, [r12, #3332]
	movw r4, #35554
	movt r4, #38035
	str r4, [r12, #3336]
	movw r4, #19438
	movt r4, #58167
	str r4, [r12, #3340]
	movw r4, #8340
	movt r4, #7938
	str r4, [r12, #3344]
	movw r4, #8692
	movt r4, #46635
	str r4, [r12, #3348]
	movw r4, #49145
	movt r4, #24655
	str r4, [r12, #3352]
	movw r4, #4427
	movt r4, #52488
	str r4, [r12, #3356]
	mov r11, #4194304
	add r11, r11, #32
21:
22:
	sub r11, r11, #1
	mov r4, #12
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	mov r9, #0
	add r9, r9, r9
	ldrb r5, [r4, #888]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #886]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #884]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #882]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #880]
	add r9, r9, r5
	ldrb r10, [r4, #890]
	sub r10, r10, #1
	lsr r10, r10, #27
	eor r9, r9, r10
	add r9, r9, #1
	movw r8, #:lower16:({VG_P384_HCOMB}
	movt r8, #:upper16:({VG_P384_HCOMB}
2:
	add r8, pc
3:
	mov r4, #3072
	mul r4, r4, r11
	add r8, r8, r4
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3120]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3124]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3128]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3132]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3136]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3140]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3144]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3148]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3152]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3156]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3160]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3164]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3168]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3172]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3176]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3180]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3184]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3188]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3192]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3196]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3200]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3204]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3208]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3212]
	mov r7, #1
23:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3120]
	ldr r5, [r8, #0]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3120]
	ldr r4, [r12, #3124]
	ldr r5, [r8, #4]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3124]
	ldr r4, [r12, #3128]
	ldr r5, [r8, #8]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3128]
	ldr r4, [r12, #3132]
	ldr r5, [r8, #12]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3132]
	ldr r4, [r12, #3136]
	ldr r5, [r8, #16]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3136]
	ldr r4, [r12, #3140]
	ldr r5, [r8, #20]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3140]
	ldr r4, [r12, #3144]
	ldr r5, [r8, #24]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3144]
	ldr r4, [r12, #3148]
	ldr r5, [r8, #28]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3148]
	ldr r4, [r12, #3152]
	ldr r5, [r8, #32]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3152]
	ldr r4, [r12, #3156]
	ldr r5, [r8, #36]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3156]
	ldr r4, [r12, #3160]
	ldr r5, [r8, #40]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3160]
	ldr r4, [r12, #3164]
	ldr r5, [r8, #44]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3164]
	ldr r4, [r12, #3168]
	ldr r5, [r8, #48]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3168]
	ldr r4, [r12, #3172]
	ldr r5, [r8, #52]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3172]
	ldr r4, [r12, #3176]
	ldr r5, [r8, #56]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3176]
	ldr r4, [r12, #3180]
	ldr r5, [r8, #60]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3180]
	ldr r4, [r12, #3184]
	ldr r5, [r8, #64]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3184]
	ldr r4, [r12, #3188]
	ldr r5, [r8, #68]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3188]
	ldr r4, [r12, #3192]
	ldr r5, [r8, #72]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3192]
	ldr r4, [r12, #3196]
	ldr r5, [r8, #76]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3196]
	ldr r4, [r12, #3200]
	ldr r5, [r8, #80]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3200]
	ldr r4, [r12, #3204]
	ldr r5, [r8, #84]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3204]
	ldr r4, [r12, #3208]
	ldr r5, [r8, #88]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3208]
	ldr r4, [r12, #3212]
	ldr r5, [r8, #92]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3212]
	add r8, r8, #96
	add r7, r7, #1
	cmp r7, #33
	bne 23b
	movw r4, #1
	movt r4, #0
	str r4, [r12, #3216]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #3220]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #3224]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3228]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #3232]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3236]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3240]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3244]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3248]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3252]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3256]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3260]
	eor r10, r9, #0
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3168]
	ldr r5, [r12, #3216]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3168]
	ldr r4, [r12, #3172]
	ldr r5, [r12, #3220]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3172]
	ldr r4, [r12, #3176]
	ldr r5, [r12, #3224]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3176]
	ldr r4, [r12, #3180]
	ldr r5, [r12, #3228]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3180]
	ldr r4, [r12, #3184]
	ldr r5, [r12, #3232]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3184]
	ldr r4, [r12, #3188]
	ldr r5, [r12, #3236]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3188]
	ldr r4, [r12, #3192]
	ldr r5, [r12, #3240]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3192]
	ldr r4, [r12, #3196]
	ldr r5, [r12, #3244]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3196]
	ldr r4, [r12, #3200]
	ldr r5, [r12, #3248]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3200]
	ldr r4, [r12, #3204]
	ldr r5, [r12, #3252]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3204]
	ldr r4, [r12, #3208]
	ldr r5, [r12, #3256]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3208]
	ldr r4, [r12, #3212]
	ldr r5, [r12, #3260]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3212]
	ldr r4, [r12, #3216]
	ldr r5, [r12, #208]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3216]
	ldr r4, [r12, #3220]
	ldr r5, [r12, #212]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3220]
	ldr r4, [r12, #3224]
	ldr r5, [r12, #216]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3224]
	ldr r4, [r12, #3228]
	ldr r5, [r12, #220]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3228]
	ldr r4, [r12, #3232]
	ldr r5, [r12, #224]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3232]
	ldr r4, [r12, #3236]
	ldr r5, [r12, #228]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3236]
	ldr r4, [r12, #3240]
	ldr r5, [r12, #232]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3240]
	ldr r4, [r12, #3244]
	ldr r5, [r12, #236]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3244]
	ldr r4, [r12, #3248]
	ldr r5, [r12, #240]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3248]
	ldr r4, [r12, #3252]
	ldr r5, [r12, #244]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3252]
	ldr r4, [r12, #3256]
	ldr r5, [r12, #248]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3256]
	ldr r4, [r12, #3260]
	ldr r5, [r12, #252]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3260]
	mov r10, lr
	mov r0, r12
	movw r1, #1456
	movw r2, #208
	movw r3, #3168
	bl {vg_p384_sub_mod_p_umaal}
	mov lr, r10
	mov r4, #12
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	ldrb r4, [r4, #890]
	sub r10, r4, #1
	ldr r4, [r12, #3168]
	ldr r5, [r12, #1456]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3168]
	ldr r4, [r12, #3172]
	ldr r5, [r12, #1460]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3172]
	ldr r4, [r12, #3176]
	ldr r5, [r12, #1464]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3176]
	ldr r4, [r12, #3180]
	ldr r5, [r12, #1468]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3180]
	ldr r4, [r12, #3184]
	ldr r5, [r12, #1472]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3184]
	ldr r4, [r12, #3188]
	ldr r5, [r12, #1476]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3188]
	ldr r4, [r12, #3192]
	ldr r5, [r12, #1480]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3192]
	ldr r4, [r12, #3196]
	ldr r5, [r12, #1484]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3196]
	ldr r4, [r12, #3200]
	ldr r5, [r12, #1488]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3200]
	ldr r4, [r12, #3204]
	ldr r5, [r12, #1492]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3204]
	ldr r4, [r12, #3208]
	ldr r5, [r12, #1496]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3208]
	ldr r4, [r12, #3212]
	ldr r5, [r12, #1500]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3212]
	mov r4, #4194304
	add r4, r4, #31
	cmp r11, r4
	beq 24f
	mov r10, lr
	mov r0, r12
	bl {vg_p384_point_jmadd_umaal}
	mov lr, r10
	b 25f
24:
	ldr r4, [r12, #3120]
	str r4, [r12, #2976]
	ldr r4, [r12, #3124]
	str r4, [r12, #2980]
	ldr r4, [r12, #3128]
	str r4, [r12, #2984]
	ldr r4, [r12, #3132]
	str r4, [r12, #2988]
	ldr r4, [r12, #3136]
	str r4, [r12, #2992]
	ldr r4, [r12, #3140]
	str r4, [r12, #2996]
	ldr r4, [r12, #3144]
	str r4, [r12, #3000]
	ldr r4, [r12, #3148]
	str r4, [r12, #3004]
	ldr r4, [r12, #3152]
	str r4, [r12, #3008]
	ldr r4, [r12, #3156]
	str r4, [r12, #3012]
	ldr r4, [r12, #3160]
	str r4, [r12, #3016]
	ldr r4, [r12, #3164]
	str r4, [r12, #3020]
	ldr r4, [r12, #3168]
	str r4, [r12, #3024]
	ldr r4, [r12, #3172]
	str r4, [r12, #3028]
	ldr r4, [r12, #3176]
	str r4, [r12, #3032]
	ldr r4, [r12, #3180]
	str r4, [r12, #3036]
	ldr r4, [r12, #3184]
	str r4, [r12, #3040]
	ldr r4, [r12, #3188]
	str r4, [r12, #3044]
	ldr r4, [r12, #3192]
	str r4, [r12, #3048]
	ldr r4, [r12, #3196]
	str r4, [r12, #3052]
	ldr r4, [r12, #3200]
	str r4, [r12, #3056]
	ldr r4, [r12, #3204]
	str r4, [r12, #3060]
	ldr r4, [r12, #3208]
	str r4, [r12, #3064]
	ldr r4, [r12, #3212]
	str r4, [r12, #3068]
	ldr r4, [r12, #3216]
	str r4, [r12, #3072]
	ldr r4, [r12, #3220]
	str r4, [r12, #3076]
	ldr r4, [r12, #3224]
	str r4, [r12, #3080]
	ldr r4, [r12, #3228]
	str r4, [r12, #3084]
	ldr r4, [r12, #3232]
	str r4, [r12, #3088]
	ldr r4, [r12, #3236]
	str r4, [r12, #3092]
	ldr r4, [r12, #3240]
	str r4, [r12, #3096]
	ldr r4, [r12, #3244]
	str r4, [r12, #3100]
	ldr r4, [r12, #3248]
	str r4, [r12, #3104]
	ldr r4, [r12, #3252]
	str r4, [r12, #3108]
	ldr r4, [r12, #3256]
	str r4, [r12, #3112]
	ldr r4, [r12, #3260]
	str r4, [r12, #3116]
25:
	and r4, r11, #255
	cmp r4, #0
	bne 22b
	cmp r11, #0
	beq 26f
	mov r10, lr
	mov r0, r12
	bl {vg_p384_point_jdbl_umaal}
	mov lr, r10
	sub r11, r11, #4194304
	add r11, r11, #32
	cmp r11, #0
26:
	bne 21b
	mov r10, lr
	mov r0, r12
	bl {vg_p384_point_jtoh_umaal}
	mov lr, r10
	ldr r4, [r12, #2976]
	str r4, [r12, #736]
	ldr r4, [r12, #2980]
	str r4, [r12, #740]
	ldr r4, [r12, #2984]
	str r4, [r12, #744]
	ldr r4, [r12, #2988]
	str r4, [r12, #748]
	ldr r4, [r12, #2992]
	str r4, [r12, #752]
	ldr r4, [r12, #2996]
	str r4, [r12, #756]
	ldr r4, [r12, #3000]
	str r4, [r12, #760]
	ldr r4, [r12, #3004]
	str r4, [r12, #764]
	ldr r4, [r12, #3008]
	str r4, [r12, #768]
	ldr r4, [r12, #3012]
	str r4, [r12, #772]
	ldr r4, [r12, #3016]
	str r4, [r12, #776]
	ldr r4, [r12, #3020]
	str r4, [r12, #780]
	ldr r4, [r12, #3024]
	str r4, [r12, #784]
	ldr r4, [r12, #3028]
	str r4, [r12, #788]
	ldr r4, [r12, #3032]
	str r4, [r12, #792]
	ldr r4, [r12, #3036]
	str r4, [r12, #796]
	ldr r4, [r12, #3040]
	str r4, [r12, #800]
	ldr r4, [r12, #3044]
	str r4, [r12, #804]
	ldr r4, [r12, #3048]
	str r4, [r12, #808]
	ldr r4, [r12, #3052]
	str r4, [r12, #812]
	ldr r4, [r12, #3056]
	str r4, [r12, #816]
	ldr r4, [r12, #3060]
	str r4, [r12, #820]
	ldr r4, [r12, #3064]
	str r4, [r12, #824]
	ldr r4, [r12, #3068]
	str r4, [r12, #828]
	ldr r4, [r12, #3072]
	str r4, [r12, #832]
	ldr r4, [r12, #3076]
	str r4, [r12, #836]
	ldr r4, [r12, #3080]
	str r4, [r12, #840]
	ldr r4, [r12, #3084]
	str r4, [r12, #844]
	ldr r4, [r12, #3088]
	str r4, [r12, #848]
	ldr r4, [r12, #3092]
	str r4, [r12, #852]
	ldr r4, [r12, #3096]
	str r4, [r12, #856]
	ldr r4, [r12, #3100]
	str r4, [r12, #860]
	ldr r4, [r12, #3104]
	str r4, [r12, #864]
	ldr r4, [r12, #3108]
	str r4, [r12, #868]
	ldr r4, [r12, #3112]
	str r4, [r12, #872]
	ldr r4, [r12, #3116]
	str r4, [r12, #876]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #880]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #884]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #888]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #892]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #896]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #900]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #904]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #908]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #912]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #916]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #920]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #924]
	mov r6, #0
	ldr r4, [r12, #1552]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #880]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1024]
	ldr r4, [r12, #1556]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #884]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1028]
	ldr r4, [r12, #1560]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #888]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1032]
	ldr r4, [r12, #1564]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #892]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1036]
	ldr r4, [r12, #1568]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #896]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1040]
	ldr r4, [r12, #1572]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #900]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1044]
	ldr r4, [r12, #1576]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #904]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1048]
	ldr r4, [r12, #1580]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #908]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1052]
	ldr r4, [r12, #1584]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #912]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1056]
	ldr r4, [r12, #1588]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #916]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1060]
	ldr r4, [r12, #1592]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #920]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1064]
	ldr r4, [r12, #1596]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #924]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1068]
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
	ldr r4, [r12, #1048]
	orr r5, r5, r4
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
	sub r10, r4, r5
	sub r10, r10, #1
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1024]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1028]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1032]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1036]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1040]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1044]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1048]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1052]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1056]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1060]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1064]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1068]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1072]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1076]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1080]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1084]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1088]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1092]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1096]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1100]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1104]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1108]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1112]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1116]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1120]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1124]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1128]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1132]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1136]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1140]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1144]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1148]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1152]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1156]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1160]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1164]
	ldr r4, [r12, #736]
	ldr r5, [r12, #1024]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #736]
	ldr r4, [r12, #740]
	ldr r5, [r12, #1028]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #740]
	ldr r4, [r12, #744]
	ldr r5, [r12, #1032]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #744]
	ldr r4, [r12, #748]
	ldr r5, [r12, #1036]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #748]
	ldr r4, [r12, #752]
	ldr r5, [r12, #1040]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #752]
	ldr r4, [r12, #756]
	ldr r5, [r12, #1044]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #756]
	ldr r4, [r12, #760]
	ldr r5, [r12, #1048]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #1052]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #764]
	ldr r4, [r12, #768]
	ldr r5, [r12, #1056]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #768]
	ldr r4, [r12, #772]
	ldr r5, [r12, #1060]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #772]
	ldr r4, [r12, #776]
	ldr r5, [r12, #1064]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #776]
	ldr r4, [r12, #780]
	ldr r5, [r12, #1068]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #780]
	ldr r4, [r12, #784]
	ldr r5, [r12, #1072]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #784]
	ldr r4, [r12, #788]
	ldr r5, [r12, #1076]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #788]
	ldr r4, [r12, #792]
	ldr r5, [r12, #1080]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #792]
	ldr r4, [r12, #796]
	ldr r5, [r12, #1084]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #796]
	ldr r4, [r12, #800]
	ldr r5, [r12, #1088]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #800]
	ldr r4, [r12, #804]
	ldr r5, [r12, #1092]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #804]
	ldr r4, [r12, #808]
	ldr r5, [r12, #1096]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #808]
	ldr r4, [r12, #812]
	ldr r5, [r12, #1100]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #812]
	ldr r4, [r12, #816]
	ldr r5, [r12, #1104]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #816]
	ldr r4, [r12, #820]
	ldr r5, [r12, #1108]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #820]
	ldr r4, [r12, #824]
	ldr r5, [r12, #1112]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #824]
	ldr r4, [r12, #828]
	ldr r5, [r12, #1116]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #828]
	ldr r4, [r12, #832]
	ldr r5, [r12, #1120]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #832]
	ldr r4, [r12, #836]
	ldr r5, [r12, #1124]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #836]
	ldr r4, [r12, #840]
	ldr r5, [r12, #1128]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #840]
	ldr r4, [r12, #844]
	ldr r5, [r12, #1132]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #844]
	ldr r4, [r12, #848]
	ldr r5, [r12, #1136]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #848]
	ldr r4, [r12, #852]
	ldr r5, [r12, #1140]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #852]
	ldr r4, [r12, #856]
	ldr r5, [r12, #1144]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #856]
	ldr r4, [r12, #860]
	ldr r5, [r12, #1148]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #860]
	ldr r4, [r12, #864]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #864]
	ldr r4, [r12, #868]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #868]
	ldr r4, [r12, #872]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #872]
	ldr r4, [r12, #876]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #876]
	movw r4, #64819
	movt r4, #65535
	str r4, [r12, #880]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #884]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #888]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #892]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #896]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #900]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #904]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #908]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #912]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #916]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #920]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #924]
	mov r6, #0
	ldr r4, [r12, #1552]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #880]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1024]
	ldr r4, [r12, #1556]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #884]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1028]
	ldr r4, [r12, #1560]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #888]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1032]
	ldr r4, [r12, #1564]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #892]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1036]
	ldr r4, [r12, #1568]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #896]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1040]
	ldr r4, [r12, #1572]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #900]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1044]
	ldr r4, [r12, #1576]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #904]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1048]
	ldr r4, [r12, #1580]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #908]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1052]
	ldr r4, [r12, #1584]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #912]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1056]
	ldr r4, [r12, #1588]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #916]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1060]
	ldr r4, [r12, #1592]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #920]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1064]
	ldr r4, [r12, #1596]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #924]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1068]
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
	ldr r4, [r12, #1048]
	orr r5, r5, r4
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
	sub r10, r4, r5
	sub r10, r10, #1
	movw r4, #17073
	movt r4, #14358
	str r4, [r12, #1024]
	movw r4, #44084
	movt r4, #41809
	str r4, [r12, #1028]
	movw r4, #45753
	movt r4, #17728
	str r4, [r12, #1032]
	movw r4, #26058
	movt r4, #33651
	str r4, [r12, #1036]
	movw r4, #19985
	movt r4, #50068
	str r4, [r12, #1040]
	movw r4, #65513
	movt r4, #30576
	str r4, [r12, #1044]
	movw r4, #37100
	movt r4, #56799
	str r4, [r12, #1048]
	movw r4, #8762
	movt r4, #46674
	str r4, [r12, #1052]
	movw r4, #14905
	movt r4, #64789
	str r4, [r12, #1056]
	movw r4, #53062
	movt r4, #52179
	str r4, [r12, #1060]
	movw r4, #22990
	movt r4, #27493
	str r4, [r12, #1064]
	movw r4, #25063
	movt r4, #56772
	str r4, [r12, #1068]
	movw r4, #20143
	movt r4, #61893
	str r4, [r12, #1072]
	movw r4, #19386
	movt r4, #60051
	str r4, [r12, #1076]
	movw r4, #61396
	movt r4, #22439
	str r4, [r12, #1080]
	movw r4, #58625
	movt r4, #62031
	str r4, [r12, #1084]
	movw r4, #15937
	movt r4, #33347
	str r4, [r12, #1088]
	movw r4, #26519
	movt r4, #4569
	str r4, [r12, #1092]
	movw r4, #662
	movt r4, #16635
	str r4, [r12, #1096]
	movw r4, #10930
	movt r4, #16803
	str r4, [r12, #1100]
	movw r4, #19076
	movt r4, #32801
	str r4, [r12, #1104]
	movw r4, #62402
	movt r4, #16540
	str r4, [r12, #1108]
	movw r4, #38859
	movt r4, #21136
	str r4, [r12, #1112]
	movw r4, #38576
	movt r4, #602
	str r4, [r12, #1116]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1120]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1124]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1128]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1132]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1136]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1140]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1144]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1148]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1152]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1156]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1160]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1164]
	ldr r4, [r12, #736]
	ldr r5, [r12, #1024]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #736]
	ldr r4, [r12, #740]
	ldr r5, [r12, #1028]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #740]
	ldr r4, [r12, #744]
	ldr r5, [r12, #1032]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #744]
	ldr r4, [r12, #748]
	ldr r5, [r12, #1036]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #748]
	ldr r4, [r12, #752]
	ldr r5, [r12, #1040]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #752]
	ldr r4, [r12, #756]
	ldr r5, [r12, #1044]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #756]
	ldr r4, [r12, #760]
	ldr r5, [r12, #1048]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #1052]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #764]
	ldr r4, [r12, #768]
	ldr r5, [r12, #1056]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #768]
	ldr r4, [r12, #772]
	ldr r5, [r12, #1060]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #772]
	ldr r4, [r12, #776]
	ldr r5, [r12, #1064]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #776]
	ldr r4, [r12, #780]
	ldr r5, [r12, #1068]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #780]
	ldr r4, [r12, #784]
	ldr r5, [r12, #1072]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #784]
	ldr r4, [r12, #788]
	ldr r5, [r12, #1076]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #788]
	ldr r4, [r12, #792]
	ldr r5, [r12, #1080]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #792]
	ldr r4, [r12, #796]
	ldr r5, [r12, #1084]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #796]
	ldr r4, [r12, #800]
	ldr r5, [r12, #1088]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #800]
	ldr r4, [r12, #804]
	ldr r5, [r12, #1092]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #804]
	ldr r4, [r12, #808]
	ldr r5, [r12, #1096]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #808]
	ldr r4, [r12, #812]
	ldr r5, [r12, #1100]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #812]
	ldr r4, [r12, #816]
	ldr r5, [r12, #1104]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #816]
	ldr r4, [r12, #820]
	ldr r5, [r12, #1108]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #820]
	ldr r4, [r12, #824]
	ldr r5, [r12, #1112]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #824]
	ldr r4, [r12, #828]
	ldr r5, [r12, #1116]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #828]
	ldr r4, [r12, #832]
	ldr r5, [r12, #1120]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #832]
	ldr r4, [r12, #836]
	ldr r5, [r12, #1124]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #836]
	ldr r4, [r12, #840]
	ldr r5, [r12, #1128]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #840]
	ldr r4, [r12, #844]
	ldr r5, [r12, #1132]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #844]
	ldr r4, [r12, #848]
	ldr r5, [r12, #1136]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #848]
	ldr r4, [r12, #852]
	ldr r5, [r12, #1140]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #852]
	ldr r4, [r12, #856]
	ldr r5, [r12, #1144]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #856]
	ldr r4, [r12, #860]
	ldr r5, [r12, #1148]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #860]
	ldr r4, [r12, #864]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #864]
	ldr r4, [r12, #868]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #868]
	ldr r4, [r12, #872]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #872]
	ldr r4, [r12, #876]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #876]
	movw r4, #55642
	movt r4, #13114
	str r4, [r12, #880]
	movw r4, #59029
	movt r4, #4883
	str r4, [r12, #884]
	movw r4, #22661
	movt r4, #46927
	str r4, [r12, #888]
	movw r4, #62029
	movt r4, #42981
	str r4, [r12, #892]
	movw r4, #53792
	movt r4, #3016
	str r4, [r12, #896]
	movw r4, #45694
	movt r4, #14492
	str r4, [r12, #900]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #904]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #908]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #912]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #916]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #920]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #924]
	mov r6, #0
	ldr r4, [r12, #1552]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #880]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1024]
	ldr r4, [r12, #1556]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #884]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1028]
	ldr r4, [r12, #1560]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #888]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1032]
	ldr r4, [r12, #1564]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #892]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1036]
	ldr r4, [r12, #1568]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #896]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1040]
	ldr r4, [r12, #1572]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #900]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1044]
	ldr r4, [r12, #1576]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #904]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1048]
	ldr r4, [r12, #1580]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #908]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1052]
	ldr r4, [r12, #1584]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #912]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1056]
	ldr r4, [r12, #1588]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #916]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1060]
	ldr r4, [r12, #1592]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #920]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1064]
	ldr r4, [r12, #1596]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #924]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1068]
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
	ldr r4, [r12, #1048]
	orr r5, r5, r4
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
	sub r10, r4, r5
	sub r10, r10, #1
	movw r4, #17073
	movt r4, #14358
	str r4, [r12, #1024]
	movw r4, #44084
	movt r4, #41809
	str r4, [r12, #1028]
	movw r4, #45753
	movt r4, #17728
	str r4, [r12, #1032]
	movw r4, #26058
	movt r4, #33651
	str r4, [r12, #1036]
	movw r4, #19985
	movt r4, #50068
	str r4, [r12, #1040]
	movw r4, #65513
	movt r4, #30576
	str r4, [r12, #1044]
	movw r4, #37100
	movt r4, #56799
	str r4, [r12, #1048]
	movw r4, #8762
	movt r4, #46674
	str r4, [r12, #1052]
	movw r4, #14905
	movt r4, #64789
	str r4, [r12, #1056]
	movw r4, #53062
	movt r4, #52179
	str r4, [r12, #1060]
	movw r4, #22990
	movt r4, #27493
	str r4, [r12, #1064]
	movw r4, #25063
	movt r4, #56772
	str r4, [r12, #1068]
	movw r4, #45392
	movt r4, #3642
	str r4, [r12, #1072]
	movw r4, #46150
	movt r4, #5484
	str r4, [r12, #1076]
	movw r4, #4139
	movt r4, #43096
	str r4, [r12, #1080]
	movw r4, #6909
	movt r4, #3504
	str r4, [r12, #1084]
	movw r4, #49597
	movt r4, #32188
	str r4, [r12, #1088]
	movw r4, #39016
	movt r4, #60966
	str r4, [r12, #1092]
	movw r4, #64873
	movt r4, #48900
	str r4, [r12, #1096]
	movw r4, #54605
	movt r4, #48732
	str r4, [r12, #1100]
	movw r4, #46459
	movt r4, #32734
	str r4, [r12, #1104]
	movw r4, #3133
	movt r4, #48995
	str r4, [r12, #1108]
	movw r4, #26676
	movt r4, #44399
	str r4, [r12, #1112]
	movw r4, #26959
	movt r4, #64933
	str r4, [r12, #1116]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1120]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1124]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1128]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1132]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1136]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1140]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1144]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1148]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1152]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1156]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1160]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1164]
	ldr r4, [r12, #736]
	ldr r5, [r12, #1024]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #736]
	ldr r4, [r12, #740]
	ldr r5, [r12, #1028]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #740]
	ldr r4, [r12, #744]
	ldr r5, [r12, #1032]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #744]
	ldr r4, [r12, #748]
	ldr r5, [r12, #1036]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #748]
	ldr r4, [r12, #752]
	ldr r5, [r12, #1040]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #752]
	ldr r4, [r12, #756]
	ldr r5, [r12, #1044]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #756]
	ldr r4, [r12, #760]
	ldr r5, [r12, #1048]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #1052]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #764]
	ldr r4, [r12, #768]
	ldr r5, [r12, #1056]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #768]
	ldr r4, [r12, #772]
	ldr r5, [r12, #1060]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #772]
	ldr r4, [r12, #776]
	ldr r5, [r12, #1064]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #776]
	ldr r4, [r12, #780]
	ldr r5, [r12, #1068]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #780]
	ldr r4, [r12, #784]
	ldr r5, [r12, #1072]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #784]
	ldr r4, [r12, #788]
	ldr r5, [r12, #1076]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #788]
	ldr r4, [r12, #792]
	ldr r5, [r12, #1080]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #792]
	ldr r4, [r12, #796]
	ldr r5, [r12, #1084]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #796]
	ldr r4, [r12, #800]
	ldr r5, [r12, #1088]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #800]
	ldr r4, [r12, #804]
	ldr r5, [r12, #1092]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #804]
	ldr r4, [r12, #808]
	ldr r5, [r12, #1096]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #808]
	ldr r4, [r12, #812]
	ldr r5, [r12, #1100]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #812]
	ldr r4, [r12, #816]
	ldr r5, [r12, #1104]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #816]
	ldr r4, [r12, #820]
	ldr r5, [r12, #1108]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #820]
	ldr r4, [r12, #824]
	ldr r5, [r12, #1112]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #824]
	ldr r4, [r12, #828]
	ldr r5, [r12, #1116]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #828]
	ldr r4, [r12, #832]
	ldr r5, [r12, #1120]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #832]
	ldr r4, [r12, #836]
	ldr r5, [r12, #1124]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #836]
	ldr r4, [r12, #840]
	ldr r5, [r12, #1128]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #840]
	ldr r4, [r12, #844]
	ldr r5, [r12, #1132]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #844]
	ldr r4, [r12, #848]
	ldr r5, [r12, #1136]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #848]
	ldr r4, [r12, #852]
	ldr r5, [r12, #1140]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #852]
	ldr r4, [r12, #856]
	ldr r5, [r12, #1144]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #856]
	ldr r4, [r12, #860]
	ldr r5, [r12, #1148]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #860]
	ldr r4, [r12, #864]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #864]
	ldr r4, [r12, #868]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #868]
	ldr r4, [r12, #872]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #872]
	ldr r4, [r12, #876]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #876]
	movw r4, #54925
	movt r4, #13114
	str r4, [r12, #880]
	movw r4, #59029
	movt r4, #4883
	str r4, [r12, #884]
	movw r4, #22661
	movt r4, #46927
	str r4, [r12, #888]
	movw r4, #62029
	movt r4, #42981
	str r4, [r12, #892]
	movw r4, #53792
	movt r4, #3016
	str r4, [r12, #896]
	movw r4, #45694
	movt r4, #14492
	str r4, [r12, #900]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #904]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #908]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #912]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #916]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #920]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #924]
	mov r6, #0
	ldr r4, [r12, #1552]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #880]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1024]
	ldr r4, [r12, #1556]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #884]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1028]
	ldr r4, [r12, #1560]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #888]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1032]
	ldr r4, [r12, #1564]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #892]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1036]
	ldr r4, [r12, #1568]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #896]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1040]
	ldr r4, [r12, #1572]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #900]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1044]
	ldr r4, [r12, #1576]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #904]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1048]
	ldr r4, [r12, #1580]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #908]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1052]
	ldr r4, [r12, #1584]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #912]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1056]
	ldr r4, [r12, #1588]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #916]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1060]
	ldr r4, [r12, #1592]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #920]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1064]
	ldr r4, [r12, #1596]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #924]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1068]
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
	ldr r4, [r12, #1048]
	orr r5, r5, r4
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
	sub r10, r4, r5
	sub r10, r10, #1
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1024]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1028]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1032]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1036]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1040]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1044]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1048]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1052]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1056]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1060]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1064]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1068]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1072]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1076]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1080]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1084]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1088]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1092]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1096]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1100]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1104]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1108]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1112]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1116]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1120]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1124]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1128]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1132]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1136]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1140]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1144]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1148]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1152]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1156]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1160]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1164]
	ldr r4, [r12, #736]
	ldr r5, [r12, #1024]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #736]
	ldr r4, [r12, #740]
	ldr r5, [r12, #1028]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #740]
	ldr r4, [r12, #744]
	ldr r5, [r12, #1032]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #744]
	ldr r4, [r12, #748]
	ldr r5, [r12, #1036]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #748]
	ldr r4, [r12, #752]
	ldr r5, [r12, #1040]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #752]
	ldr r4, [r12, #756]
	ldr r5, [r12, #1044]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #756]
	ldr r4, [r12, #760]
	ldr r5, [r12, #1048]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #1052]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #764]
	ldr r4, [r12, #768]
	ldr r5, [r12, #1056]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #768]
	ldr r4, [r12, #772]
	ldr r5, [r12, #1060]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #772]
	ldr r4, [r12, #776]
	ldr r5, [r12, #1064]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #776]
	ldr r4, [r12, #780]
	ldr r5, [r12, #1068]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #780]
	ldr r4, [r12, #784]
	ldr r5, [r12, #1072]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #784]
	ldr r4, [r12, #788]
	ldr r5, [r12, #1076]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #788]
	ldr r4, [r12, #792]
	ldr r5, [r12, #1080]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #792]
	ldr r4, [r12, #796]
	ldr r5, [r12, #1084]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #796]
	ldr r4, [r12, #800]
	ldr r5, [r12, #1088]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #800]
	ldr r4, [r12, #804]
	ldr r5, [r12, #1092]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #804]
	ldr r4, [r12, #808]
	ldr r5, [r12, #1096]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #808]
	ldr r4, [r12, #812]
	ldr r5, [r12, #1100]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #812]
	ldr r4, [r12, #816]
	ldr r5, [r12, #1104]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #816]
	ldr r4, [r12, #820]
	ldr r5, [r12, #1108]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #820]
	ldr r4, [r12, #824]
	ldr r5, [r12, #1112]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #824]
	ldr r4, [r12, #828]
	ldr r5, [r12, #1116]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #828]
	ldr r4, [r12, #832]
	ldr r5, [r12, #1120]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #832]
	ldr r4, [r12, #836]
	ldr r5, [r12, #1124]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #836]
	ldr r4, [r12, #840]
	ldr r5, [r12, #1128]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #840]
	ldr r4, [r12, #844]
	ldr r5, [r12, #1132]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #844]
	ldr r4, [r12, #848]
	ldr r5, [r12, #1136]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #848]
	ldr r4, [r12, #852]
	ldr r5, [r12, #1140]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #852]
	ldr r4, [r12, #856]
	ldr r5, [r12, #1144]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #856]
	ldr r4, [r12, #860]
	ldr r5, [r12, #1148]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #860]
	ldr r4, [r12, #864]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #864]
	ldr r4, [r12, #868]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #868]
	ldr r4, [r12, #872]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #872]
	ldr r4, [r12, #876]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #876]
	movw r4, #54208
	movt r4, #13114
	str r4, [r12, #880]
	movw r4, #59029
	movt r4, #4883
	str r4, [r12, #884]
	movw r4, #22661
	movt r4, #46927
	str r4, [r12, #888]
	movw r4, #62029
	movt r4, #42981
	str r4, [r12, #892]
	movw r4, #53792
	movt r4, #3016
	str r4, [r12, #896]
	movw r4, #45694
	movt r4, #14492
	str r4, [r12, #900]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #904]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #908]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #912]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #916]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #920]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #924]
	mov r6, #0
	ldr r4, [r12, #1552]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #880]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1024]
	ldr r4, [r12, #1556]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #884]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1028]
	ldr r4, [r12, #1560]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #888]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1032]
	ldr r4, [r12, #1564]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #892]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1036]
	ldr r4, [r12, #1568]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #896]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1040]
	ldr r4, [r12, #1572]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #900]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1044]
	ldr r4, [r12, #1576]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #904]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1048]
	ldr r4, [r12, #1580]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #908]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1052]
	ldr r4, [r12, #1584]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #912]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1056]
	ldr r4, [r12, #1588]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #916]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1060]
	ldr r4, [r12, #1592]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #920]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1064]
	ldr r4, [r12, #1596]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #924]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1068]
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
	ldr r4, [r12, #1048]
	orr r5, r5, r4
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
	sub r10, r4, r5
	sub r10, r10, #1
	movw r4, #17073
	movt r4, #14358
	str r4, [r12, #1024]
	movw r4, #44084
	movt r4, #41809
	str r4, [r12, #1028]
	movw r4, #45753
	movt r4, #17728
	str r4, [r12, #1032]
	movw r4, #26058
	movt r4, #33651
	str r4, [r12, #1036]
	movw r4, #19985
	movt r4, #50068
	str r4, [r12, #1040]
	movw r4, #65513
	movt r4, #30576
	str r4, [r12, #1044]
	movw r4, #37100
	movt r4, #56799
	str r4, [r12, #1048]
	movw r4, #8762
	movt r4, #46674
	str r4, [r12, #1052]
	movw r4, #14905
	movt r4, #64789
	str r4, [r12, #1056]
	movw r4, #53062
	movt r4, #52179
	str r4, [r12, #1060]
	movw r4, #22990
	movt r4, #27493
	str r4, [r12, #1064]
	movw r4, #25063
	movt r4, #56772
	str r4, [r12, #1068]
	movw r4, #20143
	movt r4, #61893
	str r4, [r12, #1072]
	movw r4, #19386
	movt r4, #60051
	str r4, [r12, #1076]
	movw r4, #61396
	movt r4, #22439
	str r4, [r12, #1080]
	movw r4, #58625
	movt r4, #62031
	str r4, [r12, #1084]
	movw r4, #15937
	movt r4, #33347
	str r4, [r12, #1088]
	movw r4, #26519
	movt r4, #4569
	str r4, [r12, #1092]
	movw r4, #662
	movt r4, #16635
	str r4, [r12, #1096]
	movw r4, #10930
	movt r4, #16803
	str r4, [r12, #1100]
	movw r4, #19076
	movt r4, #32801
	str r4, [r12, #1104]
	movw r4, #62402
	movt r4, #16540
	str r4, [r12, #1108]
	movw r4, #38859
	movt r4, #21136
	str r4, [r12, #1112]
	movw r4, #38576
	movt r4, #602
	str r4, [r12, #1116]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1120]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1124]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1128]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1132]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #1136]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1140]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1144]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1148]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1152]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1156]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1160]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1164]
	ldr r4, [r12, #736]
	ldr r5, [r12, #1024]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #736]
	ldr r4, [r12, #740]
	ldr r5, [r12, #1028]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #740]
	ldr r4, [r12, #744]
	ldr r5, [r12, #1032]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #744]
	ldr r4, [r12, #748]
	ldr r5, [r12, #1036]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #748]
	ldr r4, [r12, #752]
	ldr r5, [r12, #1040]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #752]
	ldr r4, [r12, #756]
	ldr r5, [r12, #1044]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #756]
	ldr r4, [r12, #760]
	ldr r5, [r12, #1048]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #1052]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #764]
	ldr r4, [r12, #768]
	ldr r5, [r12, #1056]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #768]
	ldr r4, [r12, #772]
	ldr r5, [r12, #1060]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #772]
	ldr r4, [r12, #776]
	ldr r5, [r12, #1064]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #776]
	ldr r4, [r12, #780]
	ldr r5, [r12, #1068]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #780]
	ldr r4, [r12, #784]
	ldr r5, [r12, #1072]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #784]
	ldr r4, [r12, #788]
	ldr r5, [r12, #1076]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #788]
	ldr r4, [r12, #792]
	ldr r5, [r12, #1080]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #792]
	ldr r4, [r12, #796]
	ldr r5, [r12, #1084]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #796]
	ldr r4, [r12, #800]
	ldr r5, [r12, #1088]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #800]
	ldr r4, [r12, #804]
	ldr r5, [r12, #1092]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #804]
	ldr r4, [r12, #808]
	ldr r5, [r12, #1096]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #808]
	ldr r4, [r12, #812]
	ldr r5, [r12, #1100]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #812]
	ldr r4, [r12, #816]
	ldr r5, [r12, #1104]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #816]
	ldr r4, [r12, #820]
	ldr r5, [r12, #1108]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #820]
	ldr r4, [r12, #824]
	ldr r5, [r12, #1112]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #824]
	ldr r4, [r12, #828]
	ldr r5, [r12, #1116]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #828]
	ldr r4, [r12, #832]
	ldr r5, [r12, #1120]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #832]
	ldr r4, [r12, #836]
	ldr r5, [r12, #1124]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #836]
	ldr r4, [r12, #840]
	ldr r5, [r12, #1128]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #840]
	ldr r4, [r12, #844]
	ldr r5, [r12, #1132]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #844]
	ldr r4, [r12, #848]
	ldr r5, [r12, #1136]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #848]
	ldr r4, [r12, #852]
	ldr r5, [r12, #1140]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #852]
	ldr r4, [r12, #856]
	ldr r5, [r12, #1144]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #856]
	ldr r4, [r12, #860]
	ldr r5, [r12, #1148]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #860]
	ldr r4, [r12, #864]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #864]
	ldr r4, [r12, #868]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #868]
	ldr r4, [r12, #872]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #872]
	ldr r4, [r12, #876]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #876]
	mov r10, lr
	ldr r4, [r12, #2224]
	ldr r5, [r12, #2228]
	ldr r6, [r12, #2232]
	ldr r7, [r12, #2236]
	ldr r8, [r12, #2240]
	ldr r9, [r12, #2244]
	ldr r11, [r12, #2252]
	ldr lr, [r12, #2256]
	bx lr
