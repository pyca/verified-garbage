// The functions of `src/internal/vg_brainpoolp384r1_mul_g_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_mul_g_umaal:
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
	movw r4, #39579
	movt r4, #5883
	str r4, [r12, #880]
	movw r4, #52733
	movt r4, #50295
	str r4, [r12, #884]
	movw r4, #15599
	movt r4, #38016
	str r4, [r12, #888]
	movw r4, #18768
	movt r4, #12485
	str r4, [r12, #892]
	movw r4, #55896
	movt r4, #21499
	str r4, [r12, #896]
	movw r4, #37267
	movt r4, #57577
	str r4, [r12, #900]
	movw r4, #43340
	movt r4, #4779
	str r4, [r12, #904]
	movw r4, #36598
	movt r4, #60112
	str r4, [r12, #908]
	movw r4, #48672
	movt r4, #44825
	str r4, [r12, #912]
	movw r4, #36993
	movt r4, #61602
	str r4, [r12, #916]
	movw r4, #37591
	movt r4, #23751
	str r4, [r12, #920]
	movw r4, #57725
	movt r4, #29510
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
	movw r4, #52557
	movt r4, #35709
	str r4, [r12, #880]
	movw r4, #59134
	movt r4, #57915
	str r4, [r12, #884]
	movw r4, #7799
	movt r4, #19008
	str r4, [r12, #888]
	movw r4, #42152
	movt r4, #6242
	str r4, [r12, #892]
	movw r4, #60716
	movt r4, #43517
	str r4, [r12, #896]
	movw r4, #51401
	movt r4, #28788
	str r4, [r12, #900]
	movw r4, #54438
	movt r4, #2389
	str r4, [r12, #904]
	movw r4, #18299
	movt r4, #30056
	str r4, [r12, #908]
	movw r4, #57104
	movt r4, #55180
	str r4, [r12, #912]
	movw r4, #18496
	movt r4, #63569
	str r4, [r12, #916]
	movw r4, #51563
	movt r4, #44643
	str r4, [r12, #920]
	movw r4, #28862
	movt r4, #14755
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
	mov r11, #4194304
	add r11, r11, #31
21:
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
	movw r8, #:lower16:({VG_BRAINPOOLP384R1_HCOMB}
	movt r8, #:upper16:({VG_BRAINPOOLP384R1_HCOMB}
2:
	add r8, pc
3:
	movw r4, #29696
	movt r4, #1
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
22:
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
	bne 22b
	movw r4, #5037
	movt r4, #52984
	str r4, [r12, #3216]
	movw r4, #65516
	movt r4, #30904
	str r4, [r12, #3220]
	movw r4, #58766
	movt r4, #28642
	str r4, [r12, #3224]
	movw r4, #22742
	movt r4, #21292
	str r4, [r12, #3228]
	movw r4, #61148
	movt r4, #32840
	str r4, [r12, #3232]
	movw r4, #9702
	movt r4, #60750
	str r4, [r12, #3236]
	movw r4, #43339
	movt r4, #4779
	str r4, [r12, #3240]
	movw r4, #36598
	movt r4, #60112
	str r4, [r12, #3244]
	movw r4, #48672
	movt r4, #44825
	str r4, [r12, #3248]
	movw r4, #36993
	movt r4, #61602
	str r4, [r12, #3252]
	movw r4, #37591
	movt r4, #23751
	str r4, [r12, #3256]
	movw r4, #57725
	movt r4, #29510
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
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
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
	beq 23f
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp384r1_point_zmadd_umaal}
	mov lr, r10
	b 24f
23:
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
	ldr r4, [r12, #3216]
	str r4, [r12, #2928]
	ldr r4, [r12, #3220]
	str r4, [r12, #2932]
	ldr r4, [r12, #3224]
	str r4, [r12, #2936]
	ldr r4, [r12, #3228]
	str r4, [r12, #2940]
	ldr r4, [r12, #3232]
	str r4, [r12, #2944]
	ldr r4, [r12, #3236]
	str r4, [r12, #2948]
	ldr r4, [r12, #3240]
	str r4, [r12, #2952]
	ldr r4, [r12, #3244]
	str r4, [r12, #2956]
	ldr r4, [r12, #3248]
	str r4, [r12, #2960]
	ldr r4, [r12, #3252]
	str r4, [r12, #2964]
	ldr r4, [r12, #3256]
	str r4, [r12, #2968]
	ldr r4, [r12, #3260]
	str r4, [r12, #2972]
24:
25:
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
	movw r8, #:lower16:({VG_BRAINPOOLP384R1_HCOMB}
	movt r8, #:upper16:({VG_BRAINPOOLP384R1_HCOMB}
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
26:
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
	bne 26b
	movw r4, #5037
	movt r4, #52984
	str r4, [r12, #3216]
	movw r4, #65516
	movt r4, #30904
	str r4, [r12, #3220]
	movw r4, #58766
	movt r4, #28642
	str r4, [r12, #3224]
	movw r4, #22742
	movt r4, #21292
	str r4, [r12, #3228]
	movw r4, #61148
	movt r4, #32840
	str r4, [r12, #3232]
	movw r4, #9702
	movt r4, #60750
	str r4, [r12, #3236]
	movw r4, #43339
	movt r4, #4779
	str r4, [r12, #3240]
	movw r4, #36598
	movt r4, #60112
	str r4, [r12, #3244]
	movw r4, #48672
	movt r4, #44825
	str r4, [r12, #3248]
	movw r4, #36993
	movt r4, #61602
	str r4, [r12, #3252]
	movw r4, #37591
	movt r4, #23751
	str r4, [r12, #3256]
	movw r4, #57725
	movt r4, #29510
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
	bl {vg_brainpoolp384r1_sub_mod_p_umaal}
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
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp384r1_point_zmadd_umaal}
	mov lr, r10
	and r4, r11, #255
	cmp r4, #0
	bne 25b
	cmp r11, #0
	beq 27f
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp384r1_point_zdbla_umaal}
	mov lr, r10
	sub r11, r11, #4194304
	add r11, r11, #31
	cmp r11, #0
27:
	bne 21b
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp384r1_point_ztoh_umaal}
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
	movw r4, #5037
	movt r4, #52984
	str r4, [r12, #1120]
	movw r4, #65516
	movt r4, #30904
	str r4, [r12, #1124]
	movw r4, #58766
	movt r4, #28642
	str r4, [r12, #1128]
	movw r4, #22742
	movt r4, #21292
	str r4, [r12, #1132]
	movw r4, #61148
	movt r4, #32840
	str r4, [r12, #1136]
	movw r4, #9702
	movt r4, #60750
	str r4, [r12, #1140]
	movw r4, #43339
	movt r4, #4779
	str r4, [r12, #1144]
	movw r4, #36598
	movt r4, #60112
	str r4, [r12, #1148]
	movw r4, #48672
	movt r4, #44825
	str r4, [r12, #1152]
	movw r4, #36993
	movt r4, #61602
	str r4, [r12, #1156]
	movw r4, #37591
	movt r4, #23751
	str r4, [r12, #1160]
	movw r4, #57725
	movt r4, #29510
	str r4, [r12, #1164]
	ldr r5, [r12, #832]
	ldr r4, [r12, #836]
	orr r5, r5, r4
	ldr r4, [r12, #840]
	orr r5, r5, r4
	ldr r4, [r12, #844]
	orr r5, r5, r4
	ldr r4, [r12, #848]
	orr r5, r5, r4
	ldr r4, [r12, #852]
	orr r5, r5, r4
	ldr r4, [r12, #856]
	orr r5, r5, r4
	ldr r4, [r12, #860]
	orr r5, r5, r4
	ldr r4, [r12, #864]
	orr r5, r5, r4
	ldr r4, [r12, #868]
	orr r5, r5, r4
	ldr r4, [r12, #872]
	orr r5, r5, r4
	ldr r4, [r12, #876]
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
	ldr r4, [r12, #784]
	ldr r5, [r12, #1120]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #784]
	ldr r4, [r12, #788]
	ldr r5, [r12, #1124]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #788]
	ldr r4, [r12, #792]
	ldr r5, [r12, #1128]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #792]
	ldr r4, [r12, #796]
	ldr r5, [r12, #1132]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #796]
	ldr r4, [r12, #800]
	ldr r5, [r12, #1136]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #800]
	ldr r4, [r12, #804]
	ldr r5, [r12, #1140]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #804]
	ldr r4, [r12, #808]
	ldr r5, [r12, #1144]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #808]
	ldr r4, [r12, #812]
	ldr r5, [r12, #1148]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #812]
	ldr r4, [r12, #816]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #816]
	ldr r4, [r12, #820]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #820]
	ldr r4, [r12, #824]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #824]
	ldr r4, [r12, #828]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #828]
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
	.p2align 5
