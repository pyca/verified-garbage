// The functions of `src/internal/vg_brainpoolp320r1_mul_g_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_mul_g_umaal:
	mov r12, r0
	str r4, [r12, #1864]
	str r5, [r12, #1868]
	str r6, [r12, #1872]
	str r7, [r12, #1876]
	str r8, [r12, #1880]
	str r9, [r12, #1884]
	str r11, [r12, #1892]
	str lr, [r12, #1896]
	mov lr, r10
	movw r4, #27887
	movt r4, #47930
	str r4, [r12, #744]
	movw r4, #43684
	movt r4, #31086
	str r4, [r12, #748]
	movw r4, #42774
	movt r4, #4473
	str r4, [r12, #752]
	movw r4, #53560
	movt r4, #53943
	str r4, [r12, #756]
	movw r4, #60764
	movt r4, #18800
	str r4, [r12, #760]
	movw r4, #12378
	movt r4, #1648
	str r4, [r12, #764]
	movw r4, #8090
	movt r4, #11774
	str r4, [r12, #768]
	movw r4, #34721
	movt r4, #7875
	str r4, [r12, #772]
	movw r4, #45128
	movt r4, #51523
	str r4, [r12, #776]
	movw r4, #47327
	movt r4, #11425
	str r4, [r12, #780]
	mov r6, #0
	ldr r4, [r12, #1304]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #744]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #864]
	ldr r4, [r12, #1308]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #748]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #868]
	ldr r4, [r12, #1312]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #752]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #872]
	ldr r4, [r12, #1316]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #756]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #876]
	ldr r4, [r12, #1320]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #760]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #880]
	ldr r4, [r12, #1324]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #764]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #884]
	ldr r4, [r12, #1328]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #768]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #888]
	ldr r4, [r12, #1332]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #772]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #892]
	ldr r4, [r12, #1336]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #776]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #896]
	ldr r4, [r12, #1340]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #780]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #900]
	mov r10, #0
	sub r10, r10, r6
	ldr r4, [r12, #1304]
	ldr r5, [r12, #864]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #864]
	ldr r4, [r12, #1308]
	ldr r5, [r12, #868]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #868]
	ldr r4, [r12, #1312]
	ldr r5, [r12, #872]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #872]
	ldr r4, [r12, #1316]
	ldr r5, [r12, #876]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #876]
	ldr r4, [r12, #1320]
	ldr r5, [r12, #880]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #880]
	ldr r4, [r12, #1324]
	ldr r5, [r12, #884]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #884]
	ldr r4, [r12, #1328]
	ldr r5, [r12, #888]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #888]
	ldr r4, [r12, #1332]
	ldr r5, [r12, #892]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #892]
	ldr r4, [r12, #1336]
	ldr r5, [r12, #896]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #896]
	ldr r4, [r12, #1340]
	ldr r5, [r12, #900]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #900]
	movw r4, #13943
	movt r4, #23965
	str r4, [r12, #744]
	movw r4, #21842
	movt r4, #15543
	str r4, [r12, #748]
	movw r4, #54155
	movt r4, #2236
	str r4, [r12, #752]
	movw r4, #59548
	movt r4, #26971
	str r4, [r12, #756]
	movw r4, #30382
	movt r4, #9400
	str r4, [r12, #760]
	movw r4, #6189
	movt r4, #824
	str r4, [r12, #764]
	movw r4, #4045
	movt r4, #38655
	str r4, [r12, #768]
	movw r4, #50128
	movt r4, #3937
	str r4, [r12, #772]
	movw r4, #55332
	movt r4, #58529
	str r4, [r12, #776]
	movw r4, #56431
	movt r4, #5712
	str r4, [r12, #780]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #784]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #788]
	mov r6, #0
	ldr r4, [r12, #744]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #864]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1224]
	ldr r4, [r12, #748]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #868]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1228]
	ldr r4, [r12, #752]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #872]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1232]
	ldr r4, [r12, #756]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #876]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1236]
	ldr r4, [r12, #760]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #880]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1240]
	ldr r4, [r12, #764]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #884]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1244]
	ldr r4, [r12, #768]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #888]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1248]
	ldr r4, [r12, #772]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #892]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1252]
	ldr r4, [r12, #776]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #896]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1256]
	ldr r4, [r12, #780]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #900]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1260]
	ldr r4, [r12, #784]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #1264]
	ldr r4, [r12, #788]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #1268]
	mov r11, #48
20:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #1224]
	add r5, r12, r11, lsl #3
	and r7, r4, #1
	strb r7, [r5, #744]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #745]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #746]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #747]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #748]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #749]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #750]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #751]
	cmp r11, #0
	bne 20b
	ldr r4, [r12, #384]
	str r4, [r12, #3272]
	ldr r4, [r12, #388]
	str r4, [r12, #3276]
	ldr r4, [r12, #392]
	str r4, [r12, #3280]
	ldr r4, [r12, #396]
	str r4, [r12, #3284]
	ldr r4, [r12, #400]
	str r4, [r12, #3288]
	ldr r4, [r12, #404]
	str r4, [r12, #3292]
	ldr r4, [r12, #408]
	str r4, [r12, #3296]
	ldr r4, [r12, #412]
	str r4, [r12, #3300]
	ldr r4, [r12, #416]
	str r4, [r12, #3304]
	ldr r4, [r12, #420]
	str r4, [r12, #3308]
	ldr r4, [r12, #424]
	str r4, [r12, #3312]
	ldr r4, [r12, #428]
	str r4, [r12, #3316]
	ldr r4, [r12, #432]
	str r4, [r12, #3320]
	ldr r4, [r12, #436]
	str r4, [r12, #3324]
	ldr r4, [r12, #440]
	str r4, [r12, #3328]
	ldr r4, [r12, #444]
	str r4, [r12, #3332]
	ldr r4, [r12, #448]
	str r4, [r12, #3336]
	ldr r4, [r12, #452]
	str r4, [r12, #3340]
	ldr r4, [r12, #456]
	str r4, [r12, #3344]
	ldr r4, [r12, #460]
	str r4, [r12, #3348]
	ldr r4, [r12, #264]
	str r4, [r12, #3352]
	ldr r4, [r12, #268]
	str r4, [r12, #3356]
	ldr r4, [r12, #272]
	str r4, [r12, #3360]
	ldr r4, [r12, #276]
	str r4, [r12, #3364]
	ldr r4, [r12, #280]
	str r4, [r12, #3368]
	ldr r4, [r12, #284]
	str r4, [r12, #3372]
	ldr r4, [r12, #288]
	str r4, [r12, #3376]
	ldr r4, [r12, #292]
	str r4, [r12, #3380]
	ldr r4, [r12, #296]
	str r4, [r12, #3384]
	ldr r4, [r12, #300]
	str r4, [r12, #3388]
	ldr r4, [r12, #304]
	str r4, [r12, #3392]
	ldr r4, [r12, #308]
	str r4, [r12, #3396]
	ldr r4, [r12, #312]
	str r4, [r12, #3400]
	ldr r4, [r12, #316]
	str r4, [r12, #3404]
	ldr r4, [r12, #320]
	str r4, [r12, #3408]
	ldr r4, [r12, #324]
	str r4, [r12, #3412]
	ldr r4, [r12, #328]
	str r4, [r12, #3416]
	ldr r4, [r12, #332]
	str r4, [r12, #3420]
	ldr r4, [r12, #336]
	str r4, [r12, #3424]
	ldr r4, [r12, #340]
	str r4, [r12, #3428]
	ldr r4, [r12, #344]
	str r4, [r12, #3432]
	ldr r4, [r12, #348]
	str r4, [r12, #3436]
	ldr r4, [r12, #352]
	str r4, [r12, #3440]
	ldr r4, [r12, #356]
	str r4, [r12, #3444]
	ldr r4, [r12, #360]
	str r4, [r12, #3448]
	ldr r4, [r12, #364]
	str r4, [r12, #3452]
	ldr r4, [r12, #368]
	str r4, [r12, #3456]
	ldr r4, [r12, #372]
	str r4, [r12, #3460]
	ldr r4, [r12, #376]
	str r4, [r12, #3464]
	ldr r4, [r12, #380]
	str r4, [r12, #3468]
	mov r11, #4194304
	add r11, r11, #26
21:
	mov r4, #8
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	mov r9, #0
	add r9, r9, r9
	ldrb r5, [r4, #852]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #850]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #848]
	add r9, r9, r5
	ldrb r10, [r4, #854]
	sub r10, r10, #1
	lsr r10, r10, #29
	eor r9, r9, r10
	add r9, r9, #1
	movw r8, #:lower16:({VG_BRAINPOOLP320R1_HCOMB}
	movt r8, #:upper16:({VG_BRAINPOOLP320R1_HCOMB}
2:
	add r8, pc
3:
	movw r4, #1024
	movt r4, #1
	add r8, r8, r4
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3272]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3276]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3280]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3284]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3288]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3292]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3296]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3300]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3304]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3308]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3312]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3316]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3320]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3324]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3328]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3332]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3336]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3340]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3344]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3348]
	mov r7, #1
22:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3272]
	ldr r5, [r8, #0]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3272]
	ldr r4, [r12, #3276]
	ldr r5, [r8, #4]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3276]
	ldr r4, [r12, #3280]
	ldr r5, [r8, #8]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3280]
	ldr r4, [r12, #3284]
	ldr r5, [r8, #12]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3284]
	ldr r4, [r12, #3288]
	ldr r5, [r8, #16]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3288]
	ldr r4, [r12, #3292]
	ldr r5, [r8, #20]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3292]
	ldr r4, [r12, #3296]
	ldr r5, [r8, #24]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3296]
	ldr r4, [r12, #3300]
	ldr r5, [r8, #28]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3300]
	ldr r4, [r12, #3304]
	ldr r5, [r8, #32]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3304]
	ldr r4, [r12, #3308]
	ldr r5, [r8, #36]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3308]
	ldr r4, [r12, #3312]
	ldr r5, [r8, #40]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3312]
	ldr r4, [r12, #3316]
	ldr r5, [r8, #44]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3316]
	ldr r4, [r12, #3320]
	ldr r5, [r8, #48]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3320]
	ldr r4, [r12, #3324]
	ldr r5, [r8, #52]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3324]
	ldr r4, [r12, #3328]
	ldr r5, [r8, #56]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3328]
	ldr r4, [r12, #3332]
	ldr r5, [r8, #60]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3332]
	ldr r4, [r12, #3336]
	ldr r5, [r8, #64]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3336]
	ldr r4, [r12, #3340]
	ldr r5, [r8, #68]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3340]
	ldr r4, [r12, #3344]
	ldr r5, [r8, #72]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3344]
	ldr r4, [r12, #3348]
	ldr r5, [r8, #76]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3348]
	add r8, r8, #80
	add r7, r7, #1
	cmp r7, #9
	bne 22b
	movw r4, #53721
	movt r4, #3660
	str r4, [r12, #3352]
	movw r4, #60750
	movt r4, #811
	str r4, [r12, #3356]
	movw r4, #5079
	movt r4, #34668
	str r4, [r12, #3360]
	movw r4, #17939
	movt r4, #45165
	str r4, [r12, #3364]
	movw r4, #61968
	movt r4, #2315
	str r4, [r12, #3368]
	movw r4, #12377
	movt r4, #1648
	str r4, [r12, #3372]
	movw r4, #8090
	movt r4, #11774
	str r4, [r12, #3376]
	movw r4, #34721
	movt r4, #7875
	str r4, [r12, #3380]
	movw r4, #45128
	movt r4, #51523
	str r4, [r12, #3384]
	movw r4, #47327
	movt r4, #11425
	str r4, [r12, #3388]
	eor r10, r9, #0
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3312]
	ldr r5, [r12, #3352]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3312]
	ldr r4, [r12, #3316]
	ldr r5, [r12, #3356]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3316]
	ldr r4, [r12, #3320]
	ldr r5, [r12, #3360]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3320]
	ldr r4, [r12, #3324]
	ldr r5, [r12, #3364]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3324]
	ldr r4, [r12, #3328]
	ldr r5, [r12, #3368]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3328]
	ldr r4, [r12, #3332]
	ldr r5, [r12, #3372]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3332]
	ldr r4, [r12, #3336]
	ldr r5, [r12, #3376]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3336]
	ldr r4, [r12, #3340]
	ldr r5, [r12, #3380]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3340]
	ldr r4, [r12, #3344]
	ldr r5, [r12, #3384]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3344]
	ldr r4, [r12, #3348]
	ldr r5, [r12, #3388]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3348]
	ldr r4, [r12, #3352]
	ldr r5, [r12, #184]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3352]
	ldr r4, [r12, #3356]
	ldr r5, [r12, #188]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3356]
	ldr r4, [r12, #3360]
	ldr r5, [r12, #192]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3360]
	ldr r4, [r12, #3364]
	ldr r5, [r12, #196]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3364]
	ldr r4, [r12, #3368]
	ldr r5, [r12, #200]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3368]
	ldr r4, [r12, #3372]
	ldr r5, [r12, #204]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3372]
	ldr r4, [r12, #3376]
	ldr r5, [r12, #208]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3376]
	ldr r4, [r12, #3380]
	ldr r5, [r12, #212]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3380]
	ldr r4, [r12, #3384]
	ldr r5, [r12, #216]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3384]
	ldr r4, [r12, #3388]
	ldr r5, [r12, #220]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3388]
	mov r10, lr
	mov r0, r12
	movw r1, #1224
	movw r2, #184
	movw r3, #3312
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r4, #8
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	ldrb r4, [r4, #854]
	sub r10, r4, #1
	ldr r4, [r12, #3312]
	ldr r5, [r12, #1224]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3312]
	ldr r4, [r12, #3316]
	ldr r5, [r12, #1228]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3316]
	ldr r4, [r12, #3320]
	ldr r5, [r12, #1232]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3320]
	ldr r4, [r12, #3324]
	ldr r5, [r12, #1236]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3324]
	ldr r4, [r12, #3328]
	ldr r5, [r12, #1240]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3328]
	ldr r4, [r12, #3332]
	ldr r5, [r12, #1244]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3332]
	ldr r4, [r12, #3336]
	ldr r5, [r12, #1248]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3336]
	ldr r4, [r12, #3340]
	ldr r5, [r12, #1252]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3340]
	ldr r4, [r12, #3344]
	ldr r5, [r12, #1256]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3344]
	ldr r4, [r12, #3348]
	ldr r5, [r12, #1260]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3348]
	mov r4, #4194304
	add r4, r4, #26
	cmp r11, r4
	beq 23f
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp320r1_point_zmadd_umaal}
	mov lr, r10
	b 24f
23:
	ldr r4, [r12, #3272]
	str r4, [r12, #3152]
	ldr r4, [r12, #3276]
	str r4, [r12, #3156]
	ldr r4, [r12, #3280]
	str r4, [r12, #3160]
	ldr r4, [r12, #3284]
	str r4, [r12, #3164]
	ldr r4, [r12, #3288]
	str r4, [r12, #3168]
	ldr r4, [r12, #3292]
	str r4, [r12, #3172]
	ldr r4, [r12, #3296]
	str r4, [r12, #3176]
	ldr r4, [r12, #3300]
	str r4, [r12, #3180]
	ldr r4, [r12, #3304]
	str r4, [r12, #3184]
	ldr r4, [r12, #3308]
	str r4, [r12, #3188]
	ldr r4, [r12, #3312]
	str r4, [r12, #3192]
	ldr r4, [r12, #3316]
	str r4, [r12, #3196]
	ldr r4, [r12, #3320]
	str r4, [r12, #3200]
	ldr r4, [r12, #3324]
	str r4, [r12, #3204]
	ldr r4, [r12, #3328]
	str r4, [r12, #3208]
	ldr r4, [r12, #3332]
	str r4, [r12, #3212]
	ldr r4, [r12, #3336]
	str r4, [r12, #3216]
	ldr r4, [r12, #3340]
	str r4, [r12, #3220]
	ldr r4, [r12, #3344]
	str r4, [r12, #3224]
	ldr r4, [r12, #3348]
	str r4, [r12, #3228]
	ldr r4, [r12, #3352]
	str r4, [r12, #3232]
	ldr r4, [r12, #3356]
	str r4, [r12, #3236]
	ldr r4, [r12, #3360]
	str r4, [r12, #3240]
	ldr r4, [r12, #3364]
	str r4, [r12, #3244]
	ldr r4, [r12, #3368]
	str r4, [r12, #3248]
	ldr r4, [r12, #3372]
	str r4, [r12, #3252]
	ldr r4, [r12, #3376]
	str r4, [r12, #3256]
	ldr r4, [r12, #3380]
	str r4, [r12, #3260]
	ldr r4, [r12, #3384]
	str r4, [r12, #3264]
	ldr r4, [r12, #3388]
	str r4, [r12, #3268]
	ldr r4, [r12, #3352]
	str r4, [r12, #3112]
	ldr r4, [r12, #3356]
	str r4, [r12, #3116]
	ldr r4, [r12, #3360]
	str r4, [r12, #3120]
	ldr r4, [r12, #3364]
	str r4, [r12, #3124]
	ldr r4, [r12, #3368]
	str r4, [r12, #3128]
	ldr r4, [r12, #3372]
	str r4, [r12, #3132]
	ldr r4, [r12, #3376]
	str r4, [r12, #3136]
	ldr r4, [r12, #3380]
	str r4, [r12, #3140]
	ldr r4, [r12, #3384]
	str r4, [r12, #3144]
	ldr r4, [r12, #3388]
	str r4, [r12, #3148]
24:
25:
	sub r11, r11, #1
	and r6, r11, #255
	mov r4, #12
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	mov r9, #0
	add r9, r9, r9
	ldrb r5, [r4, #752]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #750]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #748]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #746]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #744]
	add r9, r9, r5
	ldrb r10, [r4, #754]
	sub r10, r10, #1
	lsr r10, r10, #27
	eor r9, r9, r10
	add r9, r9, #1
	movw r8, #:lower16:({VG_BRAINPOOLP320R1_HCOMB}
	movt r8, #:upper16:({VG_BRAINPOOLP320R1_HCOMB}
2:
	add r8, pc
3:
	mov r4, #2560
	mul r4, r4, r6
	add r8, r8, r4
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3272]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3276]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3280]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3284]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3288]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3292]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3296]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3300]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3304]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3308]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3312]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3316]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3320]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3324]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3328]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3332]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3336]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3340]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3344]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3348]
	mov r7, #1
26:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3272]
	ldr r5, [r8, #0]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3272]
	ldr r4, [r12, #3276]
	ldr r5, [r8, #4]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3276]
	ldr r4, [r12, #3280]
	ldr r5, [r8, #8]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3280]
	ldr r4, [r12, #3284]
	ldr r5, [r8, #12]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3284]
	ldr r4, [r12, #3288]
	ldr r5, [r8, #16]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3288]
	ldr r4, [r12, #3292]
	ldr r5, [r8, #20]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3292]
	ldr r4, [r12, #3296]
	ldr r5, [r8, #24]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3296]
	ldr r4, [r12, #3300]
	ldr r5, [r8, #28]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3300]
	ldr r4, [r12, #3304]
	ldr r5, [r8, #32]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3304]
	ldr r4, [r12, #3308]
	ldr r5, [r8, #36]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3308]
	ldr r4, [r12, #3312]
	ldr r5, [r8, #40]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3312]
	ldr r4, [r12, #3316]
	ldr r5, [r8, #44]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3316]
	ldr r4, [r12, #3320]
	ldr r5, [r8, #48]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3320]
	ldr r4, [r12, #3324]
	ldr r5, [r8, #52]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3324]
	ldr r4, [r12, #3328]
	ldr r5, [r8, #56]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3328]
	ldr r4, [r12, #3332]
	ldr r5, [r8, #60]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3332]
	ldr r4, [r12, #3336]
	ldr r5, [r8, #64]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3336]
	ldr r4, [r12, #3340]
	ldr r5, [r8, #68]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3340]
	ldr r4, [r12, #3344]
	ldr r5, [r8, #72]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3344]
	ldr r4, [r12, #3348]
	ldr r5, [r8, #76]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3348]
	add r8, r8, #80
	add r7, r7, #1
	cmp r7, #33
	bne 26b
	movw r4, #53721
	movt r4, #3660
	str r4, [r12, #3352]
	movw r4, #60750
	movt r4, #811
	str r4, [r12, #3356]
	movw r4, #5079
	movt r4, #34668
	str r4, [r12, #3360]
	movw r4, #17939
	movt r4, #45165
	str r4, [r12, #3364]
	movw r4, #61968
	movt r4, #2315
	str r4, [r12, #3368]
	movw r4, #12377
	movt r4, #1648
	str r4, [r12, #3372]
	movw r4, #8090
	movt r4, #11774
	str r4, [r12, #3376]
	movw r4, #34721
	movt r4, #7875
	str r4, [r12, #3380]
	movw r4, #45128
	movt r4, #51523
	str r4, [r12, #3384]
	movw r4, #47327
	movt r4, #11425
	str r4, [r12, #3388]
	eor r10, r9, #0
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3312]
	ldr r5, [r12, #3352]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3312]
	ldr r4, [r12, #3316]
	ldr r5, [r12, #3356]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3316]
	ldr r4, [r12, #3320]
	ldr r5, [r12, #3360]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3320]
	ldr r4, [r12, #3324]
	ldr r5, [r12, #3364]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3324]
	ldr r4, [r12, #3328]
	ldr r5, [r12, #3368]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3328]
	ldr r4, [r12, #3332]
	ldr r5, [r12, #3372]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3332]
	ldr r4, [r12, #3336]
	ldr r5, [r12, #3376]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3336]
	ldr r4, [r12, #3340]
	ldr r5, [r12, #3380]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3340]
	ldr r4, [r12, #3344]
	ldr r5, [r12, #3384]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3344]
	ldr r4, [r12, #3348]
	ldr r5, [r12, #3388]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3348]
	ldr r4, [r12, #3352]
	ldr r5, [r12, #184]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3352]
	ldr r4, [r12, #3356]
	ldr r5, [r12, #188]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3356]
	ldr r4, [r12, #3360]
	ldr r5, [r12, #192]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3360]
	ldr r4, [r12, #3364]
	ldr r5, [r12, #196]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3364]
	ldr r4, [r12, #3368]
	ldr r5, [r12, #200]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3368]
	ldr r4, [r12, #3372]
	ldr r5, [r12, #204]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3372]
	ldr r4, [r12, #3376]
	ldr r5, [r12, #208]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3376]
	ldr r4, [r12, #3380]
	ldr r5, [r12, #212]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3380]
	ldr r4, [r12, #3384]
	ldr r5, [r12, #216]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3384]
	ldr r4, [r12, #3388]
	ldr r5, [r12, #220]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3388]
	mov r10, lr
	mov r0, r12
	movw r1, #1224
	movw r2, #184
	movw r3, #3312
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r4, #12
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	ldrb r4, [r4, #754]
	sub r10, r4, #1
	ldr r4, [r12, #3312]
	ldr r5, [r12, #1224]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3312]
	ldr r4, [r12, #3316]
	ldr r5, [r12, #1228]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3316]
	ldr r4, [r12, #3320]
	ldr r5, [r12, #1232]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3320]
	ldr r4, [r12, #3324]
	ldr r5, [r12, #1236]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3324]
	ldr r4, [r12, #3328]
	ldr r5, [r12, #1240]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3328]
	ldr r4, [r12, #3332]
	ldr r5, [r12, #1244]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3332]
	ldr r4, [r12, #3336]
	ldr r5, [r12, #1248]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3336]
	ldr r4, [r12, #3340]
	ldr r5, [r12, #1252]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3340]
	ldr r4, [r12, #3344]
	ldr r5, [r12, #1256]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3344]
	ldr r4, [r12, #3348]
	ldr r5, [r12, #1260]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3348]
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp320r1_point_zmadd_umaal}
	mov lr, r10
	and r4, r11, #255
	cmp r4, #0
	bne 25b
	cmp r11, #0
	beq 27f
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp320r1_point_zdbla_umaal}
	mov lr, r10
	sub r11, r11, #4194304
	add r11, r11, #26
	cmp r11, #0
27:
	bne 21b
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp320r1_point_ztoh_umaal}
	mov lr, r10
	ldr r4, [r12, #3152]
	str r4, [r12, #624]
	ldr r4, [r12, #3156]
	str r4, [r12, #628]
	ldr r4, [r12, #3160]
	str r4, [r12, #632]
	ldr r4, [r12, #3164]
	str r4, [r12, #636]
	ldr r4, [r12, #3168]
	str r4, [r12, #640]
	ldr r4, [r12, #3172]
	str r4, [r12, #644]
	ldr r4, [r12, #3176]
	str r4, [r12, #648]
	ldr r4, [r12, #3180]
	str r4, [r12, #652]
	ldr r4, [r12, #3184]
	str r4, [r12, #656]
	ldr r4, [r12, #3188]
	str r4, [r12, #660]
	ldr r4, [r12, #3192]
	str r4, [r12, #664]
	ldr r4, [r12, #3196]
	str r4, [r12, #668]
	ldr r4, [r12, #3200]
	str r4, [r12, #672]
	ldr r4, [r12, #3204]
	str r4, [r12, #676]
	ldr r4, [r12, #3208]
	str r4, [r12, #680]
	ldr r4, [r12, #3212]
	str r4, [r12, #684]
	ldr r4, [r12, #3216]
	str r4, [r12, #688]
	ldr r4, [r12, #3220]
	str r4, [r12, #692]
	ldr r4, [r12, #3224]
	str r4, [r12, #696]
	ldr r4, [r12, #3228]
	str r4, [r12, #700]
	ldr r4, [r12, #3232]
	str r4, [r12, #704]
	ldr r4, [r12, #3236]
	str r4, [r12, #708]
	ldr r4, [r12, #3240]
	str r4, [r12, #712]
	ldr r4, [r12, #3244]
	str r4, [r12, #716]
	ldr r4, [r12, #3248]
	str r4, [r12, #720]
	ldr r4, [r12, #3252]
	str r4, [r12, #724]
	ldr r4, [r12, #3256]
	str r4, [r12, #728]
	ldr r4, [r12, #3260]
	str r4, [r12, #732]
	ldr r4, [r12, #3264]
	str r4, [r12, #736]
	ldr r4, [r12, #3268]
	str r4, [r12, #740]
	movw r4, #53721
	movt r4, #3660
	str r4, [r12, #944]
	movw r4, #60750
	movt r4, #811
	str r4, [r12, #948]
	movw r4, #5079
	movt r4, #34668
	str r4, [r12, #952]
	movw r4, #17939
	movt r4, #45165
	str r4, [r12, #956]
	movw r4, #61968
	movt r4, #2315
	str r4, [r12, #960]
	movw r4, #12377
	movt r4, #1648
	str r4, [r12, #964]
	movw r4, #8090
	movt r4, #11774
	str r4, [r12, #968]
	movw r4, #34721
	movt r4, #7875
	str r4, [r12, #972]
	movw r4, #45128
	movt r4, #51523
	str r4, [r12, #976]
	movw r4, #47327
	movt r4, #11425
	str r4, [r12, #980]
	ldr r5, [r12, #704]
	ldr r4, [r12, #708]
	orr r5, r5, r4
	ldr r4, [r12, #712]
	orr r5, r5, r4
	ldr r4, [r12, #716]
	orr r5, r5, r4
	ldr r4, [r12, #720]
	orr r5, r5, r4
	ldr r4, [r12, #724]
	orr r5, r5, r4
	ldr r4, [r12, #728]
	orr r5, r5, r4
	ldr r4, [r12, #732]
	orr r5, r5, r4
	ldr r4, [r12, #736]
	orr r5, r5, r4
	ldr r4, [r12, #740]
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
	ldr r4, [r12, #664]
	ldr r5, [r12, #944]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #664]
	ldr r4, [r12, #668]
	ldr r5, [r12, #948]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #668]
	ldr r4, [r12, #672]
	ldr r5, [r12, #952]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #672]
	ldr r4, [r12, #676]
	ldr r5, [r12, #956]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #676]
	ldr r4, [r12, #680]
	ldr r5, [r12, #960]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #680]
	ldr r4, [r12, #684]
	ldr r5, [r12, #964]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #684]
	ldr r4, [r12, #688]
	ldr r5, [r12, #968]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #688]
	ldr r4, [r12, #692]
	ldr r5, [r12, #972]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #692]
	ldr r4, [r12, #696]
	ldr r5, [r12, #976]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #696]
	ldr r4, [r12, #700]
	ldr r5, [r12, #980]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #700]
	mov r10, lr
	ldr r4, [r12, #1864]
	ldr r5, [r12, #1868]
	ldr r6, [r12, #1872]
	ldr r7, [r12, #1876]
	ldr r8, [r12, #1880]
	ldr r9, [r12, #1884]
	ldr r11, [r12, #1892]
	ldr lr, [r12, #1896]
	bx lr
	.p2align 5
