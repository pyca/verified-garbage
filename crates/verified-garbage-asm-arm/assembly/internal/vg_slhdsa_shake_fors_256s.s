// The functions of `src/internal/vg_slhdsa_shake_fors_256s.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_fors_256s:
	str r4, [r0, #1152]
	str r5, [r0, #1156]
	str r6, [r0, #1160]
	str r7, [r0, #1164]
	str r8, [r0, #1168]
	str r9, [r0, #1172]
	str r10, [r0, #1176]
	str r11, [r0, #1180]
	str lr, [r0, #1184]
	mov r4, r0
	mov r8, r1
	mov r5, r2
	add r2, r4, #1472
	add r3, r4, #1728
	mov r12, #6
20:
	ldrb r0, [r2, #0]
	ldrb r1, [r2, #1]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r2, #2]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #18
	str r0, [r3, #0]
	ldrb r0, [r2, #1]
	ldrb r1, [r2, #2]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r2, #3]
	orr r0, r0, r1
	lsl r0, r0, #14
	lsr r0, r0, #18
	str r0, [r3, #4]
	ldrb r0, [r2, #3]
	ldrb r1, [r2, #4]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r2, #5]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #18
	str r0, [r3, #8]
	ldrb r0, [r2, #5]
	ldrb r1, [r2, #6]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r2, #7]
	orr r0, r0, r1
	lsl r0, r0, #10
	lsr r0, r0, #18
	str r0, [r3, #12]
	add r2, r2, #7
	add r3, r3, #16
	subs r12, r12, #1
	bne 20b
	mov r7, #0
	mov r11, #0
21:
	add r0, r4, r7, lsl #2
	ldr r6, [r0, #1728]
	mov r12, #0
	str r12, [r8, #0]
	str r12, [r8, #4]
	str r12, [r8, #8]
	str r12, [r8, #12]
	str r12, [r8, #16]
	str r12, [r8, #20]
	str r12, [r8, #24]
	str r12, [r8, #28]
	str r12, [r8, #32]
	str r12, [r8, #36]
	str r12, [r8, #40]
	str r12, [r8, #44]
	str r12, [r8, #48]
	str r12, [r8, #52]
	str r12, [r8, #56]
	str r12, [r8, #60]
	str r12, [r8, #64]
	str r12, [r8, #68]
	str r12, [r8, #72]
	str r12, [r8, #76]
	str r12, [r8, #80]
	str r12, [r8, #84]
	str r12, [r8, #88]
	str r12, [r8, #92]
	str r12, [r8, #96]
	str r12, [r8, #100]
	str r12, [r8, #104]
	str r12, [r8, #108]
	str r12, [r8, #112]
	str r12, [r8, #116]
	str r12, [r8, #120]
	str r12, [r8, #124]
	str r12, [r8, #128]
	str r12, [r8, #132]
	str r12, [r8, #136]
	str r12, [r8, #140]
	str r12, [r8, #144]
	str r12, [r8, #148]
	str r12, [r8, #152]
	str r12, [r8, #156]
	str r12, [r8, #160]
	str r12, [r8, #164]
	str r12, [r8, #168]
	str r12, [r8, #172]
	str r12, [r8, #176]
	str r12, [r8, #180]
	str r12, [r8, #184]
	str r12, [r8, #188]
	str r12, [r8, #192]
	str r12, [r8, #196]
	str r12, [r8, #200]
	str r12, [r8, #204]
	str r12, [r8, #208]
	str r12, [r8, #212]
	str r12, [r8, #216]
	str r12, [r8, #220]
	str r12, [r8, #224]
	str r12, [r8, #228]
	str r12, [r8, #232]
	str r12, [r8, #236]
	str r12, [r8, #240]
	str r12, [r8, #244]
	str r12, [r8, #248]
	str r12, [r8, #252]
	str r12, [r8, #256]
	str r12, [r8, #260]
	str r12, [r8, #264]
	str r12, [r8, #268]
	str r12, [r8, #272]
	str r12, [r8, #276]
	str r12, [r8, #280]
	str r12, [r8, #284]
	str r12, [r8, #288]
	str r12, [r8, #292]
	str r12, [r8, #296]
	str r12, [r8, #300]
	str r12, [r8, #304]
	str r12, [r8, #308]
	str r12, [r8, #312]
	str r12, [r8, #316]
	str r12, [r8, #320]
	str r12, [r8, #324]
	str r12, [r8, #328]
	str r12, [r8, #332]
	str r12, [r8, #336]
	str r12, [r8, #340]
	str r12, [r8, #344]
	str r12, [r8, #348]
	str r12, [r8, #352]
	str r12, [r8, #356]
	str r12, [r8, #360]
	str r12, [r8, #364]
	str r12, [r8, #368]
	str r12, [r8, #372]
	str r12, [r8, #376]
	str r12, [r8, #380]
	str r12, [r8, #384]
	str r12, [r8, #388]
	str r12, [r8, #392]
	str r12, [r8, #396]
	str r12, [r8, #400]
	str r12, [r8, #404]
	str r12, [r8, #408]
	str r12, [r8, #412]
	str r12, [r8, #416]
	str r12, [r8, #420]
	str r12, [r8, #424]
	str r12, [r8, #428]
	str r12, [r8, #432]
	str r12, [r8, #436]
	str r12, [r8, #440]
	str r12, [r8, #444]
	str r12, [r8, #448]
	str r12, [r8, #452]
	str r12, [r8, #456]
	str r12, [r8, #460]
	str r12, [r8, #464]
	str r12, [r8, #468]
	str r12, [r8, #472]
	str r12, [r8, #476]
	mov r9, #0
22:
	mov r10, #0
23:
	add r0, r11, r9
	add r0, r0, r10
	mov r12, #100663296
	str r12, [r4, #2800]
	rev r12, r5
	str r12, [r4, #2804]
	mov r12, #0
	str r12, [r4, #2808]
	add r1, r0, #0
	rev r12, r1
	str r12, [r4, #2812]
	ldr r12, [r4, #1344]
	str r12, [r4, #2816]
	ldr r12, [r4, #1348]
	str r12, [r4, #2820]
	ldr r12, [r4, #1352]
	str r12, [r4, #2824]
	ldr r12, [r4, #1356]
	str r12, [r4, #2828]
	ldr r12, [r4, #1360]
	str r12, [r4, #2832]
	ldr r12, [r4, #1364]
	str r12, [r4, #2836]
	ldr r12, [r4, #1368]
	str r12, [r4, #2840]
	ldr r12, [r4, #1372]
	str r12, [r4, #2844]
	mov r12, #100663296
	str r12, [r4, #2928]
	rev r12, r5
	str r12, [r4, #2932]
	mov r12, #0
	str r12, [r4, #2936]
	add r1, r0, #1
	rev r12, r1
	str r12, [r4, #2940]
	ldr r12, [r4, #1344]
	str r12, [r4, #2944]
	ldr r12, [r4, #1348]
	str r12, [r4, #2948]
	ldr r12, [r4, #1352]
	str r12, [r4, #2952]
	ldr r12, [r4, #1356]
	str r12, [r4, #2956]
	ldr r12, [r4, #1360]
	str r12, [r4, #2960]
	ldr r12, [r4, #1364]
	str r12, [r4, #2964]
	ldr r12, [r4, #1368]
	str r12, [r4, #2968]
	ldr r12, [r4, #1372]
	str r12, [r4, #2972]
	mov r12, #100663296
	str r12, [r4, #3056]
	rev r12, r5
	str r12, [r4, #3060]
	mov r12, #0
	str r12, [r4, #3064]
	add r1, r0, #2
	rev r12, r1
	str r12, [r4, #3068]
	ldr r12, [r4, #1344]
	str r12, [r4, #3072]
	ldr r12, [r4, #1348]
	str r12, [r4, #3076]
	ldr r12, [r4, #1352]
	str r12, [r4, #3080]
	ldr r12, [r4, #1356]
	str r12, [r4, #3084]
	ldr r12, [r4, #1360]
	str r12, [r4, #3088]
	ldr r12, [r4, #1364]
	str r12, [r4, #3092]
	ldr r12, [r4, #1368]
	str r12, [r4, #3096]
	ldr r12, [r4, #1372]
	str r12, [r4, #3100]
	mov r12, #100663296
	str r12, [r4, #3184]
	rev r12, r5
	str r12, [r4, #3188]
	mov r12, #0
	str r12, [r4, #3192]
	add r1, r0, #3
	rev r12, r1
	str r12, [r4, #3196]
	ldr r12, [r4, #1344]
	str r12, [r4, #3200]
	ldr r12, [r4, #1348]
	str r12, [r4, #3204]
	ldr r12, [r4, #1352]
	str r12, [r4, #3208]
	ldr r12, [r4, #1356]
	str r12, [r4, #3212]
	ldr r12, [r4, #1360]
	str r12, [r4, #3216]
	ldr r12, [r4, #1364]
	str r12, [r4, #3220]
	ldr r12, [r4, #1368]
	str r12, [r4, #3224]
	ldr r12, [r4, #1372]
	str r12, [r4, #3228]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #96
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n32}
	add r1, r9, r10
	add r2, r1, #0
	eor r2, r2, r6
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r4, #2816]
	and r3, r3, r2
	ldr r12, [r8, #0]
	eor r12, r12, r3
	str r12, [r8, #0]
	ldr r3, [r4, #2820]
	and r3, r3, r2
	ldr r12, [r8, #4]
	eor r12, r12, r3
	str r12, [r8, #4]
	ldr r3, [r4, #2824]
	and r3, r3, r2
	ldr r12, [r8, #8]
	eor r12, r12, r3
	str r12, [r8, #8]
	ldr r3, [r4, #2828]
	and r3, r3, r2
	ldr r12, [r8, #12]
	eor r12, r12, r3
	str r12, [r8, #12]
	ldr r3, [r4, #2832]
	and r3, r3, r2
	ldr r12, [r8, #16]
	eor r12, r12, r3
	str r12, [r8, #16]
	ldr r3, [r4, #2836]
	and r3, r3, r2
	ldr r12, [r8, #20]
	eor r12, r12, r3
	str r12, [r8, #20]
	ldr r3, [r4, #2840]
	and r3, r3, r2
	ldr r12, [r8, #24]
	eor r12, r12, r3
	str r12, [r8, #24]
	ldr r3, [r4, #2844]
	and r3, r3, r2
	ldr r12, [r8, #28]
	eor r12, r12, r3
	str r12, [r8, #28]
	add r2, r1, #1
	eor r2, r2, r6
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r4, #2944]
	and r3, r3, r2
	ldr r12, [r8, #0]
	eor r12, r12, r3
	str r12, [r8, #0]
	ldr r3, [r4, #2948]
	and r3, r3, r2
	ldr r12, [r8, #4]
	eor r12, r12, r3
	str r12, [r8, #4]
	ldr r3, [r4, #2952]
	and r3, r3, r2
	ldr r12, [r8, #8]
	eor r12, r12, r3
	str r12, [r8, #8]
	ldr r3, [r4, #2956]
	and r3, r3, r2
	ldr r12, [r8, #12]
	eor r12, r12, r3
	str r12, [r8, #12]
	ldr r3, [r4, #2960]
	and r3, r3, r2
	ldr r12, [r8, #16]
	eor r12, r12, r3
	str r12, [r8, #16]
	ldr r3, [r4, #2964]
	and r3, r3, r2
	ldr r12, [r8, #20]
	eor r12, r12, r3
	str r12, [r8, #20]
	ldr r3, [r4, #2968]
	and r3, r3, r2
	ldr r12, [r8, #24]
	eor r12, r12, r3
	str r12, [r8, #24]
	ldr r3, [r4, #2972]
	and r3, r3, r2
	ldr r12, [r8, #28]
	eor r12, r12, r3
	str r12, [r8, #28]
	add r2, r1, #2
	eor r2, r2, r6
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r4, #3072]
	and r3, r3, r2
	ldr r12, [r8, #0]
	eor r12, r12, r3
	str r12, [r8, #0]
	ldr r3, [r4, #3076]
	and r3, r3, r2
	ldr r12, [r8, #4]
	eor r12, r12, r3
	str r12, [r8, #4]
	ldr r3, [r4, #3080]
	and r3, r3, r2
	ldr r12, [r8, #8]
	eor r12, r12, r3
	str r12, [r8, #8]
	ldr r3, [r4, #3084]
	and r3, r3, r2
	ldr r12, [r8, #12]
	eor r12, r12, r3
	str r12, [r8, #12]
	ldr r3, [r4, #3088]
	and r3, r3, r2
	ldr r12, [r8, #16]
	eor r12, r12, r3
	str r12, [r8, #16]
	ldr r3, [r4, #3092]
	and r3, r3, r2
	ldr r12, [r8, #20]
	eor r12, r12, r3
	str r12, [r8, #20]
	ldr r3, [r4, #3096]
	and r3, r3, r2
	ldr r12, [r8, #24]
	eor r12, r12, r3
	str r12, [r8, #24]
	ldr r3, [r4, #3100]
	and r3, r3, r2
	ldr r12, [r8, #28]
	eor r12, r12, r3
	str r12, [r8, #28]
	add r2, r1, #3
	eor r2, r2, r6
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r4, #3200]
	and r3, r3, r2
	ldr r12, [r8, #0]
	eor r12, r12, r3
	str r12, [r8, #0]
	ldr r3, [r4, #3204]
	and r3, r3, r2
	ldr r12, [r8, #4]
	eor r12, r12, r3
	str r12, [r8, #4]
	ldr r3, [r4, #3208]
	and r3, r3, r2
	ldr r12, [r8, #8]
	eor r12, r12, r3
	str r12, [r8, #8]
	ldr r3, [r4, #3212]
	and r3, r3, r2
	ldr r12, [r8, #12]
	eor r12, r12, r3
	str r12, [r8, #12]
	ldr r3, [r4, #3216]
	and r3, r3, r2
	ldr r12, [r8, #16]
	eor r12, r12, r3
	str r12, [r8, #16]
	ldr r3, [r4, #3220]
	and r3, r3, r2
	ldr r12, [r8, #20]
	eor r12, r12, r3
	str r12, [r8, #20]
	ldr r3, [r4, #3224]
	and r3, r3, r2
	ldr r12, [r8, #24]
	eor r12, r12, r3
	str r12, [r8, #24]
	ldr r3, [r4, #3228]
	and r3, r3, r2
	ldr r12, [r8, #28]
	eor r12, r12, r3
	str r12, [r8, #28]
	mov r12, #50331648
	str r12, [r4, #2800]
	mov r12, #50331648
	str r12, [r4, #2928]
	mov r12, #50331648
	str r12, [r4, #3056]
	mov r12, #50331648
	str r12, [r4, #3184]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #96
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n32}
	mov r0, r10
	lsl r0, r0, #5
	add r0, r0, r4
	add r0, r0, #12096
	ldr r12, [r4, #2816]
	str r12, [r0, #0]
	ldr r12, [r4, #2820]
	str r12, [r0, #4]
	ldr r12, [r4, #2824]
	str r12, [r0, #8]
	ldr r12, [r4, #2828]
	str r12, [r0, #12]
	ldr r12, [r4, #2832]
	str r12, [r0, #16]
	ldr r12, [r4, #2836]
	str r12, [r0, #20]
	ldr r12, [r4, #2840]
	str r12, [r0, #24]
	ldr r12, [r4, #2844]
	str r12, [r0, #28]
	ldr r12, [r4, #2944]
	str r12, [r0, #32]
	ldr r12, [r4, #2948]
	str r12, [r0, #36]
	ldr r12, [r4, #2952]
	str r12, [r0, #40]
	ldr r12, [r4, #2956]
	str r12, [r0, #44]
	ldr r12, [r4, #2960]
	str r12, [r0, #48]
	ldr r12, [r4, #2964]
	str r12, [r0, #52]
	ldr r12, [r4, #2968]
	str r12, [r0, #56]
	ldr r12, [r4, #2972]
	str r12, [r0, #60]
	ldr r12, [r4, #3072]
	str r12, [r0, #64]
	ldr r12, [r4, #3076]
	str r12, [r0, #68]
	ldr r12, [r4, #3080]
	str r12, [r0, #72]
	ldr r12, [r4, #3084]
	str r12, [r0, #76]
	ldr r12, [r4, #3088]
	str r12, [r0, #80]
	ldr r12, [r4, #3092]
	str r12, [r0, #84]
	ldr r12, [r4, #3096]
	str r12, [r0, #88]
	ldr r12, [r4, #3100]
	str r12, [r0, #92]
	ldr r12, [r4, #3200]
	str r12, [r0, #96]
	ldr r12, [r4, #3204]
	str r12, [r0, #100]
	ldr r12, [r4, #3208]
	str r12, [r0, #104]
	ldr r12, [r4, #3212]
	str r12, [r0, #108]
	ldr r12, [r4, #3216]
	str r12, [r0, #112]
	ldr r12, [r4, #3220]
	str r12, [r0, #116]
	ldr r12, [r4, #3224]
	str r12, [r0, #120]
	ldr r12, [r4, #3228]
	str r12, [r0, #124]
	add r10, r10, #4
	subs r1, r10, #512
	bne 23b
	add r3, r8, #32
	add r0, r11, r9
	str r9, [r4, #1256]
	str r0, [r4, #1260]
	mov r12, #3
	str r12, [r4, #1264]
	str r5, [r4, #1268]
	str r6, [r4, #1272]
	mov r0, r4
	mov r1, #512
	mov r2, #0
	bl {vg_slhdsa_shake_levels_n32}
	lsr r0, r9, #9
	lsl r0, r0, #5
	add r0, r0, r4
	movw r1, #28736
	add r0, r0, r1
	add r1, r4, #12096
	ldr r12, [r1, #0]
	str r12, [r0, #0]
	ldr r12, [r1, #4]
	str r12, [r0, #4]
	ldr r12, [r1, #8]
	str r12, [r0, #8]
	ldr r12, [r1, #12]
	str r12, [r0, #12]
	ldr r12, [r1, #16]
	str r12, [r0, #16]
	ldr r12, [r1, #20]
	str r12, [r0, #20]
	ldr r12, [r1, #24]
	str r12, [r0, #24]
	ldr r12, [r1, #28]
	str r12, [r0, #28]
	add r9, r9, #512
	subs r0, r9, #16384
	bne 22b
	movw r0, #28736
	add r0, r4, r0
	add r1, r4, #12096
	mov r3, #256
24:
	ldr r12, [r0, #0]
	str r12, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r3, r3, #1
	bne 24b
	mov r3, r8
	add r3, r3, #320
	mov r12, #0
	str r12, [r4, #1256]
	str r11, [r4, #1260]
	mov r12, #3
	str r12, [r4, #1264]
	str r5, [r4, #1268]
	str r6, [r4, #1272]
	mov r0, r4
	mov r1, #32
	mov r2, #9
	bl {vg_slhdsa_shake_levels_n32}
	mov r0, r7
	lsl r0, r0, #5
	add r0, r0, r4
	add r0, r0, #3328
	add r1, r4, #12096
	ldr r12, [r1, #0]
	str r12, [r0, #0]
	ldr r12, [r1, #4]
	str r12, [r0, #4]
	ldr r12, [r1, #8]
	str r12, [r0, #8]
	ldr r12, [r1, #12]
	str r12, [r0, #12]
	ldr r12, [r1, #16]
	str r12, [r0, #16]
	ldr r12, [r1, #20]
	str r12, [r0, #20]
	ldr r12, [r1, #24]
	str r12, [r0, #24]
	ldr r12, [r1, #28]
	str r12, [r0, #28]
	add r8, r8, #480
	add r11, r11, #16384
	add r7, r7, #1
	cmp r7, #22
	bne 21b
	add r1, r4, #3264
	mov r12, #67108864
	str r12, [r1, #48]
	rev r12, r5
	str r12, [r1, #52]
	mov r12, #0
	str r12, [r1, #56]
	mov r12, #0
	str r12, [r1, #60]
	add r0, r4, #3264
	mov r1, #2208
	mov r2, #768
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n32}
	add r0, r4, #3328
	ldr r12, [r0, #0]
	str r12, [r4, #1664]
	ldr r12, [r0, #4]
	str r12, [r4, #1668]
	ldr r12, [r0, #8]
	str r12, [r4, #1672]
	ldr r12, [r0, #12]
	str r12, [r4, #1676]
	ldr r12, [r0, #16]
	str r12, [r4, #1680]
	ldr r12, [r0, #20]
	str r12, [r4, #1684]
	ldr r12, [r0, #24]
	str r12, [r4, #1688]
	ldr r12, [r0, #28]
	str r12, [r4, #1692]
	ldr r5, [r4, #1156]
	ldr r6, [r4, #1160]
	ldr r7, [r4, #1164]
	ldr r8, [r4, #1168]
	ldr r9, [r4, #1172]
	ldr r10, [r4, #1176]
	ldr r11, [r4, #1180]
	ldr lr, [r4, #1184]
	ldr r4, [r4, #1152]
	bx lr
	.p2align 6
