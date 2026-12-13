// The functions of `src/internal/vg_p256_mul_g_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_mul_g_umaal:
	mov r12, r0
	str r4, [r12, #1504]
	str r5, [r12, #1508]
	str r6, [r12, #1512]
	str r7, [r12, #1516]
	str r8, [r12, #1520]
	str r9, [r12, #1524]
	str r11, [r12, #1532]
	str lr, [r12, #1536]
	mov lr, r10
	movw r4, #55983
	movt r4, #924
	str r4, [r12, #608]
	movw r4, #13629
	movt r4, #3142
	str r4, [r12, #612]
	movw r4, #24955
	movt r4, #22760
	str r4, [r12, #616]
	movw r4, #1362
	movt r4, #17177
	str r4, [r12, #620]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #624]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #628]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #632]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #636]
	mov r6, #0
	ldr r4, [r12, #1056]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #608]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #704]
	ldr r4, [r12, #1060]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #612]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #708]
	ldr r4, [r12, #1064]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #616]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #712]
	ldr r4, [r12, #1068]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #620]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #716]
	ldr r4, [r12, #1072]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #624]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #720]
	ldr r4, [r12, #1076]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #628]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #724]
	ldr r4, [r12, #1080]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #632]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #728]
	ldr r4, [r12, #1084]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #636]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #732]
	mov r10, #0
	sub r10, r10, r6
	ldr r4, [r12, #1056]
	ldr r5, [r12, #704]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #704]
	ldr r4, [r12, #1060]
	ldr r5, [r12, #708]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #708]
	ldr r4, [r12, #1064]
	ldr r5, [r12, #712]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #712]
	ldr r4, [r12, #1068]
	ldr r5, [r12, #716]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #716]
	ldr r4, [r12, #1072]
	ldr r5, [r12, #720]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #720]
	ldr r4, [r12, #1076]
	ldr r5, [r12, #724]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #724]
	ldr r4, [r12, #1080]
	ldr r5, [r12, #728]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #728]
	ldr r4, [r12, #1084]
	ldr r5, [r12, #732]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #732]
	movw r4, #27991
	movt r4, #33230
	str r4, [r12, #608]
	movw r4, #6814
	movt r4, #34339
	str r4, [r12, #612]
	movw r4, #12477
	movt r4, #11380
	str r4, [r12, #616]
	movw r4, #33449
	movt r4, #8588
	str r4, [r12, #620]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #624]
	movw r4, #0
	movt r4, #32768
	str r4, [r12, #628]
	movw r4, #65535
	movt r4, #32767
	str r4, [r12, #632]
	movw r4, #0
	movt r4, #32768
	str r4, [r12, #636]
	movw r4, #7
	movt r4, #0
	str r4, [r12, #640]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #644]
	mov r6, #0
	ldr r4, [r12, #608]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #704]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #992]
	ldr r4, [r12, #612]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #708]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #996]
	ldr r4, [r12, #616]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #712]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1000]
	ldr r4, [r12, #620]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #716]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1004]
	ldr r4, [r12, #624]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #720]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1008]
	ldr r4, [r12, #628]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #724]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1012]
	ldr r4, [r12, #632]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #728]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1016]
	ldr r4, [r12, #636]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #732]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1020]
	ldr r4, [r12, #640]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #1024]
	ldr r4, [r12, #644]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #1028]
	mov r11, #40
20:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #992]
	add r5, r12, r11, lsl #3
	and r7, r4, #1
	strb r7, [r5, #608]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #609]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #610]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #611]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #612]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #613]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #614]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #615]
	cmp r11, #0
	bne 20b
	ldr r4, [r12, #320]
	str r4, [r12, #3424]
	ldr r4, [r12, #324]
	str r4, [r12, #3428]
	ldr r4, [r12, #328]
	str r4, [r12, #3432]
	ldr r4, [r12, #332]
	str r4, [r12, #3436]
	ldr r4, [r12, #336]
	str r4, [r12, #3440]
	ldr r4, [r12, #340]
	str r4, [r12, #3444]
	ldr r4, [r12, #344]
	str r4, [r12, #3448]
	ldr r4, [r12, #348]
	str r4, [r12, #3452]
	ldr r4, [r12, #352]
	str r4, [r12, #3456]
	ldr r4, [r12, #356]
	str r4, [r12, #3460]
	ldr r4, [r12, #360]
	str r4, [r12, #3464]
	ldr r4, [r12, #364]
	str r4, [r12, #3468]
	ldr r4, [r12, #368]
	str r4, [r12, #3472]
	ldr r4, [r12, #372]
	str r4, [r12, #3476]
	ldr r4, [r12, #376]
	str r4, [r12, #3480]
	ldr r4, [r12, #380]
	str r4, [r12, #3484]
	ldr r4, [r12, #224]
	str r4, [r12, #3488]
	ldr r4, [r12, #228]
	str r4, [r12, #3492]
	ldr r4, [r12, #232]
	str r4, [r12, #3496]
	ldr r4, [r12, #236]
	str r4, [r12, #3500]
	ldr r4, [r12, #240]
	str r4, [r12, #3504]
	ldr r4, [r12, #244]
	str r4, [r12, #3508]
	ldr r4, [r12, #248]
	str r4, [r12, #3512]
	ldr r4, [r12, #252]
	str r4, [r12, #3516]
	ldr r4, [r12, #256]
	str r4, [r12, #3520]
	ldr r4, [r12, #260]
	str r4, [r12, #3524]
	ldr r4, [r12, #264]
	str r4, [r12, #3528]
	ldr r4, [r12, #268]
	str r4, [r12, #3532]
	ldr r4, [r12, #272]
	str r4, [r12, #3536]
	ldr r4, [r12, #276]
	str r4, [r12, #3540]
	ldr r4, [r12, #280]
	str r4, [r12, #3544]
	ldr r4, [r12, #284]
	str r4, [r12, #3548]
	ldr r4, [r12, #288]
	str r4, [r12, #3552]
	ldr r4, [r12, #292]
	str r4, [r12, #3556]
	ldr r4, [r12, #296]
	str r4, [r12, #3560]
	ldr r4, [r12, #300]
	str r4, [r12, #3564]
	ldr r4, [r12, #304]
	str r4, [r12, #3568]
	ldr r4, [r12, #308]
	str r4, [r12, #3572]
	ldr r4, [r12, #312]
	str r4, [r12, #3576]
	ldr r4, [r12, #316]
	str r4, [r12, #3580]
	movw r4, #48607
	movt r4, #10692
	str r4, [r12, #3552]
	movw r4, #57186
	movt r4, #55452
	str r4, [r12, #3556]
	movw r4, #12432
	movt r4, #30852
	str r4, [r12, #3560]
	movw r4, #1485
	movt r4, #44272
	str r4, [r12, #3564]
	movw r4, #11990
	movt r4, #63265
	str r4, [r12, #3568]
	movw r4, #8363
	movt r4, #58786
	str r4, [r12, #3572]
	movw r4, #18484
	movt r4, #1159
	str r4, [r12, #3576]
	movw r4, #1565
	movt r4, #56368
	str r4, [r12, #3580]
	mov r11, #12582912
	add r11, r11, #13
21:
22:
	sub r11, r11, #1
	mov r4, #20
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	mov r9, #0
	add r9, r9, r9
	ldrb r5, [r4, #620]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #616]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #612]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #608]
	add r9, r9, r5
	ldrb r10, [r4, #624]
	sub r10, r10, #1
	lsr r10, r10, #28
	eor r9, r9, r10
	add r9, r9, #1
	movw r8, #:lower16:({VG_P256_HCOMB}
	movt r8, #:upper16:({VG_P256_HCOMB}
2:
	add r8, pc
3:
	mov r4, #1024
	mul r4, r4, r11
	add r8, r8, r4
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r4, #0
	mov r6, #0
	mov r7, #1
23:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	ldr r5, [r8, #0]
	mla r0, r5, r10, r0
	ldr r5, [r8, #4]
	mla r1, r5, r10, r1
	ldr r5, [r8, #8]
	mla r2, r5, r10, r2
	ldr r5, [r8, #12]
	mla r3, r5, r10, r3
	ldr r5, [r8, #16]
	mla r4, r5, r10, r4
	ldr r5, [r8, #20]
	mla r6, r5, r10, r6
	add r8, r8, #64
	add r7, r7, #1
	cmp r7, #17
	bne 23b
	sub r8, r8, #1024
	str r0, [r12, #3424]
	str r1, [r12, #3428]
	str r2, [r12, #3432]
	str r3, [r12, #3436]
	str r4, [r12, #3440]
	str r6, [r12, #3444]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r4, #0
	mov r6, #0
	mov r7, #1
24:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	ldr r5, [r8, #24]
	mla r0, r5, r10, r0
	ldr r5, [r8, #28]
	mla r1, r5, r10, r1
	ldr r5, [r8, #32]
	mla r2, r5, r10, r2
	ldr r5, [r8, #36]
	mla r3, r5, r10, r3
	ldr r5, [r8, #40]
	mla r4, r5, r10, r4
	ldr r5, [r8, #44]
	mla r6, r5, r10, r6
	add r8, r8, #64
	add r7, r7, #1
	cmp r7, #17
	bne 24b
	sub r8, r8, #1024
	str r0, [r12, #3448]
	str r1, [r12, #3452]
	str r2, [r12, #3456]
	str r3, [r12, #3460]
	str r4, [r12, #3464]
	str r6, [r12, #3468]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r7, #1
25:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	ldr r5, [r8, #48]
	mla r0, r5, r10, r0
	ldr r5, [r8, #52]
	mla r1, r5, r10, r1
	ldr r5, [r8, #56]
	mla r2, r5, r10, r2
	ldr r5, [r8, #60]
	mla r3, r5, r10, r3
	add r8, r8, #64
	add r7, r7, #1
	cmp r7, #17
	bne 25b
	sub r8, r8, #1024
	str r0, [r12, #3472]
	str r1, [r12, #3476]
	str r2, [r12, #3480]
	str r3, [r12, #3484]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #3488]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3492]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3496]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #3500]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #3504]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #3508]
	movw r4, #65534
	movt r4, #65535
	str r4, [r12, #3512]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3516]
	eor r10, r9, #0
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3456]
	ldr r5, [r12, #3488]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3456]
	ldr r4, [r12, #3460]
	ldr r5, [r12, #3492]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3460]
	ldr r4, [r12, #3464]
	ldr r5, [r12, #3496]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3464]
	ldr r4, [r12, #3468]
	ldr r5, [r12, #3500]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3468]
	ldr r4, [r12, #3472]
	ldr r5, [r12, #3504]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3472]
	ldr r4, [r12, #3476]
	ldr r5, [r12, #3508]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3476]
	ldr r4, [r12, #3480]
	ldr r5, [r12, #3512]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3480]
	ldr r4, [r12, #3484]
	ldr r5, [r12, #3516]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3484]
	ldr r4, [r12, #3488]
	ldr r5, [r12, #160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3488]
	ldr r4, [r12, #3492]
	ldr r5, [r12, #164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3492]
	ldr r4, [r12, #3496]
	ldr r5, [r12, #168]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3496]
	ldr r4, [r12, #3500]
	ldr r5, [r12, #172]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3500]
	ldr r4, [r12, #3504]
	ldr r5, [r12, #176]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3504]
	ldr r4, [r12, #3508]
	ldr r5, [r12, #180]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3508]
	ldr r4, [r12, #3512]
	ldr r5, [r12, #184]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3512]
	ldr r4, [r12, #3516]
	ldr r5, [r12, #188]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3516]
	mov r10, lr
	mov r0, r12
	movw r1, #992
	movw r2, #160
	movw r3, #3456
	bl {vg_p256_sub_mod_p_umaal}
	mov lr, r10
	mov r4, #20
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	ldrb r4, [r4, #624]
	sub r10, r4, #1
	ldr r4, [r12, #3456]
	ldr r5, [r12, #992]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3456]
	ldr r4, [r12, #3460]
	ldr r5, [r12, #996]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3460]
	ldr r4, [r12, #3464]
	ldr r5, [r12, #1000]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3464]
	ldr r4, [r12, #3468]
	ldr r5, [r12, #1004]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3468]
	ldr r4, [r12, #3472]
	ldr r5, [r12, #1008]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3472]
	ldr r4, [r12, #3476]
	ldr r5, [r12, #1012]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3476]
	ldr r4, [r12, #3480]
	ldr r5, [r12, #1016]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3480]
	ldr r4, [r12, #3484]
	ldr r5, [r12, #1020]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3484]
	mov r4, #12582912
	add r4, r4, #12
	cmp r11, r4
	beq 26f
	mov r10, lr
	mov r0, r12
	bl {vg_p256_point_zmadd_umaal}
	mov lr, r10
	b 27f
26:
	ldr r4, [r12, #3424]
	str r4, [r12, #3328]
	ldr r4, [r12, #3428]
	str r4, [r12, #3332]
	ldr r4, [r12, #3432]
	str r4, [r12, #3336]
	ldr r4, [r12, #3436]
	str r4, [r12, #3340]
	ldr r4, [r12, #3440]
	str r4, [r12, #3344]
	ldr r4, [r12, #3444]
	str r4, [r12, #3348]
	ldr r4, [r12, #3448]
	str r4, [r12, #3352]
	ldr r4, [r12, #3452]
	str r4, [r12, #3356]
	ldr r4, [r12, #3456]
	str r4, [r12, #3360]
	ldr r4, [r12, #3460]
	str r4, [r12, #3364]
	ldr r4, [r12, #3464]
	str r4, [r12, #3368]
	ldr r4, [r12, #3468]
	str r4, [r12, #3372]
	ldr r4, [r12, #3472]
	str r4, [r12, #3376]
	ldr r4, [r12, #3476]
	str r4, [r12, #3380]
	ldr r4, [r12, #3480]
	str r4, [r12, #3384]
	ldr r4, [r12, #3484]
	str r4, [r12, #3388]
	ldr r4, [r12, #3488]
	str r4, [r12, #3392]
	ldr r4, [r12, #3492]
	str r4, [r12, #3396]
	ldr r4, [r12, #3496]
	str r4, [r12, #3400]
	ldr r4, [r12, #3500]
	str r4, [r12, #3404]
	ldr r4, [r12, #3504]
	str r4, [r12, #3408]
	ldr r4, [r12, #3508]
	str r4, [r12, #3412]
	ldr r4, [r12, #3512]
	str r4, [r12, #3416]
	ldr r4, [r12, #3516]
	str r4, [r12, #3420]
	ldr r4, [r12, #3488]
	str r4, [r12, #3296]
	ldr r4, [r12, #3492]
	str r4, [r12, #3300]
	ldr r4, [r12, #3496]
	str r4, [r12, #3304]
	ldr r4, [r12, #3500]
	str r4, [r12, #3308]
	ldr r4, [r12, #3504]
	str r4, [r12, #3312]
	ldr r4, [r12, #3508]
	str r4, [r12, #3316]
	ldr r4, [r12, #3512]
	str r4, [r12, #3320]
	ldr r4, [r12, #3516]
	str r4, [r12, #3324]
27:
	and r4, r11, #255
	cmp r4, #0
	bne 22b
	cmp r11, #0
	beq 28f
	mov r10, lr
	mov r0, r12
	bl {vg_p256_point_zdbl_umaal}
	mov lr, r10
	sub r11, r11, #4194304
	add r11, r11, #13
	cmp r11, #0
28:
	bne 21b
	mov r10, lr
	mov r0, r12
	bl {vg_p256_point_ztoh_umaal}
	mov lr, r10
	ldr r4, [r12, #3328]
	str r4, [r12, #512]
	ldr r4, [r12, #3332]
	str r4, [r12, #516]
	ldr r4, [r12, #3336]
	str r4, [r12, #520]
	ldr r4, [r12, #3340]
	str r4, [r12, #524]
	ldr r4, [r12, #3344]
	str r4, [r12, #528]
	ldr r4, [r12, #3348]
	str r4, [r12, #532]
	ldr r4, [r12, #3352]
	str r4, [r12, #536]
	ldr r4, [r12, #3356]
	str r4, [r12, #540]
	ldr r4, [r12, #3360]
	str r4, [r12, #544]
	ldr r4, [r12, #3364]
	str r4, [r12, #548]
	ldr r4, [r12, #3368]
	str r4, [r12, #552]
	ldr r4, [r12, #3372]
	str r4, [r12, #556]
	ldr r4, [r12, #3376]
	str r4, [r12, #560]
	ldr r4, [r12, #3380]
	str r4, [r12, #564]
	ldr r4, [r12, #3384]
	str r4, [r12, #568]
	ldr r4, [r12, #3388]
	str r4, [r12, #572]
	ldr r4, [r12, #3392]
	str r4, [r12, #576]
	ldr r4, [r12, #3396]
	str r4, [r12, #580]
	ldr r4, [r12, #3400]
	str r4, [r12, #584]
	ldr r4, [r12, #3404]
	str r4, [r12, #588]
	ldr r4, [r12, #3408]
	str r4, [r12, #592]
	ldr r4, [r12, #3412]
	str r4, [r12, #596]
	ldr r4, [r12, #3416]
	str r4, [r12, #600]
	ldr r4, [r12, #3420]
	str r4, [r12, #604]
	mov r5, #0
	movw r4, #3823
	movt r4, #1
	ldr r6, [r12, #1056]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #1060]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #1064]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #1068]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #1072]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #1076]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #1080]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #1084]
	eor r6, r6, r4
	orr r5, r5, r6
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r7, r5
	mov r5, #0
	movw r4, #13376
	movt r4, #64612
	ldr r6, [r12, #1056]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #51906
	movt r4, #62393
	ldr r6, [r12, #1060]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #40580
	movt r4, #42775
	ldr r6, [r12, #1064]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #64173
	movt r4, #48358
	ldr r6, [r12, #1068]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #1072]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #1076]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #1080]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #1084]
	eor r6, r6, r4
	orr r5, r5, r6
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r7, r7, r5
	mov r5, #0
	movw r4, #5730
	movt r4, #64610
	ldr r6, [r12, #1056]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #51906
	movt r4, #62393
	ldr r6, [r12, #1060]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #40580
	movt r4, #42775
	ldr r6, [r12, #1064]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #64173
	movt r4, #48358
	ldr r6, [r12, #1068]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #1072]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #1076]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #1080]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #1084]
	eor r6, r6, r4
	orr r5, r5, r6
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r8, r5
	movw r4, #54809
	movt r4, #49544
	str r4, [r12, #736]
	movw r4, #7271
	movt r4, #46715
	str r4, [r12, #740]
	movw r4, #49218
	movt r4, #55858
	str r4, [r12, #744]
	movw r4, #18900
	movt r4, #62271
	str r4, [r12, #748]
	movw r4, #27367
	movt r4, #950
	str r4, [r12, #752]
	movw r4, #45771
	movt r4, #16924
	str r4, [r12, #756]
	movw r4, #16935
	movt r4, #53424
	str r4, [r12, #760]
	movw r4, #45869
	movt r4, #56868
	str r4, [r12, #764]
	movw r4, #10726
	movt r4, #15991
	str r4, [r12, #768]
	movw r4, #58264
	movt r4, #18820
	str r4, [r12, #772]
	movw r4, #16317
	movt r4, #9677
	str r4, [r12, #776]
	movw r4, #46636
	movt r4, #3264
	str r4, [r12, #780]
	movw r4, #38168
	movt r4, #64585
	str r4, [r12, #784]
	movw r4, #19764
	movt r4, #48611
	str r4, [r12, #788]
	movw r4, #48601
	movt r4, #12111
	str r4, [r12, #792]
	movw r4, #19665
	movt r4, #8667
	str r4, [r12, #796]
	mov r4, #0
	sub r10, r4, r8
	sub r10, r10, #1
	ldr r4, [r12, #736]
	ldr r5, [r12, #768]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #736]
	ldr r4, [r12, #740]
	ldr r5, [r12, #772]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #740]
	ldr r4, [r12, #744]
	ldr r5, [r12, #776]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #744]
	ldr r4, [r12, #748]
	ldr r5, [r12, #780]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #748]
	ldr r4, [r12, #752]
	ldr r5, [r12, #784]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #752]
	ldr r4, [r12, #756]
	ldr r5, [r12, #788]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #756]
	ldr r4, [r12, #760]
	ldr r5, [r12, #792]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #760]
	ldr r4, [r12, #764]
	ldr r5, [r12, #796]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #764]
	movw r4, #40287
	movt r4, #58447
	str r4, [r12, #704]
	movw r4, #30067
	movt r4, #21826
	str r4, [r12, #708]
	movw r4, #48811
	movt r4, #51928
	str r4, [r12, #712]
	movw r4, #25444
	movt r4, #65048
	str r4, [r12, #716]
	movw r4, #24799
	movt r4, #32388
	str r4, [r12, #720]
	movw r4, #3104
	movt r4, #64355
	str r4, [r12, #724]
	movw r4, #46830
	movt r4, #56752
	str r4, [r12, #728]
	movw r4, #56412
	movt r4, #3856
	str r4, [r12, #732]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #768]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #772]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #776]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #780]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #784]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #788]
	movw r4, #65534
	movt r4, #65535
	str r4, [r12, #792]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #796]
	and r5, r7, r8
	mov r4, #0
	sub r10, r4, r5
	sub r10, r10, #1
	ldr r4, [r12, #512]
	ldr r5, [r12, #704]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #512]
	ldr r4, [r12, #516]
	ldr r5, [r12, #708]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #516]
	ldr r4, [r12, #520]
	ldr r5, [r12, #712]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #520]
	ldr r4, [r12, #524]
	ldr r5, [r12, #716]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #524]
	ldr r4, [r12, #528]
	ldr r5, [r12, #720]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #528]
	ldr r4, [r12, #532]
	ldr r5, [r12, #724]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #532]
	ldr r4, [r12, #536]
	ldr r5, [r12, #728]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #536]
	ldr r4, [r12, #540]
	ldr r5, [r12, #732]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #540]
	ldr r4, [r12, #544]
	ldr r5, [r12, #736]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #544]
	ldr r4, [r12, #548]
	ldr r5, [r12, #740]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #548]
	ldr r4, [r12, #552]
	ldr r5, [r12, #744]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #552]
	ldr r4, [r12, #556]
	ldr r5, [r12, #748]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #556]
	ldr r4, [r12, #560]
	ldr r5, [r12, #752]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #560]
	ldr r4, [r12, #564]
	ldr r5, [r12, #756]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #564]
	ldr r4, [r12, #568]
	ldr r5, [r12, #760]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #568]
	ldr r4, [r12, #572]
	ldr r5, [r12, #764]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #572]
	ldr r4, [r12, #576]
	ldr r5, [r12, #768]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #576]
	ldr r4, [r12, #580]
	ldr r5, [r12, #772]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #580]
	ldr r4, [r12, #584]
	ldr r5, [r12, #776]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #584]
	ldr r4, [r12, #588]
	ldr r5, [r12, #780]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #588]
	ldr r4, [r12, #592]
	ldr r5, [r12, #784]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #592]
	ldr r4, [r12, #596]
	ldr r5, [r12, #788]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #596]
	ldr r4, [r12, #600]
	ldr r5, [r12, #792]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #600]
	ldr r4, [r12, #604]
	ldr r5, [r12, #796]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #604]
	ldr r5, [r12, #576]
	ldr r4, [r12, #580]
	orr r5, r5, r4
	ldr r4, [r12, #584]
	orr r5, r5, r4
	ldr r4, [r12, #588]
	orr r5, r5, r4
	ldr r4, [r12, #592]
	orr r5, r5, r4
	ldr r4, [r12, #596]
	orr r5, r5, r4
	ldr r4, [r12, #600]
	orr r5, r5, r4
	ldr r4, [r12, #604]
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
	ldr r4, [r12, #544]
	ldr r5, [r12, #768]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #544]
	ldr r4, [r12, #548]
	ldr r5, [r12, #772]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #548]
	ldr r4, [r12, #552]
	ldr r5, [r12, #776]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #552]
	ldr r4, [r12, #556]
	ldr r5, [r12, #780]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #556]
	ldr r4, [r12, #560]
	ldr r5, [r12, #784]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #560]
	ldr r4, [r12, #564]
	ldr r5, [r12, #788]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #564]
	ldr r4, [r12, #568]
	ldr r5, [r12, #792]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #568]
	ldr r4, [r12, #572]
	ldr r5, [r12, #796]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #572]
	mov r10, lr
	ldr r4, [r12, #1504]
	ldr r5, [r12, #1508]
	ldr r6, [r12, #1512]
	ldr r7, [r12, #1516]
	ldr r8, [r12, #1520]
	ldr r9, [r12, #1524]
	ldr r11, [r12, #1532]
	ldr lr, [r12, #1536]
	bx lr
	.p2align 6
