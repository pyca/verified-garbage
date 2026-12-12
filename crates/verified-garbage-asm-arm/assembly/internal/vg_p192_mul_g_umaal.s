// The functions of `src/internal/vg_p192_mul_g_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_mul_g_umaal:
	mov r12, r0
	str r4, [r12, #1144]
	str r5, [r12, #1148]
	str r6, [r12, #1152]
	str r7, [r12, #1156]
	str r8, [r12, #1160]
	str r9, [r12, #1164]
	str r11, [r12, #1172]
	str lr, [r12, #1176]
	mov lr, r10
	movw r4, #55247
	movt r4, #19245
	str r4, [r12, #472]
	movw r4, #13902
	movt r4, #60308
	str r4, [r12, #476]
	movw r4, #1993
	movt r4, #26145
	str r4, [r12, #480]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #484]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #488]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #492]
	mov r6, #0
	ldr r4, [r12, #808]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #472]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #544]
	ldr r4, [r12, #812]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #476]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #548]
	ldr r4, [r12, #816]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #480]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #552]
	ldr r4, [r12, #820]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #484]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #556]
	ldr r4, [r12, #824]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #488]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #560]
	ldr r4, [r12, #828]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #492]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #564]
	mov r10, #0
	sub r10, r10, r6
	ldr r4, [r12, #808]
	ldr r5, [r12, #544]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #544]
	ldr r4, [r12, #812]
	ldr r5, [r12, #548]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #548]
	ldr r4, [r12, #816]
	ldr r5, [r12, #552]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #552]
	ldr r4, [r12, #820]
	ldr r5, [r12, #556]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #556]
	ldr r4, [r12, #824]
	ldr r5, [r12, #560]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #560]
	ldr r4, [r12, #828]
	ldr r5, [r12, #564]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #564]
	movw r4, #60391
	movt r4, #9622
	str r4, [r12, #472]
	movw r4, #6951
	movt r4, #62922
	str r4, [r12, #476]
	movw r4, #33764
	movt r4, #13072
	str r4, [r12, #480]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #484]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #488]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #492]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #496]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #500]
	mov r6, #0
	ldr r4, [r12, #472]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #544]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #760]
	ldr r4, [r12, #476]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #548]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #764]
	ldr r4, [r12, #480]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #552]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #768]
	ldr r4, [r12, #484]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #556]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #772]
	ldr r4, [r12, #488]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #560]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #776]
	ldr r4, [r12, #492]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #564]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #780]
	ldr r4, [r12, #496]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #784]
	ldr r4, [r12, #500]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #788]
	mov r11, #32
20:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #760]
	add r5, r12, r11, lsl #3
	and r7, r4, #1
	strb r7, [r5, #472]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #473]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #474]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #475]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #476]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #477]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #478]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #479]
	cmp r11, #0
	bne 20b
	ldr r4, [r12, #256]
	str r4, [r12, #3576]
	ldr r4, [r12, #260]
	str r4, [r12, #3580]
	ldr r4, [r12, #264]
	str r4, [r12, #3584]
	ldr r4, [r12, #268]
	str r4, [r12, #3588]
	ldr r4, [r12, #272]
	str r4, [r12, #3592]
	ldr r4, [r12, #276]
	str r4, [r12, #3596]
	ldr r4, [r12, #280]
	str r4, [r12, #3600]
	ldr r4, [r12, #284]
	str r4, [r12, #3604]
	ldr r4, [r12, #288]
	str r4, [r12, #3608]
	ldr r4, [r12, #292]
	str r4, [r12, #3612]
	ldr r4, [r12, #296]
	str r4, [r12, #3616]
	ldr r4, [r12, #300]
	str r4, [r12, #3620]
	ldr r4, [r12, #184]
	str r4, [r12, #3624]
	ldr r4, [r12, #188]
	str r4, [r12, #3628]
	ldr r4, [r12, #192]
	str r4, [r12, #3632]
	ldr r4, [r12, #196]
	str r4, [r12, #3636]
	ldr r4, [r12, #200]
	str r4, [r12, #3640]
	ldr r4, [r12, #204]
	str r4, [r12, #3644]
	ldr r4, [r12, #208]
	str r4, [r12, #3648]
	ldr r4, [r12, #212]
	str r4, [r12, #3652]
	ldr r4, [r12, #216]
	str r4, [r12, #3656]
	ldr r4, [r12, #220]
	str r4, [r12, #3660]
	ldr r4, [r12, #224]
	str r4, [r12, #3664]
	ldr r4, [r12, #228]
	str r4, [r12, #3668]
	ldr r4, [r12, #232]
	str r4, [r12, #3672]
	ldr r4, [r12, #236]
	str r4, [r12, #3676]
	ldr r4, [r12, #240]
	str r4, [r12, #3680]
	ldr r4, [r12, #244]
	str r4, [r12, #3684]
	ldr r4, [r12, #248]
	str r4, [r12, #3688]
	ldr r4, [r12, #252]
	str r4, [r12, #3692]
	movw r4, #15000
	movt r4, #42723
	str r4, [r12, #3672]
	movw r4, #58374
	movt r4, #25305
	str r4, [r12, #3676]
	movw r4, #27362
	movt r4, #6407
	str r4, [r12, #3680]
	movw r4, #52658
	movt r4, #29313
	str r4, [r12, #3684]
	movw r4, #45361
	movt r4, #22464
	str r4, [r12, #3688]
	movw r4, #61125
	movt r4, #29640
	str r4, [r12, #3692]
	mov r11, #4194304
	add r11, r11, #13
21:
	mov r4, #10
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	mov r9, #0
	add r9, r9, r9
	ldrb r5, [r4, #530]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #528]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #526]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #524]
	add r9, r9, r5
	ldrb r10, [r4, #532]
	sub r10, r10, #1
	lsr r10, r10, #28
	eor r9, r9, r10
	add r9, r9, #1
	movw r8, #:lower16:({VG_P192_HCOMB}
	movt r8, #:upper16:({VG_P192_HCOMB}
2:
	add r8, pc
3:
	movw r4, #39936
	movt r4, #0
	add r8, r8, r4
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3576]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3580]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3584]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3588]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3592]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3596]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3600]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3604]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3608]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3612]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3616]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3620]
	mov r7, #1
22:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3576]
	ldr r5, [r8, #0]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3576]
	ldr r4, [r12, #3580]
	ldr r5, [r8, #4]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3580]
	ldr r4, [r12, #3584]
	ldr r5, [r8, #8]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3584]
	ldr r4, [r12, #3588]
	ldr r5, [r8, #12]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3588]
	ldr r4, [r12, #3592]
	ldr r5, [r8, #16]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3592]
	ldr r4, [r12, #3596]
	ldr r5, [r8, #20]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3596]
	ldr r4, [r12, #3600]
	ldr r5, [r8, #24]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3600]
	ldr r4, [r12, #3604]
	ldr r5, [r8, #28]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3604]
	ldr r4, [r12, #3608]
	ldr r5, [r8, #32]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3608]
	ldr r4, [r12, #3612]
	ldr r5, [r8, #36]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3612]
	ldr r4, [r12, #3616]
	ldr r5, [r8, #40]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3616]
	ldr r4, [r12, #3620]
	ldr r5, [r8, #44]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3620]
	add r8, r8, #48
	add r7, r7, #1
	cmp r7, #17
	bne 22b
	movw r4, #1
	movt r4, #0
	str r4, [r12, #3624]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3628]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #3632]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3636]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3640]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3644]
	eor r10, r9, #0
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3600]
	ldr r5, [r12, #3624]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3600]
	ldr r4, [r12, #3604]
	ldr r5, [r12, #3628]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3604]
	ldr r4, [r12, #3608]
	ldr r5, [r12, #3632]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3608]
	ldr r4, [r12, #3612]
	ldr r5, [r12, #3636]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3612]
	ldr r4, [r12, #3616]
	ldr r5, [r12, #3640]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3616]
	ldr r4, [r12, #3620]
	ldr r5, [r12, #3644]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3620]
	ldr r4, [r12, #3624]
	ldr r5, [r12, #136]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3624]
	ldr r4, [r12, #3628]
	ldr r5, [r12, #140]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3628]
	ldr r4, [r12, #3632]
	ldr r5, [r12, #144]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3632]
	ldr r4, [r12, #3636]
	ldr r5, [r12, #148]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3636]
	ldr r4, [r12, #3640]
	ldr r5, [r12, #152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3640]
	ldr r4, [r12, #3644]
	ldr r5, [r12, #156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3644]
	mov r10, lr
	mov r0, r12
	movw r1, #760
	movw r2, #136
	movw r3, #3600
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r4, #10
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	ldrb r4, [r4, #532]
	sub r10, r4, #1
	ldr r4, [r12, #3600]
	ldr r5, [r12, #760]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3600]
	ldr r4, [r12, #3604]
	ldr r5, [r12, #764]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3604]
	ldr r4, [r12, #3608]
	ldr r5, [r12, #768]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3608]
	ldr r4, [r12, #3612]
	ldr r5, [r12, #772]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3612]
	ldr r4, [r12, #3616]
	ldr r5, [r12, #776]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3616]
	ldr r4, [r12, #3620]
	ldr r5, [r12, #780]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3620]
	mov r4, #4194304
	add r4, r4, #13
	cmp r11, r4
	beq 23f
	mov r10, lr
	mov r0, r12
	bl {vg_p192_point_zmadd_umaal}
	mov lr, r10
	b 24f
23:
	ldr r4, [r12, #3576]
	str r4, [r12, #3504]
	ldr r4, [r12, #3580]
	str r4, [r12, #3508]
	ldr r4, [r12, #3584]
	str r4, [r12, #3512]
	ldr r4, [r12, #3588]
	str r4, [r12, #3516]
	ldr r4, [r12, #3592]
	str r4, [r12, #3520]
	ldr r4, [r12, #3596]
	str r4, [r12, #3524]
	ldr r4, [r12, #3600]
	str r4, [r12, #3528]
	ldr r4, [r12, #3604]
	str r4, [r12, #3532]
	ldr r4, [r12, #3608]
	str r4, [r12, #3536]
	ldr r4, [r12, #3612]
	str r4, [r12, #3540]
	ldr r4, [r12, #3616]
	str r4, [r12, #3544]
	ldr r4, [r12, #3620]
	str r4, [r12, #3548]
	ldr r4, [r12, #3624]
	str r4, [r12, #3552]
	ldr r4, [r12, #3628]
	str r4, [r12, #3556]
	ldr r4, [r12, #3632]
	str r4, [r12, #3560]
	ldr r4, [r12, #3636]
	str r4, [r12, #3564]
	ldr r4, [r12, #3640]
	str r4, [r12, #3568]
	ldr r4, [r12, #3644]
	str r4, [r12, #3572]
	ldr r4, [r12, #3624]
	str r4, [r12, #3480]
	ldr r4, [r12, #3628]
	str r4, [r12, #3484]
	ldr r4, [r12, #3632]
	str r4, [r12, #3488]
	ldr r4, [r12, #3636]
	str r4, [r12, #3492]
	ldr r4, [r12, #3640]
	str r4, [r12, #3496]
	ldr r4, [r12, #3644]
	str r4, [r12, #3500]
24:
25:
	sub r11, r11, #1
	mov r4, #14
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	mov r9, #0
	add r9, r9, r9
	ldrb r5, [r4, #482]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #480]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #478]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #476]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #474]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #472]
	add r9, r9, r5
	ldrb r10, [r4, #484]
	sub r10, r10, #1
	lsr r10, r10, #26
	eor r9, r9, r10
	add r9, r9, #1
	movw r8, #:lower16:({VG_P192_HCOMB}
	movt r8, #:upper16:({VG_P192_HCOMB}
2:
	add r8, pc
3:
	mov r4, #3072
	mul r4, r4, r11
	add r8, r8, r4
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3576]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3580]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3584]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3588]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3592]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3596]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3600]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3604]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3608]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3612]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3616]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3620]
	mov r7, #1
26:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3576]
	ldr r5, [r8, #0]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3576]
	ldr r4, [r12, #3580]
	ldr r5, [r8, #4]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3580]
	ldr r4, [r12, #3584]
	ldr r5, [r8, #8]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3584]
	ldr r4, [r12, #3588]
	ldr r5, [r8, #12]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3588]
	ldr r4, [r12, #3592]
	ldr r5, [r8, #16]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3592]
	ldr r4, [r12, #3596]
	ldr r5, [r8, #20]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3596]
	ldr r4, [r12, #3600]
	ldr r5, [r8, #24]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3600]
	ldr r4, [r12, #3604]
	ldr r5, [r8, #28]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3604]
	ldr r4, [r12, #3608]
	ldr r5, [r8, #32]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3608]
	ldr r4, [r12, #3612]
	ldr r5, [r8, #36]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3612]
	ldr r4, [r12, #3616]
	ldr r5, [r8, #40]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3616]
	ldr r4, [r12, #3620]
	ldr r5, [r8, #44]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3620]
	add r8, r8, #48
	add r7, r7, #1
	cmp r7, #65
	bne 26b
	movw r4, #1
	movt r4, #0
	str r4, [r12, #3624]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3628]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #3632]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3636]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3640]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #3644]
	eor r10, r9, #0
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #3600]
	ldr r5, [r12, #3624]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3600]
	ldr r4, [r12, #3604]
	ldr r5, [r12, #3628]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3604]
	ldr r4, [r12, #3608]
	ldr r5, [r12, #3632]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3608]
	ldr r4, [r12, #3612]
	ldr r5, [r12, #3636]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3612]
	ldr r4, [r12, #3616]
	ldr r5, [r12, #3640]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3616]
	ldr r4, [r12, #3620]
	ldr r5, [r12, #3644]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3620]
	ldr r4, [r12, #3624]
	ldr r5, [r12, #136]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3624]
	ldr r4, [r12, #3628]
	ldr r5, [r12, #140]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3628]
	ldr r4, [r12, #3632]
	ldr r5, [r12, #144]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3632]
	ldr r4, [r12, #3636]
	ldr r5, [r12, #148]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3636]
	ldr r4, [r12, #3640]
	ldr r5, [r12, #152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3640]
	ldr r4, [r12, #3644]
	ldr r5, [r12, #156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3644]
	mov r10, lr
	mov r0, r12
	movw r1, #760
	movw r2, #136
	movw r3, #3600
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r4, #14
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	ldrb r4, [r4, #484]
	sub r10, r4, #1
	ldr r4, [r12, #3600]
	ldr r5, [r12, #760]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3600]
	ldr r4, [r12, #3604]
	ldr r5, [r12, #764]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3604]
	ldr r4, [r12, #3608]
	ldr r5, [r12, #768]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3608]
	ldr r4, [r12, #3612]
	ldr r5, [r12, #772]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3612]
	ldr r4, [r12, #3616]
	ldr r5, [r12, #776]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3616]
	ldr r4, [r12, #3620]
	ldr r5, [r12, #780]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #3620]
	mov r10, lr
	mov r0, r12
	bl {vg_p192_point_zmadd_umaal}
	mov lr, r10
	and r4, r11, #255
	cmp r4, #0
	bne 25b
	cmp r11, #0
	beq 27f
	mov r10, lr
	mov r0, r12
	bl {vg_p192_point_zdbl_umaal}
	mov lr, r10
	sub r11, r11, #4194304
	add r11, r11, #13
	cmp r11, #0
27:
	bne 21b
	mov r10, lr
	mov r0, r12
	bl {vg_p192_point_ztoh_umaal}
	mov lr, r10
	ldr r4, [r12, #3504]
	str r4, [r12, #400]
	ldr r4, [r12, #3508]
	str r4, [r12, #404]
	ldr r4, [r12, #3512]
	str r4, [r12, #408]
	ldr r4, [r12, #3516]
	str r4, [r12, #412]
	ldr r4, [r12, #3520]
	str r4, [r12, #416]
	ldr r4, [r12, #3524]
	str r4, [r12, #420]
	ldr r4, [r12, #3528]
	str r4, [r12, #424]
	ldr r4, [r12, #3532]
	str r4, [r12, #428]
	ldr r4, [r12, #3536]
	str r4, [r12, #432]
	ldr r4, [r12, #3540]
	str r4, [r12, #436]
	ldr r4, [r12, #3544]
	str r4, [r12, #440]
	ldr r4, [r12, #3548]
	str r4, [r12, #444]
	ldr r4, [r12, #3552]
	str r4, [r12, #448]
	ldr r4, [r12, #3556]
	str r4, [r12, #452]
	ldr r4, [r12, #3560]
	str r4, [r12, #456]
	ldr r4, [r12, #3564]
	str r4, [r12, #460]
	ldr r4, [r12, #3568]
	str r4, [r12, #464]
	ldr r4, [r12, #3572]
	str r4, [r12, #468]
	mov r5, #0
	movw r4, #4811
	movt r4, #0
	ldr r6, [r12, #808]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #812]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #816]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #820]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #824]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #0
	movt r4, #0
	ldr r6, [r12, #828]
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
	movw r4, #15100
	movt r4, #46290
	ldr r6, [r12, #808]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #51633
	movt r4, #5227
	ldr r6, [r12, #812]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #63542
	movt r4, #39390
	ldr r6, [r12, #816]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #820]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #824]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #828]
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
	movw r4, #5478
	movt r4, #46290
	ldr r6, [r12, #808]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #51633
	movt r4, #5227
	ldr r6, [r12, #812]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #63542
	movt r4, #39390
	ldr r6, [r12, #816]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #820]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #824]
	eor r6, r6, r4
	orr r5, r5, r6
	movw r4, #65535
	movt r4, #65535
	ldr r6, [r12, #828]
	eor r6, r6, r4
	orr r5, r5, r6
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r8, r5
	movw r4, #37026
	movt r4, #61197
	str r4, [r12, #568]
	movw r4, #36353
	movt r4, #9247
	str r4, [r12, #572]
	movw r4, #48738
	movt r4, #50407
	str r4, [r12, #576]
	movw r4, #13446
	movt r4, #696
	str r4, [r12, #580]
	movw r4, #9088
	movt r4, #49563
	str r4, [r12, #584]
	movw r4, #59699
	movt r4, #60679
	str r4, [r12, #588]
	movw r4, #28509
	movt r4, #4338
	str r4, [r12, #592]
	movw r4, #29182
	movt r4, #56288
	str r4, [r12, #596]
	movw r4, #16796
	movt r4, #15128
	str r4, [r12, #600]
	movw r4, #52089
	movt r4, #64839
	str r4, [r12, #604]
	movw r4, #56447
	movt r4, #15972
	str r4, [r12, #608]
	movw r4, #5836
	movt r4, #4856
	str r4, [r12, #612]
	mov r4, #0
	sub r10, r4, r8
	sub r10, r10, #1
	ldr r4, [r12, #568]
	ldr r5, [r12, #592]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #568]
	ldr r4, [r12, #572]
	ldr r5, [r12, #596]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #572]
	ldr r4, [r12, #576]
	ldr r5, [r12, #600]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #576]
	ldr r4, [r12, #580]
	ldr r5, [r12, #604]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #580]
	ldr r4, [r12, #584]
	ldr r5, [r12, #608]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #584]
	ldr r4, [r12, #588]
	ldr r5, [r12, #612]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #588]
	movw r4, #2497
	movt r4, #12543
	str r4, [r12, #544]
	movw r4, #54835
	movt r4, #5024
	str r4, [r12, #548]
	movw r4, #22142
	movt r4, #13372
	str r4, [r12, #552]
	movw r4, #1165
	movt r4, #57496
	str r4, [r12, #556]
	movw r4, #43545
	movt r4, #12004
	str r4, [r12, #560]
	movw r4, #5240
	movt r4, #2164
	str r4, [r12, #564]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #592]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #596]
	movw r4, #1
	movt r4, #0
	str r4, [r12, #600]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #604]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #608]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #612]
	and r5, r7, r8
	mov r4, #0
	sub r10, r4, r5
	sub r10, r10, #1
	ldr r4, [r12, #400]
	ldr r5, [r12, #544]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #400]
	ldr r4, [r12, #404]
	ldr r5, [r12, #548]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #404]
	ldr r4, [r12, #408]
	ldr r5, [r12, #552]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #408]
	ldr r4, [r12, #412]
	ldr r5, [r12, #556]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #412]
	ldr r4, [r12, #416]
	ldr r5, [r12, #560]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #416]
	ldr r4, [r12, #420]
	ldr r5, [r12, #564]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #420]
	ldr r4, [r12, #424]
	ldr r5, [r12, #568]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #424]
	ldr r4, [r12, #428]
	ldr r5, [r12, #572]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #428]
	ldr r4, [r12, #432]
	ldr r5, [r12, #576]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #432]
	ldr r4, [r12, #436]
	ldr r5, [r12, #580]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #436]
	ldr r4, [r12, #440]
	ldr r5, [r12, #584]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #440]
	ldr r4, [r12, #444]
	ldr r5, [r12, #588]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #444]
	ldr r4, [r12, #448]
	ldr r5, [r12, #592]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #448]
	ldr r4, [r12, #452]
	ldr r5, [r12, #596]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #452]
	ldr r4, [r12, #456]
	ldr r5, [r12, #600]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #456]
	ldr r4, [r12, #460]
	ldr r5, [r12, #604]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #460]
	ldr r4, [r12, #464]
	ldr r5, [r12, #608]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #464]
	ldr r4, [r12, #468]
	ldr r5, [r12, #612]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #468]
	ldr r5, [r12, #448]
	ldr r4, [r12, #452]
	orr r5, r5, r4
	ldr r4, [r12, #456]
	orr r5, r5, r4
	ldr r4, [r12, #460]
	orr r5, r5, r4
	ldr r4, [r12, #464]
	orr r5, r5, r4
	ldr r4, [r12, #468]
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
	ldr r4, [r12, #424]
	ldr r5, [r12, #592]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #424]
	ldr r4, [r12, #428]
	ldr r5, [r12, #596]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #428]
	ldr r4, [r12, #432]
	ldr r5, [r12, #600]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #432]
	ldr r4, [r12, #436]
	ldr r5, [r12, #604]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #436]
	ldr r4, [r12, #440]
	ldr r5, [r12, #608]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #440]
	ldr r4, [r12, #444]
	ldr r5, [r12, #612]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #444]
	mov r10, lr
	ldr r4, [r12, #1144]
	ldr r5, [r12, #1148]
	ldr r6, [r12, #1152]
	ldr r7, [r12, #1156]
	ldr r8, [r12, #1160]
	ldr r9, [r12, #1164]
	ldr r11, [r12, #1172]
	ldr lr, [r12, #1176]
	bx lr
	.p2align 5
