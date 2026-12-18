// The functions of `src/slhdsa_shake_256s.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_keygen:
	str r4, [r3, #1280]
	str r5, [r3, #1284]
	str r6, [r3, #1288]
	str r7, [r3, #1292]
	str r8, [r3, #1296]
	str r9, [r3, #1300]
	str r10, [r3, #1304]
	str r11, [r3, #1308]
	str lr, [r3, #1312]
	mov r4, r3
	mov r5, r1
	mov r6, r2
	ldr r12, [r0, #0]
	str r12, [r4, #1344]
	ldr r12, [r0, #4]
	str r12, [r4, #1348]
	ldr r12, [r0, #8]
	str r12, [r4, #1352]
	ldr r12, [r0, #12]
	str r12, [r4, #1356]
	ldr r12, [r0, #16]
	str r12, [r4, #1360]
	ldr r12, [r0, #20]
	str r12, [r4, #1364]
	ldr r12, [r0, #24]
	str r12, [r4, #1368]
	ldr r12, [r0, #28]
	str r12, [r4, #1372]
	ldr r12, [r0, #32]
	str r12, [r4, #1376]
	ldr r12, [r0, #36]
	str r12, [r4, #1380]
	ldr r12, [r0, #40]
	str r12, [r4, #1384]
	ldr r12, [r0, #44]
	str r12, [r4, #1388]
	ldr r12, [r0, #48]
	str r12, [r4, #1392]
	ldr r12, [r0, #52]
	str r12, [r4, #1396]
	ldr r12, [r0, #56]
	str r12, [r4, #1400]
	ldr r12, [r0, #60]
	str r12, [r4, #1404]
	ldr r12, [r0, #64]
	str r12, [r4, #1408]
	ldr r12, [r0, #68]
	str r12, [r4, #1412]
	ldr r12, [r0, #72]
	str r12, [r4, #1416]
	ldr r12, [r0, #76]
	str r12, [r4, #1420]
	ldr r12, [r0, #80]
	str r12, [r4, #1424]
	ldr r12, [r0, #84]
	str r12, [r4, #1428]
	ldr r12, [r0, #88]
	str r12, [r4, #1432]
	ldr r12, [r0, #92]
	str r12, [r4, #1436]
	ldr r12, [r4, #1408]
	str r12, [r4, #2752]
	ldr r12, [r4, #1412]
	str r12, [r4, #2756]
	ldr r12, [r4, #1416]
	str r12, [r4, #2760]
	ldr r12, [r4, #1420]
	str r12, [r4, #2764]
	ldr r12, [r4, #1424]
	str r12, [r4, #2768]
	ldr r12, [r4, #1428]
	str r12, [r4, #2772]
	ldr r12, [r4, #1432]
	str r12, [r4, #2776]
	ldr r12, [r4, #1436]
	str r12, [r4, #2780]
	add r0, r4, #3264
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r12, [r4, #1408]
	str r12, [r4, #2880]
	ldr r12, [r4, #1412]
	str r12, [r4, #2884]
	ldr r12, [r4, #1416]
	str r12, [r4, #2888]
	ldr r12, [r4, #1420]
	str r12, [r4, #2892]
	ldr r12, [r4, #1424]
	str r12, [r4, #2896]
	ldr r12, [r4, #1428]
	str r12, [r4, #2900]
	ldr r12, [r4, #1432]
	str r12, [r4, #2904]
	ldr r12, [r4, #1436]
	str r12, [r4, #2908]
	movw r0, #5472
	add r0, r4, r0
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r12, [r4, #1408]
	str r12, [r4, #3008]
	ldr r12, [r4, #1412]
	str r12, [r4, #3012]
	ldr r12, [r4, #1416]
	str r12, [r4, #3016]
	ldr r12, [r4, #1420]
	str r12, [r4, #3020]
	ldr r12, [r4, #1424]
	str r12, [r4, #3024]
	ldr r12, [r4, #1428]
	str r12, [r4, #3028]
	ldr r12, [r4, #1432]
	str r12, [r4, #3032]
	ldr r12, [r4, #1436]
	str r12, [r4, #3036]
	add r0, r4, #7680
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r12, [r4, #1408]
	str r12, [r4, #3136]
	ldr r12, [r4, #1412]
	str r12, [r4, #3140]
	ldr r12, [r4, #1416]
	str r12, [r4, #3144]
	ldr r12, [r4, #1420]
	str r12, [r4, #3148]
	ldr r12, [r4, #1424]
	str r12, [r4, #3152]
	ldr r12, [r4, #1428]
	str r12, [r4, #3156]
	ldr r12, [r4, #1432]
	str r12, [r4, #3160]
	ldr r12, [r4, #1436]
	str r12, [r4, #3164]
	movw r0, #9888
	add r0, r4, r0
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	mov r7, #7
	mov r8, #0
	rev r1, r7
	rev r2, r8
	rev r3, r8
	mov lr, #0
	str r1, [r4, #2784]
	str lr, [r4, #2788]
	str r2, [r4, #2792]
	str r3, [r4, #2796]
	add r0, r4, #3264
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #2912]
	str lr, [r4, #2916]
	str r2, [r4, #2920]
	str r3, [r4, #2924]
	movw r0, #5472
	add r0, r4, r0
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #3040]
	str lr, [r4, #3044]
	str r2, [r4, #3048]
	str r3, [r4, #3052]
	add r0, r4, #7680
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #3168]
	str lr, [r4, #3172]
	str r2, [r4, #3176]
	str r3, [r4, #3180]
	movw r0, #9888
	add r0, r4, r0
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	mov r0, r4
	mvn r1, #2147483648
	movw r2, #29760
	add r2, r4, r2
	bl {vg_slhdsa_shake_xmss_256s}
	ldr r12, [r4, #1664]
	str r12, [r4, #1440]
	ldr r12, [r4, #1668]
	str r12, [r4, #1444]
	ldr r12, [r4, #1672]
	str r12, [r4, #1448]
	ldr r12, [r4, #1676]
	str r12, [r4, #1452]
	ldr r12, [r4, #1680]
	str r12, [r4, #1456]
	ldr r12, [r4, #1684]
	str r12, [r4, #1460]
	ldr r12, [r4, #1688]
	str r12, [r4, #1464]
	ldr r12, [r4, #1692]
	str r12, [r4, #1468]
	ldr r12, [r4, #1344]
	str r12, [r5, #0]
	ldr r12, [r4, #1348]
	str r12, [r5, #4]
	ldr r12, [r4, #1352]
	str r12, [r5, #8]
	ldr r12, [r4, #1356]
	str r12, [r5, #12]
	ldr r12, [r4, #1360]
	str r12, [r5, #16]
	ldr r12, [r4, #1364]
	str r12, [r5, #20]
	ldr r12, [r4, #1368]
	str r12, [r5, #24]
	ldr r12, [r4, #1372]
	str r12, [r5, #28]
	ldr r12, [r4, #1376]
	str r12, [r5, #32]
	ldr r12, [r4, #1380]
	str r12, [r5, #36]
	ldr r12, [r4, #1384]
	str r12, [r5, #40]
	ldr r12, [r4, #1388]
	str r12, [r5, #44]
	ldr r12, [r4, #1392]
	str r12, [r5, #48]
	ldr r12, [r4, #1396]
	str r12, [r5, #52]
	ldr r12, [r4, #1400]
	str r12, [r5, #56]
	ldr r12, [r4, #1404]
	str r12, [r5, #60]
	ldr r12, [r4, #1408]
	str r12, [r5, #64]
	ldr r12, [r4, #1412]
	str r12, [r5, #68]
	ldr r12, [r4, #1416]
	str r12, [r5, #72]
	ldr r12, [r4, #1420]
	str r12, [r5, #76]
	ldr r12, [r4, #1424]
	str r12, [r5, #80]
	ldr r12, [r4, #1428]
	str r12, [r5, #84]
	ldr r12, [r4, #1432]
	str r12, [r5, #88]
	ldr r12, [r4, #1436]
	str r12, [r5, #92]
	ldr r12, [r4, #1440]
	str r12, [r5, #96]
	ldr r12, [r4, #1444]
	str r12, [r5, #100]
	ldr r12, [r4, #1448]
	str r12, [r5, #104]
	ldr r12, [r4, #1452]
	str r12, [r5, #108]
	ldr r12, [r4, #1456]
	str r12, [r5, #112]
	ldr r12, [r4, #1460]
	str r12, [r5, #116]
	ldr r12, [r4, #1464]
	str r12, [r5, #120]
	ldr r12, [r4, #1468]
	str r12, [r5, #124]
	ldr r12, [r4, #1408]
	str r12, [r6, #0]
	ldr r12, [r4, #1412]
	str r12, [r6, #4]
	ldr r12, [r4, #1416]
	str r12, [r6, #8]
	ldr r12, [r4, #1420]
	str r12, [r6, #12]
	ldr r12, [r4, #1424]
	str r12, [r6, #16]
	ldr r12, [r4, #1428]
	str r12, [r6, #20]
	ldr r12, [r4, #1432]
	str r12, [r6, #24]
	ldr r12, [r4, #1436]
	str r12, [r6, #28]
	ldr r12, [r4, #1440]
	str r12, [r6, #32]
	ldr r12, [r4, #1444]
	str r12, [r6, #36]
	ldr r12, [r4, #1448]
	str r12, [r6, #40]
	ldr r12, [r4, #1452]
	str r12, [r6, #44]
	ldr r12, [r4, #1456]
	str r12, [r6, #48]
	ldr r12, [r4, #1460]
	str r12, [r6, #52]
	ldr r12, [r4, #1464]
	str r12, [r6, #56]
	ldr r12, [r4, #1468]
	str r12, [r6, #60]
	ldr r5, [r4, #1284]
	ldr r6, [r4, #1288]
	ldr r7, [r4, #1292]
	ldr r8, [r4, #1296]
	ldr r9, [r4, #1300]
	ldr r10, [r4, #1304]
	ldr r11, [r4, #1308]
	ldr lr, [r4, #1312]
	ldr r4, [r4, #1280]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_slhdsa_shake_256s_sign:
	ldr r12, [sp, #0]
	lsr r12, r12, #8
	cmp r12, #0
	bne 20f
	ldr r12, [sp, #12]
	str r4, [r12, #1280]
	str r5, [r12, #1284]
	str r6, [r12, #1288]
	str r7, [r12, #1292]
	str r8, [r12, #1296]
	str r9, [r12, #1300]
	str r10, [r12, #1304]
	str r11, [r12, #1308]
	str lr, [r12, #1312]
	mov r4, r12
	mov r5, r1
	mov r6, r2
	mov r7, r3
	ldr r8, [sp, #0]
	ldr r9, [sp, #4]
	ldr r10, [sp, #8]
	mov r12, #0
	strb r12, [r4, #1328]
	strb r8, [r4, #1329]
	ldr r12, [r0, #0]
	str r12, [r4, #1344]
	ldr r12, [r0, #4]
	str r12, [r4, #1348]
	ldr r12, [r0, #8]
	str r12, [r4, #1352]
	ldr r12, [r0, #12]
	str r12, [r4, #1356]
	ldr r12, [r0, #16]
	str r12, [r4, #1360]
	ldr r12, [r0, #20]
	str r12, [r4, #1364]
	ldr r12, [r0, #24]
	str r12, [r4, #1368]
	ldr r12, [r0, #28]
	str r12, [r4, #1372]
	ldr r12, [r0, #32]
	str r12, [r4, #1376]
	ldr r12, [r0, #36]
	str r12, [r4, #1380]
	ldr r12, [r0, #40]
	str r12, [r4, #1384]
	ldr r12, [r0, #44]
	str r12, [r4, #1388]
	ldr r12, [r0, #48]
	str r12, [r4, #1392]
	ldr r12, [r0, #52]
	str r12, [r4, #1396]
	ldr r12, [r0, #56]
	str r12, [r4, #1400]
	ldr r12, [r0, #60]
	str r12, [r4, #1404]
	ldr r12, [r0, #64]
	str r12, [r4, #1408]
	ldr r12, [r0, #68]
	str r12, [r4, #1412]
	ldr r12, [r0, #72]
	str r12, [r4, #1416]
	ldr r12, [r0, #76]
	str r12, [r4, #1420]
	ldr r12, [r0, #80]
	str r12, [r4, #1424]
	ldr r12, [r0, #84]
	str r12, [r4, #1428]
	ldr r12, [r0, #88]
	str r12, [r4, #1432]
	ldr r12, [r0, #92]
	str r12, [r4, #1436]
	ldr r12, [r0, #96]
	str r12, [r4, #1440]
	ldr r12, [r0, #100]
	str r12, [r4, #1444]
	ldr r12, [r0, #104]
	str r12, [r4, #1448]
	ldr r12, [r0, #108]
	str r12, [r4, #1452]
	ldr r12, [r0, #112]
	str r12, [r4, #1456]
	ldr r12, [r0, #116]
	str r12, [r4, #1460]
	ldr r12, [r0, #120]
	str r12, [r4, #1464]
	ldr r12, [r0, #124]
	str r12, [r4, #1468]
	add r0, r4, #1888
	mov r12, #0
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	str r12, [r0, #20]
	str r12, [r0, #24]
	str r12, [r0, #28]
	str r12, [r0, #32]
	str r12, [r0, #36]
	str r12, [r0, #40]
	str r12, [r0, #44]
	str r12, [r0, #48]
	str r12, [r0, #52]
	str r12, [r0, #56]
	str r12, [r0, #60]
	str r12, [r0, #64]
	str r12, [r0, #68]
	str r12, [r0, #72]
	str r12, [r0, #76]
	str r12, [r0, #80]
	str r12, [r0, #84]
	str r12, [r0, #88]
	str r12, [r0, #92]
	str r12, [r0, #96]
	str r12, [r0, #100]
	str r12, [r0, #104]
	str r12, [r0, #108]
	str r12, [r0, #112]
	str r12, [r0, #116]
	str r12, [r0, #120]
	str r12, [r0, #124]
	str r12, [r0, #128]
	str r12, [r0, #132]
	str r12, [r0, #136]
	str r12, [r0, #140]
	str r12, [r0, #144]
	str r12, [r0, #148]
	str r12, [r0, #152]
	str r12, [r0, #156]
	str r12, [r0, #160]
	str r12, [r0, #164]
	str r12, [r0, #168]
	str r12, [r0, #172]
	str r12, [r0, #176]
	str r12, [r0, #180]
	str r12, [r0, #184]
	str r12, [r0, #188]
	str r12, [r0, #192]
	str r12, [r0, #196]
	mov r2, #0
	add r0, r4, #1888
	mov r1, #136
	add r3, r4, #1376
	mov r12, #32
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, #32
	add r0, r4, #1888
	mov r1, #136
	mov r3, r9
	mov r12, #32
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, #64
	add r0, r4, #1888
	mov r1, #136
	add r3, r4, #1328
	mov r12, #2
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	add r0, r4, #1888
	mov r1, #136
	mov r3, r7
	mov r12, r8
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	add r0, r4, #1888
	mov r1, #136
	mov r3, r5
	mov r12, r6
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	add r0, r4, #1888
	mov r1, #136
	mov r3, #31
	movw lr, #2088
	add lr, r4, lr
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	mov r2, #0
	add r0, r4, #1888
	mov r1, #136
	mov r3, r10
	mov r12, #32
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	add r0, r4, #1888
	mov r12, #0
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	str r12, [r0, #20]
	str r12, [r0, #24]
	str r12, [r0, #28]
	str r12, [r0, #32]
	str r12, [r0, #36]
	str r12, [r0, #40]
	str r12, [r0, #44]
	str r12, [r0, #48]
	str r12, [r0, #52]
	str r12, [r0, #56]
	str r12, [r0, #60]
	str r12, [r0, #64]
	str r12, [r0, #68]
	str r12, [r0, #72]
	str r12, [r0, #76]
	str r12, [r0, #80]
	str r12, [r0, #84]
	str r12, [r0, #88]
	str r12, [r0, #92]
	str r12, [r0, #96]
	str r12, [r0, #100]
	str r12, [r0, #104]
	str r12, [r0, #108]
	str r12, [r0, #112]
	str r12, [r0, #116]
	str r12, [r0, #120]
	str r12, [r0, #124]
	str r12, [r0, #128]
	str r12, [r0, #132]
	str r12, [r0, #136]
	str r12, [r0, #140]
	str r12, [r0, #144]
	str r12, [r0, #148]
	str r12, [r0, #152]
	str r12, [r0, #156]
	str r12, [r0, #160]
	str r12, [r0, #164]
	str r12, [r0, #168]
	str r12, [r0, #172]
	str r12, [r0, #176]
	str r12, [r0, #180]
	str r12, [r0, #184]
	str r12, [r0, #188]
	str r12, [r0, #192]
	str r12, [r0, #196]
	mov r2, #0
	add r0, r4, #1888
	mov r1, #136
	mov r3, r10
	mov r12, #32
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, #32
	add r0, r4, #1888
	mov r1, #136
	add r3, r4, #1408
	mov r12, #32
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, #64
	add r0, r4, #1888
	mov r1, #136
	add r3, r4, #1440
	mov r12, #32
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, #96
	add r0, r4, #1888
	mov r1, #136
	add r3, r4, #1328
	mov r12, #2
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	add r0, r4, #1888
	mov r1, #136
	mov r3, r7
	mov r12, r8
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	add r0, r4, #1888
	mov r1, #136
	mov r3, r5
	mov r12, r6
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	add r0, r4, #1888
	mov r1, #136
	mov r3, #31
	movw lr, #2088
	add lr, r4, lr
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	mov r2, #0
	add r0, r4, #1888
	mov r1, #136
	add r3, r4, #1472
	mov r12, #47
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	ldr r12, [r4, #1408]
	str r12, [r4, #2752]
	ldr r12, [r4, #1412]
	str r12, [r4, #2756]
	ldr r12, [r4, #1416]
	str r12, [r4, #2760]
	ldr r12, [r4, #1420]
	str r12, [r4, #2764]
	ldr r12, [r4, #1424]
	str r12, [r4, #2768]
	ldr r12, [r4, #1428]
	str r12, [r4, #2772]
	ldr r12, [r4, #1432]
	str r12, [r4, #2776]
	ldr r12, [r4, #1436]
	str r12, [r4, #2780]
	add r0, r4, #3264
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r12, [r4, #1408]
	str r12, [r4, #2880]
	ldr r12, [r4, #1412]
	str r12, [r4, #2884]
	ldr r12, [r4, #1416]
	str r12, [r4, #2888]
	ldr r12, [r4, #1420]
	str r12, [r4, #2892]
	ldr r12, [r4, #1424]
	str r12, [r4, #2896]
	ldr r12, [r4, #1428]
	str r12, [r4, #2900]
	ldr r12, [r4, #1432]
	str r12, [r4, #2904]
	ldr r12, [r4, #1436]
	str r12, [r4, #2908]
	movw r0, #5472
	add r0, r4, r0
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r12, [r4, #1408]
	str r12, [r4, #3008]
	ldr r12, [r4, #1412]
	str r12, [r4, #3012]
	ldr r12, [r4, #1416]
	str r12, [r4, #3016]
	ldr r12, [r4, #1420]
	str r12, [r4, #3020]
	ldr r12, [r4, #1424]
	str r12, [r4, #3024]
	ldr r12, [r4, #1428]
	str r12, [r4, #3028]
	ldr r12, [r4, #1432]
	str r12, [r4, #3032]
	ldr r12, [r4, #1436]
	str r12, [r4, #3036]
	add r0, r4, #7680
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r12, [r4, #1408]
	str r12, [r4, #3136]
	ldr r12, [r4, #1412]
	str r12, [r4, #3140]
	ldr r12, [r4, #1416]
	str r12, [r4, #3144]
	ldr r12, [r4, #1420]
	str r12, [r4, #3148]
	ldr r12, [r4, #1424]
	str r12, [r4, #3152]
	ldr r12, [r4, #1428]
	str r12, [r4, #3156]
	ldr r12, [r4, #1432]
	str r12, [r4, #3160]
	ldr r12, [r4, #1436]
	str r12, [r4, #3164]
	movw r0, #9888
	add r0, r4, r0
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r8, [r4, #1511]
	ldr r7, [r4, #1515]
	rev r8, r8
	rev r7, r7
	lsr r7, r7, #8
	orr r7, r7, r8, lsl #24
	lsr r8, r8, #8
	lsl r8, r8, #8
	lsr r8, r8, #8
	ldrb r9, [r4, #1518]
	lsl r9, r9, #24
	lsr r9, r9, #24
	mov r6, #0
	rev r1, r6
	rev r2, r8
	rev r3, r7
	mov lr, #0
	str r1, [r4, #2784]
	str lr, [r4, #2788]
	str r2, [r4, #2792]
	str r3, [r4, #2796]
	add r0, r4, #3264
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #2912]
	str lr, [r4, #2916]
	str r2, [r4, #2920]
	str r3, [r4, #2924]
	movw r0, #5472
	add r0, r4, r0
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #3040]
	str lr, [r4, #3044]
	str r2, [r4, #3048]
	str r3, [r4, #3052]
	add r0, r4, #7680
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #3168]
	str lr, [r4, #3172]
	str r2, [r4, #3176]
	str r3, [r4, #3180]
	movw r0, #9888
	add r0, r4, r0
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	mov r0, r4
	add r1, r10, #32
	mov r2, r9
	bl {vg_slhdsa_shake_fors_256s}
	mov r6, #0
	mov r5, r10
	movw r0, #10592
	add r5, r5, r0
22:
	rev r1, r6
	rev r2, r8
	rev r3, r7
	mov lr, #0
	str r1, [r4, #2784]
	str lr, [r4, #2788]
	str r2, [r4, #2792]
	str r3, [r4, #2796]
	add r0, r4, #3264
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #2912]
	str lr, [r4, #2916]
	str r2, [r4, #2920]
	str r3, [r4, #2924]
	movw r0, #5472
	add r0, r4, r0
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #3040]
	str lr, [r4, #3044]
	str r2, [r4, #3048]
	str r3, [r4, #3052]
	add r0, r4, #7680
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #3168]
	str lr, [r4, #3172]
	str r2, [r4, #3176]
	str r3, [r4, #3180]
	movw r0, #9888
	add r0, r4, r0
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	mov r0, r4
	mov r1, r9
	mov r2, r5
	bl {vg_slhdsa_shake_xmss_256s}
	add r5, r5, #2400
	lsl r9, r7, #24
	lsr r9, r9, #24
	lsr r7, r7, #8
	orr r7, r7, r8, lsl #24
	lsr r8, r8, #8
	add r6, r6, #1
	cmp r6, #8
	bne 22b
	ldr r5, [r4, #1284]
	ldr r6, [r4, #1288]
	ldr r7, [r4, #1292]
	ldr r8, [r4, #1296]
	ldr r9, [r4, #1300]
	ldr r10, [r4, #1304]
	ldr r11, [r4, #1308]
	ldr lr, [r4, #1312]
	ldr r4, [r4, #1280]
	mov r0, #1
	b 21f
20:
	mov r0, #2
21:
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #16
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_slhdsa_shake_256s_sign_deterministic:
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #16]
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	add lr, r0, #64
	str lr, [r12, #4]
	ldr lr, [sp, #28]
	str lr, [r12, #8]
	ldr lr, [sp, #32]
	str lr, [r12, #12]
	bl {vg_slhdsa_shake_256s_sign}
	ldr lr, [sp, #16]
	add sp, sp, #24
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	str r2, [r12, #32]
	str r2, [r12, #36]
	add sp, sp, #40
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_slhdsa_shake_256s_verify:
	ldr r12, [sp, #0]
	lsr r12, r12, #8
	cmp r12, #0
	bne 20f
	ldr r12, [sp, #8]
	sub r12, r12, #1120
	sub r12, r12, #28672
	cmp r12, #0
	bne 22f
	ldr r12, [sp, #12]
	str r4, [r12, #1280]
	str r5, [r12, #1284]
	str r6, [r12, #1288]
	str r7, [r12, #1292]
	str r8, [r12, #1296]
	str r9, [r12, #1300]
	str r10, [r12, #1304]
	str r11, [r12, #1308]
	str lr, [r12, #1312]
	mov r4, r12
	mov r5, r1
	mov r6, r2
	mov r7, r3
	ldr r8, [sp, #0]
	ldr r10, [sp, #4]
	mov r12, #0
	strb r12, [r4, #1328]
	strb r8, [r4, #1329]
	ldr r12, [r0, #0]
	str r12, [r4, #1408]
	ldr r12, [r0, #4]
	str r12, [r4, #1412]
	ldr r12, [r0, #8]
	str r12, [r4, #1416]
	ldr r12, [r0, #12]
	str r12, [r4, #1420]
	ldr r12, [r0, #16]
	str r12, [r4, #1424]
	ldr r12, [r0, #20]
	str r12, [r4, #1428]
	ldr r12, [r0, #24]
	str r12, [r4, #1432]
	ldr r12, [r0, #28]
	str r12, [r4, #1436]
	ldr r12, [r0, #32]
	str r12, [r4, #1440]
	ldr r12, [r0, #36]
	str r12, [r4, #1444]
	ldr r12, [r0, #40]
	str r12, [r4, #1448]
	ldr r12, [r0, #44]
	str r12, [r4, #1452]
	ldr r12, [r0, #48]
	str r12, [r4, #1456]
	ldr r12, [r0, #52]
	str r12, [r4, #1460]
	ldr r12, [r0, #56]
	str r12, [r4, #1464]
	ldr r12, [r0, #60]
	str r12, [r4, #1468]
	add r0, r4, #1888
	mov r12, #0
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	str r12, [r0, #20]
	str r12, [r0, #24]
	str r12, [r0, #28]
	str r12, [r0, #32]
	str r12, [r0, #36]
	str r12, [r0, #40]
	str r12, [r0, #44]
	str r12, [r0, #48]
	str r12, [r0, #52]
	str r12, [r0, #56]
	str r12, [r0, #60]
	str r12, [r0, #64]
	str r12, [r0, #68]
	str r12, [r0, #72]
	str r12, [r0, #76]
	str r12, [r0, #80]
	str r12, [r0, #84]
	str r12, [r0, #88]
	str r12, [r0, #92]
	str r12, [r0, #96]
	str r12, [r0, #100]
	str r12, [r0, #104]
	str r12, [r0, #108]
	str r12, [r0, #112]
	str r12, [r0, #116]
	str r12, [r0, #120]
	str r12, [r0, #124]
	str r12, [r0, #128]
	str r12, [r0, #132]
	str r12, [r0, #136]
	str r12, [r0, #140]
	str r12, [r0, #144]
	str r12, [r0, #148]
	str r12, [r0, #152]
	str r12, [r0, #156]
	str r12, [r0, #160]
	str r12, [r0, #164]
	str r12, [r0, #168]
	str r12, [r0, #172]
	str r12, [r0, #176]
	str r12, [r0, #180]
	str r12, [r0, #184]
	str r12, [r0, #188]
	str r12, [r0, #192]
	str r12, [r0, #196]
	mov r2, #0
	add r0, r4, #1888
	mov r1, #136
	mov r3, r10
	mov r12, #32
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, #32
	add r0, r4, #1888
	mov r1, #136
	add r3, r4, #1408
	mov r12, #32
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, #64
	add r0, r4, #1888
	mov r1, #136
	add r3, r4, #1440
	mov r12, #32
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, #96
	add r0, r4, #1888
	mov r1, #136
	add r3, r4, #1328
	mov r12, #2
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	add r0, r4, #1888
	mov r1, #136
	mov r3, r7
	mov r12, r8
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	add r0, r4, #1888
	mov r1, #136
	mov r3, r5
	mov r12, r6
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	add r0, r4, #1888
	mov r1, #136
	mov r3, #31
	movw lr, #2088
	add lr, r4, lr
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	mov r2, #0
	add r0, r4, #1888
	mov r1, #136
	add r3, r4, #1472
	mov r12, #47
	movw lr, #2088
	add lr, r4, lr
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	ldr r12, [r4, #1408]
	str r12, [r4, #2752]
	ldr r12, [r4, #1412]
	str r12, [r4, #2756]
	ldr r12, [r4, #1416]
	str r12, [r4, #2760]
	ldr r12, [r4, #1420]
	str r12, [r4, #2764]
	ldr r12, [r4, #1424]
	str r12, [r4, #2768]
	ldr r12, [r4, #1428]
	str r12, [r4, #2772]
	ldr r12, [r4, #1432]
	str r12, [r4, #2776]
	ldr r12, [r4, #1436]
	str r12, [r4, #2780]
	add r0, r4, #3264
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r12, [r4, #1408]
	str r12, [r4, #2880]
	ldr r12, [r4, #1412]
	str r12, [r4, #2884]
	ldr r12, [r4, #1416]
	str r12, [r4, #2888]
	ldr r12, [r4, #1420]
	str r12, [r4, #2892]
	ldr r12, [r4, #1424]
	str r12, [r4, #2896]
	ldr r12, [r4, #1428]
	str r12, [r4, #2900]
	ldr r12, [r4, #1432]
	str r12, [r4, #2904]
	ldr r12, [r4, #1436]
	str r12, [r4, #2908]
	movw r0, #5472
	add r0, r4, r0
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r12, [r4, #1408]
	str r12, [r4, #3008]
	ldr r12, [r4, #1412]
	str r12, [r4, #3012]
	ldr r12, [r4, #1416]
	str r12, [r4, #3016]
	ldr r12, [r4, #1420]
	str r12, [r4, #3020]
	ldr r12, [r4, #1424]
	str r12, [r4, #3024]
	ldr r12, [r4, #1428]
	str r12, [r4, #3028]
	ldr r12, [r4, #1432]
	str r12, [r4, #3032]
	ldr r12, [r4, #1436]
	str r12, [r4, #3036]
	add r0, r4, #7680
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r12, [r4, #1408]
	str r12, [r4, #3136]
	ldr r12, [r4, #1412]
	str r12, [r4, #3140]
	ldr r12, [r4, #1416]
	str r12, [r4, #3144]
	ldr r12, [r4, #1420]
	str r12, [r4, #3148]
	ldr r12, [r4, #1424]
	str r12, [r4, #3152]
	ldr r12, [r4, #1428]
	str r12, [r4, #3156]
	ldr r12, [r4, #1432]
	str r12, [r4, #3160]
	ldr r12, [r4, #1436]
	str r12, [r4, #3164]
	movw r0, #9888
	add r0, r4, r0
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1424]
	str r12, [r0, #16]
	ldr r12, [r4, #1428]
	str r12, [r0, #20]
	ldr r12, [r4, #1432]
	str r12, [r0, #24]
	ldr r12, [r4, #1436]
	str r12, [r0, #28]
	ldr r8, [r4, #1511]
	ldr r7, [r4, #1515]
	rev r8, r8
	rev r7, r7
	lsr r7, r7, #8
	orr r7, r7, r8, lsl #24
	lsr r8, r8, #8
	lsl r8, r8, #8
	lsr r8, r8, #8
	ldrb r9, [r4, #1518]
	lsl r9, r9, #24
	lsr r9, r9, #24
	mov r6, #0
	rev r1, r6
	rev r2, r8
	rev r3, r7
	mov lr, #0
	str r1, [r4, #2784]
	str lr, [r4, #2788]
	str r2, [r4, #2792]
	str r3, [r4, #2796]
	add r0, r4, #3264
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #2912]
	str lr, [r4, #2916]
	str r2, [r4, #2920]
	str r3, [r4, #2924]
	movw r0, #5472
	add r0, r4, r0
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #3040]
	str lr, [r4, #3044]
	str r2, [r4, #3048]
	str r3, [r4, #3052]
	add r0, r4, #7680
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #3168]
	str lr, [r4, #3172]
	str r2, [r4, #3176]
	str r3, [r4, #3180]
	movw r0, #9888
	add r0, r4, r0
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	mov r0, r4
	add r1, r10, #32
	mov r2, r9
	bl {vg_slhdsa_shake_forspk_256s}
	mov r6, #0
	mov r5, r10
	movw r0, #10592
	add r5, r5, r0
24:
	rev r1, r6
	rev r2, r8
	rev r3, r7
	mov lr, #0
	str r1, [r4, #2784]
	str lr, [r4, #2788]
	str r2, [r4, #2792]
	str r3, [r4, #2796]
	add r0, r4, #3264
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #2912]
	str lr, [r4, #2916]
	str r2, [r4, #2920]
	str r3, [r4, #2924]
	movw r0, #5472
	add r0, r4, r0
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #3040]
	str lr, [r4, #3044]
	str r2, [r4, #3048]
	str r3, [r4, #3052]
	add r0, r4, #7680
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	str r1, [r4, #3168]
	str lr, [r4, #3172]
	str r2, [r4, #3176]
	str r3, [r4, #3180]
	movw r0, #9888
	add r0, r4, r0
	str r1, [r0, #32]
	str lr, [r0, #36]
	str r2, [r0, #40]
	str r3, [r0, #44]
	mov r0, r4
	mov r1, r9
	mov r2, r5
	bl {vg_slhdsa_shake_xmsspk_256s}
	add r5, r5, #2400
	lsl r9, r7, #24
	lsr r9, r9, #24
	lsr r7, r7, #8
	orr r7, r7, r8, lsl #24
	lsr r8, r8, #8
	add r6, r6, #1
	cmp r6, #8
	bne 24b
	mov r1, #0
	ldr r2, [r4, #1664]
	ldr r3, [r4, #1440]
	eor r2, r2, r3
	orr r1, r1, r2
	ldr r2, [r4, #1668]
	ldr r3, [r4, #1444]
	eor r2, r2, r3
	orr r1, r1, r2
	ldr r2, [r4, #1672]
	ldr r3, [r4, #1448]
	eor r2, r2, r3
	orr r1, r1, r2
	ldr r2, [r4, #1676]
	ldr r3, [r4, #1452]
	eor r2, r2, r3
	orr r1, r1, r2
	ldr r2, [r4, #1680]
	ldr r3, [r4, #1456]
	eor r2, r2, r3
	orr r1, r1, r2
	ldr r2, [r4, #1684]
	ldr r3, [r4, #1460]
	eor r2, r2, r3
	orr r1, r1, r2
	ldr r2, [r4, #1688]
	ldr r3, [r4, #1464]
	eor r2, r2, r3
	orr r1, r1, r2
	ldr r2, [r4, #1692]
	ldr r3, [r4, #1468]
	eor r2, r2, r3
	orr r1, r1, r2
	mov r2, #0
	sub r2, r2, r1
	orr r2, r2, r1
	lsr r2, r2, #31
	mov r3, #1
	sub r1, r3, r2
	ldr r5, [r4, #1284]
	ldr r6, [r4, #1288]
	ldr r7, [r4, #1292]
	ldr r8, [r4, #1296]
	ldr r9, [r4, #1300]
	ldr r10, [r4, #1304]
	ldr r11, [r4, #1308]
	ldr lr, [r4, #1312]
	ldr r4, [r4, #1280]
	mov r0, r1
	b 23f
22:
	mov r0, #0
23:
	b 21f
20:
	mov r0, #0
21:
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #16
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_slhdsa_shake_256s_public_key:
	ldr r12, [r0, #64]
	str r12, [r1, #0]
	ldr r12, [r0, #68]
	str r12, [r1, #4]
	ldr r12, [r0, #72]
	str r12, [r1, #8]
	ldr r12, [r0, #76]
	str r12, [r1, #12]
	ldr r12, [r0, #80]
	str r12, [r1, #16]
	ldr r12, [r0, #84]
	str r12, [r1, #20]
	ldr r12, [r0, #88]
	str r12, [r1, #24]
	ldr r12, [r0, #92]
	str r12, [r1, #28]
	ldr r12, [r0, #96]
	str r12, [r1, #32]
	ldr r12, [r0, #100]
	str r12, [r1, #36]
	ldr r12, [r0, #104]
	str r12, [r1, #40]
	ldr r12, [r0, #108]
	str r12, [r1, #44]
	ldr r12, [r0, #112]
	str r12, [r1, #48]
	ldr r12, [r0, #116]
	str r12, [r1, #52]
	ldr r12, [r0, #120]
	str r12, [r1, #56]
	ldr r12, [r0, #124]
	str r12, [r1, #60]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6
