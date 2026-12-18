// The functions of `src/slhdsa_sha2_128s.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen:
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
	str r12, [r4, #1376]
	ldr r12, [r0, #20]
	str r12, [r4, #1380]
	ldr r12, [r0, #24]
	str r12, [r4, #1384]
	ldr r12, [r0, #28]
	str r12, [r4, #1388]
	ldr r12, [r0, #32]
	str r12, [r4, #1408]
	ldr r12, [r0, #36]
	str r12, [r4, #1412]
	ldr r12, [r0, #40]
	str r12, [r4, #1416]
	ldr r12, [r0, #44]
	str r12, [r4, #1420]
	ldr r12, [r4, #1408]
	str r12, [r4, #640]
	ldr r12, [r4, #1412]
	str r12, [r4, #644]
	ldr r12, [r4, #1416]
	str r12, [r4, #648]
	ldr r12, [r4, #1420]
	str r12, [r4, #652]
	mov r12, #0
	str r12, [r4, #656]
	str r12, [r4, #660]
	str r12, [r4, #664]
	str r12, [r4, #668]
	str r12, [r4, #672]
	str r12, [r4, #676]
	str r12, [r4, #680]
	str r12, [r4, #684]
	str r12, [r4, #688]
	str r12, [r4, #692]
	str r12, [r4, #696]
	str r12, [r4, #700]
	movw r12, #58983
	movt r12, #27145
	str r12, [r4, #928]
	movw r12, #44677
	movt r12, #47975
	str r12, [r4, #932]
	movw r12, #62322
	movt r12, #15470
	str r12, [r4, #936]
	movw r12, #62778
	movt r12, #42319
	str r12, [r4, #940]
	movw r12, #21119
	movt r12, #20750
	str r12, [r4, #944]
	movw r12, #26764
	movt r12, #39685
	str r12, [r4, #948]
	movw r12, #55723
	movt r12, #8067
	str r12, [r4, #952]
	movw r12, #52505
	movt r12, #23520
	str r12, [r4, #956]
	add r0, r4, #928
	add r1, r4, #640
	mov r2, #1
	add r3, r4, #768
	bl {vg_sha256_compress}
	ldr r12, [r4, #1408]
	str r12, [r4, #2752]
	ldr r12, [r4, #1412]
	str r12, [r4, #2756]
	ldr r12, [r4, #1416]
	str r12, [r4, #2760]
	ldr r12, [r4, #1420]
	str r12, [r4, #2764]
	add r0, r4, #3264
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1408]
	str r12, [r4, #2880]
	ldr r12, [r4, #1412]
	str r12, [r4, #2884]
	ldr r12, [r4, #1416]
	str r12, [r4, #2888]
	ldr r12, [r4, #1420]
	str r12, [r4, #2892]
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
	ldr r12, [r4, #1408]
	str r12, [r4, #3008]
	ldr r12, [r4, #1412]
	str r12, [r4, #3012]
	ldr r12, [r4, #1416]
	str r12, [r4, #3016]
	ldr r12, [r4, #1420]
	str r12, [r4, #3020]
	add r0, r4, #7680
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1408]
	str r12, [r4, #3136]
	ldr r12, [r4, #1412]
	str r12, [r4, #3140]
	ldr r12, [r4, #1416]
	str r12, [r4, #3144]
	ldr r12, [r4, #1420]
	str r12, [r4, #3148]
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
	mov r7, #6
	mov r8, #0
	rev r1, r7
	rev r2, r8
	rev r3, r8
	mov lr, #0
	str r1, [r4, #2768]
	str lr, [r4, #2772]
	str r2, [r4, #2776]
	str r3, [r4, #2780]
	add r0, r4, #3264
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #2896]
	str lr, [r4, #2900]
	str r2, [r4, #2904]
	str r3, [r4, #2908]
	movw r0, #5472
	add r0, r4, r0
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #3024]
	str lr, [r4, #3028]
	str r2, [r4, #3032]
	str r3, [r4, #3036]
	add r0, r4, #7680
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #3152]
	str lr, [r4, #3156]
	str r2, [r4, #3160]
	str r3, [r4, #3164]
	movw r0, #9888
	add r0, r4, r0
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	mov r0, r4
	mvn r1, #2147483648
	movw r2, #29760
	add r2, r4, r2
	bl {vg_slhdsa_sha2_xmss_128s}
	ldr r12, [r4, #1664]
	str r12, [r4, #1440]
	ldr r12, [r4, #1668]
	str r12, [r4, #1444]
	ldr r12, [r4, #1672]
	str r12, [r4, #1448]
	ldr r12, [r4, #1676]
	str r12, [r4, #1452]
	ldr r12, [r4, #1344]
	str r12, [r5, #0]
	ldr r12, [r4, #1348]
	str r12, [r5, #4]
	ldr r12, [r4, #1352]
	str r12, [r5, #8]
	ldr r12, [r4, #1356]
	str r12, [r5, #12]
	ldr r12, [r4, #1376]
	str r12, [r5, #16]
	ldr r12, [r4, #1380]
	str r12, [r5, #20]
	ldr r12, [r4, #1384]
	str r12, [r5, #24]
	ldr r12, [r4, #1388]
	str r12, [r5, #28]
	ldr r12, [r4, #1408]
	str r12, [r5, #32]
	ldr r12, [r4, #1412]
	str r12, [r5, #36]
	ldr r12, [r4, #1416]
	str r12, [r5, #40]
	ldr r12, [r4, #1420]
	str r12, [r5, #44]
	ldr r12, [r4, #1440]
	str r12, [r5, #48]
	ldr r12, [r4, #1444]
	str r12, [r5, #52]
	ldr r12, [r4, #1448]
	str r12, [r5, #56]
	ldr r12, [r4, #1452]
	str r12, [r5, #60]
	ldr r12, [r4, #1408]
	str r12, [r6, #0]
	ldr r12, [r4, #1412]
	str r12, [r6, #4]
	ldr r12, [r4, #1416]
	str r12, [r6, #8]
	ldr r12, [r4, #1420]
	str r12, [r6, #12]
	ldr r12, [r4, #1440]
	str r12, [r6, #16]
	ldr r12, [r4, #1444]
	str r12, [r6, #20]
	ldr r12, [r4, #1448]
	str r12, [r6, #24]
	ldr r12, [r4, #1452]
	str r12, [r6, #28]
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

vg_slhdsa_sha2_128s_sign:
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
	str r12, [r4, #1376]
	ldr r12, [r0, #20]
	str r12, [r4, #1380]
	ldr r12, [r0, #24]
	str r12, [r4, #1384]
	ldr r12, [r0, #28]
	str r12, [r4, #1388]
	ldr r12, [r0, #32]
	str r12, [r4, #1408]
	ldr r12, [r0, #36]
	str r12, [r4, #1412]
	ldr r12, [r0, #40]
	str r12, [r4, #1416]
	ldr r12, [r0, #44]
	str r12, [r4, #1420]
	ldr r12, [r0, #48]
	str r12, [r4, #1440]
	ldr r12, [r0, #52]
	str r12, [r4, #1444]
	ldr r12, [r0, #56]
	str r12, [r4, #1448]
	ldr r12, [r0, #60]
	str r12, [r4, #1452]
	movw r1, #13878
	movt r1, #13878
	movw r2, #32192
	add r2, r4, r2
	ldr r0, [r4, #1376]
	eor r0, r0, r1
	str r0, [r2, #0]
	ldr r0, [r4, #1380]
	eor r0, r0, r1
	str r0, [r2, #4]
	ldr r0, [r4, #1384]
	eor r0, r0, r1
	str r0, [r2, #8]
	ldr r0, [r4, #1388]
	eor r0, r0, r1
	str r0, [r2, #12]
	str r1, [r2, #16]
	str r1, [r2, #20]
	str r1, [r2, #24]
	str r1, [r2, #28]
	str r1, [r2, #32]
	str r1, [r2, #36]
	str r1, [r2, #40]
	str r1, [r2, #44]
	str r1, [r2, #48]
	str r1, [r2, #52]
	str r1, [r2, #56]
	str r1, [r2, #60]
	movw r0, #32360
	add r0, r4, r0
	bl {vg_sha256_init_core}
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #0
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	movw lr, #32192
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #64
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #64
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	mov lr, r9
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #16
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #80
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #1328
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #2
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #82
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	mov lr, r7
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, r8
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r2, r8, #82
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	mov lr, r5
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, r6
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r2, r8, r6
	add r2, r2, #82
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #32256
	add r12, sp, #0
	str lr, [r12, #0]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #4]
	bl {vg_sha256_finalize_scratch}
	add sp, sp, #8
	movw r1, #23644
	movt r1, #23644
	movw r2, #32192
	add r2, r4, r2
	ldr r0, [r4, #1376]
	eor r0, r0, r1
	str r0, [r2, #0]
	ldr r0, [r4, #1380]
	eor r0, r0, r1
	str r0, [r2, #4]
	ldr r0, [r4, #1384]
	eor r0, r0, r1
	str r0, [r2, #8]
	ldr r0, [r4, #1388]
	eor r0, r0, r1
	str r0, [r2, #12]
	str r1, [r2, #16]
	str r1, [r2, #20]
	str r1, [r2, #24]
	str r1, [r2, #28]
	str r1, [r2, #32]
	str r1, [r2, #36]
	str r1, [r2, #40]
	str r1, [r2, #44]
	str r1, [r2, #48]
	str r1, [r2, #52]
	str r1, [r2, #56]
	str r1, [r2, #60]
	movw r0, #32360
	add r0, r4, r0
	bl {vg_sha256_init_core}
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #0
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	movw lr, #32192
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #64
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #64
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #32256
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #32
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #96
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	mov lr, r10
	add r12, sp, #0
	str lr, [r12, #0]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #4]
	bl {vg_sha256_finalize_scratch}
	add sp, sp, #8
	movw r0, #32360
	add r0, r4, r0
	bl {vg_sha256_init_core}
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #0
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	mov lr, r10
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #16
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #16
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #1408
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #16
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #32
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #1440
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #16
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #48
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #1328
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #2
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #50
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	mov lr, r7
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, r8
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r2, r8, #50
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	mov lr, r5
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, r6
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r2, r8, r6
	add r2, r2, #50
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	movw lr, #32320
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #0]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #4]
	bl {vg_sha256_finalize_scratch}
	add sp, sp, #8
	movw r0, #32288
	add r0, r4, r0
	ldr r12, [r10, #0]
	str r12, [r0, #0]
	ldr r12, [r10, #4]
	str r12, [r0, #4]
	ldr r12, [r10, #8]
	str r12, [r0, #8]
	ldr r12, [r10, #12]
	str r12, [r0, #12]
	ldr r12, [r4, #1408]
	str r12, [r0, #16]
	ldr r12, [r4, #1412]
	str r12, [r0, #20]
	ldr r12, [r4, #1416]
	str r12, [r0, #24]
	ldr r12, [r4, #1420]
	str r12, [r0, #28]
	mov r12, #0
	str r12, [r0, #64]
	movw r0, #32360
	add r0, r4, r0
	bl {vg_sha256_init_core}
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #0
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	movw lr, #32288
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #68
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #68
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #1472
	add r12, sp, #0
	str lr, [r12, #0]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #4]
	bl {vg_sha256_finalize_scratch}
	add sp, sp, #8
	ldr r12, [r4, #1408]
	str r12, [r4, #640]
	ldr r12, [r4, #1412]
	str r12, [r4, #644]
	ldr r12, [r4, #1416]
	str r12, [r4, #648]
	ldr r12, [r4, #1420]
	str r12, [r4, #652]
	mov r12, #0
	str r12, [r4, #656]
	str r12, [r4, #660]
	str r12, [r4, #664]
	str r12, [r4, #668]
	str r12, [r4, #672]
	str r12, [r4, #676]
	str r12, [r4, #680]
	str r12, [r4, #684]
	str r12, [r4, #688]
	str r12, [r4, #692]
	str r12, [r4, #696]
	str r12, [r4, #700]
	movw r12, #58983
	movt r12, #27145
	str r12, [r4, #928]
	movw r12, #44677
	movt r12, #47975
	str r12, [r4, #932]
	movw r12, #62322
	movt r12, #15470
	str r12, [r4, #936]
	movw r12, #62778
	movt r12, #42319
	str r12, [r4, #940]
	movw r12, #21119
	movt r12, #20750
	str r12, [r4, #944]
	movw r12, #26764
	movt r12, #39685
	str r12, [r4, #948]
	movw r12, #55723
	movt r12, #8067
	str r12, [r4, #952]
	movw r12, #52505
	movt r12, #23520
	str r12, [r4, #956]
	add r0, r4, #928
	add r1, r4, #640
	mov r2, #1
	add r3, r4, #768
	bl {vg_sha256_compress}
	ldr r12, [r4, #1408]
	str r12, [r4, #2752]
	ldr r12, [r4, #1412]
	str r12, [r4, #2756]
	ldr r12, [r4, #1416]
	str r12, [r4, #2760]
	ldr r12, [r4, #1420]
	str r12, [r4, #2764]
	add r0, r4, #3264
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1408]
	str r12, [r4, #2880]
	ldr r12, [r4, #1412]
	str r12, [r4, #2884]
	ldr r12, [r4, #1416]
	str r12, [r4, #2888]
	ldr r12, [r4, #1420]
	str r12, [r4, #2892]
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
	ldr r12, [r4, #1408]
	str r12, [r4, #3008]
	ldr r12, [r4, #1412]
	str r12, [r4, #3012]
	ldr r12, [r4, #1416]
	str r12, [r4, #3016]
	ldr r12, [r4, #1420]
	str r12, [r4, #3020]
	add r0, r4, #7680
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1408]
	str r12, [r4, #3136]
	ldr r12, [r4, #1412]
	str r12, [r4, #3140]
	ldr r12, [r4, #1416]
	str r12, [r4, #3144]
	ldr r12, [r4, #1420]
	str r12, [r4, #3148]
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
	ldr r8, [r4, #1493]
	ldr r7, [r4, #1497]
	rev r8, r8
	rev r7, r7
	lsr r7, r7, #8
	orr r7, r7, r8, lsl #24
	lsr r8, r8, #8
	lsl r8, r8, #10
	lsr r8, r8, #10
	ldrb r9, [r4, #1500]
	ldrb r0, [r4, #1501]
	orr r9, r0, r9, lsl #8
	lsl r9, r9, #23
	lsr r9, r9, #23
	mov r6, #0
	rev r1, r6
	rev r2, r8
	rev r3, r7
	mov lr, #0
	str r1, [r4, #2768]
	str lr, [r4, #2772]
	str r2, [r4, #2776]
	str r3, [r4, #2780]
	add r0, r4, #3264
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #2896]
	str lr, [r4, #2900]
	str r2, [r4, #2904]
	str r3, [r4, #2908]
	movw r0, #5472
	add r0, r4, r0
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #3024]
	str lr, [r4, #3028]
	str r2, [r4, #3032]
	str r3, [r4, #3036]
	add r0, r4, #7680
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #3152]
	str lr, [r4, #3156]
	str r2, [r4, #3160]
	str r3, [r4, #3164]
	movw r0, #9888
	add r0, r4, r0
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	mov r0, r4
	add r1, r10, #16
	mov r2, r9
	bl {vg_slhdsa_sha2_fors_128s}
	mov r6, #0
	mov r5, r10
	add r5, r5, #2928
22:
	rev r1, r6
	rev r2, r8
	rev r3, r7
	mov lr, #0
	str r1, [r4, #2768]
	str lr, [r4, #2772]
	str r2, [r4, #2776]
	str r3, [r4, #2780]
	add r0, r4, #3264
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #2896]
	str lr, [r4, #2900]
	str r2, [r4, #2904]
	str r3, [r4, #2908]
	movw r0, #5472
	add r0, r4, r0
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #3024]
	str lr, [r4, #3028]
	str r2, [r4, #3032]
	str r3, [r4, #3036]
	add r0, r4, #7680
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #3152]
	str lr, [r4, #3156]
	str r2, [r4, #3160]
	str r3, [r4, #3164]
	movw r0, #9888
	add r0, r4, r0
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	mov r0, r4
	mov r1, r9
	mov r2, r5
	bl {vg_slhdsa_sha2_xmss_128s}
	add r5, r5, #704
	lsl r9, r7, #23
	lsr r9, r9, #23
	lsr r7, r7, #9
	orr r7, r7, r8, lsl #23
	lsr r8, r8, #9
	add r6, r6, #1
	cmp r6, #7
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

vg_slhdsa_sha2_128s_sign_deterministic:
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #16]
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	add lr, r0, #32
	str lr, [r12, #4]
	ldr lr, [sp, #28]
	str lr, [r12, #8]
	ldr lr, [sp, #32]
	str lr, [r12, #12]
	bl {vg_slhdsa_sha2_128s_sign}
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

vg_slhdsa_sha2_128s_verify:
	ldr r12, [sp, #0]
	lsr r12, r12, #8
	cmp r12, #0
	bne 20f
	ldr r12, [sp, #8]
	sub r12, r12, #3760
	sub r12, r12, #4096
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
	str r12, [r4, #1440]
	ldr r12, [r0, #20]
	str r12, [r4, #1444]
	ldr r12, [r0, #24]
	str r12, [r4, #1448]
	ldr r12, [r0, #28]
	str r12, [r4, #1452]
	movw r0, #32360
	add r0, r4, r0
	bl {vg_sha256_init_core}
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #0
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	mov lr, r10
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #16
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #16
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #1408
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #16
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #32
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #1440
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #16
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #48
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #1328
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #2
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #50
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	mov lr, r7
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, r8
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r2, r8, #50
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	mov lr, r5
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, r6
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r2, r8, r6
	add r2, r2, #50
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	movw lr, #32320
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #0]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #4]
	bl {vg_sha256_finalize_scratch}
	add sp, sp, #8
	movw r0, #32288
	add r0, r4, r0
	ldr r12, [r10, #0]
	str r12, [r0, #0]
	ldr r12, [r10, #4]
	str r12, [r0, #4]
	ldr r12, [r10, #8]
	str r12, [r0, #8]
	ldr r12, [r10, #12]
	str r12, [r0, #12]
	ldr r12, [r4, #1408]
	str r12, [r0, #16]
	ldr r12, [r4, #1412]
	str r12, [r0, #20]
	ldr r12, [r4, #1416]
	str r12, [r0, #24]
	ldr r12, [r4, #1420]
	str r12, [r0, #28]
	mov r12, #0
	str r12, [r0, #64]
	movw r0, #32360
	add r0, r4, r0
	bl {vg_sha256_init_core}
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	mov r2, #0
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	movw lr, #32288
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #0]
	mov lr, #68
	add r12, sp, #0
	str lr, [r12, #4]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #8]
	bl {vg_sha256_update_scratch}
	add sp, sp, #16
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #68
	movw r0, #32360
	add r0, r4, r0
	mov r3, #0
	add lr, r4, #1472
	add r12, sp, #0
	str lr, [r12, #0]
	movw lr, #32456
	add lr, r4, lr
	add r12, sp, #0
	str lr, [r12, #4]
	bl {vg_sha256_finalize_scratch}
	add sp, sp, #8
	ldr r12, [r4, #1408]
	str r12, [r4, #640]
	ldr r12, [r4, #1412]
	str r12, [r4, #644]
	ldr r12, [r4, #1416]
	str r12, [r4, #648]
	ldr r12, [r4, #1420]
	str r12, [r4, #652]
	mov r12, #0
	str r12, [r4, #656]
	str r12, [r4, #660]
	str r12, [r4, #664]
	str r12, [r4, #668]
	str r12, [r4, #672]
	str r12, [r4, #676]
	str r12, [r4, #680]
	str r12, [r4, #684]
	str r12, [r4, #688]
	str r12, [r4, #692]
	str r12, [r4, #696]
	str r12, [r4, #700]
	movw r12, #58983
	movt r12, #27145
	str r12, [r4, #928]
	movw r12, #44677
	movt r12, #47975
	str r12, [r4, #932]
	movw r12, #62322
	movt r12, #15470
	str r12, [r4, #936]
	movw r12, #62778
	movt r12, #42319
	str r12, [r4, #940]
	movw r12, #21119
	movt r12, #20750
	str r12, [r4, #944]
	movw r12, #26764
	movt r12, #39685
	str r12, [r4, #948]
	movw r12, #55723
	movt r12, #8067
	str r12, [r4, #952]
	movw r12, #52505
	movt r12, #23520
	str r12, [r4, #956]
	add r0, r4, #928
	add r1, r4, #640
	mov r2, #1
	add r3, r4, #768
	bl {vg_sha256_compress}
	ldr r12, [r4, #1408]
	str r12, [r4, #2752]
	ldr r12, [r4, #1412]
	str r12, [r4, #2756]
	ldr r12, [r4, #1416]
	str r12, [r4, #2760]
	ldr r12, [r4, #1420]
	str r12, [r4, #2764]
	add r0, r4, #3264
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1408]
	str r12, [r4, #2880]
	ldr r12, [r4, #1412]
	str r12, [r4, #2884]
	ldr r12, [r4, #1416]
	str r12, [r4, #2888]
	ldr r12, [r4, #1420]
	str r12, [r4, #2892]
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
	ldr r12, [r4, #1408]
	str r12, [r4, #3008]
	ldr r12, [r4, #1412]
	str r12, [r4, #3012]
	ldr r12, [r4, #1416]
	str r12, [r4, #3016]
	ldr r12, [r4, #1420]
	str r12, [r4, #3020]
	add r0, r4, #7680
	ldr r12, [r4, #1408]
	str r12, [r0, #0]
	ldr r12, [r4, #1412]
	str r12, [r0, #4]
	ldr r12, [r4, #1416]
	str r12, [r0, #8]
	ldr r12, [r4, #1420]
	str r12, [r0, #12]
	ldr r12, [r4, #1408]
	str r12, [r4, #3136]
	ldr r12, [r4, #1412]
	str r12, [r4, #3140]
	ldr r12, [r4, #1416]
	str r12, [r4, #3144]
	ldr r12, [r4, #1420]
	str r12, [r4, #3148]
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
	ldr r8, [r4, #1493]
	ldr r7, [r4, #1497]
	rev r8, r8
	rev r7, r7
	lsr r7, r7, #8
	orr r7, r7, r8, lsl #24
	lsr r8, r8, #8
	lsl r8, r8, #10
	lsr r8, r8, #10
	ldrb r9, [r4, #1500]
	ldrb r0, [r4, #1501]
	orr r9, r0, r9, lsl #8
	lsl r9, r9, #23
	lsr r9, r9, #23
	mov r6, #0
	rev r1, r6
	rev r2, r8
	rev r3, r7
	mov lr, #0
	str r1, [r4, #2768]
	str lr, [r4, #2772]
	str r2, [r4, #2776]
	str r3, [r4, #2780]
	add r0, r4, #3264
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #2896]
	str lr, [r4, #2900]
	str r2, [r4, #2904]
	str r3, [r4, #2908]
	movw r0, #5472
	add r0, r4, r0
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #3024]
	str lr, [r4, #3028]
	str r2, [r4, #3032]
	str r3, [r4, #3036]
	add r0, r4, #7680
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #3152]
	str lr, [r4, #3156]
	str r2, [r4, #3160]
	str r3, [r4, #3164]
	movw r0, #9888
	add r0, r4, r0
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	mov r0, r4
	add r1, r10, #16
	mov r2, r9
	bl {vg_slhdsa_sha2_forspk_128s}
	mov r6, #0
	mov r5, r10
	add r5, r5, #2928
24:
	rev r1, r6
	rev r2, r8
	rev r3, r7
	mov lr, #0
	str r1, [r4, #2768]
	str lr, [r4, #2772]
	str r2, [r4, #2776]
	str r3, [r4, #2780]
	add r0, r4, #3264
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #2896]
	str lr, [r4, #2900]
	str r2, [r4, #2904]
	str r3, [r4, #2908]
	movw r0, #5472
	add r0, r4, r0
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #3024]
	str lr, [r4, #3028]
	str r2, [r4, #3032]
	str r3, [r4, #3036]
	add r0, r4, #7680
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	str r1, [r4, #3152]
	str lr, [r4, #3156]
	str r2, [r4, #3160]
	str r3, [r4, #3164]
	movw r0, #9888
	add r0, r4, r0
	str r1, [r0, #16]
	str lr, [r0, #20]
	str r2, [r0, #24]
	str r3, [r0, #28]
	mov r0, r4
	mov r1, r9
	mov r2, r5
	bl {vg_slhdsa_sha2_xmsspk_128s}
	add r5, r5, #704
	lsl r9, r7, #23
	lsr r9, r9, #23
	lsr r7, r7, #9
	orr r7, r7, r8, lsl #23
	lsr r8, r8, #9
	add r6, r6, #1
	cmp r6, #7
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

vg_slhdsa_sha2_128s_public_key:
	ldr r12, [r0, #32]
	str r12, [r1, #0]
	ldr r12, [r0, #36]
	str r12, [r1, #4]
	ldr r12, [r0, #40]
	str r12, [r1, #8]
	ldr r12, [r0, #44]
	str r12, [r1, #12]
	ldr r12, [r0, #48]
	str r12, [r1, #16]
	ldr r12, [r0, #52]
	str r12, [r1, #20]
	ldr r12, [r0, #56]
	str r12, [r1, #24]
	ldr r12, [r0, #60]
	str r12, [r1, #28]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6
