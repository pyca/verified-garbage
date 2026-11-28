// The functions of `src/internal/vg_sha512_compress.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha512_compress:
	str r4, [r3, #192]
	str r5, [r3, #196]
	str r6, [r3, #200]
	str r7, [r3, #204]
	str r8, [r3, #208]
	str r9, [r3, #212]
	str r10, [r3, #216]
	str r11, [r3, #220]
	mov r4, r1
	mov r5, r2
	cmp r2, #0
	beq 20f
22:
	ldr r1, [r0, #0]
	ldr r2, [r0, #4]
	str r1, [r3, #0]
	str r2, [r3, #4]
	ldr r1, [r0, #8]
	ldr r2, [r0, #12]
	str r1, [r3, #8]
	str r2, [r3, #12]
	ldr r1, [r0, #16]
	ldr r2, [r0, #20]
	str r1, [r3, #16]
	str r2, [r3, #20]
	ldr r1, [r0, #24]
	ldr r2, [r0, #28]
	str r1, [r3, #24]
	str r2, [r3, #28]
	ldr r1, [r0, #32]
	ldr r2, [r0, #36]
	str r1, [r3, #32]
	str r2, [r3, #36]
	ldr r1, [r0, #40]
	ldr r2, [r0, #44]
	str r1, [r3, #40]
	str r2, [r3, #44]
	ldr r1, [r0, #48]
	ldr r2, [r0, #52]
	str r1, [r3, #48]
	str r2, [r3, #52]
	ldr r1, [r0, #56]
	ldr r2, [r0, #60]
	str r1, [r3, #56]
	str r2, [r3, #60]
	mov r6, #0
23:
	cmp r6, #0
	beq 24f
	ldr r1, [r3, #176]
	ldr r2, [r3, #180]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #136]
	ldr r10, [r3, #140]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #72]
	ldr r2, [r3, #76]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #64]
	ldr r10, [r3, #68]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #64]
	str r8, [r3, #68]
	b 25f
24:
	ldr r1, [r4, #0]
	ldr r2, [r4, #4]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #64]
	str r1, [r3, #68]
25:
	ldr r7, [r3, #56]
	ldr r8, [r3, #60]
	ldr r1, [r3, #32]
	ldr r2, [r3, #36]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #40]
	ldr r10, [r3, #48]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #44]
	ldr r10, [r3, #52]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 26f
	cmp r6, #1
	beq 28f
	cmp r6, #2
	beq 210f
	cmp r6, #3
	beq 212f
	movw r9, #24988
	movt r9, #59942
	movw r10, #16078
	movt r10, #51751
	b 213f
212:
	movw r9, #53448
	movt r9, #47314
	movw r10, #49430
	movt r10, #6564
213:
	b 211f
210:
	movw r9, #12284
	movt r9, #18130
	movw r10, #2693
	movt r10, #10167
211:
	b 29f
28:
	movw r9, #19154
	movt r9, #40689
	movw r10, #27073
	movt r10, #58523
29:
	b 27f
26:
	movw r9, #44578
	movt r9, #55080
	movw r10, #12184
	movt r10, #17034
27:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #64]
	ldr r10, [r3, #68]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #24]
	ldr r12, [r3, #28]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #0]
	ldr r2, [r3, #4]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #8]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #16]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #12]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #20]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #56]
	str r8, [r3, #60]
	str r11, [r3, #24]
	str r12, [r3, #28]
	cmp r6, #0
	beq 214f
	ldr r1, [r3, #184]
	ldr r2, [r3, #188]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #144]
	ldr r10, [r3, #148]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #80]
	ldr r2, [r3, #84]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #72]
	ldr r10, [r3, #76]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #72]
	str r8, [r3, #76]
	b 215f
214:
	ldr r1, [r4, #8]
	ldr r2, [r4, #12]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #72]
	str r1, [r3, #76]
215:
	ldr r7, [r3, #48]
	ldr r8, [r3, #52]
	ldr r1, [r3, #24]
	ldr r2, [r3, #28]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #32]
	ldr r10, [r3, #40]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #36]
	ldr r10, [r3, #44]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 216f
	cmp r6, #1
	beq 218f
	cmp r6, #2
	beq 220f
	cmp r6, #3
	beq 222f
	movw r9, #49671
	movt r9, #8640
	movw r10, #47303
	movt r10, #53638
	b 223f
222:
	movw r9, #43859
	movt r9, #20801
	movw r10, #27656
	movt r10, #7735
223:
	b 221f
220:
	movw r9, #51494
	movt r9, #23590
	movw r10, #8504
	movt r10, #11803
221:
	b 219f
218:
	movw r9, #9699
	movt r9, #14415
	movw r10, #18310
	movt r10, #61374
219:
	b 217f
216:
	movw r9, #26061
	movt r9, #9199
	movw r10, #17553
	movt r10, #28983
217:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #72]
	ldr r10, [r3, #76]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #16]
	ldr r12, [r3, #20]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #56]
	ldr r2, [r3, #60]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #0]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #8]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #4]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #12]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #48]
	str r8, [r3, #52]
	str r11, [r3, #16]
	str r12, [r3, #20]
	cmp r6, #0
	beq 224f
	ldr r1, [r3, #64]
	ldr r2, [r3, #68]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #152]
	ldr r10, [r3, #156]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #88]
	ldr r2, [r3, #92]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #80]
	ldr r10, [r3, #84]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #80]
	str r8, [r3, #84]
	b 225f
224:
	ldr r1, [r4, #16]
	ldr r2, [r4, #20]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #80]
	str r1, [r3, #84]
225:
	ldr r7, [r3, #40]
	ldr r8, [r3, #44]
	ldr r1, [r3, #16]
	ldr r2, [r3, #20]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #24]
	ldr r10, [r3, #32]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #28]
	ldr r10, [r3, #36]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 226f
	cmp r6, #1
	beq 228f
	cmp r6, #2
	beq 230f
	cmp r6, #3
	beq 232f
	movw r9, #60190
	movt r9, #52704
	movw r10, #32214
	movt r10, #60122
	b 233f
232:
	movw r9, #60313
	movt r9, #57230
	movw r10, #30540
	movt r10, #10056
233:
	b 231f
230:
	movw r9, #10989
	movt r9, #23236
	movw r10, #28156
	movt r10, #19756
231:
	b 229f
228:
	movw r9, #54709
	movt r9, #35724
	movw r10, #40390
	movt r10, #4033
229:
	b 227f
226:
	movw r9, #15151
	movt r9, #60493
	movw r10, #64463
	movt r10, #46528
227:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #80]
	ldr r10, [r3, #84]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #8]
	ldr r12, [r3, #12]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #48]
	ldr r2, [r3, #52]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #56]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #0]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #60]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #4]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #40]
	str r8, [r3, #44]
	str r11, [r3, #8]
	str r12, [r3, #12]
	cmp r6, #0
	beq 234f
	ldr r1, [r3, #72]
	ldr r2, [r3, #76]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #160]
	ldr r10, [r3, #164]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #96]
	ldr r2, [r3, #100]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #88]
	ldr r10, [r3, #92]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #88]
	str r8, [r3, #92]
	b 235f
234:
	ldr r1, [r4, #24]
	ldr r2, [r4, #28]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #88]
	str r1, [r3, #92]
235:
	ldr r7, [r3, #32]
	ldr r8, [r3, #36]
	ldr r1, [r3, #8]
	ldr r2, [r3, #12]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #16]
	ldr r10, [r3, #24]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #20]
	ldr r10, [r3, #28]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 236f
	cmp r6, #1
	beq 238f
	cmp r6, #2
	beq 240f
	cmp r6, #3
	beq 242f
	movw r9, #53624
	movt r9, #61038
	movw r10, #20351
	movt r10, #62845
	b 243f
242:
	movw r9, #18600
	movt r9, #57755
	movw r10, #48309
	movt r10, #13488
243:
	b 241f
240:
	movw r9, #46047
	movt r9, #40341
	movw r10, #3347
	movt r10, #21304
241:
	b 239f
238:
	movw r9, #40037
	movt r9, #30636
	movw r10, #41420
	movt r10, #9228
239:
	b 237f
236:
	movw r9, #56252
	movt r9, #33161
	movw r10, #56229
	movt r10, #59829
237:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #88]
	ldr r10, [r3, #92]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #0]
	ldr r12, [r3, #4]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #40]
	ldr r2, [r3, #44]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #48]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #56]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #52]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #60]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #32]
	str r8, [r3, #36]
	str r11, [r3, #0]
	str r12, [r3, #4]
	cmp r6, #0
	beq 244f
	ldr r1, [r3, #80]
	ldr r2, [r3, #84]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #168]
	ldr r10, [r3, #172]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #104]
	ldr r2, [r3, #108]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #96]
	ldr r10, [r3, #100]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #96]
	str r8, [r3, #100]
	b 245f
244:
	ldr r1, [r4, #32]
	ldr r2, [r4, #36]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #96]
	str r1, [r3, #100]
245:
	ldr r7, [r3, #24]
	ldr r8, [r3, #28]
	ldr r1, [r3, #0]
	ldr r2, [r3, #4]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #8]
	ldr r10, [r3, #16]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #12]
	ldr r10, [r3, #20]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 246f
	cmp r6, #1
	beq 248f
	cmp r6, #2
	beq 250f
	cmp r6, #3
	beq 252f
	movw r9, #28602
	movt r9, #29207
	movw r10, #26538
	movt r10, #1776
	b 253f
252:
	movw r9, #23139
	movt r9, #50633
	movw r10, #3251
	movt r10, #14620
253:
	b 251f
250:
	movw r9, #25566
	movt r9, #35759
	movw r10, #29524
	movt r10, #25866
251:
	b 249f
248:
	movw r9, #629
	movt r9, #22827
	movw r10, #11375
	movt r10, #11753
249:
	b 247f
246:
	movw r9, #46392
	movt r9, #62280
	movw r10, #49755
	movt r10, #14678
247:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #96]
	ldr r10, [r3, #100]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #56]
	ldr r12, [r3, #60]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #32]
	ldr r2, [r3, #36]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #40]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #48]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #44]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #52]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #24]
	str r8, [r3, #28]
	str r11, [r3, #56]
	str r12, [r3, #60]
	cmp r6, #0
	beq 254f
	ldr r1, [r3, #88]
	ldr r2, [r3, #92]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #176]
	ldr r10, [r3, #180]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #112]
	ldr r2, [r3, #116]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #104]
	ldr r10, [r3, #108]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #104]
	str r8, [r3, #108]
	b 255f
254:
	ldr r1, [r4, #40]
	ldr r2, [r4, #44]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #104]
	str r1, [r3, #108]
255:
	ldr r7, [r3, #16]
	ldr r8, [r3, #20]
	ldr r1, [r3, #56]
	ldr r2, [r3, #60]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #0]
	ldr r10, [r3, #8]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #4]
	ldr r10, [r3, #12]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 256f
	cmp r6, #1
	beq 258f
	cmp r6, #2
	beq 260f
	cmp r6, #3
	beq 262f
	movw r9, #39078
	movt r9, #41672
	movw r10, #32197
	movt r10, #2659
	b 263f
262:
	movw r9, #35531
	movt r9, #58177
	movw r10, #43594
	movt r10, #20184
263:
	b 261f
260:
	movw r9, #45736
	movt r9, #15479
	movw r10, #2747
	movt r10, #30314
261:
	b 259f
258:
	movw r9, #58499
	movt r9, #28326
	movw r10, #33962
	movt r10, #19060
259:
	b 257f
256:
	movw r9, #53273
	movt r9, #46597
	movw r10, #4593
	movt r10, #23025
257:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #104]
	ldr r10, [r3, #108]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #48]
	ldr r12, [r3, #52]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #24]
	ldr r2, [r3, #28]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #32]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #40]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #36]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #44]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #16]
	str r8, [r3, #20]
	str r11, [r3, #48]
	str r12, [r3, #52]
	cmp r6, #0
	beq 264f
	ldr r1, [r3, #96]
	ldr r2, [r3, #100]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #184]
	ldr r10, [r3, #188]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #120]
	ldr r2, [r3, #124]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #112]
	ldr r10, [r3, #116]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #112]
	str r8, [r3, #116]
	b 265f
264:
	ldr r1, [r4, #48]
	ldr r2, [r4, #52]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #112]
	str r1, [r3, #116]
265:
	ldr r7, [r3, #8]
	ldr r8, [r3, #12]
	ldr r1, [r3, #48]
	ldr r2, [r3, #52]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #56]
	ldr r10, [r3, #0]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #60]
	ldr r10, [r3, #4]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 266f
	cmp r6, #1
	beq 268f
	cmp r6, #2
	beq 270f
	cmp r6, #3
	beq 272f
	movw r9, #3502
	movt r9, #48889
	movw r10, #38916
	movt r10, #4415
	b 273f
272:
	movw r9, #58227
	movt r9, #30563
	movw r10, #51791
	movt r10, #23452
273:
	b 271f
270:
	movw r9, #44774
	movt r9, #18413
	movw r10, #51502
	movt r10, #33218
271:
	b 269f
268:
	movw r9, #64468
	movt r9, #48449
	movw r10, #43484
	movt r10, #23728
269:
	b 267f
266:
	movw r9, #20379
	movt r9, #44825
	movw r10, #33444
	movt r10, #37439
267:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #112]
	ldr r10, [r3, #116]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #40]
	ldr r12, [r3, #44]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #16]
	ldr r2, [r3, #20]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #24]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #32]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #28]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #36]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #8]
	str r8, [r3, #12]
	str r11, [r3, #40]
	str r12, [r3, #44]
	cmp r6, #0
	beq 274f
	ldr r1, [r3, #104]
	ldr r2, [r3, #108]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #64]
	ldr r10, [r3, #68]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #128]
	ldr r2, [r3, #132]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #120]
	ldr r10, [r3, #124]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #120]
	str r8, [r3, #124]
	b 275f
274:
	ldr r1, [r4, #56]
	ldr r2, [r4, #60]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #120]
	str r1, [r3, #124]
275:
	ldr r7, [r3, #0]
	ldr r8, [r3, #4]
	ldr r1, [r3, #40]
	ldr r2, [r3, #44]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #48]
	ldr r10, [r3, #56]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #52]
	ldr r10, [r3, #60]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 276f
	cmp r6, #1
	beq 278f
	cmp r6, #2
	beq 280f
	cmp r6, #3
	beq 282f
	movw r9, #18203
	movt r9, #4892
	movw r10, #2869
	movt r10, #7025
	b 283f
282:
	movw r9, #47267
	movt r9, #54962
	movw r10, #28659
	movt r10, #26670
283:
	b 281f
280:
	movw r9, #13627
	movt r9, #5250
	movw r10, #11397
	movt r10, #37490
281:
	b 279f
278:
	movw r9, #21429
	movt r9, #33553
	movw r10, #35034
	movt r10, #30457
279:
	b 277f
276:
	movw r9, #33048
	movt r9, #55917
	movw r10, #24277
	movt r10, #43804
277:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #120]
	ldr r10, [r3, #124]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #32]
	ldr r12, [r3, #36]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #8]
	ldr r2, [r3, #12]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #16]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #24]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #20]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #28]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #0]
	str r8, [r3, #4]
	str r11, [r3, #32]
	str r12, [r3, #36]
	cmp r6, #0
	beq 284f
	ldr r1, [r3, #112]
	ldr r2, [r3, #116]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #72]
	ldr r10, [r3, #76]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #136]
	ldr r2, [r3, #140]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #128]
	ldr r10, [r3, #132]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #128]
	str r8, [r3, #132]
	b 285f
284:
	ldr r1, [r4, #64]
	ldr r2, [r4, #68]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #128]
	str r1, [r3, #132]
285:
	ldr r7, [r3, #56]
	ldr r8, [r3, #60]
	ldr r1, [r3, #32]
	ldr r2, [r3, #36]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #40]
	ldr r10, [r3, #48]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #44]
	ldr r10, [r3, #52]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 286f
	cmp r6, #1
	beq 288f
	cmp r6, #2
	beq 290f
	cmp r6, #3
	beq 292f
	movw r9, #32132
	movt r9, #8964
	movw r10, #30709
	movt r10, #10459
	b 293f
292:
	movw r9, #45820
	movt r9, #24047
	movw r10, #33518
	movt r10, #29839
293:
	b 291f
290:
	movw r9, #868
	movt r9, #19697
	movw r10, #59553
	movt r10, #41663
291:
	b 289f
288:
	movw r9, #57259
	movt r9, #61030
	movw r10, #20818
	movt r10, #38974
289:
	b 287f
286:
	movw r9, #578
	movt r9, #41731
	movw r10, #43672
	movt r10, #55303
287:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #128]
	ldr r10, [r3, #132]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #24]
	ldr r12, [r3, #28]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #0]
	ldr r2, [r3, #4]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #8]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #16]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #12]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #20]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #56]
	str r8, [r3, #60]
	str r11, [r3, #24]
	str r12, [r3, #28]
	cmp r6, #0
	beq 294f
	ldr r1, [r3, #120]
	ldr r2, [r3, #124]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #80]
	ldr r10, [r3, #84]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #144]
	ldr r2, [r3, #148]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #136]
	ldr r10, [r3, #140]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #136]
	str r8, [r3, #140]
	b 295f
294:
	ldr r1, [r4, #72]
	ldr r2, [r4, #76]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #136]
	str r1, [r3, #140]
295:
	ldr r7, [r3, #48]
	ldr r8, [r3, #52]
	ldr r1, [r3, #24]
	ldr r2, [r3, #28]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #32]
	ldr r10, [r3, #40]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #36]
	ldr r10, [r3, #44]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 296f
	cmp r6, #1
	beq 298f
	cmp r6, #2
	beq 2100f
	cmp r6, #3
	beq 2102f
	movw r9, #9363
	movt r9, #16583
	movw r10, #43899
	movt r10, #13002
	b 2103f
2102:
	movw r9, #12128
	movt r9, #17175
	movw r10, #25455
	movt r10, #30885
2103:
	b 2101f
2100:
	movw r9, #12289
	movt r9, #48194
	movw r10, #26187
	movt r10, #43034
2101:
	b 299f
298:
	movw r9, #12816
	movt r9, #11700
	movw r10, #50797
	movt r10, #43057
299:
	b 297f
296:
	movw r9, #28606
	movt r9, #17776
	movw r10, #23297
	movt r10, #4739
297:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #136]
	ldr r10, [r3, #140]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #16]
	ldr r12, [r3, #20]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #56]
	ldr r2, [r3, #60]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #0]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #8]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #4]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #12]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #48]
	str r8, [r3, #52]
	str r11, [r3, #16]
	str r12, [r3, #20]
	cmp r6, #0
	beq 2104f
	ldr r1, [r3, #128]
	ldr r2, [r3, #132]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #88]
	ldr r10, [r3, #92]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #152]
	ldr r2, [r3, #156]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #144]
	ldr r10, [r3, #148]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #144]
	str r8, [r3, #148]
	b 2105f
2104:
	ldr r1, [r4, #80]
	ldr r2, [r4, #84]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #144]
	str r1, [r3, #148]
2105:
	ldr r7, [r3, #40]
	ldr r8, [r3, #44]
	ldr r1, [r3, #16]
	ldr r2, [r3, #20]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #24]
	ldr r10, [r3, #32]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #28]
	ldr r10, [r3, #36]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 2106f
	cmp r6, #1
	beq 2108f
	cmp r6, #2
	beq 2110f
	cmp r6, #3
	beq 2112f
	movw r9, #48828
	movt r9, #5577
	movw r10, #48650
	movt r10, #15518
	b 2113f
2112:
	movw r9, #43890
	movt r9, #41456
	movw r10, #30740
	movt r10, #33992
2113:
	b 2111f
2110:
	movw r9, #38801
	movt r9, #53496
	movw r10, #35696
	movt r10, #49739
2111:
	b 2109f
2108:
	movw r9, #8511
	movt r9, #39163
	movw r10, #10184
	movt r10, #45059
2109:
	b 2107f
2106:
	movw r9, #45708
	movt r9, #20196
	movw r10, #34238
	movt r10, #9265
2107:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #144]
	ldr r10, [r3, #148]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #8]
	ldr r12, [r3, #12]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #48]
	ldr r2, [r3, #52]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #56]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #0]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #60]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #4]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #40]
	str r8, [r3, #44]
	str r11, [r3, #8]
	str r12, [r3, #12]
	cmp r6, #0
	beq 2114f
	ldr r1, [r3, #136]
	ldr r2, [r3, #140]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #96]
	ldr r10, [r3, #100]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #160]
	ldr r2, [r3, #164]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #152]
	ldr r10, [r3, #156]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #152]
	str r8, [r3, #156]
	b 2115f
2114:
	ldr r1, [r4, #88]
	ldr r2, [r4, #92]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #152]
	str r1, [r3, #156]
2115:
	ldr r7, [r3, #32]
	ldr r8, [r3, #36]
	ldr r1, [r3, #8]
	ldr r2, [r3, #12]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #16]
	ldr r10, [r3, #24]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #20]
	ldr r10, [r3, #28]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 2116f
	cmp r6, #1
	beq 2118f
	cmp r6, #2
	beq 2120f
	cmp r6, #3
	beq 2122f
	movw r9, #3404
	movt r9, #39952
	movw r10, #26564
	movt r10, #17181
	b 2123f
2122:
	movw r9, #14828
	movt r9, #6756
	movw r10, #520
	movt r10, #36039
2123:
	b 2121f
2120:
	movw r9, #48688
	movt r9, #1620
	movw r10, #20899
	movt r10, #51052
2121:
	b 2119f
2118:
	movw r9, #3812
	movt r9, #48879
	movw r10, #32711
	movt r10, #48985
2119:
	b 2117f
2116:
	movw r9, #46306
	movt r9, #54783
	movw r10, #32195
	movt r10, #21772
2117:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #152]
	ldr r10, [r3, #156]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #0]
	ldr r12, [r3, #4]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #40]
	ldr r2, [r3, #44]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #48]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #56]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #52]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #60]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #32]
	str r8, [r3, #36]
	str r11, [r3, #0]
	str r12, [r3, #4]
	cmp r6, #0
	beq 2124f
	ldr r1, [r3, #144]
	ldr r2, [r3, #148]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #104]
	ldr r10, [r3, #108]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #168]
	ldr r2, [r3, #172]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #160]
	ldr r10, [r3, #164]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #160]
	str r8, [r3, #164]
	b 2125f
2124:
	ldr r1, [r4, #96]
	ldr r2, [r4, #100]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #160]
	str r1, [r3, #164]
2125:
	ldr r7, [r3, #24]
	ldr r8, [r3, #28]
	ldr r1, [r3, #0]
	ldr r2, [r3, #4]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #8]
	ldr r10, [r3, #16]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #12]
	ldr r10, [r3, #20]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 2126f
	cmp r6, #1
	beq 2128f
	cmp r6, #2
	beq 2130f
	cmp r6, #3
	beq 2132f
	movw r9, #17078
	movt r9, #52030
	movw r10, #54462
	movt r10, #19653
	b 2133f
2132:
	movw r9, #7720
	movt r9, #9059
	movw r10, #65530
	movt r10, #37054
2133:
	b 2131f
2130:
	movw r9, #21016
	movt r9, #55023
	movw r10, #59417
	movt r10, #53650
2131:
	b 2129f
2128:
	movw r9, #36802
	movt r9, #15784
	movw r10, #3059
	movt r10, #50912
2129:
	b 2127f
2126:
	movw r9, #35183
	movt r9, #62075
	movw r10, #23924
	movt r10, #29374
2127:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #160]
	ldr r10, [r3, #164]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #56]
	ldr r12, [r3, #60]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #32]
	ldr r2, [r3, #36]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #40]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #48]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #44]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #52]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #24]
	str r8, [r3, #28]
	str r11, [r3, #56]
	str r12, [r3, #60]
	cmp r6, #0
	beq 2134f
	ldr r1, [r3, #152]
	ldr r2, [r3, #156]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #112]
	ldr r10, [r3, #116]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #176]
	ldr r2, [r3, #180]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #168]
	ldr r10, [r3, #172]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #168]
	str r8, [r3, #172]
	b 2135f
2134:
	ldr r1, [r4, #104]
	ldr r2, [r4, #108]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #168]
	str r1, [r3, #172]
2135:
	ldr r7, [r3, #16]
	ldr r8, [r3, #20]
	ldr r1, [r3, #56]
	ldr r2, [r3, #60]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #0]
	ldr r10, [r3, #8]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #4]
	ldr r10, [r3, #12]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 2136f
	cmp r6, #1
	beq 2138f
	cmp r6, #2
	beq 2140f
	cmp r6, #3
	beq 2142f
	movw r9, #32298
	movt r9, #64613
	movw r10, #10652
	movt r10, #22911
	b 2143f
2142:
	movw r9, #48617
	movt r9, #56962
	movw r10, #27883
	movt r10, #42064
2143:
	b 2141f
2140:
	movw r9, #43280
	movt r9, #21861
	movw r10, #1572
	movt r10, #54937
2141:
	b 2139f
2138:
	movw r9, #42789
	movt r9, #37642
	movw r10, #37191
	movt r10, #54695
2139:
	b 2137f
2136:
	movw r9, #38577
	movt r9, #15126
	movw r10, #45566
	movt r10, #32990
2137:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #168]
	ldr r10, [r3, #172]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #48]
	ldr r12, [r3, #52]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #24]
	ldr r2, [r3, #28]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #32]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #40]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #36]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #44]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #16]
	str r8, [r3, #20]
	str r11, [r3, #48]
	str r12, [r3, #52]
	cmp r6, #0
	beq 2144f
	ldr r1, [r3, #160]
	ldr r2, [r3, #164]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #120]
	ldr r10, [r3, #124]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #184]
	ldr r2, [r3, #188]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #176]
	ldr r10, [r3, #180]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #176]
	str r8, [r3, #180]
	b 2145f
2144:
	ldr r1, [r4, #112]
	ldr r2, [r4, #116]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #176]
	str r1, [r3, #180]
2145:
	ldr r7, [r3, #8]
	ldr r8, [r3, #12]
	ldr r1, [r3, #48]
	ldr r2, [r3, #52]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #56]
	ldr r10, [r3, #0]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #60]
	ldr r10, [r3, #4]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 2146f
	cmp r6, #1
	beq 2148f
	cmp r6, #2
	beq 2150f
	cmp r6, #3
	beq 2152f
	movw r9, #64236
	movt r9, #15062
	movw r10, #28587
	movt r10, #24523
	b 2153f
2152:
	movw r9, #30997
	movt r9, #45766
	movw r10, #41975
	movt r10, #48889
2153:
	b 2151f
2150:
	movw r9, #8234
	movt r9, #22385
	movw r10, #13701
	movt r10, #62478
2151:
	b 2149f
2148:
	movw r9, #33391
	movt r9, #57347
	movw r10, #25425
	movt r10, #1738
2149:
	b 2147f
2146:
	movw r9, #4661
	movt r9, #9671
	movw r10, #1703
	movt r10, #39900
2147:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #176]
	ldr r10, [r3, #180]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #40]
	ldr r12, [r3, #44]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #16]
	ldr r2, [r3, #20]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #24]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #32]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #28]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #36]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #8]
	str r8, [r3, #12]
	str r11, [r3, #40]
	str r12, [r3, #44]
	cmp r6, #0
	beq 2154f
	ldr r1, [r3, #168]
	ldr r2, [r3, #172]
	lsr r7, r1, #19
	eor r7, r7, r2, lsl #13
	eor r7, r7, r2, lsr #29
	eor r7, r7, r1, lsl #3
	eor r7, r7, r1, lsr #6
	eor r7, r7, r2, lsl #26
	lsr r8, r2, #19
	eor r8, r8, r1, lsl #13
	eor r8, r8, r1, lsr #29
	eor r8, r8, r2, lsl #3
	eor r8, r8, r2, lsr #6
	ldr r9, [r3, #128]
	ldr r10, [r3, #132]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r1, [r3, #64]
	ldr r2, [r3, #68]
	lsr r9, r1, #1
	eor r9, r9, r2, lsl #31
	eor r9, r9, r1, lsr #8
	eor r9, r9, r2, lsl #24
	eor r9, r9, r1, lsr #7
	eor r9, r9, r2, lsl #25
	lsr r10, r2, #1
	eor r10, r10, r1, lsl #31
	eor r10, r10, r2, lsr #8
	eor r10, r10, r1, lsl #24
	eor r10, r10, r2, lsr #7
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #184]
	ldr r10, [r3, #188]
	adds r7, r7, r9
	adc r8, r8, r10
	str r7, [r3, #184]
	str r8, [r3, #188]
	b 2155f
2154:
	ldr r1, [r4, #120]
	ldr r2, [r4, #124]
	rev r1, r1
	rev r2, r2
	str r2, [r3, #184]
	str r1, [r3, #188]
2155:
	ldr r7, [r3, #0]
	ldr r8, [r3, #4]
	ldr r1, [r3, #40]
	ldr r2, [r3, #44]
	lsr r9, r1, #14
	eor r9, r9, r2, lsl #18
	eor r9, r9, r1, lsr #18
	eor r9, r9, r2, lsl #14
	eor r9, r9, r2, lsr #9
	eor r9, r9, r1, lsl #23
	lsr r10, r2, #14
	eor r10, r10, r1, lsl #18
	eor r10, r10, r2, lsr #18
	eor r10, r10, r1, lsl #14
	eor r10, r10, r1, lsr #9
	eor r10, r10, r2, lsl #23
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #48]
	ldr r10, [r3, #56]
	eor r9, r9, r10
	and r9, r9, r1
	eor r9, r9, r10
	ldr r1, [r3, #52]
	ldr r10, [r3, #60]
	eor r1, r1, r10
	and r1, r1, r2
	eor r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	cmp r6, #0
	beq 2156f
	cmp r6, #1
	beq 2158f
	cmp r6, #2
	beq 2160f
	cmp r6, #3
	beq 2162f
	movw r9, #22551
	movt r9, #19015
	movw r10, #6540
	movt r10, #27716
	b 2163f
2162:
	movw r9, #21291
	movt r9, #58226
	movw r10, #30962
	movt r10, #50801
2163:
	b 2161f
2160:
	movw r9, #53688
	movt r9, #12987
	movw r10, #41072
	movt r10, #4202
2161:
	b 2159f
2158:
	movw r9, #28272
	movt r9, #2574
	movw r10, #10599
	movt r10, #5161
2159:
	b 2157f
2156:
	movw r9, #9876
	movt r9, #53097
	movw r10, #61812
	movt r10, #49563
2157:
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #184]
	ldr r10, [r3, #188]
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r11, [r3, #32]
	ldr r12, [r3, #36]
	adds r11, r11, r7
	adc r12, r12, r8
	ldr r1, [r3, #8]
	ldr r2, [r3, #12]
	lsr r9, r1, #28
	eor r9, r9, r2, lsl #4
	eor r9, r9, r2, lsr #2
	eor r9, r9, r1, lsl #30
	eor r9, r9, r2, lsr #7
	eor r9, r9, r1, lsl #25
	lsr r10, r2, #28
	eor r10, r10, r1, lsl #4
	eor r10, r10, r1, lsr #2
	eor r10, r10, r2, lsl #30
	eor r10, r10, r1, lsr #7
	eor r10, r10, r2, lsl #25
	adds r7, r7, r9
	adc r8, r8, r10
	ldr r9, [r3, #16]
	and r10, r1, r9
	orr r9, r1, r9
	ldr r1, [r3, #24]
	and r9, r9, r1
	orr r9, r9, r10
	ldr r1, [r3, #20]
	and r10, r2, r1
	orr r1, r2, r1
	ldr r2, [r3, #28]
	and r1, r1, r2
	orr r1, r1, r10
	adds r7, r7, r9
	adc r8, r8, r1
	str r7, [r3, #0]
	str r8, [r3, #4]
	str r11, [r3, #32]
	str r12, [r3, #36]
	add r6, r6, #1
	cmp r6, #5
	bne 23b
	ldr r9, [r3, #0]
	ldr r10, [r3, #4]
	ldr r1, [r0, #0]
	ldr r2, [r0, #4]
	adds r9, r9, r1
	adc r10, r10, r2
	str r9, [r0, #0]
	str r10, [r0, #4]
	ldr r9, [r3, #8]
	ldr r10, [r3, #12]
	ldr r1, [r0, #8]
	ldr r2, [r0, #12]
	adds r9, r9, r1
	adc r10, r10, r2
	str r9, [r0, #8]
	str r10, [r0, #12]
	ldr r9, [r3, #16]
	ldr r10, [r3, #20]
	ldr r1, [r0, #16]
	ldr r2, [r0, #20]
	adds r9, r9, r1
	adc r10, r10, r2
	str r9, [r0, #16]
	str r10, [r0, #20]
	ldr r9, [r3, #24]
	ldr r10, [r3, #28]
	ldr r1, [r0, #24]
	ldr r2, [r0, #28]
	adds r9, r9, r1
	adc r10, r10, r2
	str r9, [r0, #24]
	str r10, [r0, #28]
	ldr r9, [r3, #32]
	ldr r10, [r3, #36]
	ldr r1, [r0, #32]
	ldr r2, [r0, #36]
	adds r9, r9, r1
	adc r10, r10, r2
	str r9, [r0, #32]
	str r10, [r0, #36]
	ldr r9, [r3, #40]
	ldr r10, [r3, #44]
	ldr r1, [r0, #40]
	ldr r2, [r0, #44]
	adds r9, r9, r1
	adc r10, r10, r2
	str r9, [r0, #40]
	str r10, [r0, #44]
	ldr r9, [r3, #48]
	ldr r10, [r3, #52]
	ldr r1, [r0, #48]
	ldr r2, [r0, #52]
	adds r9, r9, r1
	adc r10, r10, r2
	str r9, [r0, #48]
	str r10, [r0, #52]
	ldr r9, [r3, #56]
	ldr r10, [r3, #60]
	ldr r1, [r0, #56]
	ldr r2, [r0, #60]
	adds r9, r9, r1
	adc r10, r10, r2
	str r9, [r0, #56]
	str r10, [r0, #60]
	add r4, r4, #128
	subs r5, r5, #1
	bne 22b
	b 21f
20:
21:
	ldr r4, [r3, #192]
	ldr r5, [r3, #196]
	ldr r6, [r3, #200]
	ldr r7, [r3, #204]
	ldr r8, [r3, #208]
	ldr r9, [r3, #212]
	ldr r10, [r3, #216]
	ldr r11, [r3, #220]
	bx lr
