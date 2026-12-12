// The functions of `src/internal/vg_dsa_table2_32.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_table2_32:
	mov r12, r0
	str r4, [r12, #8]
	str r5, [r12, #12]
	str r6, [r12, #16]
	str r7, [r12, #20]
	str r8, [r12, #24]
	str r9, [r12, #28]
	str r10, [r12, #32]
	str r11, [r12, #36]
	str lr, [r12, #40]
	movw r11, #2632
	add r11, r12, r11
	movw r10, #2104
	add r10, r12, r10
	movw r9, #2360
	add r9, r12, r9
20:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 20b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #1840
	add r10, r12, r10
	movw r9, #2096
	add r9, r12, r9
21:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 21b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #3424
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
22:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 22b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
23:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 23b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #2104
	add r10, r12, r10
	movw r9, #2360
	add r9, r12, r9
24:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 24b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #3688
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
25:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 25b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
26:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 26b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #2104
	add r10, r12, r10
	movw r9, #2360
	add r9, r12, r9
27:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 27b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #4480
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
28:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 28b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
29:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 29b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
210:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 210b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #3952
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
211:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 211b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #3952
	add r10, r12, r10
	movw r9, #4208
	add r9, r12, r9
212:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 212b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
213:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 213b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #4216
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
214:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 214b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
215:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 215b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
216:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 216b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #4744
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
217:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 217b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
218:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 218b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #3952
	add r10, r12, r10
	movw r9, #4208
	add r9, r12, r9
219:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 219b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #5008
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
220:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 220b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
221:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 221b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #4216
	add r10, r12, r10
	movw r9, #4472
	add r9, r12, r9
222:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 222b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #5272
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
223:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 223b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
224:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 224b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
225:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 225b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #5536
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
226:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 226b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #5536
	add r10, r12, r10
	movw r9, #5792
	add r9, r12, r9
227:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 227b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
228:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 228b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #5800
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
229:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 229b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #5536
	add r10, r12, r10
	movw r9, #5792
	add r9, r12, r9
230:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 230b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #3952
	add r10, r12, r10
	movw r9, #4208
	add r9, r12, r9
231:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 231b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #6064
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
232:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 232b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #5536
	add r10, r12, r10
	movw r9, #5792
	add r9, r12, r9
233:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 233b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #4216
	add r10, r12, r10
	movw r9, #4472
	add r9, r12, r9
234:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 234b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #6328
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
235:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 235b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #5536
	add r10, r12, r10
	movw r9, #5792
	add r9, r12, r9
236:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 236b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
237:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 237b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #6592
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
238:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 238b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #6592
	add r10, r12, r10
	movw r9, #6848
	add r9, r12, r9
239:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 239b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
240:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 240b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #6856
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
241:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 241b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #6592
	add r10, r12, r10
	movw r9, #6848
	add r9, r12, r9
242:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 242b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #3952
	add r10, r12, r10
	movw r9, #4208
	add r9, r12, r9
243:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 243b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #7120
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
244:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 244b
	movw r11, #2632
	add r11, r12, r11
	movw r10, #6592
	add r10, r12, r10
	movw r9, #6848
	add r9, r12, r9
245:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 245b
	movw r11, #2896
	add r11, r12, r11
	movw r10, #4216
	add r10, r12, r10
	movw r9, #4472
	add r9, r12, r9
246:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 246b
	mov r11, r12
	bl {vg_dsa_mul_32}
	movw r11, #7384
	add r11, r12, r11
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
247:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 247b
	movw r10, #784
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
248:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	movw r6, #65535
	movw r0, #784
	add r0, r12, r0
	movw r1, #2104
	add r1, r12, r1
249:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1840
	add r8, r12, r8
	movw r9, #2096
	add r9, r12, r9
250:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 250b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
251:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 251b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1840
	add r8, r12, r8
	movw r9, #2096
	add r9, r12, r9
252:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 252b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
253:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 253b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #2360
	add r9, r12, r9
	cmp r1, r9
	bne 249b
	movw r6, #65535
	mov r3, #1
	movw r10, #1296
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #520
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
254:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 254b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1296
	add r10, r12, r10
	movw r8, #520
	add r8, r12, r8
	movw r1, #2632
	add r1, r12, r1
	movw r9, #776
	add r9, r12, r9
255:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 255b
	ldr r4, [r12, #8]
	ldr r5, [r12, #12]
	ldr r6, [r12, #16]
	ldr r7, [r12, #20]
	ldr r8, [r12, #24]
	ldr r9, [r12, #28]
	ldr r10, [r12, #32]
	ldr r11, [r12, #36]
	ldr lr, [r12, #40]
	bx lr
	.p2align 5
