// The functions of `src/internal/vg_dsa_table2_32_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_table2_32_umaal:
	mov r12, r0
	str r4, [r12, #8]
	str r5, [r12, #12]
	str r6, [r12, #16]
	str r7, [r12, #20]
	str r8, [r12, #24]
	str r9, [r12, #28]
	str r10, [r12, #32]
	str lr, [r12, #36]
	movw lr, #2632
	add lr, r12, lr
	movw r10, #2104
	add r10, r12, r10
	movw r9, #2360
	add r9, r12, r9
20:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 20b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #1840
	add r10, r12, r10
	movw r9, #2096
	add r9, r12, r9
21:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 21b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #3424
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
22:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 22b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
23:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 23b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #2104
	add r10, r12, r10
	movw r9, #2360
	add r9, r12, r9
24:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 24b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #3688
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
25:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 25b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
26:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 26b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #2104
	add r10, r12, r10
	movw r9, #2360
	add r9, r12, r9
27:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 27b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #4480
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
28:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 28b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
29:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 29b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
210:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 210b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #3952
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
211:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 211b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #3952
	add r10, r12, r10
	movw r9, #4208
	add r9, r12, r9
212:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 212b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
213:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 213b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #4216
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
214:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 214b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
215:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 215b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
216:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 216b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #4744
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
217:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 217b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
218:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 218b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #3952
	add r10, r12, r10
	movw r9, #4208
	add r9, r12, r9
219:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 219b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #5008
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
220:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 220b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
221:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 221b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #4216
	add r10, r12, r10
	movw r9, #4472
	add r9, r12, r9
222:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 222b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #5272
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
223:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 223b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
224:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 224b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
225:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 225b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #5536
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
226:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 226b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #5536
	add r10, r12, r10
	movw r9, #5792
	add r9, r12, r9
227:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 227b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
228:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 228b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #5800
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
229:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 229b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #5536
	add r10, r12, r10
	movw r9, #5792
	add r9, r12, r9
230:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 230b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #3952
	add r10, r12, r10
	movw r9, #4208
	add r9, r12, r9
231:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 231b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #6064
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
232:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 232b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #5536
	add r10, r12, r10
	movw r9, #5792
	add r9, r12, r9
233:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 233b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #4216
	add r10, r12, r10
	movw r9, #4472
	add r9, r12, r9
234:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 234b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #6328
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
235:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 235b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #5536
	add r10, r12, r10
	movw r9, #5792
	add r9, r12, r9
236:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 236b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #4480
	add r10, r12, r10
	movw r9, #4736
	add r9, r12, r9
237:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 237b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #6592
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
238:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 238b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #6592
	add r10, r12, r10
	movw r9, #6848
	add r9, r12, r9
239:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 239b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #3688
	add r10, r12, r10
	movw r9, #3944
	add r9, r12, r9
240:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 240b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #6856
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
241:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 241b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #6592
	add r10, r12, r10
	movw r9, #6848
	add r9, r12, r9
242:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 242b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #3952
	add r10, r12, r10
	movw r9, #4208
	add r9, r12, r9
243:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 243b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #7120
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
244:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 244b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #6592
	add r10, r12, r10
	movw r9, #6848
	add r9, r12, r9
245:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 245b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #4216
	add r10, r12, r10
	movw r9, #4472
	add r9, r12, r9
246:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 246b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	movw lr, #7384
	add lr, r12, lr
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
247:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 247b
	movw lr, #2632
	add lr, r12, lr
	movw r10, #3424
	add r10, r12, r10
	movw r9, #3680
	add r9, r12, r9
248:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 248b
	ldr r4, [r12, #8]
	ldr r5, [r12, #12]
	ldr r6, [r12, #16]
	ldr r7, [r12, #20]
	ldr r8, [r12, #24]
	ldr r9, [r12, #28]
	ldr r10, [r12, #32]
	ldr lr, [r12, #36]
	bx lr
	.p2align 6
