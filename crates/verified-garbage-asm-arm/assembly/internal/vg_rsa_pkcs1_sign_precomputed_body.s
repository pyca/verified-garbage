// The functions of `src/internal/vg_rsa_pkcs1_sign_precomputed_body.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_sign_precomputed_body:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #1120
	add r12, sp, #0
	add r0, r12, #72
	ldr r1, [sp, #1188]
	ldr r2, [sp, #1184]
	ldr r3, [sp, #1132]
	ldr lr, [sp, #1192]
	cmp r2, #0
	beq 20f
	cmp r2, #1
	beq 22f
	cmp r2, #2
	beq 24f
	cmp r2, #3
	beq 26f
	cmp r2, #4
	beq 28f
	cmp r2, #5
	beq 210f
	cmp r2, #6
	beq 212f
	cmp r2, #7
	beq 214f
	cmp r2, #8
	beq 216f
	cmp r2, #9
	beq 218f
	cmp r2, #10
	beq 220f
	cmp r2, #11
	beq 222f
	mov r3, #0
	b 223f
222:
	cmp lr, #64
	bne 224f
	sub r2, r3, #94
	lsr r2, r2, #31
	cmp r2, #0
	bne 226f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #86
	mov r2, #255
228:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 228b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #81
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #13
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #9
	strb r2, [r0, #6]
	mov r2, #96
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #1
	strb r2, [r0, #10]
	mov r2, #101
	strb r2, [r0, #11]
	mov r2, #3
	strb r2, [r0, #12]
	mov r2, #4
	strb r2, [r0, #13]
	mov r2, #2
	strb r2, [r0, #14]
	mov r2, #10
	strb r2, [r0, #15]
	mov r2, #5
	strb r2, [r0, #16]
	mov r2, #0
	strb r2, [r0, #17]
	mov r2, #4
	strb r2, [r0, #18]
	mov r2, #64
	strb r2, [r0, #19]
	add r0, r0, #20
	mov lr, #64
229:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 229b
	mov r3, #1
	b 227f
226:
	mov r3, #0
227:
	b 225f
224:
	mov r3, #0
225:
223:
	b 221f
220:
	cmp lr, #48
	bne 230f
	sub r2, r3, #78
	lsr r2, r2, #31
	cmp r2, #0
	bne 232f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #70
	mov r2, #255
234:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 234b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #65
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #13
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #9
	strb r2, [r0, #6]
	mov r2, #96
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #1
	strb r2, [r0, #10]
	mov r2, #101
	strb r2, [r0, #11]
	mov r2, #3
	strb r2, [r0, #12]
	mov r2, #4
	strb r2, [r0, #13]
	mov r2, #2
	strb r2, [r0, #14]
	mov r2, #9
	strb r2, [r0, #15]
	mov r2, #5
	strb r2, [r0, #16]
	mov r2, #0
	strb r2, [r0, #17]
	mov r2, #4
	strb r2, [r0, #18]
	mov r2, #48
	strb r2, [r0, #19]
	add r0, r0, #20
	mov lr, #48
235:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 235b
	mov r3, #1
	b 233f
232:
	mov r3, #0
233:
	b 231f
230:
	mov r3, #0
231:
221:
	b 219f
218:
	cmp lr, #32
	bne 236f
	sub r2, r3, #62
	lsr r2, r2, #31
	cmp r2, #0
	bne 238f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #54
	mov r2, #255
240:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 240b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #49
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #13
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #9
	strb r2, [r0, #6]
	mov r2, #96
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #1
	strb r2, [r0, #10]
	mov r2, #101
	strb r2, [r0, #11]
	mov r2, #3
	strb r2, [r0, #12]
	mov r2, #4
	strb r2, [r0, #13]
	mov r2, #2
	strb r2, [r0, #14]
	mov r2, #8
	strb r2, [r0, #15]
	mov r2, #5
	strb r2, [r0, #16]
	mov r2, #0
	strb r2, [r0, #17]
	mov r2, #4
	strb r2, [r0, #18]
	mov r2, #32
	strb r2, [r0, #19]
	add r0, r0, #20
	mov lr, #32
241:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 241b
	mov r3, #1
	b 239f
238:
	mov r3, #0
239:
	b 237f
236:
	mov r3, #0
237:
219:
	b 217f
216:
	cmp lr, #28
	bne 242f
	sub r2, r3, #58
	lsr r2, r2, #31
	cmp r2, #0
	bne 244f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #50
	mov r2, #255
246:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 246b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #45
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #13
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #9
	strb r2, [r0, #6]
	mov r2, #96
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #1
	strb r2, [r0, #10]
	mov r2, #101
	strb r2, [r0, #11]
	mov r2, #3
	strb r2, [r0, #12]
	mov r2, #4
	strb r2, [r0, #13]
	mov r2, #2
	strb r2, [r0, #14]
	mov r2, #7
	strb r2, [r0, #15]
	mov r2, #5
	strb r2, [r0, #16]
	mov r2, #0
	strb r2, [r0, #17]
	mov r2, #4
	strb r2, [r0, #18]
	mov r2, #28
	strb r2, [r0, #19]
	add r0, r0, #20
	mov lr, #28
247:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 247b
	mov r3, #1
	b 245f
244:
	mov r3, #0
245:
	b 243f
242:
	mov r3, #0
243:
217:
	b 215f
214:
	cmp lr, #32
	bne 248f
	sub r2, r3, #62
	lsr r2, r2, #31
	cmp r2, #0
	bne 250f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #54
	mov r2, #255
252:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 252b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #49
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #13
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #9
	strb r2, [r0, #6]
	mov r2, #96
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #1
	strb r2, [r0, #10]
	mov r2, #101
	strb r2, [r0, #11]
	mov r2, #3
	strb r2, [r0, #12]
	mov r2, #4
	strb r2, [r0, #13]
	mov r2, #2
	strb r2, [r0, #14]
	mov r2, #6
	strb r2, [r0, #15]
	mov r2, #5
	strb r2, [r0, #16]
	mov r2, #0
	strb r2, [r0, #17]
	mov r2, #4
	strb r2, [r0, #18]
	mov r2, #32
	strb r2, [r0, #19]
	add r0, r0, #20
	mov lr, #32
253:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 253b
	mov r3, #1
	b 251f
250:
	mov r3, #0
251:
	b 249f
248:
	mov r3, #0
249:
215:
	b 213f
212:
	cmp lr, #28
	bne 254f
	sub r2, r3, #58
	lsr r2, r2, #31
	cmp r2, #0
	bne 256f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #50
	mov r2, #255
258:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 258b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #45
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #13
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #9
	strb r2, [r0, #6]
	mov r2, #96
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #1
	strb r2, [r0, #10]
	mov r2, #101
	strb r2, [r0, #11]
	mov r2, #3
	strb r2, [r0, #12]
	mov r2, #4
	strb r2, [r0, #13]
	mov r2, #2
	strb r2, [r0, #14]
	mov r2, #5
	strb r2, [r0, #15]
	mov r2, #5
	strb r2, [r0, #16]
	mov r2, #0
	strb r2, [r0, #17]
	mov r2, #4
	strb r2, [r0, #18]
	mov r2, #28
	strb r2, [r0, #19]
	add r0, r0, #20
	mov lr, #28
259:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 259b
	mov r3, #1
	b 257f
256:
	mov r3, #0
257:
	b 255f
254:
	mov r3, #0
255:
213:
	b 211f
210:
	cmp lr, #64
	bne 260f
	sub r2, r3, #94
	lsr r2, r2, #31
	cmp r2, #0
	bne 262f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #86
	mov r2, #255
264:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 264b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #81
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #13
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #9
	strb r2, [r0, #6]
	mov r2, #96
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #1
	strb r2, [r0, #10]
	mov r2, #101
	strb r2, [r0, #11]
	mov r2, #3
	strb r2, [r0, #12]
	mov r2, #4
	strb r2, [r0, #13]
	mov r2, #2
	strb r2, [r0, #14]
	mov r2, #3
	strb r2, [r0, #15]
	mov r2, #5
	strb r2, [r0, #16]
	mov r2, #0
	strb r2, [r0, #17]
	mov r2, #4
	strb r2, [r0, #18]
	mov r2, #64
	strb r2, [r0, #19]
	add r0, r0, #20
	mov lr, #64
265:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 265b
	mov r3, #1
	b 263f
262:
	mov r3, #0
263:
	b 261f
260:
	mov r3, #0
261:
211:
	b 29f
28:
	cmp lr, #48
	bne 266f
	sub r2, r3, #78
	lsr r2, r2, #31
	cmp r2, #0
	bne 268f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #70
	mov r2, #255
270:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 270b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #65
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #13
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #9
	strb r2, [r0, #6]
	mov r2, #96
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #1
	strb r2, [r0, #10]
	mov r2, #101
	strb r2, [r0, #11]
	mov r2, #3
	strb r2, [r0, #12]
	mov r2, #4
	strb r2, [r0, #13]
	mov r2, #2
	strb r2, [r0, #14]
	mov r2, #2
	strb r2, [r0, #15]
	mov r2, #5
	strb r2, [r0, #16]
	mov r2, #0
	strb r2, [r0, #17]
	mov r2, #4
	strb r2, [r0, #18]
	mov r2, #48
	strb r2, [r0, #19]
	add r0, r0, #20
	mov lr, #48
271:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 271b
	mov r3, #1
	b 269f
268:
	mov r3, #0
269:
	b 267f
266:
	mov r3, #0
267:
29:
	b 27f
26:
	cmp lr, #32
	bne 272f
	sub r2, r3, #62
	lsr r2, r2, #31
	cmp r2, #0
	bne 274f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #54
	mov r2, #255
276:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 276b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #49
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #13
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #9
	strb r2, [r0, #6]
	mov r2, #96
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #1
	strb r2, [r0, #10]
	mov r2, #101
	strb r2, [r0, #11]
	mov r2, #3
	strb r2, [r0, #12]
	mov r2, #4
	strb r2, [r0, #13]
	mov r2, #2
	strb r2, [r0, #14]
	mov r2, #1
	strb r2, [r0, #15]
	mov r2, #5
	strb r2, [r0, #16]
	mov r2, #0
	strb r2, [r0, #17]
	mov r2, #4
	strb r2, [r0, #18]
	mov r2, #32
	strb r2, [r0, #19]
	add r0, r0, #20
	mov lr, #32
277:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 277b
	mov r3, #1
	b 275f
274:
	mov r3, #0
275:
	b 273f
272:
	mov r3, #0
273:
27:
	b 25f
24:
	cmp lr, #28
	bne 278f
	sub r2, r3, #58
	lsr r2, r2, #31
	cmp r2, #0
	bne 280f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #50
	mov r2, #255
282:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 282b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #45
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #13
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #9
	strb r2, [r0, #6]
	mov r2, #96
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #1
	strb r2, [r0, #10]
	mov r2, #101
	strb r2, [r0, #11]
	mov r2, #3
	strb r2, [r0, #12]
	mov r2, #4
	strb r2, [r0, #13]
	mov r2, #2
	strb r2, [r0, #14]
	mov r2, #4
	strb r2, [r0, #15]
	mov r2, #5
	strb r2, [r0, #16]
	mov r2, #0
	strb r2, [r0, #17]
	mov r2, #4
	strb r2, [r0, #18]
	mov r2, #28
	strb r2, [r0, #19]
	add r0, r0, #20
	mov lr, #28
283:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 283b
	mov r3, #1
	b 281f
280:
	mov r3, #0
281:
	b 279f
278:
	mov r3, #0
279:
25:
	b 23f
22:
	cmp lr, #20
	bne 284f
	sub r2, r3, #46
	lsr r2, r2, #31
	cmp r2, #0
	bne 286f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #38
	mov r2, #255
288:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 288b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #33
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #9
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #5
	strb r2, [r0, #6]
	mov r2, #43
	strb r2, [r0, #7]
	mov r2, #14
	strb r2, [r0, #8]
	mov r2, #3
	strb r2, [r0, #9]
	mov r2, #2
	strb r2, [r0, #10]
	mov r2, #26
	strb r2, [r0, #11]
	mov r2, #5
	strb r2, [r0, #12]
	mov r2, #0
	strb r2, [r0, #13]
	mov r2, #4
	strb r2, [r0, #14]
	mov r2, #20
	strb r2, [r0, #15]
	add r0, r0, #16
	mov lr, #20
289:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 289b
	mov r3, #1
	b 287f
286:
	mov r3, #0
287:
	b 285f
284:
	mov r3, #0
285:
23:
	b 21f
20:
	cmp lr, #16
	bne 290f
	sub r2, r3, #45
	lsr r2, r2, #31
	cmp r2, #0
	bne 292f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #37
	mov r2, #255
294:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 294b
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #48
	strb r2, [r0, #1]
	mov r2, #32
	strb r2, [r0, #2]
	mov r2, #48
	strb r2, [r0, #3]
	mov r2, #12
	strb r2, [r0, #4]
	mov r2, #6
	strb r2, [r0, #5]
	mov r2, #8
	strb r2, [r0, #6]
	mov r2, #42
	strb r2, [r0, #7]
	mov r2, #134
	strb r2, [r0, #8]
	mov r2, #72
	strb r2, [r0, #9]
	mov r2, #134
	strb r2, [r0, #10]
	mov r2, #247
	strb r2, [r0, #11]
	mov r2, #13
	strb r2, [r0, #12]
	mov r2, #2
	strb r2, [r0, #13]
	mov r2, #5
	strb r2, [r0, #14]
	mov r2, #5
	strb r2, [r0, #15]
	mov r2, #0
	strb r2, [r0, #16]
	mov r2, #4
	strb r2, [r0, #17]
	mov r2, #16
	strb r2, [r0, #18]
	add r0, r0, #19
	mov lr, #16
295:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 295b
	mov r3, #1
	b 293f
292:
	mov r3, #0
293:
	b 291f
290:
	mov r3, #0
291:
21:
	cmp r3, #0
	beq 296f
	add r12, sp, #0
	ldr r0, [sp, #1176]
	str r0, [r12, #0]
	ldr r0, [sp, #1180]
	str r0, [r12, #4]
	add r0, r12, #72
	str r0, [r12, #8]
	ldr r0, [sp, #1132]
	str r0, [r12, #12]
	ldr r0, [sp, #1196]
	str r0, [r12, #16]
	ldr r0, [sp, #1200]
	str r0, [r12, #20]
	ldr r0, [sp, #1204]
	str r0, [r12, #24]
	ldr r0, [sp, #1208]
	str r0, [r12, #28]
	ldr r0, [sp, #1212]
	str r0, [r12, #32]
	ldr r0, [sp, #1216]
	str r0, [r12, #36]
	ldr r0, [sp, #1220]
	str r0, [r12, #40]
	ldr r0, [sp, #1224]
	str r0, [r12, #44]
	ldr r0, [sp, #1228]
	str r0, [r12, #48]
	ldr r0, [sp, #1232]
	str r0, [r12, #52]
	ldr r0, [sp, #1236]
	str r0, [r12, #56]
	ldr r0, [sp, #1240]
	str r0, [r12, #60]
	ldr r0, [sp, #1244]
	str r0, [r12, #64]
	ldr r0, [sp, #1248]
	str r0, [r12, #68]
	ldr r0, [sp, #1120]
	ldr r1, [sp, #1132]
	ldr r2, [sp, #1128]
	ldr r3, [sp, #1132]
	ldr r12, [sp, #1160]
	blx r12
	add r12, sp, #0
	mov r3, r0
	add r0, r12, #72
	ldr lr, [sp, #1132]
	mov r2, #0
298:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 298b
	mov r0, r3
	b 297f
296:
	add r12, sp, #0
	ldr r0, [sp, #1120]
	ldr lr, [sp, #1132]
	mov r2, #0
299:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 299b
	mov r0, #0
297:
	add sp, sp, #1120
	ldr r4, [sp, #16]
	ldr r5, [sp, #20]
	ldr r6, [sp, #24]
	ldr r7, [sp, #28]
	ldr r8, [sp, #32]
	ldr r9, [sp, #36]
	ldr r10, [sp, #40]
	ldr r11, [sp, #44]
	ldr lr, [sp, #52]
	ldr r12, [sp], #56
	bx lr
	.p2align 6
