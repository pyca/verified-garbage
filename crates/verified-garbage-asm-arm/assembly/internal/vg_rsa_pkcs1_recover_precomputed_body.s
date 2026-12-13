// The functions of `src/internal/vg_rsa_pkcs1_recover_precomputed_body.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_recover_precomputed_body:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #2080
	add r12, sp, #0
	ldr r0, [sp, #2152]
	ldr r1, [sp, #2092]
	sub r0, r0, r1
	cmp r0, #0
	bne 20f
	add r12, sp, #0
	ldr r0, [sp, #2136]
	str r0, [r12, #0]
	ldr r0, [sp, #2140]
	str r0, [r12, #4]
	ldr r0, [sp, #2148]
	str r0, [r12, #8]
	ldr r0, [sp, #2092]
	str r0, [r12, #12]
	ldr r0, [sp, #2156]
	str r0, [r12, #16]
	ldr r0, [sp, #2160]
	str r0, [r12, #20]
	add r0, r12, #32
	ldr r1, [sp, #2092]
	ldr r2, [sp, #2164]
	ldr r3, [sp, #2168]
	ldr r12, [sp, #2120]
	blx r12
	add r12, sp, #0
	str r0, [r12, #24]
	add r0, r12, #1056
	ldr r3, [sp, #2092]
	ldr lr, [sp, #2084]
	add r1, r12, #32
	add r1, r1, r3
	sub r1, r1, lr
	ldr r2, [sp, #2144]
	cmp r2, #0
	beq 22f
	cmp r2, #1
	beq 24f
	cmp r2, #2
	beq 26f
	cmp r2, #3
	beq 28f
	cmp r2, #4
	beq 210f
	cmp r2, #5
	beq 212f
	cmp r2, #6
	beq 214f
	cmp r2, #7
	beq 216f
	cmp r2, #8
	beq 218f
	cmp r2, #9
	beq 220f
	cmp r2, #10
	beq 222f
	cmp r2, #11
	beq 224f
	mov r3, #0
	b 225f
224:
	cmp lr, #64
	bne 226f
	sub r2, r3, #94
	lsr r2, r2, #31
	cmp r2, #0
	bne 228f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #86
	mov r2, #255
230:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 230b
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
231:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 231b
	mov r3, #1
	b 229f
228:
	mov r3, #0
229:
	b 227f
226:
	mov r3, #0
227:
225:
	b 223f
222:
	cmp lr, #48
	bne 232f
	sub r2, r3, #78
	lsr r2, r2, #31
	cmp r2, #0
	bne 234f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #70
	mov r2, #255
236:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 236b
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
237:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 237b
	mov r3, #1
	b 235f
234:
	mov r3, #0
235:
	b 233f
232:
	mov r3, #0
233:
223:
	b 221f
220:
	cmp lr, #32
	bne 238f
	sub r2, r3, #62
	lsr r2, r2, #31
	cmp r2, #0
	bne 240f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #54
	mov r2, #255
242:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 242b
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
243:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 243b
	mov r3, #1
	b 241f
240:
	mov r3, #0
241:
	b 239f
238:
	mov r3, #0
239:
221:
	b 219f
218:
	cmp lr, #28
	bne 244f
	sub r2, r3, #58
	lsr r2, r2, #31
	cmp r2, #0
	bne 246f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #50
	mov r2, #255
248:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 248b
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
249:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 249b
	mov r3, #1
	b 247f
246:
	mov r3, #0
247:
	b 245f
244:
	mov r3, #0
245:
219:
	b 217f
216:
	cmp lr, #32
	bne 250f
	sub r2, r3, #62
	lsr r2, r2, #31
	cmp r2, #0
	bne 252f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #54
	mov r2, #255
254:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 254b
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
255:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 255b
	mov r3, #1
	b 253f
252:
	mov r3, #0
253:
	b 251f
250:
	mov r3, #0
251:
217:
	b 215f
214:
	cmp lr, #28
	bne 256f
	sub r2, r3, #58
	lsr r2, r2, #31
	cmp r2, #0
	bne 258f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #50
	mov r2, #255
260:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 260b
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
261:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 261b
	mov r3, #1
	b 259f
258:
	mov r3, #0
259:
	b 257f
256:
	mov r3, #0
257:
215:
	b 213f
212:
	cmp lr, #64
	bne 262f
	sub r2, r3, #94
	lsr r2, r2, #31
	cmp r2, #0
	bne 264f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #86
	mov r2, #255
266:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 266b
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
267:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 267b
	mov r3, #1
	b 265f
264:
	mov r3, #0
265:
	b 263f
262:
	mov r3, #0
263:
213:
	b 211f
210:
	cmp lr, #48
	bne 268f
	sub r2, r3, #78
	lsr r2, r2, #31
	cmp r2, #0
	bne 270f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #70
	mov r2, #255
272:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 272b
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
273:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 273b
	mov r3, #1
	b 271f
270:
	mov r3, #0
271:
	b 269f
268:
	mov r3, #0
269:
211:
	b 29f
28:
	cmp lr, #32
	bne 274f
	sub r2, r3, #62
	lsr r2, r2, #31
	cmp r2, #0
	bne 276f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #54
	mov r2, #255
278:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 278b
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
279:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 279b
	mov r3, #1
	b 277f
276:
	mov r3, #0
277:
	b 275f
274:
	mov r3, #0
275:
29:
	b 27f
26:
	cmp lr, #28
	bne 280f
	sub r2, r3, #58
	lsr r2, r2, #31
	cmp r2, #0
	bne 282f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #50
	mov r2, #255
284:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 284b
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
285:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 285b
	mov r3, #1
	b 283f
282:
	mov r3, #0
283:
	b 281f
280:
	mov r3, #0
281:
27:
	b 25f
24:
	cmp lr, #20
	bne 286f
	sub r2, r3, #46
	lsr r2, r2, #31
	cmp r2, #0
	bne 288f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #38
	mov r2, #255
290:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 290b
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
291:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 291b
	mov r3, #1
	b 289f
288:
	mov r3, #0
289:
	b 287f
286:
	mov r3, #0
287:
25:
	b 23f
22:
	cmp lr, #16
	bne 292f
	sub r2, r3, #45
	lsr r2, r2, #31
	cmp r2, #0
	bne 294f
	mov r2, #0
	strb r2, [r0, #0]
	mov r2, #1
	strb r2, [r0, #1]
	add r0, r0, #2
	sub r3, r3, #37
	mov r2, #255
296:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs r3, r3, #1
	bne 296b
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
297:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 297b
	mov r3, #1
	b 295f
294:
	mov r3, #0
295:
	b 293f
292:
	mov r3, #0
293:
23:
	add r12, sp, #0
	str r3, [r12, #28]
	add r0, r12, #32
	add r1, r12, #1056
	ldr lr, [sp, #2092]
	mov r2, #0
298:
	ldrb r3, [r0, #0]
	ldrb r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 298b
	add r12, sp, #0
	ldr r0, [sp, #24]
	ldr r3, [sp, #28]
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	mov r2, #1
	sub r1, r2, r1
	and r0, r0, r3
	and r3, r0, r1
	add r12, sp, #0
	ldr r0, [sp, #2080]
	add r1, r12, #32
	ldr r2, [sp, #2092]
	add r1, r1, r2
	ldr lr, [sp, #2084]
	sub r1, r1, lr
299:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 299b
	add r12, sp, #0
	mov r2, #0
	sub r2, r2, r3
	ldr r0, [sp, #2080]
	ldr lr, [sp, #2084]
2100:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2100b
	mov r0, r3
	b 21f
20:
	add r12, sp, #0
	ldr r0, [sp, #2080]
	ldr lr, [sp, #2084]
	mov r2, #0
2101:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2101b
	mov r0, #0
21:
	add sp, sp, #2080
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
