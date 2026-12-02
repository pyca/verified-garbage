// The functions of `src/internal/vg_rsa_pkcs1_encode.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_encode:
	sub w0, w10, #0
	cbz w0, 20f
	sub w0, w10, #1
	cbz w0, 22f
	sub w0, w10, #2
	cbz w0, 24f
	sub w0, w10, #3
	cbz w0, 26f
	sub w0, w10, #4
	cbz w0, 28f
	sub w0, w10, #5
	cbz w0, 210f
	sub w0, w10, #6
	cbz w0, 212f
	sub w0, w10, #7
	cbz w0, 214f
	sub w0, w10, #8
	cbz w0, 216f
	sub w0, w10, #9
	cbz w0, 218f
	sub w0, w10, #10
	cbz w0, 220f
	sub w0, w10, #11
	cbz w0, 222f
	movz x13, #2048, lsl #0
	movz x15, #0, lsl #0
	b 223f
222:
	movz x13, #83, lsl #0
	movz x15, #64, lsl #0
223:
	b 221f
220:
	movz x13, #67, lsl #0
	movz x15, #48, lsl #0
221:
	b 219f
218:
	movz x13, #51, lsl #0
	movz x15, #32, lsl #0
219:
	b 217f
216:
	movz x13, #47, lsl #0
	movz x15, #28, lsl #0
217:
	b 215f
214:
	movz x13, #51, lsl #0
	movz x15, #32, lsl #0
215:
	b 213f
212:
	movz x13, #47, lsl #0
	movz x15, #28, lsl #0
213:
	b 211f
210:
	movz x13, #83, lsl #0
	movz x15, #64, lsl #0
211:
	b 29f
28:
	movz x13, #67, lsl #0
	movz x15, #48, lsl #0
29:
	b 27f
26:
	movz x13, #51, lsl #0
	movz x15, #32, lsl #0
27:
	b 25f
24:
	movz x13, #47, lsl #0
	movz x15, #28, lsl #0
25:
	b 23f
22:
	movz x13, #35, lsl #0
	movz x15, #20, lsl #0
23:
	b 21f
20:
	movz x13, #34, lsl #0
	movz x15, #16, lsl #0
21:
	sub x0, x12, x15
	cbnz x0, 224f
	add x0, x13, #11
	sub x0, x9, x0
	lsr x0, x0, #63
	cbnz x0, 226f
	add x14, x8, #0
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	sub x13, x9, x13
	sub x13, x13, #3
	movz x15, #255, lsl #0
228:
	strb w15, [x14, #0]
	add x14, x14, #1
	sub x13, x13, #1
	cbnz x13, 228b
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	sub w0, w10, #0
	cbz w0, 229f
	sub w0, w10, #1
	cbz w0, 231f
	sub w0, w10, #2
	cbz w0, 233f
	sub w0, w10, #3
	cbz w0, 235f
	sub w0, w10, #4
	cbz w0, 237f
	sub w0, w10, #5
	cbz w0, 239f
	sub w0, w10, #6
	cbz w0, 241f
	sub w0, w10, #7
	cbz w0, 243f
	sub w0, w10, #8
	cbz w0, 245f
	sub w0, w10, #9
	cbz w0, 247f
	sub w0, w10, #10
	cbz w0, 249f
	sub w0, w10, #11
	cbz w0, 251f
	b 252f
251:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #81, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #96, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #101, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #10, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #64, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
252:
	b 250f
249:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #65, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #96, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #101, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
250:
	b 248f
247:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #49, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #96, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #101, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #8, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #32, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
248:
	b 246f
245:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #45, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #96, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #101, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #7, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #28, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
246:
	b 244f
243:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #49, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #96, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #101, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #32, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
244:
	b 242f
241:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #45, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #96, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #101, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #28, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
242:
	b 240f
239:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #81, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #96, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #101, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #64, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
240:
	b 238f
237:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #65, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #96, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #101, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
238:
	b 236f
235:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #49, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #96, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #101, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #32, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
236:
	b 234f
233:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #45, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #96, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #1, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #101, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #28, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
234:
	b 232f
231:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #33, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #9, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #43, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #14, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #3, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #26, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #20, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
232:
	b 230f
229:
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #32, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #48, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #12, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #6, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #8, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #42, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #72, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #134, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #247, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #13, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #2, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #5, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #0, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #4, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
	movz x15, #16, lsl #0
	strb w15, [x14, #0]
	add x14, x14, #1
230:
253:
	ldrb w15, [x11, #0]
	strb w15, [x14, #0]
	add x11, x11, #1
	add x14, x14, #1
	sub x12, x12, #1
	cbnz x12, 253b
	movz x0, #1, lsl #0
	b 227f
226:
	movz x0, #0, lsl #0
227:
	b 225f
224:
	movz x0, #0, lsl #0
225:
	ret
	.p2align 6
