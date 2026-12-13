// The functions of `src/internal/vg_brainpoolp224r1_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_inv_mod_n:
	mflr %r0
	std %r0, 1512(%r3)
	ld %r4, 1248(%r3)
	std %r4, 608(%r3)
	ld %r4, 1256(%r3)
	std %r4, 616(%r3)
	ld %r4, 1264(%r3)
	std %r4, 624(%r3)
	ld %r4, 1272(%r3)
	std %r4, 632(%r3)
	li %r4, 864
	li %r5, 1248
	li %r6, 1248
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r4, 640
	li %r5, 608
	li %r6, 864
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r4, 672
	li %r5, 640
	li %r6, 864
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r4, 704
	li %r5, 672
	li %r6, 864
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r4, 736
	li %r5, 704
	li %r6, 864
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r4, 768
	li %r5, 736
	li %r6, 864
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r4, 800
	li %r5, 768
	li %r6, 864
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r4, 832
	li %r5, 800
	li %r6, 864
	bl {vg_brainpoolp224r1_mul_mod_n}
	ld %r4, 800(%r3)
	std %r4, 992(%r3)
	ld %r4, 808(%r3)
	std %r4, 1000(%r3)
	ld %r4, 816(%r3)
	std %r4, 1008(%r3)
	ld %r4, 824(%r3)
	std %r4, 1016(%r3)
	li %r31, 5
20:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	li %r4, 992
	li %r5, 992
	li %r6, 832
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 1
21:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	li %r4, 992
	li %r5, 992
	li %r6, 608
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 9
22:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	li %r4, 992
	li %r5, 992
	li %r6, 736
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 3
23:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 23b
	li %r4, 992
	li %r5, 992
	li %r6, 672
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 5
24:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 24b
	li %r4, 992
	li %r5, 992
	li %r6, 672
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 4
25:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 25b
	li %r4, 992
	li %r5, 992
	li %r6, 672
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 7
26:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 26b
	li %r4, 992
	li %r5, 992
	li %r6, 736
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 4
27:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 27b
	li %r4, 992
	li %r5, 992
	li %r6, 736
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 8
28:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 28b
	li %r4, 992
	li %r5, 992
	li %r6, 800
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 4
29:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 29b
	li %r4, 992
	li %r5, 992
	li %r6, 736
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 3
210:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 210b
	li %r4, 992
	li %r5, 992
	li %r6, 672
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 6
211:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 211b
	li %r4, 992
	li %r5, 992
	li %r6, 640
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 6
212:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 212b
	li %r4, 992
	li %r5, 992
	li %r6, 672
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 2
213:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 213b
	li %r4, 992
	li %r5, 992
	li %r6, 608
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 6
214:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 214b
	li %r4, 992
	li %r5, 992
	li %r6, 640
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 7
215:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 215b
	li %r4, 992
	li %r5, 992
	li %r6, 640
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 10
216:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 216b
	li %r4, 992
	li %r5, 992
	li %r6, 736
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 5
217:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 217b
	li %r4, 992
	li %r5, 992
	li %r6, 768
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 3
218:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 218b
	li %r4, 992
	li %r5, 992
	li %r6, 672
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 4
219:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 219b
	li %r4, 992
	li %r5, 992
	li %r6, 704
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 2
220:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 220b
	li %r4, 992
	li %r5, 992
	li %r6, 608
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 8
221:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 221b
	li %r4, 992
	li %r5, 992
	li %r6, 832
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 4
222:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 222b
	li %r4, 992
	li %r5, 992
	li %r6, 768
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 4
223:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 223b
	li %r4, 992
	li %r5, 992
	li %r6, 736
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 1
224:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 224b
	li %r4, 992
	li %r5, 992
	li %r6, 608
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 7
225:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 225b
	li %r4, 992
	li %r5, 992
	li %r6, 800
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 4
226:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 226b
	li %r4, 992
	li %r5, 992
	li %r6, 608
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 7
227:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 227b
	li %r4, 992
	li %r5, 992
	li %r6, 768
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 5
228:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 228b
	li %r4, 992
	li %r5, 992
	li %r6, 768
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 2
229:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 229b
	li %r4, 992
	li %r5, 992
	li %r6, 640
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 7
230:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 230b
	li %r4, 992
	li %r5, 992
	li %r6, 736
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 5
231:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 231b
	li %r4, 992
	li %r5, 992
	li %r6, 800
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 4
232:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 232b
	li %r4, 992
	li %r5, 992
	li %r6, 768
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 4
233:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 233b
	li %r4, 992
	li %r5, 992
	li %r6, 704
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 5
234:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 234b
	li %r4, 992
	li %r5, 992
	li %r6, 832
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 5
235:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 235b
	li %r4, 992
	li %r5, 992
	li %r6, 768
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 2
236:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 236b
	li %r4, 992
	li %r5, 992
	li %r6, 640
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 5
237:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 237b
	li %r4, 992
	li %r5, 992
	li %r6, 672
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 6
238:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 238b
	li %r4, 992
	li %r5, 992
	li %r6, 704
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 5
239:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 239b
	li %r4, 992
	li %r5, 992
	li %r6, 736
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 5
240:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 240b
	li %r4, 992
	li %r5, 992
	li %r6, 800
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 6
241:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 241b
	li %r4, 992
	li %r5, 992
	li %r6, 832
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 6
242:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 242b
	li %r4, 992
	li %r5, 992
	li %r6, 736
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 2
243:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 243b
	li %r4, 992
	li %r5, 992
	li %r6, 640
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 5
244:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 244b
	li %r4, 992
	li %r5, 992
	li %r6, 704
	bl {vg_brainpoolp224r1_mul_mod_n}
	li %r31, 2
245:
	addi %r31, %r31, -1
	li %r4, 992
	li %r5, 992
	li %r6, 992
	bl {vg_brainpoolp224r1_mul_mod_n}
	cmpldi %cr0, %r31, 0
	bne %cr0, 245b
	li %r4, 992
	li %r5, 992
	li %r6, 608
	bl {vg_brainpoolp224r1_mul_mod_n}
	ld %r0, 1512(%r3)
	mtlr %r0
	blr
	.p2align 6
