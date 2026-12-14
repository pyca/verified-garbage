// The functions of `src/internal/vg_rsa_pkcs1_encode.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_encode:
	addi %r9, %r6, -0
	cmplwi %cr0, %r9, 0
	beq %cr0, 20f
	addi %r9, %r6, -1
	cmplwi %cr0, %r9, 0
	beq %cr0, 22f
	addi %r9, %r6, -2
	cmplwi %cr0, %r9, 0
	beq %cr0, 24f
	addi %r9, %r6, -3
	cmplwi %cr0, %r9, 0
	beq %cr0, 26f
	addi %r9, %r6, -4
	cmplwi %cr0, %r9, 0
	beq %cr0, 28f
	addi %r9, %r6, -5
	cmplwi %cr0, %r9, 0
	beq %cr0, 210f
	addi %r9, %r6, -6
	cmplwi %cr0, %r9, 0
	beq %cr0, 212f
	addi %r9, %r6, -7
	cmplwi %cr0, %r9, 0
	beq %cr0, 214f
	addi %r9, %r6, -8
	cmplwi %cr0, %r9, 0
	beq %cr0, 216f
	addi %r9, %r6, -9
	cmplwi %cr0, %r9, 0
	beq %cr0, 218f
	addi %r9, %r6, -10
	cmplwi %cr0, %r9, 0
	beq %cr0, 220f
	addi %r9, %r6, -11
	cmplwi %cr0, %r9, 0
	beq %cr0, 222f
	li %r9, 2048
	li %r10, 0
	b 223f
222:
	li %r9, 83
	li %r10, 64
223:
	b 221f
220:
	li %r9, 67
	li %r10, 48
221:
	b 219f
218:
	li %r9, 51
	li %r10, 32
219:
	b 217f
216:
	li %r9, 47
	li %r10, 28
217:
	b 215f
214:
	li %r9, 51
	li %r10, 32
215:
	b 213f
212:
	li %r9, 47
	li %r10, 28
213:
	b 211f
210:
	li %r9, 83
	li %r10, 64
211:
	b 29f
28:
	li %r9, 67
	li %r10, 48
29:
	b 27f
26:
	li %r9, 51
	li %r10, 32
27:
	b 25f
24:
	li %r9, 47
	li %r10, 28
25:
	b 23f
22:
	li %r9, 35
	li %r10, 20
23:
	b 21f
20:
	li %r9, 34
	li %r10, 16
21:
	subf %r11, %r10, %r8
	cmpldi %cr0, %r11, 0
	bne %cr0, 224f
	addi %r11, %r9, 11
	subf %r11, %r11, %r5
	rldicl %r11, %r11, 1, 63
	cmpldi %cr0, %r11, 0
	bne %cr0, 226f
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	subf %r11, %r9, %r5
	addi %r11, %r11, -3
	li %r0, 255
228:
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 228b
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	addi %r9, %r6, -0
	cmplwi %cr0, %r9, 0
	beq %cr0, 229f
	addi %r9, %r6, -1
	cmplwi %cr0, %r9, 0
	beq %cr0, 231f
	addi %r9, %r6, -2
	cmplwi %cr0, %r9, 0
	beq %cr0, 233f
	addi %r9, %r6, -3
	cmplwi %cr0, %r9, 0
	beq %cr0, 235f
	addi %r9, %r6, -4
	cmplwi %cr0, %r9, 0
	beq %cr0, 237f
	addi %r9, %r6, -5
	cmplwi %cr0, %r9, 0
	beq %cr0, 239f
	addi %r9, %r6, -6
	cmplwi %cr0, %r9, 0
	beq %cr0, 241f
	addi %r9, %r6, -7
	cmplwi %cr0, %r9, 0
	beq %cr0, 243f
	addi %r9, %r6, -8
	cmplwi %cr0, %r9, 0
	beq %cr0, 245f
	addi %r9, %r6, -9
	cmplwi %cr0, %r9, 0
	beq %cr0, 247f
	addi %r9, %r6, -10
	cmplwi %cr0, %r9, 0
	beq %cr0, 249f
	addi %r9, %r6, -11
	cmplwi %cr0, %r9, 0
	beq %cr0, 251f
	b 252f
251:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 81
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 96
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 101
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 10
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 64
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
252:
	b 250f
249:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 65
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 96
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 101
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
250:
	b 248f
247:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 49
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 96
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 101
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 8
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 32
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
248:
	b 246f
245:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 45
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 96
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 101
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 7
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 28
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
246:
	b 244f
243:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 49
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 96
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 101
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 32
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
244:
	b 242f
241:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 45
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 96
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 101
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 28
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
242:
	b 240f
239:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 81
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 96
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 101
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 64
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
240:
	b 238f
237:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 65
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 96
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 101
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
238:
	b 236f
235:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 49
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 96
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 101
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 32
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
236:
	b 234f
233:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 45
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 96
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 1
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 101
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 28
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
234:
	b 232f
231:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 33
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 9
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 43
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 14
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 3
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 26
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 20
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
232:
	b 230f
229:
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 32
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 48
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 12
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 6
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 8
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 42
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 72
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 134
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 247
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 13
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 2
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 5
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 0
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 4
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	li %r0, 16
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
230:
253:
	lbz %r0, 0(%r7)
	stb %r0, 0(%r4)
	addi %r7, %r7, 1
	addi %r4, %r4, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 253b
	li %r3, 1
	b 227f
226:
	li %r3, 0
227:
	b 225f
224:
	li %r3, 0
225:
	blr
