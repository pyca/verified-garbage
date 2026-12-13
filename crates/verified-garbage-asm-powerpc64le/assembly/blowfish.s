// The functions of `src/blowfish.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_expand_key:
	stdu %r1, -64(%r1)
	addi %r6, %r1, 32
	std %r14, 0(%r6)
	std %r15, 8(%r6)
	std %r16, 16(%r6)
	std %r17, 24(%r6)
	mflr %r7
	bcl 20, 31, 2f
2:
	mflr %r12
	addis %r12, %r12, ({VG_BLOWFISH_INIT}
	addi %r12, %r12, ({VG_BLOWFISH_INIT}
	mtlr %r7
	or %r16, %r5, %r5
	li %r17, 521
20:
	ld %r7, 0(%r12)
	std %r7, 0(%r16)
	addi %r12, %r12, 8
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	li %r9, 0
	addi %r8, %r5, 4096
	li %r17, 18
21:
	li %r10, 0
	add %r12, %r3, %r9
	lbz %r11, 0(%r12)
	rldicr %r10, %r10, 8, 55
	or %r10, %r10, %r11
	addi %r9, %r9, 1
	subf %r12, %r4, %r9
	cmpldi %cr0, %r12, 0
	beq %cr0, 22f
	b 23f
22:
	li %r9, 0
23:
	add %r12, %r3, %r9
	lbz %r11, 0(%r12)
	rldicr %r10, %r10, 8, 55
	or %r10, %r10, %r11
	addi %r9, %r9, 1
	subf %r12, %r4, %r9
	cmpldi %cr0, %r12, 0
	beq %cr0, 24f
	b 25f
24:
	li %r9, 0
25:
	add %r12, %r3, %r9
	lbz %r11, 0(%r12)
	rldicr %r10, %r10, 8, 55
	or %r10, %r10, %r11
	addi %r9, %r9, 1
	subf %r12, %r4, %r9
	cmpldi %cr0, %r12, 0
	beq %cr0, 26f
	b 27f
26:
	li %r9, 0
27:
	add %r12, %r3, %r9
	lbz %r11, 0(%r12)
	rldicr %r10, %r10, 8, 55
	or %r10, %r10, %r11
	addi %r9, %r9, 1
	subf %r12, %r4, %r9
	cmpldi %cr0, %r12, 0
	beq %cr0, 28f
	b 29f
28:
	li %r9, 0
29:
	lwz %r11, 0(%r8)
	xor %r11, %r11, %r10
	stw %r11, 0(%r8)
	addi %r8, %r8, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 21b
	li %r0, 0
	or %r3, %r5, %r5
	li %r4, 0
	li %r5, 0
	addi %r16, %r3, 4096
	li %r17, 9
210:
	addi %r8, %r3, 4096
211:
	lwz %r12, 0(%r8)
	xor %r4, %r4, %r12
	rldicr %r9, %r4, 32, 31
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 0
	li %r11, 16
	li %r14, 256
	li %r9, 272
212:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -256
	cmpldi %cr0, %r12, 0
	bne %cr0, 212b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	or %r7, %r10, %r10
	rldicr %r9, %r4, 40, 23
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 1024
	li %r11, 16
	li %r14, 256
	li %r9, 272
213:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -1280
	cmpldi %cr0, %r12, 0
	bne %cr0, 213b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	add %r7, %r7, %r10
	rldicr %r9, %r4, 48, 15
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 2048
	li %r11, 16
	li %r14, 256
	li %r9, 272
214:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -2304
	cmpldi %cr0, %r12, 0
	bne %cr0, 214b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	xor %r7, %r7, %r10
	rldicr %r9, %r4, 56, 7
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 3072
	li %r11, 16
	li %r14, 256
	li %r9, 272
215:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -3328
	cmpldi %cr0, %r12, 0
	bne %cr0, 215b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	add %r7, %r7, %r10
	xor %r5, %r5, %r7
	or %r12, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r12, %r12
	addi %r8, %r8, 4
	subf %r12, %r3, %r8
	addi %r12, %r12, -4160
	cmpldi %cr0, %r12, 0
	bne %cr0, 211b
	lwz %r12, 0(%r8)
	xor %r12, %r4, %r12
	lwz %r4, 4(%r8)
	xor %r4, %r4, %r5
	or %r5, %r12, %r12
	stw %r4, 0(%r16)
	stw %r5, 4(%r16)
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 210b
	or %r16, %r3, %r3
	li %r17, 512
216:
	addi %r8, %r3, 4096
217:
	lwz %r12, 0(%r8)
	xor %r4, %r4, %r12
	rldicr %r9, %r4, 32, 31
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 0
	li %r11, 16
	li %r14, 256
	li %r9, 272
218:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -256
	cmpldi %cr0, %r12, 0
	bne %cr0, 218b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	or %r7, %r10, %r10
	rldicr %r9, %r4, 40, 23
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 1024
	li %r11, 16
	li %r14, 256
	li %r9, 272
219:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -1280
	cmpldi %cr0, %r12, 0
	bne %cr0, 219b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	add %r7, %r7, %r10
	rldicr %r9, %r4, 48, 15
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 2048
	li %r11, 16
	li %r14, 256
	li %r9, 272
220:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -2304
	cmpldi %cr0, %r12, 0
	bne %cr0, 220b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	xor %r7, %r7, %r10
	rldicr %r9, %r4, 56, 7
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 3072
	li %r11, 16
	li %r14, 256
	li %r9, 272
221:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -3328
	cmpldi %cr0, %r12, 0
	bne %cr0, 221b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	add %r7, %r7, %r10
	xor %r5, %r5, %r7
	or %r12, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r12, %r12
	addi %r8, %r8, 4
	subf %r12, %r3, %r8
	addi %r12, %r12, -4160
	cmpldi %cr0, %r12, 0
	bne %cr0, 217b
	lwz %r12, 0(%r8)
	xor %r12, %r4, %r12
	lwz %r4, 4(%r8)
	xor %r4, %r4, %r5
	or %r5, %r12, %r12
	stb %r4, 0(%r16)
	rlwinm %r12, %r4, 24, 8, 31
	stb %r12, 256(%r16)
	rlwinm %r12, %r4, 16, 16, 31
	stb %r12, 512(%r16)
	rlwinm %r12, %r4, 8, 24, 31
	stb %r12, 768(%r16)
	stb %r5, 1(%r16)
	rlwinm %r12, %r5, 24, 8, 31
	stb %r12, 257(%r16)
	rlwinm %r12, %r5, 16, 16, 31
	stb %r12, 513(%r16)
	rlwinm %r12, %r5, 8, 24, 31
	stb %r12, 769(%r16)
	addi %r16, %r16, 2
	subf %r12, %r3, %r16
	rldicr %r12, %r12, 56, 7
	cmpldi %cr0, %r12, 0
	beq %cr0, 222f
	b 223f
222:
	addi %r16, %r16, 768
223:
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 216b
	ld %r14, 0(%r6)
	ld %r15, 8(%r6)
	ld %r16, 16(%r6)
	ld %r17, 24(%r6)
	addi %r12, %r1, 32
	li %r0, 0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	addi %r1, %r1, 64
	li %r0, 0
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	blr

vg_blowfish_ecb_encrypt:
	stdu %r1, -288(%r1)
	addi %r6, %r1, 32
	std %r14, 0(%r6)
	std %r15, 8(%r6)
	std %r16, 16(%r6)
	std %r17, 24(%r6)
	li %r0, 0
	or %r16, %r4, %r4
	or %r17, %r5, %r5
	cmpldi %cr0, %r17, 0
	beq %cr0, 20f
21:
	lwbrx %r4, %r16, %r0
	addi %r12, %r16, 4
	lwbrx %r5, %r12, %r0
	addi %r8, %r3, 4096
22:
	lwz %r12, 0(%r8)
	xor %r4, %r4, %r12
	rldicr %r9, %r4, 32, 31
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 0
	li %r11, 16
	li %r14, 256
	li %r9, 272
23:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -256
	cmpldi %cr0, %r12, 0
	bne %cr0, 23b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	or %r7, %r10, %r10
	rldicr %r9, %r4, 40, 23
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 1024
	li %r11, 16
	li %r14, 256
	li %r9, 272
24:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -1280
	cmpldi %cr0, %r12, 0
	bne %cr0, 24b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	add %r7, %r7, %r10
	rldicr %r9, %r4, 48, 15
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 2048
	li %r11, 16
	li %r14, 256
	li %r9, 272
25:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -2304
	cmpldi %cr0, %r12, 0
	bne %cr0, 25b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	xor %r7, %r7, %r10
	rldicr %r9, %r4, 56, 7
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 3072
	li %r11, 16
	li %r14, 256
	li %r9, 272
26:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -3328
	cmpldi %cr0, %r12, 0
	bne %cr0, 26b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	add %r7, %r7, %r10
	xor %r5, %r5, %r7
	or %r12, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r12, %r12
	addi %r8, %r8, 4
	subf %r12, %r3, %r8
	addi %r12, %r12, -4160
	cmpldi %cr0, %r12, 0
	bne %cr0, 22b
	lwz %r12, 0(%r8)
	xor %r12, %r4, %r12
	lwz %r4, 4(%r8)
	xor %r4, %r4, %r5
	or %r5, %r12, %r12
	stwbrx %r4, %r16, %r0
	addi %r12, %r16, 4
	stwbrx %r5, %r12, %r0
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 21b
20:
	ld %r14, 0(%r6)
	ld %r15, 8(%r6)
	ld %r16, 16(%r6)
	ld %r17, 24(%r6)
	addi %r12, %r1, 32
	li %r0, 0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	addi %r1, %r1, 288
	li %r0, 0
	stdu %r1, -288(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	addi %r1, %r1, 288
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	blr

vg_blowfish_ecb_decrypt:
	stdu %r1, -288(%r1)
	addi %r6, %r1, 32
	std %r14, 0(%r6)
	std %r15, 8(%r6)
	std %r16, 16(%r6)
	std %r17, 24(%r6)
	li %r0, 0
	or %r16, %r4, %r4
	or %r17, %r5, %r5
	cmpldi %cr0, %r17, 0
	beq %cr0, 20f
21:
	lwbrx %r4, %r16, %r0
	addi %r12, %r16, 4
	lwbrx %r5, %r12, %r0
	addi %r8, %r3, 4160
22:
	lwz %r12, 4(%r8)
	xor %r4, %r4, %r12
	rldicr %r9, %r4, 32, 31
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 0
	li %r11, 16
	li %r14, 256
	li %r9, 272
23:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -256
	cmpldi %cr0, %r12, 0
	bne %cr0, 23b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	or %r7, %r10, %r10
	rldicr %r9, %r4, 40, 23
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 1024
	li %r11, 16
	li %r14, 256
	li %r9, 272
24:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -1280
	cmpldi %cr0, %r12, 0
	bne %cr0, 24b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	add %r7, %r7, %r10
	rldicr %r9, %r4, 48, 15
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 2048
	li %r11, 16
	li %r14, 256
	li %r9, 272
25:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -2304
	cmpldi %cr0, %r12, 0
	bne %cr0, 25b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	xor %r7, %r7, %r10
	rldicr %r9, %r4, 56, 7
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 3072
	li %r11, 16
	li %r14, 256
	li %r9, 272
26:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -3328
	cmpldi %cr0, %r12, 0
	bne %cr0, 26b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	add %r7, %r7, %r10
	xor %r5, %r5, %r7
	or %r12, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r12, %r12
	addi %r8, %r8, -4
	subf %r12, %r3, %r8
	addi %r12, %r12, -4096
	cmpldi %cr0, %r12, 0
	bne %cr0, 22b
	lwz %r12, 4(%r8)
	xor %r12, %r4, %r12
	lwz %r4, 0(%r8)
	xor %r4, %r4, %r5
	or %r5, %r12, %r12
	stwbrx %r4, %r16, %r0
	addi %r12, %r16, 4
	stwbrx %r5, %r12, %r0
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 21b
20:
	ld %r14, 0(%r6)
	ld %r15, 8(%r6)
	ld %r16, 16(%r6)
	ld %r17, 24(%r6)
	addi %r12, %r1, 32
	li %r0, 0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	addi %r1, %r1, 288
	li %r0, 0
	stdu %r1, -288(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	addi %r1, %r1, 288
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	blr
