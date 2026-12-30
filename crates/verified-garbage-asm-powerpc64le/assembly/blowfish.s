// The functions of `src/blowfish.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_expand_key:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -80(%r1)
	addi %r6, %r1, 32
	std %r14, 0(%r6)
	std %r15, 8(%r6)
	std %r16, 16(%r6)
	std %r17, 24(%r6)
	mflr %r12
	std %r12, 32(%r6)
	bcl 20, 31, 2f
2:
	mflr %r7
	addis %r7, %r7, ({VG_BLOWFISH_INIT}
	addi %r7, %r7, ({VG_BLOWFISH_INIT}
	or %r16, %r5, %r5
	li %r17, 521
20:
	ld %r12, 0(%r7)
	std %r12, 0(%r16)
	addi %r7, %r7, 8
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
	bl {vg_blowfish_encrypt_block}
	stw %r4, 0(%r16)
	stw %r5, 4(%r16)
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 210b
	or %r16, %r3, %r3
	li %r17, 512
211:
	bl {vg_blowfish_encrypt_block}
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
	beq %cr0, 212f
	b 213f
212:
	addi %r16, %r16, 768
213:
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 211b
	ld %r12, 32(%r6)
	mtlr %r12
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
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	addi %r1, %r1, 80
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
	addi %r1, %r1, 32
	blr

vg_blowfish_ecb_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -288(%r1)
	addi %r6, %r1, 32
	std %r14, 0(%r6)
	std %r15, 8(%r6)
	std %r16, 16(%r6)
	std %r17, 24(%r6)
	mflr %r12
	std %r12, 32(%r6)
	li %r0, 0
	or %r16, %r4, %r4
	or %r17, %r5, %r5
	cmpldi %cr0, %r17, 0
	beq %cr0, 20f
21:
	lwbrx %r4, %r16, %r0
	addi %r12, %r16, 4
	lwbrx %r5, %r12, %r0
	bl {vg_blowfish_encrypt_block}
	stwbrx %r4, %r16, %r0
	addi %r12, %r16, 4
	stwbrx %r5, %r12, %r0
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 21b
20:
	ld %r12, 32(%r6)
	mtlr %r12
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
	addi %r1, %r1, 32
	blr

vg_blowfish_ecb_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -288(%r1)
	addi %r6, %r1, 32
	std %r14, 0(%r6)
	std %r15, 8(%r6)
	std %r16, 16(%r6)
	std %r17, 24(%r6)
	mflr %r12
	std %r12, 32(%r6)
	li %r0, 0
	or %r16, %r4, %r4
	or %r17, %r5, %r5
	cmpldi %cr0, %r17, 0
	beq %cr0, 20f
21:
	lwbrx %r4, %r16, %r0
	addi %r12, %r16, 4
	lwbrx %r5, %r12, %r0
	bl {vg_blowfish_decrypt_block}
	stwbrx %r4, %r16, %r0
	addi %r12, %r16, 4
	stwbrx %r5, %r12, %r0
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 21b
20:
	ld %r12, 32(%r6)
	mtlr %r12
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
	addi %r1, %r1, 32
	blr
