// The functions of `src/seed_cfb.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_cfb128_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -1184(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 1128(%r7)
	std %r29, 1104(%r7)
	std %r30, 1112(%r7)
	std %r31, 1120(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 1136(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1140(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 1144(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 1148(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 1136(%r5)
	stw %r8, 1088(%r5)
	lwz %r8, 1140(%r5)
	stw %r8, 1092(%r5)
	lwz %r8, 1144(%r5)
	stw %r8, 1096(%r5)
	lwz %r8, 1148(%r5)
	stw %r8, 1100(%r5)
	li %r9, 8
	bl {vg_seed_serial}
	addi %r3, %r3, -120
	lwz %r8, 0(%r31)
	lwz %r9, 1088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 1092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 1096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 1100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 1136(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1140(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 1144(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 1148(%r5)
	addi %r31, %r31, 16
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
20:
	or %r31, %r29, %r29
	lwz %r8, 1136(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 1140(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 1144(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 1148(%r5)
	stw %r8, 12(%r31)
	ld %r29, 1104(%r5)
	ld %r30, 1112(%r5)
	ld %r31, 1120(%r5)
	ld %r0, 1128(%r5)
	mtlr %r0
	addi %r12, %r1, 32
	li %r0, 0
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
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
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
	addi %r1, %r1, 1184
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
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	addi %r1, %r1, 32
	blr

vg_seed_cfb128_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -1424(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 1368(%r7)
	std %r29, 1344(%r7)
	std %r30, 1352(%r7)
	std %r31, 1360(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 1388(%r5)
	or %r31, %r6, %r6
	rldicl %r8, %r30, 60, 4
	cmpldi %cr0, %r8, 0
	beq %cr0, 20f
21:
	lwz %r8, 1376(%r5)
	stw %r8, 1088(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1092(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1096(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1100(%r5)
	lwz %r8, 0(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1104(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1108(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1112(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1116(%r5)
	lwz %r8, 16(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 20(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 24(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 28(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1120(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1124(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1128(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1132(%r5)
	lwz %r8, 32(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 36(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 40(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 44(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1136(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1140(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1144(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1148(%r5)
	lwz %r8, 48(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 52(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 56(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 60(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1152(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1156(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1160(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1164(%r5)
	lwz %r8, 64(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 68(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 72(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 76(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1168(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1172(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1176(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1180(%r5)
	lwz %r8, 80(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 84(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 88(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 92(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1184(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1188(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1192(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1196(%r5)
	lwz %r8, 96(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 100(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 104(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 108(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1200(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1204(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1208(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1212(%r5)
	lwz %r8, 112(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 116(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 120(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 124(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1216(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1220(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1224(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1228(%r5)
	lwz %r8, 128(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 132(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 136(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 140(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1232(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1236(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1240(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1244(%r5)
	lwz %r8, 144(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 148(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 152(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 156(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1248(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1252(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1256(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1260(%r5)
	lwz %r8, 160(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 164(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 168(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 172(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1264(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1268(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1272(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1276(%r5)
	lwz %r8, 176(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 180(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 184(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 188(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1280(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1284(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1288(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1292(%r5)
	lwz %r8, 192(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 196(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 200(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 204(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1296(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1300(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1304(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1308(%r5)
	lwz %r8, 208(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 212(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 216(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 220(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1312(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1316(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1320(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1324(%r5)
	lwz %r8, 224(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 228(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 232(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 236(%r31)
	stw %r8, 1388(%r5)
	lwz %r8, 1376(%r5)
	stw %r8, 1328(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1332(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1336(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1340(%r5)
	lwz %r8, 240(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 244(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 248(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 252(%r31)
	stw %r8, 1388(%r5)
	addi %r4, %r5, 1088
	or %r6, %r5, %r5
	li %r5, 16
	li %r7, 0
	bl {vg_seed_blocks}
	or %r5, %r8, %r8
	addi %r3, %r3, -0
	lwz %r8, 0(%r31)
	lwz %r9, 1088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 1092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 1096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 1100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	lwz %r8, 16(%r31)
	lwz %r9, 1104(%r5)
	xor %r8, %r8, %r9
	stw %r8, 16(%r31)
	lwz %r8, 20(%r31)
	lwz %r9, 1108(%r5)
	xor %r8, %r8, %r9
	stw %r8, 20(%r31)
	lwz %r8, 24(%r31)
	lwz %r9, 1112(%r5)
	xor %r8, %r8, %r9
	stw %r8, 24(%r31)
	lwz %r8, 28(%r31)
	lwz %r9, 1116(%r5)
	xor %r8, %r8, %r9
	stw %r8, 28(%r31)
	lwz %r8, 32(%r31)
	lwz %r9, 1120(%r5)
	xor %r8, %r8, %r9
	stw %r8, 32(%r31)
	lwz %r8, 36(%r31)
	lwz %r9, 1124(%r5)
	xor %r8, %r8, %r9
	stw %r8, 36(%r31)
	lwz %r8, 40(%r31)
	lwz %r9, 1128(%r5)
	xor %r8, %r8, %r9
	stw %r8, 40(%r31)
	lwz %r8, 44(%r31)
	lwz %r9, 1132(%r5)
	xor %r8, %r8, %r9
	stw %r8, 44(%r31)
	lwz %r8, 48(%r31)
	lwz %r9, 1136(%r5)
	xor %r8, %r8, %r9
	stw %r8, 48(%r31)
	lwz %r8, 52(%r31)
	lwz %r9, 1140(%r5)
	xor %r8, %r8, %r9
	stw %r8, 52(%r31)
	lwz %r8, 56(%r31)
	lwz %r9, 1144(%r5)
	xor %r8, %r8, %r9
	stw %r8, 56(%r31)
	lwz %r8, 60(%r31)
	lwz %r9, 1148(%r5)
	xor %r8, %r8, %r9
	stw %r8, 60(%r31)
	lwz %r8, 64(%r31)
	lwz %r9, 1152(%r5)
	xor %r8, %r8, %r9
	stw %r8, 64(%r31)
	lwz %r8, 68(%r31)
	lwz %r9, 1156(%r5)
	xor %r8, %r8, %r9
	stw %r8, 68(%r31)
	lwz %r8, 72(%r31)
	lwz %r9, 1160(%r5)
	xor %r8, %r8, %r9
	stw %r8, 72(%r31)
	lwz %r8, 76(%r31)
	lwz %r9, 1164(%r5)
	xor %r8, %r8, %r9
	stw %r8, 76(%r31)
	lwz %r8, 80(%r31)
	lwz %r9, 1168(%r5)
	xor %r8, %r8, %r9
	stw %r8, 80(%r31)
	lwz %r8, 84(%r31)
	lwz %r9, 1172(%r5)
	xor %r8, %r8, %r9
	stw %r8, 84(%r31)
	lwz %r8, 88(%r31)
	lwz %r9, 1176(%r5)
	xor %r8, %r8, %r9
	stw %r8, 88(%r31)
	lwz %r8, 92(%r31)
	lwz %r9, 1180(%r5)
	xor %r8, %r8, %r9
	stw %r8, 92(%r31)
	lwz %r8, 96(%r31)
	lwz %r9, 1184(%r5)
	xor %r8, %r8, %r9
	stw %r8, 96(%r31)
	lwz %r8, 100(%r31)
	lwz %r9, 1188(%r5)
	xor %r8, %r8, %r9
	stw %r8, 100(%r31)
	lwz %r8, 104(%r31)
	lwz %r9, 1192(%r5)
	xor %r8, %r8, %r9
	stw %r8, 104(%r31)
	lwz %r8, 108(%r31)
	lwz %r9, 1196(%r5)
	xor %r8, %r8, %r9
	stw %r8, 108(%r31)
	lwz %r8, 112(%r31)
	lwz %r9, 1200(%r5)
	xor %r8, %r8, %r9
	stw %r8, 112(%r31)
	lwz %r8, 116(%r31)
	lwz %r9, 1204(%r5)
	xor %r8, %r8, %r9
	stw %r8, 116(%r31)
	lwz %r8, 120(%r31)
	lwz %r9, 1208(%r5)
	xor %r8, %r8, %r9
	stw %r8, 120(%r31)
	lwz %r8, 124(%r31)
	lwz %r9, 1212(%r5)
	xor %r8, %r8, %r9
	stw %r8, 124(%r31)
	lwz %r8, 128(%r31)
	lwz %r9, 1216(%r5)
	xor %r8, %r8, %r9
	stw %r8, 128(%r31)
	lwz %r8, 132(%r31)
	lwz %r9, 1220(%r5)
	xor %r8, %r8, %r9
	stw %r8, 132(%r31)
	lwz %r8, 136(%r31)
	lwz %r9, 1224(%r5)
	xor %r8, %r8, %r9
	stw %r8, 136(%r31)
	lwz %r8, 140(%r31)
	lwz %r9, 1228(%r5)
	xor %r8, %r8, %r9
	stw %r8, 140(%r31)
	lwz %r8, 144(%r31)
	lwz %r9, 1232(%r5)
	xor %r8, %r8, %r9
	stw %r8, 144(%r31)
	lwz %r8, 148(%r31)
	lwz %r9, 1236(%r5)
	xor %r8, %r8, %r9
	stw %r8, 148(%r31)
	lwz %r8, 152(%r31)
	lwz %r9, 1240(%r5)
	xor %r8, %r8, %r9
	stw %r8, 152(%r31)
	lwz %r8, 156(%r31)
	lwz %r9, 1244(%r5)
	xor %r8, %r8, %r9
	stw %r8, 156(%r31)
	lwz %r8, 160(%r31)
	lwz %r9, 1248(%r5)
	xor %r8, %r8, %r9
	stw %r8, 160(%r31)
	lwz %r8, 164(%r31)
	lwz %r9, 1252(%r5)
	xor %r8, %r8, %r9
	stw %r8, 164(%r31)
	lwz %r8, 168(%r31)
	lwz %r9, 1256(%r5)
	xor %r8, %r8, %r9
	stw %r8, 168(%r31)
	lwz %r8, 172(%r31)
	lwz %r9, 1260(%r5)
	xor %r8, %r8, %r9
	stw %r8, 172(%r31)
	lwz %r8, 176(%r31)
	lwz %r9, 1264(%r5)
	xor %r8, %r8, %r9
	stw %r8, 176(%r31)
	lwz %r8, 180(%r31)
	lwz %r9, 1268(%r5)
	xor %r8, %r8, %r9
	stw %r8, 180(%r31)
	lwz %r8, 184(%r31)
	lwz %r9, 1272(%r5)
	xor %r8, %r8, %r9
	stw %r8, 184(%r31)
	lwz %r8, 188(%r31)
	lwz %r9, 1276(%r5)
	xor %r8, %r8, %r9
	stw %r8, 188(%r31)
	lwz %r8, 192(%r31)
	lwz %r9, 1280(%r5)
	xor %r8, %r8, %r9
	stw %r8, 192(%r31)
	lwz %r8, 196(%r31)
	lwz %r9, 1284(%r5)
	xor %r8, %r8, %r9
	stw %r8, 196(%r31)
	lwz %r8, 200(%r31)
	lwz %r9, 1288(%r5)
	xor %r8, %r8, %r9
	stw %r8, 200(%r31)
	lwz %r8, 204(%r31)
	lwz %r9, 1292(%r5)
	xor %r8, %r8, %r9
	stw %r8, 204(%r31)
	lwz %r8, 208(%r31)
	lwz %r9, 1296(%r5)
	xor %r8, %r8, %r9
	stw %r8, 208(%r31)
	lwz %r8, 212(%r31)
	lwz %r9, 1300(%r5)
	xor %r8, %r8, %r9
	stw %r8, 212(%r31)
	lwz %r8, 216(%r31)
	lwz %r9, 1304(%r5)
	xor %r8, %r8, %r9
	stw %r8, 216(%r31)
	lwz %r8, 220(%r31)
	lwz %r9, 1308(%r5)
	xor %r8, %r8, %r9
	stw %r8, 220(%r31)
	lwz %r8, 224(%r31)
	lwz %r9, 1312(%r5)
	xor %r8, %r8, %r9
	stw %r8, 224(%r31)
	lwz %r8, 228(%r31)
	lwz %r9, 1316(%r5)
	xor %r8, %r8, %r9
	stw %r8, 228(%r31)
	lwz %r8, 232(%r31)
	lwz %r9, 1320(%r5)
	xor %r8, %r8, %r9
	stw %r8, 232(%r31)
	lwz %r8, 236(%r31)
	lwz %r9, 1324(%r5)
	xor %r8, %r8, %r9
	stw %r8, 236(%r31)
	lwz %r8, 240(%r31)
	lwz %r9, 1328(%r5)
	xor %r8, %r8, %r9
	stw %r8, 240(%r31)
	lwz %r8, 244(%r31)
	lwz %r9, 1332(%r5)
	xor %r8, %r8, %r9
	stw %r8, 244(%r31)
	lwz %r8, 248(%r31)
	lwz %r9, 1336(%r5)
	xor %r8, %r8, %r9
	stw %r8, 248(%r31)
	lwz %r8, 252(%r31)
	lwz %r9, 1340(%r5)
	xor %r8, %r8, %r9
	stw %r8, 252(%r31)
	addi %r31, %r31, 256
	addi %r30, %r30, -16
	rldicl %r8, %r30, 60, 4
	cmpldi %cr0, %r8, 0
	bne %cr0, 21b
20:
	cmpldi %cr0, %r30, 0
	beq %cr0, 22f
23:
	lwz %r8, 1376(%r5)
	stw %r8, 1088(%r5)
	lwz %r8, 1380(%r5)
	stw %r8, 1092(%r5)
	lwz %r8, 1384(%r5)
	stw %r8, 1096(%r5)
	lwz %r8, 1388(%r5)
	stw %r8, 1100(%r5)
	lwz %r8, 0(%r31)
	stw %r8, 1376(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1380(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 1384(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 1388(%r5)
	li %r9, 8
	bl {vg_seed_serial}
	addi %r3, %r3, -120
	lwz %r8, 0(%r31)
	lwz %r9, 1088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 1092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 1096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 1100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	addi %r31, %r31, 16
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 23b
22:
	or %r31, %r29, %r29
	lwz %r8, 1376(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 1380(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 1384(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 1388(%r5)
	stw %r8, 12(%r31)
	ld %r29, 1344(%r5)
	ld %r30, 1352(%r5)
	ld %r31, 1360(%r5)
	ld %r0, 1368(%r5)
	mtlr %r0
	addi %r12, %r1, 32
	li %r0, 0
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
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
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
	addi %r1, %r1, 1424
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
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	addi %r1, %r1, 32
	blr

vg_seed_cfb128_encrypt_final:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -1184(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 1128(%r7)
	std %r29, 1104(%r7)
	std %r30, 1112(%r7)
	std %r31, 1120(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 1136(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1140(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 1144(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 1148(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 1136(%r5)
	stw %r8, 1088(%r5)
	lwz %r8, 1140(%r5)
	stw %r8, 1092(%r5)
	lwz %r8, 1144(%r5)
	stw %r8, 1096(%r5)
	lwz %r8, 1148(%r5)
	stw %r8, 1100(%r5)
	li %r9, 8
	bl {vg_seed_serial}
	addi %r3, %r3, -120
	rldicl %r8, %r30, 60, 4
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	lwz %r8, 0(%r31)
	lwz %r9, 1088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 1092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 1096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 1100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 1136(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1140(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 1144(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 1148(%r5)
	addi %r31, %r31, 16
	addi %r30, %r30, -16
	b 23f
22:
	lwz %r8, 1088(%r5)
	stw %r8, 1136(%r5)
	lwz %r8, 1092(%r5)
	stw %r8, 1140(%r5)
	lwz %r8, 1096(%r5)
	stw %r8, 1144(%r5)
	lwz %r8, 1100(%r5)
	stw %r8, 1148(%r5)
	addi %r8, %r5, 1088
24:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 24b
23:
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
20:
	or %r31, %r29, %r29
	lwz %r8, 1136(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 1140(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 1144(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 1148(%r5)
	stw %r8, 12(%r31)
	ld %r29, 1104(%r5)
	ld %r30, 1112(%r5)
	ld %r31, 1120(%r5)
	ld %r0, 1128(%r5)
	mtlr %r0
	addi %r12, %r1, 32
	li %r0, 0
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
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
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
	addi %r1, %r1, 1184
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
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	addi %r1, %r1, 32
	blr

vg_seed_cfb128_decrypt_final:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -1184(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 1128(%r7)
	std %r29, 1104(%r7)
	std %r30, 1112(%r7)
	std %r31, 1120(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 1136(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1140(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 1144(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 1148(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 1136(%r5)
	stw %r8, 1088(%r5)
	lwz %r8, 1140(%r5)
	stw %r8, 1092(%r5)
	lwz %r8, 1144(%r5)
	stw %r8, 1096(%r5)
	lwz %r8, 1148(%r5)
	stw %r8, 1100(%r5)
	li %r9, 8
	bl {vg_seed_serial}
	addi %r3, %r3, -120
	rldicl %r8, %r30, 60, 4
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	lwz %r8, 0(%r31)
	stw %r8, 1136(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1140(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 1144(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 1148(%r5)
	lwz %r8, 0(%r31)
	lwz %r9, 1088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 1092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 1096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 1100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	addi %r31, %r31, 16
	addi %r30, %r30, -16
	b 23f
22:
	lwz %r8, 1088(%r5)
	stw %r8, 1136(%r5)
	lwz %r8, 1092(%r5)
	stw %r8, 1140(%r5)
	lwz %r8, 1096(%r5)
	stw %r8, 1144(%r5)
	lwz %r8, 1100(%r5)
	stw %r8, 1148(%r5)
	addi %r8, %r5, 1088
24:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 24b
23:
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
20:
	or %r31, %r29, %r29
	lwz %r8, 1136(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 1140(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 1144(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 1148(%r5)
	stw %r8, 12(%r31)
	ld %r29, 1104(%r5)
	ld %r30, 1112(%r5)
	ld %r31, 1120(%r5)
	ld %r0, 1128(%r5)
	mtlr %r0
	addi %r12, %r1, 32
	li %r0, 0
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
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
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
	addi %r1, %r1, 1184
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
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	addi %r1, %r1, 32
	blr
