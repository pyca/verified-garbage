// The functions of `src/internal/vg_ecdsa_p521_sign_k.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p521_sign_k:
	std %r14, 0(%r7)
	std %r31, 8(%r7)
	mflr %r0
	std %r0, 16(%r7)
	or %r14, %r3, %r3
	or %r3, %r7, %r7
	li %r9, 58
	ldbrx %r8, %r6, %r9
	std %r8, 2296(%r3)
	li %r9, 50
	ldbrx %r8, %r6, %r9
	std %r8, 2304(%r3)
	li %r9, 42
	ldbrx %r8, %r6, %r9
	std %r8, 2312(%r3)
	li %r9, 34
	ldbrx %r8, %r6, %r9
	std %r8, 2320(%r3)
	li %r9, 26
	ldbrx %r8, %r6, %r9
	std %r8, 2328(%r3)
	li %r9, 18
	ldbrx %r8, %r6, %r9
	std %r8, 2336(%r3)
	li %r9, 10
	ldbrx %r8, %r6, %r9
	std %r8, 2344(%r3)
	li %r9, 2
	ldbrx %r8, %r6, %r9
	std %r8, 2352(%r3)
	li %r9, 0
	ldbrx %r8, %r6, %r9
	rldicl %r8, %r8, 16, 48
	std %r8, 2360(%r3)
	li %r9, 58
	ldbrx %r8, %r4, %r9
	std %r8, 2368(%r3)
	li %r9, 50
	ldbrx %r8, %r4, %r9
	std %r8, 2376(%r3)
	li %r9, 42
	ldbrx %r8, %r4, %r9
	std %r8, 2384(%r3)
	li %r9, 34
	ldbrx %r8, %r4, %r9
	std %r8, 2392(%r3)
	li %r9, 26
	ldbrx %r8, %r4, %r9
	std %r8, 2400(%r3)
	li %r9, 18
	ldbrx %r8, %r4, %r9
	std %r8, 2408(%r3)
	li %r9, 10
	ldbrx %r8, %r4, %r9
	std %r8, 2416(%r3)
	li %r9, 2
	ldbrx %r8, %r4, %r9
	std %r8, 2424(%r3)
	li %r9, 0
	ldbrx %r8, %r4, %r9
	rldicl %r8, %r8, 16, 48
	std %r8, 2432(%r3)
	li %r9, 58
	ldbrx %r8, %r5, %r9
	std %r8, 2440(%r3)
	li %r9, 50
	ldbrx %r8, %r5, %r9
	std %r8, 2448(%r3)
	li %r9, 42
	ldbrx %r8, %r5, %r9
	std %r8, 2456(%r3)
	li %r9, 34
	ldbrx %r8, %r5, %r9
	std %r8, 2464(%r3)
	li %r9, 26
	ldbrx %r8, %r5, %r9
	std %r8, 2472(%r3)
	li %r9, 18
	ldbrx %r8, %r5, %r9
	std %r8, 2480(%r3)
	li %r9, 10
	ldbrx %r8, %r5, %r9
	std %r8, 2488(%r3)
	li %r9, 2
	ldbrx %r8, %r5, %r9
	std %r8, 2496(%r3)
	li %r9, 0
	ldbrx %r8, %r5, %r9
	rldicl %r8, %r8, 16, 48
	std %r8, 2504(%r3)
	ld %r4, 2440(%r3)
	rldicl %r4, %r4, 57, 7
	ld %r8, 2448(%r3)
	rldicr %r8, %r8, 57, 6
	or %r4, %r4, %r8
	std %r4, 2440(%r3)
	ld %r4, 2448(%r3)
	rldicl %r4, %r4, 57, 7
	ld %r8, 2456(%r3)
	rldicr %r8, %r8, 57, 6
	or %r4, %r4, %r8
	std %r4, 2448(%r3)
	ld %r4, 2456(%r3)
	rldicl %r4, %r4, 57, 7
	ld %r8, 2464(%r3)
	rldicr %r8, %r8, 57, 6
	or %r4, %r4, %r8
	std %r4, 2456(%r3)
	ld %r4, 2464(%r3)
	rldicl %r4, %r4, 57, 7
	ld %r8, 2472(%r3)
	rldicr %r8, %r8, 57, 6
	or %r4, %r4, %r8
	std %r4, 2464(%r3)
	ld %r4, 2472(%r3)
	rldicl %r4, %r4, 57, 7
	ld %r8, 2480(%r3)
	rldicr %r8, %r8, 57, 6
	or %r4, %r4, %r8
	std %r4, 2472(%r3)
	ld %r4, 2480(%r3)
	rldicl %r4, %r4, 57, 7
	ld %r8, 2488(%r3)
	rldicr %r8, %r8, 57, 6
	or %r4, %r4, %r8
	std %r4, 2480(%r3)
	ld %r4, 2488(%r3)
	rldicl %r4, %r4, 57, 7
	ld %r8, 2496(%r3)
	rldicr %r8, %r8, 57, 6
	or %r4, %r4, %r8
	std %r4, 2488(%r3)
	ld %r4, 2496(%r3)
	rldicl %r4, %r4, 57, 7
	ld %r8, 2504(%r3)
	rldicr %r8, %r8, 57, 6
	or %r4, %r4, %r8
	std %r4, 2496(%r3)
	ld %r4, 2504(%r3)
	rldicl %r4, %r4, 57, 7
	std %r4, 2504(%r3)
	mflr %r11
	bcl 20, 31, 2f
2:
	mflr %r4
	addis %r4, %r4, ({VG_P521_FRAME_CONSTS}
	addi %r4, %r4, ({VG_P521_FRAME_CONSTS}
	mtlr %r11
	li %r31, 17
	addi %r9, %r3, 0
20:
	addi %r31, %r31, -1
	ld %r11, 0(%r4)
	std %r11, 64(%r9)
	ld %r11, 8(%r4)
	std %r11, 72(%r9)
	ld %r11, 16(%r4)
	std %r11, 80(%r9)
	ld %r11, 24(%r4)
	std %r11, 88(%r9)
	ld %r11, 32(%r4)
	std %r11, 96(%r9)
	ld %r11, 40(%r4)
	std %r11, 104(%r9)
	ld %r11, 48(%r4)
	std %r11, 112(%r9)
	ld %r11, 56(%r4)
	std %r11, 120(%r9)
	ld %r11, 64(%r4)
	std %r11, 128(%r9)
	addi %r4, %r4, 72
	addi %r9, %r9, 72
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	li %r4, 0
	addi %r4, %r4, -1
	std %r4, 3232(%r3)
	li %r31, 72
21:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 2296(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4096(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4097(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4098(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4099(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4100(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4101(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4102(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4103(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	li %r31, 72
22:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 928(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4672(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4673(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4674(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4675(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4676(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4677(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4678(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4679(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	li %r31, 72
23:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 1000(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 5248(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 5249(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 5250(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 5251(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 5252(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 5253(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 5254(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 5255(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 23b
	lis %r11, -18589
	ori %r11, %r11, 52731
	stw %r11, 1288(%r3)
	lis %r11, -23992
	ori %r11, %r11, 9328
	stw %r11, 1292(%r3)
	lis %r11, -17615
	ori %r11, %r11, 56360
	stw %r11, 1296(%r3)
	lis %r11, -7643
	ori %r11, %r11, 6947
	stw %r11, 1300(%r3)
	lis %r11, -31621
	ori %r11, %r11, 11543
	stw %r11, 1304(%r3)
	lis %r11, 16409
	ori %r11, %r11, 65371
	stw %r11, 1308(%r3)
	lis %r11, 8296
	ori %r11, %r11, 13514
	stw %r11, 1312(%r3)
	lis %r11, -10436
	ori %r11, %r11, 48190
	stw %r11, 1316(%r3)
	lis %r11, 0
	ori %r11, %r11, 2
	stw %r11, 1320(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1324(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1328(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1332(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1336(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1340(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1344(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1348(%r3)
	lis %r11, 7
	ori %r11, %r11, 65280
	stw %r11, 1352(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1356(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1360(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1364(%r3)
	ld %r11, 2296(%r3)
	ld %r12, 1288(%r3)
	addc %r11, %r11, %r12
	std %r11, 2152(%r3)
	ld %r11, 2304(%r3)
	ld %r12, 1296(%r3)
	adde %r11, %r11, %r12
	std %r11, 2160(%r3)
	ld %r11, 2312(%r3)
	ld %r12, 1304(%r3)
	adde %r11, %r11, %r12
	std %r11, 2168(%r3)
	ld %r11, 2320(%r3)
	ld %r12, 1312(%r3)
	adde %r11, %r11, %r12
	std %r11, 2176(%r3)
	ld %r11, 2328(%r3)
	ld %r12, 1320(%r3)
	adde %r11, %r11, %r12
	std %r11, 2184(%r3)
	ld %r11, 2336(%r3)
	ld %r12, 1328(%r3)
	adde %r11, %r11, %r12
	std %r11, 2192(%r3)
	ld %r11, 2344(%r3)
	ld %r12, 1336(%r3)
	adde %r11, %r11, %r12
	std %r11, 2200(%r3)
	ld %r11, 2352(%r3)
	ld %r12, 1344(%r3)
	adde %r11, %r11, %r12
	std %r11, 2208(%r3)
	ld %r11, 2360(%r3)
	ld %r12, 1352(%r3)
	adde %r11, %r11, %r12
	std %r11, 2216(%r3)
	ld %r11, 1360(%r3)
	addze %r11, %r11
	std %r11, 2224(%r3)
	li %r31, 80
24:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 2152(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 6400(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 6401(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 6402(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 6403(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 6404(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 6405(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 6406(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 6407(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 24b
	bl {vg_p521_mul_g}
	bl {vg_p521_inv_mod_p}
	li %r4, 2512
	li %r5, 1072
	li %r6, 2152
	bl {vg_p521_mul_mod_p}
	li %r4, 2584
	li %r5, 2512
	li %r6, 352
	bl {vg_p521_mul_mod_p}
	li %r4, 2656
	li %r5, 2584
	li %r6, 280
	bl {vg_p521_add_mod_n}
	li %r4, 2728
	li %r5, 2296
	li %r6, 784
	bl {vg_p521_mul_mod_n}
	li %r0, 0
	ori %r0, %r0, 65535
	oris %r0, %r0, 65535
	li %r6, 1
	lwz %r7, 2368(%r3)
	lwz %r8, 136(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2372(%r3)
	lwz %r8, 140(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2376(%r3)
	lwz %r8, 144(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2380(%r3)
	lwz %r8, 148(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2384(%r3)
	lwz %r8, 152(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2388(%r3)
	lwz %r8, 156(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2392(%r3)
	lwz %r8, 160(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2396(%r3)
	lwz %r8, 164(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2400(%r3)
	lwz %r8, 168(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2404(%r3)
	lwz %r8, 172(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2408(%r3)
	lwz %r8, 176(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2412(%r3)
	lwz %r8, 180(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2416(%r3)
	lwz %r8, 184(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2420(%r3)
	lwz %r8, 188(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2424(%r3)
	lwz %r8, 192(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2428(%r3)
	lwz %r8, 196(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2432(%r3)
	lwz %r8, 200(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2436(%r3)
	lwz %r8, 204(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	addi %r5, %r6, -1
	or %r9, %r5, %r5
	ld %r5, 2368(%r3)
	ld %r4, 2376(%r3)
	or %r5, %r5, %r4
	ld %r4, 2384(%r3)
	or %r5, %r5, %r4
	ld %r4, 2392(%r3)
	or %r5, %r5, %r4
	ld %r4, 2400(%r3)
	or %r5, %r5, %r4
	ld %r4, 2408(%r3)
	or %r5, %r5, %r4
	ld %r4, 2416(%r3)
	or %r5, %r5, %r4
	ld %r4, 2424(%r3)
	or %r5, %r5, %r4
	ld %r4, 2432(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	and %r5, %r5, %r9
	ld %r4, 3232(%r3)
	and %r4, %r4, %r5
	std %r4, 3232(%r3)
	li %r0, 0
	ori %r0, %r0, 65535
	oris %r0, %r0, 65535
	li %r6, 1
	lwz %r7, 2296(%r3)
	lwz %r8, 136(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2300(%r3)
	lwz %r8, 140(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2304(%r3)
	lwz %r8, 144(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2308(%r3)
	lwz %r8, 148(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2312(%r3)
	lwz %r8, 152(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2316(%r3)
	lwz %r8, 156(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2320(%r3)
	lwz %r8, 160(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2324(%r3)
	lwz %r8, 164(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2328(%r3)
	lwz %r8, 168(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2332(%r3)
	lwz %r8, 172(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2336(%r3)
	lwz %r8, 176(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2340(%r3)
	lwz %r8, 180(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2344(%r3)
	lwz %r8, 184(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2348(%r3)
	lwz %r8, 188(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2352(%r3)
	lwz %r8, 192(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2356(%r3)
	lwz %r8, 196(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2360(%r3)
	lwz %r8, 200(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2364(%r3)
	lwz %r8, 204(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	addi %r5, %r6, -1
	or %r9, %r5, %r5
	ld %r5, 2296(%r3)
	ld %r4, 2304(%r3)
	or %r5, %r5, %r4
	ld %r4, 2312(%r3)
	or %r5, %r5, %r4
	ld %r4, 2320(%r3)
	or %r5, %r5, %r4
	ld %r4, 2328(%r3)
	or %r5, %r5, %r4
	ld %r4, 2336(%r3)
	or %r5, %r5, %r4
	ld %r4, 2344(%r3)
	or %r5, %r5, %r4
	ld %r4, 2352(%r3)
	or %r5, %r5, %r4
	ld %r4, 2360(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	and %r5, %r5, %r9
	ld %r4, 3232(%r3)
	and %r4, %r4, %r5
	std %r4, 3232(%r3)
	ld %r5, 2656(%r3)
	ld %r4, 2664(%r3)
	or %r5, %r5, %r4
	ld %r4, 2672(%r3)
	or %r5, %r5, %r4
	ld %r4, 2680(%r3)
	or %r5, %r5, %r4
	ld %r4, 2688(%r3)
	or %r5, %r5, %r4
	ld %r4, 2696(%r3)
	or %r5, %r5, %r4
	ld %r4, 2704(%r3)
	or %r5, %r5, %r4
	ld %r4, 2712(%r3)
	or %r5, %r5, %r4
	ld %r4, 2720(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	ld %r4, 3232(%r3)
	and %r4, %r4, %r5
	std %r4, 3232(%r3)
	bl {vg_p521_inv_mod_n}
	li %r4, 2800
	li %r5, 2656
	li %r6, 784
	bl {vg_p521_mul_mod_n}
	li %r4, 2872
	li %r5, 2368
	li %r6, 784
	bl {vg_p521_mul_mod_n}
	li %r4, 2944
	li %r5, 2440
	li %r6, 784
	bl {vg_p521_mul_mod_n}
	li %r4, 3016
	li %r5, 2800
	li %r6, 2872
	bl {vg_p521_mul_mod_n}
	li %r4, 3016
	li %r5, 3016
	li %r6, 2944
	bl {vg_p521_add_mod_n}
	li %r4, 3088
	li %r5, 2152
	li %r6, 3016
	bl {vg_p521_mul_mod_n}
	li %r4, 3160
	li %r5, 3088
	li %r6, 352
	bl {vg_p521_mul_mod_n}
	ld %r5, 3160(%r3)
	ld %r4, 3168(%r3)
	or %r5, %r5, %r4
	ld %r4, 3176(%r3)
	or %r5, %r5, %r4
	ld %r4, 3184(%r3)
	or %r5, %r5, %r4
	ld %r4, 3192(%r3)
	or %r5, %r5, %r4
	ld %r4, 3200(%r3)
	or %r5, %r5, %r4
	ld %r4, 3208(%r3)
	or %r5, %r5, %r4
	ld %r4, 3216(%r3)
	or %r5, %r5, %r4
	ld %r4, 3224(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	ld %r4, 3232(%r3)
	and %r4, %r4, %r5
	std %r4, 3232(%r3)
	ld %r10, 3232(%r3)
	ld %r4, 2656(%r3)
	and %r4, %r4, %r10
	li %r6, 58
	stdbrx %r4, %r14, %r6
	ld %r4, 2664(%r3)
	and %r4, %r4, %r10
	li %r6, 50
	stdbrx %r4, %r14, %r6
	ld %r4, 2672(%r3)
	and %r4, %r4, %r10
	li %r6, 42
	stdbrx %r4, %r14, %r6
	ld %r4, 2680(%r3)
	and %r4, %r4, %r10
	li %r6, 34
	stdbrx %r4, %r14, %r6
	ld %r4, 2688(%r3)
	and %r4, %r4, %r10
	li %r6, 26
	stdbrx %r4, %r14, %r6
	ld %r4, 2696(%r3)
	and %r4, %r4, %r10
	li %r6, 18
	stdbrx %r4, %r14, %r6
	ld %r4, 2704(%r3)
	and %r4, %r4, %r10
	li %r6, 10
	stdbrx %r4, %r14, %r6
	ld %r4, 2712(%r3)
	and %r4, %r4, %r10
	li %r6, 2
	stdbrx %r4, %r14, %r6
	ld %r4, 2720(%r3)
	and %r4, %r4, %r10
	rldicl %r5, %r4, 56, 8
	stb %r5, 0(%r14)
	stb %r4, 1(%r14)
	ld %r4, 3160(%r3)
	and %r4, %r4, %r10
	li %r6, 124
	stdbrx %r4, %r14, %r6
	ld %r4, 3168(%r3)
	and %r4, %r4, %r10
	li %r6, 116
	stdbrx %r4, %r14, %r6
	ld %r4, 3176(%r3)
	and %r4, %r4, %r10
	li %r6, 108
	stdbrx %r4, %r14, %r6
	ld %r4, 3184(%r3)
	and %r4, %r4, %r10
	li %r6, 100
	stdbrx %r4, %r14, %r6
	ld %r4, 3192(%r3)
	and %r4, %r4, %r10
	li %r6, 92
	stdbrx %r4, %r14, %r6
	ld %r4, 3200(%r3)
	and %r4, %r4, %r10
	li %r6, 84
	stdbrx %r4, %r14, %r6
	ld %r4, 3208(%r3)
	and %r4, %r4, %r10
	li %r6, 76
	stdbrx %r4, %r14, %r6
	ld %r4, 3216(%r3)
	and %r4, %r4, %r10
	li %r6, 68
	stdbrx %r4, %r14, %r6
	ld %r4, 3224(%r3)
	and %r4, %r4, %r10
	rldicl %r5, %r4, 56, 8
	stb %r5, 66(%r14)
	stb %r4, 67(%r14)
	li %r4, 1
	and %r4, %r10, %r4
	ld %r0, 16(%r3)
	mtlr %r0
	ld %r14, 0(%r3)
	ld %r31, 8(%r3)
	or %r3, %r4, %r4
	blr
