// The functions of `src/internal/vg_ecdsa_brainpoolp512r1_sign_k.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_sign_k:
	std %r14, 0(%r7)
	std %r31, 8(%r7)
	mflr %r0
	std %r0, 16(%r7)
	or %r14, %r3, %r3
	or %r3, %r7, %r7
	li %r9, 56
	ldbrx %r8, %r6, %r9
	std %r8, 2048(%r3)
	li %r9, 48
	ldbrx %r8, %r6, %r9
	std %r8, 2056(%r3)
	li %r9, 40
	ldbrx %r8, %r6, %r9
	std %r8, 2064(%r3)
	li %r9, 32
	ldbrx %r8, %r6, %r9
	std %r8, 2072(%r3)
	li %r9, 24
	ldbrx %r8, %r6, %r9
	std %r8, 2080(%r3)
	li %r9, 16
	ldbrx %r8, %r6, %r9
	std %r8, 2088(%r3)
	li %r9, 8
	ldbrx %r8, %r6, %r9
	std %r8, 2096(%r3)
	li %r9, 0
	ldbrx %r8, %r6, %r9
	std %r8, 2104(%r3)
	li %r9, 56
	ldbrx %r8, %r4, %r9
	std %r8, 2112(%r3)
	li %r9, 48
	ldbrx %r8, %r4, %r9
	std %r8, 2120(%r3)
	li %r9, 40
	ldbrx %r8, %r4, %r9
	std %r8, 2128(%r3)
	li %r9, 32
	ldbrx %r8, %r4, %r9
	std %r8, 2136(%r3)
	li %r9, 24
	ldbrx %r8, %r4, %r9
	std %r8, 2144(%r3)
	li %r9, 16
	ldbrx %r8, %r4, %r9
	std %r8, 2152(%r3)
	li %r9, 8
	ldbrx %r8, %r4, %r9
	std %r8, 2160(%r3)
	li %r9, 0
	ldbrx %r8, %r4, %r9
	std %r8, 2168(%r3)
	li %r9, 56
	ldbrx %r8, %r5, %r9
	std %r8, 2176(%r3)
	li %r9, 48
	ldbrx %r8, %r5, %r9
	std %r8, 2184(%r3)
	li %r9, 40
	ldbrx %r8, %r5, %r9
	std %r8, 2192(%r3)
	li %r9, 32
	ldbrx %r8, %r5, %r9
	std %r8, 2200(%r3)
	li %r9, 24
	ldbrx %r8, %r5, %r9
	std %r8, 2208(%r3)
	li %r9, 16
	ldbrx %r8, %r5, %r9
	std %r8, 2216(%r3)
	li %r9, 8
	ldbrx %r8, %r5, %r9
	std %r8, 2224(%r3)
	li %r9, 0
	ldbrx %r8, %r5, %r9
	std %r8, 2232(%r3)
	mflr %r11
	bcl 20, 31, 2f
2:
	mflr %r4
	addis %r4, %r4, ({VG_BRAINPOOLP512R1_FRAME_CONSTS}
	addi %r4, %r4, ({VG_BRAINPOOLP512R1_FRAME_CONSTS}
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
	addi %r4, %r4, 64
	addi %r9, %r9, 64
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	li %r4, 0
	addi %r4, %r4, -1
	std %r4, 2880(%r3)
	li %r31, 64
21:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 2048(%r4)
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
	li %r31, 64
22:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 832(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4608(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4609(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4610(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4611(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4612(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4613(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4614(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4615(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	li %r31, 64
23:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 896(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 5120(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 5121(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 5122(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 5123(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 5124(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 5125(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 5126(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 5127(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 23b
	ld %r4, 2048(%r3)
	std %r4, 1152(%r3)
	ld %r4, 2056(%r3)
	std %r4, 1160(%r3)
	ld %r4, 2064(%r3)
	std %r4, 1168(%r3)
	ld %r4, 2072(%r3)
	std %r4, 1176(%r3)
	ld %r4, 2080(%r3)
	std %r4, 1184(%r3)
	ld %r4, 2088(%r3)
	std %r4, 1192(%r3)
	ld %r4, 2096(%r3)
	std %r4, 1200(%r3)
	ld %r4, 2104(%r3)
	std %r4, 1208(%r3)
	bl {vg_brainpoolp512r1_mul_g}
	bl {vg_brainpoolp512r1_inv_mod_p}
	li %r4, 2240
	li %r5, 960
	li %r6, 1920
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2304
	li %r5, 2240
	li %r6, 320
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2368
	li %r5, 2304
	li %r6, 256
	bl {vg_brainpoolp512r1_add_mod_n}
	li %r4, 2432
	li %r5, 2048
	li %r6, 704
	bl {vg_brainpoolp512r1_mul_mod_n}
	li %r0, 0
	ori %r0, %r0, 65535
	oris %r0, %r0, 65535
	li %r6, 1
	lwz %r7, 2112(%r3)
	lwz %r8, 128(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2116(%r3)
	lwz %r8, 132(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2120(%r3)
	lwz %r8, 136(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2124(%r3)
	lwz %r8, 140(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2128(%r3)
	lwz %r8, 144(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2132(%r3)
	lwz %r8, 148(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2136(%r3)
	lwz %r8, 152(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2140(%r3)
	lwz %r8, 156(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2144(%r3)
	lwz %r8, 160(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2148(%r3)
	lwz %r8, 164(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2152(%r3)
	lwz %r8, 168(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2156(%r3)
	lwz %r8, 172(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2160(%r3)
	lwz %r8, 176(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2164(%r3)
	lwz %r8, 180(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2168(%r3)
	lwz %r8, 184(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2172(%r3)
	lwz %r8, 188(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	addi %r5, %r6, -1
	or %r9, %r5, %r5
	ld %r5, 2112(%r3)
	ld %r4, 2120(%r3)
	or %r5, %r5, %r4
	ld %r4, 2128(%r3)
	or %r5, %r5, %r4
	ld %r4, 2136(%r3)
	or %r5, %r5, %r4
	ld %r4, 2144(%r3)
	or %r5, %r5, %r4
	ld %r4, 2152(%r3)
	or %r5, %r5, %r4
	ld %r4, 2160(%r3)
	or %r5, %r5, %r4
	ld %r4, 2168(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	and %r5, %r5, %r9
	ld %r4, 2880(%r3)
	and %r4, %r4, %r5
	std %r4, 2880(%r3)
	li %r0, 0
	ori %r0, %r0, 65535
	oris %r0, %r0, 65535
	li %r6, 1
	lwz %r7, 2048(%r3)
	lwz %r8, 128(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2052(%r3)
	lwz %r8, 132(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2056(%r3)
	lwz %r8, 136(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2060(%r3)
	lwz %r8, 140(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2064(%r3)
	lwz %r8, 144(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2068(%r3)
	lwz %r8, 148(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2072(%r3)
	lwz %r8, 152(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2076(%r3)
	lwz %r8, 156(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2080(%r3)
	lwz %r8, 160(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2084(%r3)
	lwz %r8, 164(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2088(%r3)
	lwz %r8, 168(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2092(%r3)
	lwz %r8, 172(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2096(%r3)
	lwz %r8, 176(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2100(%r3)
	lwz %r8, 180(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2104(%r3)
	lwz %r8, 184(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2108(%r3)
	lwz %r8, 188(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	addi %r5, %r6, -1
	or %r9, %r5, %r5
	ld %r5, 2048(%r3)
	ld %r4, 2056(%r3)
	or %r5, %r5, %r4
	ld %r4, 2064(%r3)
	or %r5, %r5, %r4
	ld %r4, 2072(%r3)
	or %r5, %r5, %r4
	ld %r4, 2080(%r3)
	or %r5, %r5, %r4
	ld %r4, 2088(%r3)
	or %r5, %r5, %r4
	ld %r4, 2096(%r3)
	or %r5, %r5, %r4
	ld %r4, 2104(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	and %r5, %r5, %r9
	ld %r4, 2880(%r3)
	and %r4, %r4, %r5
	std %r4, 2880(%r3)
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
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	ld %r4, 2880(%r3)
	and %r4, %r4, %r5
	std %r4, 2880(%r3)
	bl {vg_brainpoolp512r1_inv_mod_n}
	li %r4, 2496
	li %r5, 2368
	li %r6, 704
	bl {vg_brainpoolp512r1_mul_mod_n}
	li %r4, 2560
	li %r5, 2112
	li %r6, 704
	bl {vg_brainpoolp512r1_mul_mod_n}
	li %r4, 2624
	li %r5, 2176
	li %r6, 704
	bl {vg_brainpoolp512r1_mul_mod_n}
	li %r4, 2688
	li %r5, 2496
	li %r6, 2560
	bl {vg_brainpoolp512r1_mul_mod_n}
	li %r4, 2688
	li %r5, 2688
	li %r6, 2624
	bl {vg_brainpoolp512r1_add_mod_n}
	li %r4, 2752
	li %r5, 1920
	li %r6, 2688
	bl {vg_brainpoolp512r1_mul_mod_n}
	li %r4, 2816
	li %r5, 2752
	li %r6, 320
	bl {vg_brainpoolp512r1_mul_mod_n}
	ld %r5, 2816(%r3)
	ld %r4, 2824(%r3)
	or %r5, %r5, %r4
	ld %r4, 2832(%r3)
	or %r5, %r5, %r4
	ld %r4, 2840(%r3)
	or %r5, %r5, %r4
	ld %r4, 2848(%r3)
	or %r5, %r5, %r4
	ld %r4, 2856(%r3)
	or %r5, %r5, %r4
	ld %r4, 2864(%r3)
	or %r5, %r5, %r4
	ld %r4, 2872(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	ld %r4, 2880(%r3)
	and %r4, %r4, %r5
	std %r4, 2880(%r3)
	ld %r10, 2880(%r3)
	ld %r4, 2368(%r3)
	and %r4, %r4, %r10
	li %r6, 56
	stdbrx %r4, %r14, %r6
	ld %r4, 2376(%r3)
	and %r4, %r4, %r10
	li %r6, 48
	stdbrx %r4, %r14, %r6
	ld %r4, 2384(%r3)
	and %r4, %r4, %r10
	li %r6, 40
	stdbrx %r4, %r14, %r6
	ld %r4, 2392(%r3)
	and %r4, %r4, %r10
	li %r6, 32
	stdbrx %r4, %r14, %r6
	ld %r4, 2400(%r3)
	and %r4, %r4, %r10
	li %r6, 24
	stdbrx %r4, %r14, %r6
	ld %r4, 2408(%r3)
	and %r4, %r4, %r10
	li %r6, 16
	stdbrx %r4, %r14, %r6
	ld %r4, 2416(%r3)
	and %r4, %r4, %r10
	li %r6, 8
	stdbrx %r4, %r14, %r6
	ld %r4, 2424(%r3)
	and %r4, %r4, %r10
	li %r6, 0
	stdbrx %r4, %r14, %r6
	ld %r4, 2816(%r3)
	and %r4, %r4, %r10
	li %r6, 120
	stdbrx %r4, %r14, %r6
	ld %r4, 2824(%r3)
	and %r4, %r4, %r10
	li %r6, 112
	stdbrx %r4, %r14, %r6
	ld %r4, 2832(%r3)
	and %r4, %r4, %r10
	li %r6, 104
	stdbrx %r4, %r14, %r6
	ld %r4, 2840(%r3)
	and %r4, %r4, %r10
	li %r6, 96
	stdbrx %r4, %r14, %r6
	ld %r4, 2848(%r3)
	and %r4, %r4, %r10
	li %r6, 88
	stdbrx %r4, %r14, %r6
	ld %r4, 2856(%r3)
	and %r4, %r4, %r10
	li %r6, 80
	stdbrx %r4, %r14, %r6
	ld %r4, 2864(%r3)
	and %r4, %r4, %r10
	li %r6, 72
	stdbrx %r4, %r14, %r6
	ld %r4, 2872(%r3)
	and %r4, %r4, %r10
	li %r6, 64
	stdbrx %r4, %r14, %r6
	li %r4, 1
	and %r4, %r10, %r4
	ld %r0, 16(%r3)
	mtlr %r0
	ld %r14, 0(%r3)
	ld %r31, 8(%r3)
	or %r3, %r4, %r4
	blr
	.p2align 6
