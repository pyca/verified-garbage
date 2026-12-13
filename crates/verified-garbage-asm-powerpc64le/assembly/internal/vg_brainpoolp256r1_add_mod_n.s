// The functions of `src/internal/vg_brainpoolp256r1_add_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_add_mod_n:
	rlwinm %r4, %r4, 0, 0, 31
	rlwinm %r5, %r5, 0, 0, 31
	rlwinm %r6, %r6, 0, 0, 31
	add %r4, %r3, %r4
	add %r5, %r3, %r5
	add %r6, %r3, %r6
	ld %r11, 0(%r5)
	ld %r12, 0(%r6)
	addc %r7, %r11, %r12
	ld %r11, 8(%r5)
	ld %r12, 8(%r6)
	adde %r8, %r11, %r12
	ld %r11, 16(%r5)
	ld %r12, 16(%r6)
	adde %r9, %r11, %r12
	ld %r11, 24(%r5)
	ld %r12, 24(%r6)
	adde %r10, %r11, %r12
	li %r0, 0
	addze %r0, %r0
	lis %r12, -28642
	ori %r12, %r12, 3714
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 38728
	ori %r12, %r12, 22183
	subfc %r7, %r12, %r7
	lis %r12, -29639
	ori %r12, %r12, 31395
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 46433
	ori %r12, %r12, 42743
	subfe %r8, %r12, %r8
	lis %r12, 15974
	ori %r12, %r12, 2704
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 40323
	ori %r12, %r12, 36209
	subfe %r9, %r12, %r9
	lis %r12, -22021
	ori %r12, %r12, 22491
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 41454
	ori %r12, %r12, 43452
	subfe %r10, %r12, %r10
	addze %r11, %r0
	addi %r11, %r11, -1
	lis %r12, -28642
	ori %r12, %r12, 3714
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 38728
	ori %r12, %r12, 22183
	and %r12, %r12, %r11
	addc %r7, %r7, %r12
	std %r7, 0(%r4)
	lis %r12, -29639
	ori %r12, %r12, 31395
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 46433
	ori %r12, %r12, 42743
	and %r12, %r12, %r11
	adde %r8, %r8, %r12
	std %r8, 8(%r4)
	lis %r12, 15974
	ori %r12, %r12, 2704
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 40323
	ori %r12, %r12, 36209
	and %r12, %r12, %r11
	adde %r9, %r9, %r12
	std %r9, 16(%r4)
	lis %r12, -22021
	ori %r12, %r12, 22491
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 41454
	ori %r12, %r12, 43452
	and %r12, %r12, %r11
	adde %r10, %r10, %r12
	std %r10, 24(%r4)
	blr
	.p2align 6
