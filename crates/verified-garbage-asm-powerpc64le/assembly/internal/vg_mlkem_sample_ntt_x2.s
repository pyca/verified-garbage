// The functions of `src/internal/vg_mlkem_sample_ntt_x2.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_sample_ntt_x2:
	mflr %r0
	std %r27, 4704(%r6)
	std %r28, 4712(%r6)
	std %r29, 4720(%r6)
	std %r30, 4728(%r6)
	std %r31, 4736(%r6)
	std %r0, 4744(%r6)
	addi %r27, %r4, 0
	addi %r28, %r5, 0
	addi %r31, %r6, 0
	ld %r9, 0(%r3)
	ld %r10, 8(%r3)
	ld %r11, 16(%r3)
	ld %r12, 24(%r3)
	oris %r7, %r7, 31
	oris %r8, %r8, 31
	li %r5, 0
	li %r6, 1
	rldicr %r6, %r6, 63, 0
	std %r9, 4624(%r31)
	std %r9, 4664(%r31)
	std %r10, 4632(%r31)
	std %r10, 4672(%r31)
	std %r11, 4640(%r31)
	std %r11, 4680(%r31)
	std %r12, 4648(%r31)
	std %r12, 4688(%r31)
	std %r7, 4656(%r31)
	std %r8, 4696(%r31)
	std %r9, 4096(%r31)
	std %r9, 4104(%r31)
	std %r10, 4112(%r31)
	std %r10, 4120(%r31)
	std %r11, 4128(%r31)
	std %r11, 4136(%r31)
	std %r12, 4144(%r31)
	std %r12, 4152(%r31)
	std %r7, 4160(%r31)
	std %r8, 4168(%r31)
	std %r5, 4176(%r31)
	std %r5, 4184(%r31)
	std %r5, 4192(%r31)
	std %r5, 4200(%r31)
	std %r5, 4208(%r31)
	std %r5, 4216(%r31)
	std %r5, 4224(%r31)
	std %r5, 4232(%r31)
	std %r5, 4240(%r31)
	std %r5, 4248(%r31)
	std %r5, 4256(%r31)
	std %r5, 4264(%r31)
	std %r5, 4272(%r31)
	std %r5, 4280(%r31)
	std %r5, 4288(%r31)
	std %r5, 4296(%r31)
	std %r5, 4304(%r31)
	std %r5, 4312(%r31)
	std %r5, 4320(%r31)
	std %r5, 4328(%r31)
	std %r5, 4336(%r31)
	std %r5, 4344(%r31)
	std %r5, 4352(%r31)
	std %r5, 4360(%r31)
	std %r5, 4368(%r31)
	std %r5, 4376(%r31)
	std %r5, 4384(%r31)
	std %r5, 4392(%r31)
	std %r5, 4400(%r31)
	std %r5, 4408(%r31)
	std %r6, 4416(%r31)
	std %r6, 4424(%r31)
	std %r5, 4432(%r31)
	std %r5, 4440(%r31)
	std %r5, 4448(%r31)
	std %r5, 4456(%r31)
	std %r5, 4464(%r31)
	std %r5, 4472(%r31)
	std %r5, 4480(%r31)
	std %r5, 4488(%r31)
	addi %r29, %r31, 840
	li %r30, 3
20:
	addi %r3, %r31, 4096
	addi %r4, %r31, 4496
	bl {vg_keccak_f1600_x2}
	ld %r9, 4096(%r31)
	ld %r10, 4104(%r31)
	std %r9, 0(%r29)
	std %r10, 2048(%r29)
	ld %r9, 4112(%r31)
	ld %r10, 4120(%r31)
	std %r9, 8(%r29)
	std %r10, 2056(%r29)
	ld %r9, 4128(%r31)
	ld %r10, 4136(%r31)
	std %r9, 16(%r29)
	std %r10, 2064(%r29)
	ld %r9, 4144(%r31)
	ld %r10, 4152(%r31)
	std %r9, 24(%r29)
	std %r10, 2072(%r29)
	ld %r9, 4160(%r31)
	ld %r10, 4168(%r31)
	std %r9, 32(%r29)
	std %r10, 2080(%r29)
	ld %r9, 4176(%r31)
	ld %r10, 4184(%r31)
	std %r9, 40(%r29)
	std %r10, 2088(%r29)
	ld %r9, 4192(%r31)
	ld %r10, 4200(%r31)
	std %r9, 48(%r29)
	std %r10, 2096(%r29)
	ld %r9, 4208(%r31)
	ld %r10, 4216(%r31)
	std %r9, 56(%r29)
	std %r10, 2104(%r29)
	ld %r9, 4224(%r31)
	ld %r10, 4232(%r31)
	std %r9, 64(%r29)
	std %r10, 2112(%r29)
	ld %r9, 4240(%r31)
	ld %r10, 4248(%r31)
	std %r9, 72(%r29)
	std %r10, 2120(%r29)
	ld %r9, 4256(%r31)
	ld %r10, 4264(%r31)
	std %r9, 80(%r29)
	std %r10, 2128(%r29)
	ld %r9, 4272(%r31)
	ld %r10, 4280(%r31)
	std %r9, 88(%r29)
	std %r10, 2136(%r29)
	ld %r9, 4288(%r31)
	ld %r10, 4296(%r31)
	std %r9, 96(%r29)
	std %r10, 2144(%r29)
	ld %r9, 4304(%r31)
	ld %r10, 4312(%r31)
	std %r9, 104(%r29)
	std %r10, 2152(%r29)
	ld %r9, 4320(%r31)
	ld %r10, 4328(%r31)
	std %r9, 112(%r29)
	std %r10, 2160(%r29)
	ld %r9, 4336(%r31)
	ld %r10, 4344(%r31)
	std %r9, 120(%r29)
	std %r10, 2168(%r29)
	ld %r9, 4352(%r31)
	ld %r10, 4360(%r31)
	std %r9, 128(%r29)
	std %r10, 2176(%r29)
	ld %r9, 4368(%r31)
	ld %r10, 4376(%r31)
	std %r9, 136(%r29)
	std %r10, 2184(%r29)
	ld %r9, 4384(%r31)
	ld %r10, 4392(%r31)
	std %r9, 144(%r29)
	std %r10, 2192(%r29)
	ld %r9, 4400(%r31)
	ld %r10, 4408(%r31)
	std %r9, 152(%r29)
	std %r10, 2200(%r29)
	ld %r9, 4416(%r31)
	ld %r10, 4424(%r31)
	std %r9, 160(%r29)
	std %r10, 2208(%r29)
	addi %r29, %r29, 168
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 20b
	addi %r3, %r31, 4624
	addi %r4, %r27, 0
	addi %r5, %r31, 0
	bl {vg_mlkem_sample_ntt_from}
	addi %r29, %r3, 0
	addi %r3, %r31, 4664
	addi %r4, %r28, 0
	addi %r5, %r31, 2048
	bl {vg_mlkem_sample_ntt_from}
	addi %r4, %r3, 0
	addi %r3, %r29, 0
	ld %r0, 4744(%r31)
	mtlr %r0
	ld %r27, 4704(%r31)
	ld %r28, 4712(%r31)
	ld %r29, 4720(%r31)
	ld %r30, 4728(%r31)
	ld %r31, 4736(%r31)
	blr
	.p2align 6
