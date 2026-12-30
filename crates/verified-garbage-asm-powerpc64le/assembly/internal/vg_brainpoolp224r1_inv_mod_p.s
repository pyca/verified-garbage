// The functions of `src/internal/vg_brainpoolp224r1_inv_mod_p.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_inv_mod_p:
	mflr %r0
	std %r0, 1512(%r3)
	ld %r4, 64(%r3)
	std %r4, 3888(%r3)
	ld %r4, 72(%r3)
	std %r4, 3896(%r3)
	ld %r4, 80(%r3)
	std %r4, 3904(%r3)
	ld %r4, 88(%r3)
	std %r4, 3912(%r3)
	ld %r4, 576(%r3)
	std %r4, 648(%r3)
	ld %r4, 584(%r3)
	std %r4, 656(%r3)
	ld %r4, 592(%r3)
	std %r4, 664(%r3)
	ld %r4, 600(%r3)
	std %r4, 672(%r3)
	lis %r4, -7603
	ori %r4, %r4, 8554
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 57673
	ori %r4, %r4, 49409
	std %r4, 3920(%r3)
	bl {vg_ec4_inv}
	lis %r11, -15677
	ori %r11, %r11, 40763
	stw %r11, 768(%r3)
	lis %r11, -11778
	ori %r11, %r11, 54651
	stw %r11, 772(%r3)
	lis %r11, -3877
	ori %r11, %r11, 57533
	stw %r11, 776(%r3)
	lis %r11, 25039
	ori %r11, %r11, 12320
	stw %r11, 780(%r3)
	lis %r11, 29273
	ori %r11, %r11, 12310
	stw %r11, 784(%r3)
	lis %r11, 27508
	ori %r11, %r11, 16644
	stw %r11, 788(%r3)
	lis %r11, -24214
	ori %r11, %r11, 20876
	stw %r11, 792(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 796(%r3)
	li %r4, 992
	li %r5, 688
	li %r6, 768
	bl {vg_brainpoolp224r1_mul_mod_p}
	ld %r0, 1512(%r3)
	mtlr %r0
	blr
