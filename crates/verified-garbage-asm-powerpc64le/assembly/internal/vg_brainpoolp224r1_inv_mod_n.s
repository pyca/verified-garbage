// The functions of `src/internal/vg_brainpoolp224r1_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_inv_mod_n:
	mflr %r0
	std %r0, 1512(%r3)
	ld %r4, 96(%r3)
	std %r4, 3888(%r3)
	ld %r4, 104(%r3)
	std %r4, 3896(%r3)
	ld %r4, 112(%r3)
	std %r4, 3904(%r3)
	ld %r4, 120(%r3)
	std %r4, 3912(%r3)
	ld %r4, 1248(%r3)
	std %r4, 648(%r3)
	ld %r4, 1256(%r3)
	std %r4, 656(%r3)
	ld %r4, 1264(%r3)
	std %r4, 664(%r3)
	ld %r4, 1272(%r3)
	std %r4, 672(%r3)
	lis %r4, 24516
	ori %r4, %r4, 34935
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 27899
	ori %r4, %r4, 14241
	std %r4, 3920(%r3)
	bl {vg_ec4_inv}
	lis %r11, 6721
	ori %r11, %r11, 3755
	stw %r11, 768(%r3)
	lis %r11, 18355
	ori %r11, %r11, 40550
	stw %r11, 772(%r3)
	lis %r11, -4707
	ori %r11, %r11, 10461
	stw %r11, 776(%r3)
	lis %r11, 18806
	ori %r11, %r11, 29275
	stw %r11, 780(%r3)
	lis %r11, 6670
	ori %r11, %r11, 39681
	stw %r11, 784(%r3)
	lis %r11, 9041
	ori %r11, %r11, 28417
	stw %r11, 788(%r3)
	lis %r11, 4251
	ori %r11, %r11, 1078
	stw %r11, 792(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 796(%r3)
	li %r4, 992
	li %r5, 688
	li %r6, 768
	bl {vg_brainpoolp224r1_mul_mod_n}
	ld %r0, 1512(%r3)
	mtlr %r0
	blr
