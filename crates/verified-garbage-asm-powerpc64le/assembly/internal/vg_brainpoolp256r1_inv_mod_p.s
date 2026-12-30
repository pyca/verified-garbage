// The functions of `src/internal/vg_brainpoolp256r1_inv_mod_p.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_inv_mod_p:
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
	lis %r4, -14681
	ori %r4, %r4, 21904
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 52989
	ori %r4, %r4, 35257
	std %r4, 3920(%r3)
	bl {vg_ec4_inv}
	lis %r11, -2196
	ori %r11, %r11, 25383
	stw %r11, 768(%r3)
	lis %r11, -27393
	ori %r11, %r11, 17501
	stw %r11, 772(%r3)
	lis %r11, 14646
	ori %r11, %r11, 3464
	stw %r11, 776(%r3)
	lis %r11, -24905
	ori %r11, %r11, 54760
	stw %r11, 780(%r3)
	lis %r11, 21892
	ori %r11, %r11, 65403
	stw %r11, 784(%r3)
	lis %r11, -19190
	ori %r11, %r11, 14852
	stw %r11, 788(%r3)
	lis %r11, -27537
	ori %r11, %r11, 29887
	stw %r11, 792(%r3)
	lis %r11, -32576
	ori %r11, %r11, 35405
	stw %r11, 796(%r3)
	li %r4, 992
	li %r5, 688
	li %r6, 768
	bl {vg_brainpoolp256r1_mul_mod_p}
	ld %r0, 1512(%r3)
	mtlr %r0
	blr
