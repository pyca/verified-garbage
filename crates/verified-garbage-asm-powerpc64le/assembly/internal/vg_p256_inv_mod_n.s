// The functions of `src/internal/vg_p256_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_inv_mod_n:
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
	lis %r4, -13103
	ori %r4, %r4, 51370
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 60928
	ori %r4, %r4, 48207
	std %r4, 3920(%r3)
	bl {vg_ec4_inv}
	lis %r11, 31497
	ori %r11, %r11, 44044
	stw %r11, 768(%r3)
	lis %r11, -13080
	ori %r11, %r11, 45276
	stw %r11, 772(%r3)
	lis %r11, 30001
	ori %r11, %r11, 60877
	stw %r11, 776(%r3)
	lis %r11, -2429
	ori %r11, %r11, 7830
	stw %r11, 780(%r3)
	lis %r11, 9796
	ori %r11, %r11, 17388
	stw %r11, 784(%r3)
	lis %r11, -23063
	ori %r11, %r11, 16166
	stw %r11, 788(%r3)
	lis %r11, 2404
	ori %r11, %r11, 15543
	stw %r11, 792(%r3)
	lis %r11, 16915
	ori %r11, %r11, 19593
	stw %r11, 796(%r3)
	li %r4, 992
	li %r5, 688
	li %r6, 768
	bl {vg_p256_mul_mod_n}
	ld %r0, 1512(%r3)
	mtlr %r0
	blr
