// The functions of `src/internal/vg_secp256k1_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_inv_mod_n:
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
	lis %r4, 19213
	ori %r4, %r4, 65382
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 21896
	ori %r4, %r4, 45375
	std %r4, 3920(%r3)
	bl {vg_ec4_inv}
	lis %r11, -19878
	ori %r11, %r11, 54760
	stw %r11, 768(%r3)
	lis %r11, -26870
	ori %r11, %r11, 64159
	stw %r11, 772(%r3)
	lis %r11, 26389
	ori %r11, %r11, 21512
	stw %r11, 776(%r3)
	lis %r11, -21168
	ori %r11, %r11, 27719
	stw %r11, 780(%r3)
	lis %r11, -28122
	ori %r11, %r11, 23900
	stw %r11, 784(%r3)
	lis %r11, -12110
	ori %r11, %r11, 55916
	stw %r11, 788(%r3)
	lis %r11, -19693
	ori %r11, %r11, 18417
	stw %r11, 792(%r3)
	lis %r11, -4335
	ori %r11, %r11, 28081
	stw %r11, 796(%r3)
	li %r4, 992
	li %r5, 688
	li %r6, 768
	bl {vg_secp256k1_mul_mod_n}
	ld %r0, 1512(%r3)
	mtlr %r0
	blr
