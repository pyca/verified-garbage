// The functions of `src/internal/vg_seed_serial.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_serial:
	mflr %r6
	bcl 20, 31, 2f
2:
	mflr %r10
	addis %r10, %r10, ({VG_SEED_PPC64LE_AFFINE}
	addi %r10, %r10, ({VG_SEED_PPC64LE_AFFINE}
	mtlr %r6
	li %r11, 0
	lxvd2x 35, %r10, %r11
	li %r11, 16
	lxvd2x 36, %r10, %r11
	li %r11, 32
	lxvd2x 37, %r10, %r11
	li %r11, 48
	lxvd2x 38, %r10, %r11
	li %r11, 256
	lxvd2x 32, %r5, %r11
	li %r11, 256
	lxvd2x 33, %r5, %r11
	li %r11, 256
	lxvd2x 34, %r5, %r11
	li %r11, 256
	lxvd2x 48, %r5, %r11
	vperm %v17, %v0, %v1, %v4
	vperm %v0, %v0, %v1, %v3
	vperm %v1, %v2, %v16, %v4
	vperm %v2, %v2, %v16, %v3
	vperm %v16, %v17, %v1, %v5
	xxlor 0, 48, 48
	vperm %v16, %v0, %v2, %v5
	xxlor 1, 48, 48
	vperm %v16, %v17, %v1, %v6
	xxlor 2, 48, 48
	vperm %v16, %v0, %v2, %v6
	xxlor 3, 48, 48
	li %r11, 64
	lxvd2x 44, %r10, %r11
	li %r11, 80
	lxvd2x 45, %r10, %r11
	li %r11, 96
	lxvd2x 46, %r10, %r11
	li %r11, 112
	lxvd2x 47, %r10, %r11
	li %r11, 128
	lxvd2x 48, %r10, %r11
	li %r11, 144
	lxvd2x 49, %r10, %r11
	li %r11, 160
	lxvd2x 41, %r10, %r11
	li %r11, 176
	lxvd2x 42, %r10, %r11
	li %r11, 192
	lxvd2x 43, %r10, %r11
	vspltisw %v7, -4
	vspltisw %v8, -8
	li %r6, 16
20:
	ld %r11, 0(%r3)
	add %r3, %r3, %r9
	mtvsrd 36, %r11
	vspltw %v3, %v4, 1
	vspltw %v4, %v4, 0
	xxlxor 37, 2, 35
	xxlxor 32, 37, 3
	xxlxor 32, 32, 36
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	xxlor 38, 32, 32
	vadduwm %v0, %v0, %v5
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	xxlor 37, 32, 32
	vadduwm %v0, %v0, %v6
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	vadduwm %v5, %v0, %v5
	xxlxor 32, 32, 1
	xxlxor 37, 37, 0
	xxlor 0, 2, 2
	xxlor 1, 3, 3
	xxlor 2, 37, 37
	xxlor 3, 32, 32
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 20b
	li %r11, 0
	lxvd2x 35, %r10, %r11
	li %r11, 16
	lxvd2x 36, %r10, %r11
	li %r11, 32
	lxvd2x 37, %r10, %r11
	li %r11, 48
	lxvd2x 38, %r10, %r11
	rldicr %r10, %r9, 4, 59
	subf %r3, %r10, %r3
	xxlor 32, 2, 2
	xxlor 33, 3, 3
	xxlor 34, 0, 0
	xxlor 48, 1, 1
	vperm %v17, %v0, %v2, %v5
	vperm %v0, %v0, %v2, %v6
	vperm %v2, %v1, %v16, %v5
	vperm %v1, %v1, %v16, %v6
	vperm %v16, %v2, %v17, %v3
	li %r11, 256
	stxvd2x 48, %r5, %r11
	blr
