// The functions of `src/internal/vg_seed_serial.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_serial:
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r10
	addis %r10, %r10, ({VG_SEED_PPC64LE_AFFINE}
	addi %r10, %r10, ({VG_SEED_PPC64LE_AFFINE}
	mtlr %r0
	li %r11, 0
	lxvd2x 40, %r10, %r11
	li %r11, 16
	lxvd2x 41, %r10, %r11
	li %r11, 32
	lxvd2x 42, %r10, %r11
	li %r11, 48
	lxvd2x 43, %r10, %r11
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
	lis %r12, 3855
	ori %r12, %r12, 3855
	li %r0, 1088
	lwbrx %r4, %r5, %r0
	li %r0, 1092
	lwbrx %r6, %r5, %r0
	li %r0, 1096
	lwbrx %r7, %r5, %r0
	li %r0, 1100
	lwbrx %r8, %r5, %r0
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r7
	xor %r10, %r10, %r8
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r4, %r4, %r11
	xor %r6, %r6, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r4
	xor %r10, %r10, %r6
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r7, %r7, %r11
	xor %r8, %r8, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r7
	xor %r10, %r10, %r8
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r4, %r4, %r11
	xor %r6, %r6, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r4
	xor %r10, %r10, %r6
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r7, %r7, %r11
	xor %r8, %r8, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r7
	xor %r10, %r10, %r8
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r4, %r4, %r11
	xor %r6, %r6, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r4
	xor %r10, %r10, %r6
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r7, %r7, %r11
	xor %r8, %r8, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r7
	xor %r10, %r10, %r8
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r4, %r4, %r11
	xor %r6, %r6, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r4
	xor %r10, %r10, %r6
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r7, %r7, %r11
	xor %r8, %r8, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r7
	xor %r10, %r10, %r8
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r4, %r4, %r11
	xor %r6, %r6, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r4
	xor %r10, %r10, %r6
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r7, %r7, %r11
	xor %r8, %r8, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r7
	xor %r10, %r10, %r8
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r4, %r4, %r11
	xor %r6, %r6, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r4
	xor %r10, %r10, %r6
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r7, %r7, %r11
	xor %r8, %r8, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r7
	xor %r10, %r10, %r8
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r4, %r4, %r11
	xor %r6, %r6, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r4
	xor %r10, %r10, %r6
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r7, %r7, %r11
	xor %r8, %r8, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	add %r3, %r3, %r9
	xor %r11, %r11, %r7
	xor %r10, %r10, %r8
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r4, %r4, %r11
	xor %r6, %r6, %r10
	lwz %r11, 0(%r3)
	lwz %r10, 4(%r3)
	xor %r11, %r11, %r4
	xor %r10, %r10, %r6
	xor %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r11, 32
	and %r0, %r11, %r12
	rlwinm %r11, %r11, 28, 4, 31
	and %r11, %r11, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r11
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r11, 32
	add %r10, %r11, %r10
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vperm %v0, %v8, %v8, %v0
	vperm %v1, %v9, %v9, %v1
	vxor %v0, %v0, %v1
	vsbox %v0, %v0
	mfvsrd %r10, 32
	and %r0, %r10, %r12
	rlwinm %r10, %r10, 28, 4, 31
	and %r10, %r10, %r12
	mtvsrd 32, %r0
	mtvsrd 33, %r10
	vor %v0, %v0, %v14
	vor %v1, %v1, %v14
	vperm %v0, %v10, %v11, %v0
	vperm %v1, %v12, %v13, %v1
	vxor %v0, %v0, %v1
	vperm %v0, %v0, %v0, %v15
	vand %v0, %v0, %v16
	vsldoi %v1, %v0, %v0, 8
	vxor %v0, %v0, %v1
	vsldoi %v1, %v0, %v0, 4
	vxor %v0, %v0, %v1
	mfvsrd %r10, 32
	add %r11, %r10, %r11
	xor %r7, %r7, %r11
	xor %r8, %r8, %r10
	li %r0, 1088
	stwbrx %r7, %r5, %r0
	li %r0, 1092
	stwbrx %r8, %r5, %r0
	li %r0, 1096
	stwbrx %r4, %r5, %r0
	li %r0, 1100
	stwbrx %r6, %r5, %r0
	blr
