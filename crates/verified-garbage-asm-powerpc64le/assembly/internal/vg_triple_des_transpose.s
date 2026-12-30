// The functions of `src/internal/vg_triple_des_transpose.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_transpose:
	mflr %r26
	lis %r21, -1
	ori %r21, %r21, 65535
	rldicl %r21, %r21, 32, 32
	rldicr %r22, %r21, 16, 47
	xor %r22, %r22, %r21
	rldicr %r23, %r22, 8, 55
	xor %r23, %r23, %r22
	rldicr %r27, %r23, 4, 59
	xor %r27, %r27, %r23
	rldicr %r28, %r27, 2, 61
	xor %r28, %r28, %r27
	rldicr %r29, %r28, 1, 62
	xor %r29, %r29, %r28
	addi %r25, %r10, 0
	bl {vg_triple_des_transpose_column}
	addi %r25, %r10, 8
	bl {vg_triple_des_transpose_column}
	addi %r25, %r10, 16
	bl {vg_triple_des_transpose_column}
	addi %r25, %r10, 24
	bl {vg_triple_des_transpose_column}
	addi %r25, %r10, 32
	bl {vg_triple_des_transpose_column}
	addi %r25, %r10, 40
	bl {vg_triple_des_transpose_column}
	addi %r25, %r10, 48
	bl {vg_triple_des_transpose_column}
	addi %r25, %r10, 56
	bl {vg_triple_des_transpose_column}
	addi %r25, %r10, 0
	bl {vg_triple_des_transpose_row}
	addi %r25, %r10, 64
	bl {vg_triple_des_transpose_row}
	addi %r25, %r10, 128
	bl {vg_triple_des_transpose_row}
	addi %r25, %r10, 192
	bl {vg_triple_des_transpose_row}
	addi %r25, %r10, 256
	bl {vg_triple_des_transpose_row}
	addi %r25, %r10, 320
	bl {vg_triple_des_transpose_row}
	addi %r25, %r10, 384
	bl {vg_triple_des_transpose_row}
	addi %r25, %r10, 448
	bl {vg_triple_des_transpose_row}
	mtlr %r26
	lis %r11, -1
	ori %r11, %r11, 65535
	blr
