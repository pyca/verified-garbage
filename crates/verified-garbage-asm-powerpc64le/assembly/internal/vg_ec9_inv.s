// The functions of `src/internal/vg_ec9_inv.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec9_inv:
	mflr %r0
	std %r0, 3688(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 4088(%r3)
	li %r31, 84
	ld %r4, 3608(%r3)
	std %r4, 1288(%r3)
	ld %r4, 3616(%r3)
	std %r4, 1296(%r3)
	ld %r4, 3624(%r3)
	std %r4, 1304(%r3)
	ld %r4, 3632(%r3)
	std %r4, 1312(%r3)
	ld %r4, 3640(%r3)
	std %r4, 1320(%r3)
	ld %r4, 3648(%r3)
	std %r4, 1328(%r3)
	ld %r4, 3656(%r3)
	std %r4, 1336(%r3)
	ld %r4, 3664(%r3)
	std %r4, 1344(%r3)
	ld %r4, 3672(%r3)
	std %r4, 1352(%r3)
	li %r4, 0
	std %r4, 1360(%r3)
	li %r4, 0
	std %r4, 1440(%r3)
	li %r4, 0
	std %r4, 1448(%r3)
	li %r4, 0
	std %r4, 1456(%r3)
	li %r4, 0
	std %r4, 1464(%r3)
	li %r4, 0
	std %r4, 1472(%r3)
	li %r4, 0
	std %r4, 1480(%r3)
	li %r4, 0
	std %r4, 1488(%r3)
	li %r4, 0
	std %r4, 1496(%r3)
	li %r4, 0
	std %r4, 1504(%r3)
	li %r4, 0
	std %r4, 1512(%r3)
	li %r4, 0
	std %r4, 1520(%r3)
	li %r4, 0
	std %r4, 1528(%r3)
	li %r4, 0
	std %r4, 1536(%r3)
	li %r4, 0
	std %r4, 1544(%r3)
	li %r4, 0
	std %r4, 1552(%r3)
	li %r4, 0
	std %r4, 1560(%r3)
	li %r4, 0
	std %r4, 1568(%r3)
	li %r4, 0
	std %r4, 1576(%r3)
	li %r4, 0
	std %r4, 1584(%r3)
	li %r4, 0
	std %r4, 1592(%r3)
	li %r4, 0
	std %r4, 1600(%r3)
	li %r4, 1
	std %r4, 1528(%r3)
20:
	ld %r4, 1288(%r3)
	std %r4, 4040(%r3)
	ld %r4, 1368(%r3)
	std %r4, 4048(%r3)
	bl {vg_ec_inv_divsteps}
	addi %r9, %r3, 0
	addi %r10, %r3, 0
	bl {vg_ec9_inv_lin}
	ld %r4, 3520(%r3)
	ld %r0, 3528(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1608(%r3)
	ld %r4, 3528(%r3)
	ld %r0, 3536(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1616(%r3)
	ld %r4, 3536(%r3)
	ld %r0, 3544(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1624(%r3)
	ld %r4, 3544(%r3)
	ld %r0, 3552(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1632(%r3)
	ld %r4, 3552(%r3)
	ld %r0, 3560(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1640(%r3)
	ld %r4, 3560(%r3)
	ld %r0, 3568(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1648(%r3)
	ld %r4, 3568(%r3)
	ld %r0, 3576(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1656(%r3)
	ld %r4, 3576(%r3)
	ld %r0, 3584(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1664(%r3)
	ld %r4, 3584(%r3)
	ld %r0, 3592(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1672(%r3)
	ld %r4, 3592(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1680(%r3)
	addi %r9, %r3, 16
	addi %r10, %r3, 0
	bl {vg_ec9_inv_lin}
	ld %r4, 3520(%r3)
	ld %r0, 3528(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1688(%r3)
	ld %r4, 3528(%r3)
	ld %r0, 3536(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1696(%r3)
	ld %r4, 3536(%r3)
	ld %r0, 3544(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1704(%r3)
	ld %r4, 3544(%r3)
	ld %r0, 3552(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1712(%r3)
	ld %r4, 3552(%r3)
	ld %r0, 3560(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1720(%r3)
	ld %r4, 3560(%r3)
	ld %r0, 3568(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1728(%r3)
	ld %r4, 3568(%r3)
	ld %r0, 3576(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1736(%r3)
	ld %r4, 3576(%r3)
	ld %r0, 3584(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1744(%r3)
	ld %r4, 3584(%r3)
	ld %r0, 3592(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1752(%r3)
	ld %r4, 3592(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1760(%r3)
	ld %r4, 1608(%r3)
	std %r4, 1288(%r3)
	ld %r4, 1616(%r3)
	std %r4, 1296(%r3)
	ld %r4, 1624(%r3)
	std %r4, 1304(%r3)
	ld %r4, 1632(%r3)
	std %r4, 1312(%r3)
	ld %r4, 1640(%r3)
	std %r4, 1320(%r3)
	ld %r4, 1648(%r3)
	std %r4, 1328(%r3)
	ld %r4, 1656(%r3)
	std %r4, 1336(%r3)
	ld %r4, 1664(%r3)
	std %r4, 1344(%r3)
	ld %r4, 1672(%r3)
	std %r4, 1352(%r3)
	ld %r4, 1680(%r3)
	std %r4, 1360(%r3)
	ld %r4, 1688(%r3)
	std %r4, 1368(%r3)
	ld %r4, 1696(%r3)
	std %r4, 1376(%r3)
	ld %r4, 1704(%r3)
	std %r4, 1384(%r3)
	ld %r4, 1712(%r3)
	std %r4, 1392(%r3)
	ld %r4, 1720(%r3)
	std %r4, 1400(%r3)
	ld %r4, 1728(%r3)
	std %r4, 1408(%r3)
	ld %r4, 1736(%r3)
	std %r4, 1416(%r3)
	ld %r4, 1744(%r3)
	std %r4, 1424(%r3)
	ld %r4, 1752(%r3)
	std %r4, 1432(%r3)
	ld %r4, 1760(%r3)
	std %r4, 1440(%r3)
	addi %r9, %r3, 0
	addi %r10, %r3, 160
	bl {vg_ec9_inv_lin}
	bl {vg_ec9_inv_mred}
	ld %r4, 3528(%r3)
	std %r4, 1608(%r3)
	ld %r4, 3536(%r3)
	std %r4, 1616(%r3)
	ld %r4, 3544(%r3)
	std %r4, 1624(%r3)
	ld %r4, 3552(%r3)
	std %r4, 1632(%r3)
	ld %r4, 3560(%r3)
	std %r4, 1640(%r3)
	ld %r4, 3568(%r3)
	std %r4, 1648(%r3)
	ld %r4, 3576(%r3)
	std %r4, 1656(%r3)
	ld %r4, 3584(%r3)
	std %r4, 1664(%r3)
	ld %r4, 3592(%r3)
	std %r4, 1672(%r3)
	ld %r4, 3600(%r3)
	std %r4, 1680(%r3)
	addi %r9, %r3, 16
	addi %r10, %r3, 160
	bl {vg_ec9_inv_lin}
	bl {vg_ec9_inv_mred}
	ld %r4, 3528(%r3)
	std %r4, 1528(%r3)
	ld %r4, 3536(%r3)
	std %r4, 1536(%r3)
	ld %r4, 3544(%r3)
	std %r4, 1544(%r3)
	ld %r4, 3552(%r3)
	std %r4, 1552(%r3)
	ld %r4, 3560(%r3)
	std %r4, 1560(%r3)
	ld %r4, 3568(%r3)
	std %r4, 1568(%r3)
	ld %r4, 3576(%r3)
	std %r4, 1576(%r3)
	ld %r4, 3584(%r3)
	std %r4, 1584(%r3)
	ld %r4, 3592(%r3)
	std %r4, 1592(%r3)
	ld %r4, 3600(%r3)
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	std %r4, 1448(%r3)
	ld %r4, 1616(%r3)
	std %r4, 1456(%r3)
	ld %r4, 1624(%r3)
	std %r4, 1464(%r3)
	ld %r4, 1632(%r3)
	std %r4, 1472(%r3)
	ld %r4, 1640(%r3)
	std %r4, 1480(%r3)
	ld %r4, 1648(%r3)
	std %r4, 1488(%r3)
	ld %r4, 1656(%r3)
	std %r4, 1496(%r3)
	ld %r4, 1664(%r3)
	std %r4, 1504(%r3)
	ld %r4, 1672(%r3)
	std %r4, 1512(%r3)
	ld %r4, 1680(%r3)
	std %r4, 1520(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 1520(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 3608(%r3)
	and %r4, %r4, %r8
	ld %r5, 1448(%r3)
	addc %r5, %r5, %r4
	std %r5, 1448(%r3)
	ld %r4, 3616(%r3)
	and %r4, %r4, %r8
	ld %r5, 1456(%r3)
	adde %r5, %r5, %r4
	std %r5, 1456(%r3)
	ld %r4, 3624(%r3)
	and %r4, %r4, %r8
	ld %r5, 1464(%r3)
	adde %r5, %r5, %r4
	std %r5, 1464(%r3)
	ld %r4, 3632(%r3)
	and %r4, %r4, %r8
	ld %r5, 1472(%r3)
	adde %r5, %r5, %r4
	std %r5, 1472(%r3)
	ld %r4, 3640(%r3)
	and %r4, %r4, %r8
	ld %r5, 1480(%r3)
	adde %r5, %r5, %r4
	std %r5, 1480(%r3)
	ld %r4, 3648(%r3)
	and %r4, %r4, %r8
	ld %r5, 1488(%r3)
	adde %r5, %r5, %r4
	std %r5, 1488(%r3)
	ld %r4, 3656(%r3)
	and %r4, %r4, %r8
	ld %r5, 1496(%r3)
	adde %r5, %r5, %r4
	std %r5, 1496(%r3)
	ld %r4, 3664(%r3)
	and %r4, %r4, %r8
	ld %r5, 1504(%r3)
	adde %r5, %r5, %r4
	std %r5, 1504(%r3)
	ld %r4, 3672(%r3)
	and %r4, %r4, %r8
	ld %r5, 1512(%r3)
	adde %r5, %r5, %r4
	std %r5, 1512(%r3)
	ld %r5, 1520(%r3)
	addze %r5, %r5
	std %r5, 1520(%r3)
	li %r12, 0
	ld %r4, 3608(%r3)
	ld %r5, 1448(%r3)
	subfc %r5, %r4, %r5
	std %r5, 1448(%r3)
	ld %r4, 3616(%r3)
	ld %r5, 1456(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1456(%r3)
	ld %r4, 3624(%r3)
	ld %r5, 1464(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1464(%r3)
	ld %r4, 3632(%r3)
	ld %r5, 1472(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1472(%r3)
	ld %r4, 3640(%r3)
	ld %r5, 1480(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1480(%r3)
	ld %r4, 3648(%r3)
	ld %r5, 1488(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1488(%r3)
	ld %r4, 3656(%r3)
	ld %r5, 1496(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1496(%r3)
	ld %r4, 3664(%r3)
	ld %r5, 1504(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1504(%r3)
	ld %r4, 3672(%r3)
	ld %r5, 1512(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1512(%r3)
	ld %r5, 1520(%r3)
	subfe %r5, %r12, %r5
	std %r5, 1520(%r3)
	ld %r4, 1520(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 3608(%r3)
	and %r4, %r4, %r8
	ld %r5, 1448(%r3)
	addc %r5, %r5, %r4
	std %r5, 1448(%r3)
	ld %r4, 3616(%r3)
	and %r4, %r4, %r8
	ld %r5, 1456(%r3)
	adde %r5, %r5, %r4
	std %r5, 1456(%r3)
	ld %r4, 3624(%r3)
	and %r4, %r4, %r8
	ld %r5, 1464(%r3)
	adde %r5, %r5, %r4
	std %r5, 1464(%r3)
	ld %r4, 3632(%r3)
	and %r4, %r4, %r8
	ld %r5, 1472(%r3)
	adde %r5, %r5, %r4
	std %r5, 1472(%r3)
	ld %r4, 3640(%r3)
	and %r4, %r4, %r8
	ld %r5, 1480(%r3)
	adde %r5, %r5, %r4
	std %r5, 1480(%r3)
	ld %r4, 3648(%r3)
	and %r4, %r4, %r8
	ld %r5, 1488(%r3)
	adde %r5, %r5, %r4
	std %r5, 1488(%r3)
	ld %r4, 3656(%r3)
	and %r4, %r4, %r8
	ld %r5, 1496(%r3)
	adde %r5, %r5, %r4
	std %r5, 1496(%r3)
	ld %r4, 3664(%r3)
	and %r4, %r4, %r8
	ld %r5, 1504(%r3)
	adde %r5, %r5, %r4
	std %r5, 1504(%r3)
	ld %r4, 3672(%r3)
	and %r4, %r4, %r8
	ld %r5, 1512(%r3)
	adde %r5, %r5, %r4
	std %r5, 1512(%r3)
	ld %r5, 1520(%r3)
	addze %r5, %r5
	std %r5, 1520(%r3)
	ld %r4, 1360(%r3)
	rldicl %r6, %r4, 1, 63
	li %r5, 0
	subf %r6, %r6, %r5
	ld %r4, 1448(%r3)
	ld %r5, 3608(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfc %r4, %r4, %r5
	std %r4, 1448(%r3)
	ld %r4, 1456(%r3)
	ld %r5, 3616(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1456(%r3)
	ld %r4, 1464(%r3)
	ld %r5, 3624(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1464(%r3)
	ld %r4, 1472(%r3)
	ld %r5, 3632(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1472(%r3)
	ld %r4, 1480(%r3)
	ld %r5, 3640(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1480(%r3)
	ld %r4, 1488(%r3)
	ld %r5, 3648(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1488(%r3)
	ld %r4, 1496(%r3)
	ld %r5, 3656(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1496(%r3)
	ld %r4, 1504(%r3)
	ld %r5, 3664(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1504(%r3)
	ld %r4, 1512(%r3)
	ld %r5, 3672(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1512(%r3)
	ld %r0, 3688(%r3)
	mtlr %r0
	blr
