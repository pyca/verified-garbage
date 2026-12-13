// The functions of `src/internal/vg_p521_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
	lis %r11, -25550
	ori %r11, %r11, 1152
	stw %r11, 1504(%r3)
	lis %r11, -18469
	ori %r11, %r11, 36680
	stw %r11, 1508(%r3)
	lis %r11, -12765
	ori %r11, %r11, 55133
	stw %r11, 1512(%r3)
	lis %r11, -9500
	ori %r11, %r11, 56388
	stw %r11, 1516(%r3)
	lis %r11, -31534
	ori %r11, %r11, 59421
	stw %r11, 1520(%r3)
	lis %r11, -6656
	ori %r11, %r11, 42107
	stw %r11, 1524(%r3)
	lis %r11, -26677
	ori %r11, %r11, 13759
	stw %r11, 1528(%r3)
	lis %r11, -15549
	ori %r11, %r11, 49631
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 64808
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 65535
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, 19993
	ori %r11, %r11, 576
	stw %r11, 1504(%r3)
	lis %r11, -9235
	ori %r11, %r11, 51108
	stw %r11, 1508(%r3)
	lis %r11, 26385
	ori %r11, %r11, 60334
	stw %r11, 1512(%r3)
	lis %r11, -4750
	ori %r11, %r11, 28194
	stw %r11, 1516(%r3)
	lis %r11, -15767
	ori %r11, %r11, 29710
	stw %r11, 1520(%r3)
	lis %r11, -3328
	ori %r11, %r11, 21053
	stw %r11, 1524(%r3)
	lis %r11, -13339
	ori %r11, %r11, 39647
	stw %r11, 1528(%r3)
	lis %r11, 24993
	ori %r11, %r11, 57583
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65172
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 32767
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, 9996
	ori %r11, %r11, 33056
	stw %r11, 1504(%r3)
	lis %r11, 28150
	ori %r11, %r11, 58322
	stw %r11, 1508(%r3)
	lis %r11, 13192
	ori %r11, %r11, 62935
	stw %r11, 1512(%r3)
	lis %r11, 30393
	ori %r11, %r11, 14097
	stw %r11, 1516(%r3)
	lis %r11, -7884
	ori %r11, %r11, 47623
	stw %r11, 1520(%r3)
	lis %r11, -1664
	ori %r11, %r11, 10526
	stw %r11, 1524(%r3)
	lis %r11, -6670
	ori %r11, %r11, 52591
	stw %r11, 1528(%r3)
	lis %r11, 12496
	ori %r11, %r11, 61559
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65354
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 16383
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, 4998
	ori %r11, %r11, 16528
	stw %r11, 1504(%r3)
	lis %r11, -18693
	ori %r11, %r11, 29161
	stw %r11, 1508(%r3)
	lis %r11, -26172
	ori %r11, %r11, 31467
	stw %r11, 1512(%r3)
	lis %r11, -17572
	ori %r11, %r11, 39816
	stw %r11, 1516(%r3)
	lis %r11, 28826
	ori %r11, %r11, 23811
	stw %r11, 1520(%r3)
	lis %r11, -832
	ori %r11, %r11, 5263
	stw %r11, 1524(%r3)
	lis %r11, -3335
	ori %r11, %r11, 26295
	stw %r11, 1528(%r3)
	lis %r11, 6248
	ori %r11, %r11, 30779
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65445
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 8191
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, -30269
	ori %r11, %r11, 8264
	stw %r11, 1504(%r3)
	lis %r11, -9347
	ori %r11, %r11, 47348
	stw %r11, 1508(%r3)
	lis %r11, 19682
	ori %r11, %r11, 15733
	stw %r11, 1512(%r3)
	lis %r11, -8786
	ori %r11, %r11, 19908
	stw %r11, 1516(%r3)
	lis %r11, -18355
	ori %r11, %r11, 11905
	stw %r11, 1520(%r3)
	lis %r11, -416
	ori %r11, %r11, 2631
	stw %r11, 1524(%r3)
	lis %r11, -1668
	ori %r11, %r11, 45915
	stw %r11, 1528(%r3)
	lis %r11, -29644
	ori %r11, %r11, 15389
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65490
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 4095
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, 17633
	ori %r11, %r11, 36900
	stw %r11, 1504(%r3)
	lis %r11, -4674
	ori %r11, %r11, 56442
	stw %r11, 1508(%r3)
	lis %r11, 9841
	ori %r11, %r11, 7866
	stw %r11, 1512(%r3)
	lis %r11, -4393
	ori %r11, %r11, 9954
	stw %r11, 1516(%r3)
	lis %r11, -9178
	ori %r11, %r11, 38720
	stw %r11, 1520(%r3)
	lis %r11, -208
	ori %r11, %r11, 1315
	stw %r11, 1524(%r3)
	lis %r11, -834
	ori %r11, %r11, 22957
	stw %r11, 1528(%r3)
	lis %r11, 17946
	ori %r11, %r11, 7694
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65513
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 2047
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, 8816
	ori %r11, %r11, 51218
	stw %r11, 1504(%r3)
	lis %r11, 30431
	ori %r11, %r11, 28221
	stw %r11, 1508(%r3)
	lis %r11, 4920
	ori %r11, %r11, 36701
	stw %r11, 1512(%r3)
	lis %r11, 30571
	ori %r11, %r11, 37745
	stw %r11, 1516(%r3)
	lis %r11, -4589
	ori %r11, %r11, 19360
	stw %r11, 1520(%r3)
	lis %r11, -104
	ori %r11, %r11, 657
	stw %r11, 1524(%r3)
	lis %r11, 32351
	ori %r11, %r11, 11478
	stw %r11, 1528(%r3)
	lis %r11, -23795
	ori %r11, %r11, 3847
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65524
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 1023
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 136
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, -18589
	ori %r11, %r11, 52731
	stw %r11, 1288(%r3)
	lis %r11, -23992
	ori %r11, %r11, 9328
	stw %r11, 1292(%r3)
	lis %r11, -17615
	ori %r11, %r11, 56360
	stw %r11, 1296(%r3)
	lis %r11, -7643
	ori %r11, %r11, 6947
	stw %r11, 1300(%r3)
	lis %r11, -31621
	ori %r11, %r11, 11543
	stw %r11, 1304(%r3)
	lis %r11, 16409
	ori %r11, %r11, 65371
	stw %r11, 1308(%r3)
	lis %r11, 8296
	ori %r11, %r11, 13514
	stw %r11, 1312(%r3)
	lis %r11, -10436
	ori %r11, %r11, 48190
	stw %r11, 1316(%r3)
	lis %r11, 0
	ori %r11, %r11, 2
	stw %r11, 1320(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1324(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1328(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1332(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1336(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1340(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1344(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1348(%r3)
	lis %r11, 0
	ori %r11, %r11, 32512
	stw %r11, 1352(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1356(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1360(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1364(%r3)
	ld %r11, 2224(%r3)
	ld %r12, 1288(%r3)
	addc %r11, %r11, %r12
	std %r11, 2152(%r3)
	ld %r11, 2232(%r3)
	ld %r12, 1296(%r3)
	adde %r11, %r11, %r12
	std %r11, 2160(%r3)
	ld %r11, 2240(%r3)
	ld %r12, 1304(%r3)
	adde %r11, %r11, %r12
	std %r11, 2168(%r3)
	ld %r11, 2248(%r3)
	ld %r12, 1312(%r3)
	adde %r11, %r11, %r12
	std %r11, 2176(%r3)
	ld %r11, 2256(%r3)
	ld %r12, 1320(%r3)
	adde %r11, %r11, %r12
	std %r11, 2184(%r3)
	ld %r11, 2264(%r3)
	ld %r12, 1328(%r3)
	adde %r11, %r11, %r12
	std %r11, 2192(%r3)
	ld %r11, 2272(%r3)
	ld %r12, 1336(%r3)
	adde %r11, %r11, %r12
	std %r11, 2200(%r3)
	ld %r11, 2280(%r3)
	ld %r12, 1344(%r3)
	adde %r11, %r11, %r12
	std %r11, 2208(%r3)
	ld %r11, 2288(%r3)
	ld %r12, 1352(%r3)
	adde %r11, %r11, %r12
	std %r11, 2216(%r3)
	ld %r11, 1360(%r3)
	addze %r11, %r11
	std %r11, 2224(%r3)
	li %r31, 80
20:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 2152(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 6400(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 6401(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 6402(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 6403(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 6404(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 6405(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 6406(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 6407(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	li %r31, 43
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6409(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6407(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6405(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6403(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6401(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6411(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P521_HCOMB}
	addi %r8, %r8, ({VG_P521_HCOMB}
	li %r4, 4608
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	li %r7, 1
21:
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	mtvsrd 51, %r10
	vspltw %v19, %v19, 0
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v0, %v0, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v1, %v1, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v2, %v2, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v3, %v3, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v4, %v4, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v5, %v5, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v6, %v6, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v7, %v7, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v8, %v8, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 21b
	li %r4, 1504
	stxvd2x 32, %r3, %r4
	li %r4, 1520
	stxvd2x 33, %r3, %r4
	li %r4, 1536
	stxvd2x 34, %r3, %r4
	li %r4, 1552
	stxvd2x 35, %r3, %r4
	li %r4, 1568
	stxvd2x 36, %r3, %r4
	li %r4, 1584
	stxvd2x 37, %r3, %r4
	li %r4, 1600
	stxvd2x 38, %r3, %r4
	li %r4, 1616
	stxvd2x 39, %r3, %r4
	li %r4, 1632
	stxvd2x 40, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1648(%r3)
	lis %r11, 128
	ori %r11, %r11, 0
	stw %r11, 1652(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1656(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1660(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1664(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1668(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1672(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1676(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1680(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1684(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1688(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1692(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1696(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1700(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1704(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1708(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1712(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1716(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1576(%r3)
	ld %r5, 1648(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1656(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1664(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1672(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1680(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1688(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1696(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1704(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1712(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	ld %r4, 1648(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1648(%r3)
	ld %r4, 1656(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1656(%r3)
	ld %r4, 1664(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1664(%r3)
	ld %r4, 1672(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1672(%r3)
	ld %r4, 1680(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1680(%r3)
	ld %r4, 1688(%r3)
	ld %r5, 320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1688(%r3)
	ld %r4, 1696(%r3)
	ld %r5, 328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1696(%r3)
	ld %r4, 1704(%r3)
	ld %r5, 336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1704(%r3)
	ld %r4, 1712(%r3)
	ld %r5, 344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1712(%r3)
	li %r4, 1288
	li %r5, 280
	li %r6, 1576
	bl {vg_p521_sub_mod_p}
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6411(%r4)
	addi %r10, %r4, -1
	ld %r4, 1576(%r3)
	ld %r5, 1288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1352(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	ld %r4, 1504(%r3)
	std %r4, 1072(%r3)
	ld %r4, 1512(%r3)
	std %r4, 1080(%r3)
	ld %r4, 1520(%r3)
	std %r4, 1088(%r3)
	ld %r4, 1528(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1536(%r3)
	std %r4, 1104(%r3)
	ld %r4, 1544(%r3)
	std %r4, 1112(%r3)
	ld %r4, 1552(%r3)
	std %r4, 1120(%r3)
	ld %r4, 1560(%r3)
	std %r4, 1128(%r3)
	ld %r4, 1568(%r3)
	std %r4, 1136(%r3)
	ld %r4, 1576(%r3)
	std %r4, 1144(%r3)
	ld %r4, 1584(%r3)
	std %r4, 1152(%r3)
	ld %r4, 1592(%r3)
	std %r4, 1160(%r3)
	ld %r4, 1600(%r3)
	std %r4, 1168(%r3)
	ld %r4, 1608(%r3)
	std %r4, 1176(%r3)
	ld %r4, 1616(%r3)
	std %r4, 1184(%r3)
	ld %r4, 1624(%r3)
	std %r4, 1192(%r3)
	ld %r4, 1632(%r3)
	std %r4, 1200(%r3)
	ld %r4, 1640(%r3)
	std %r4, 1208(%r3)
	ld %r4, 1648(%r3)
	std %r4, 1216(%r3)
	ld %r4, 1656(%r3)
	std %r4, 1224(%r3)
	ld %r4, 1664(%r3)
	std %r4, 1232(%r3)
	ld %r4, 1672(%r3)
	std %r4, 1240(%r3)
	ld %r4, 1680(%r3)
	std %r4, 1248(%r3)
	ld %r4, 1688(%r3)
	std %r4, 1256(%r3)
	ld %r4, 1696(%r3)
	std %r4, 1264(%r3)
	ld %r4, 1704(%r3)
	std %r4, 1272(%r3)
	ld %r4, 1712(%r3)
	std %r4, 1280(%r3)
	ld %r4, 1648(%r3)
	std %r4, 2080(%r3)
	ld %r4, 1656(%r3)
	std %r4, 2088(%r3)
	ld %r4, 1664(%r3)
	std %r4, 2096(%r3)
	ld %r4, 1672(%r3)
	std %r4, 2104(%r3)
	ld %r4, 1680(%r3)
	std %r4, 2112(%r3)
	ld %r4, 1688(%r3)
	std %r4, 2120(%r3)
	ld %r4, 1696(%r3)
	std %r4, 2128(%r3)
	ld %r4, 1704(%r3)
	std %r4, 2136(%r3)
	ld %r4, 1712(%r3)
	std %r4, 2144(%r3)
22:
	addi %r31, %r31, -1
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6409(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6407(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6405(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6403(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6401(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6411(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P521_HCOMB}
	addi %r8, %r8, ({VG_P521_HCOMB}
	li %r4, 4608
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	li %r7, 1
23:
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	mtvsrd 51, %r10
	vspltw %v19, %v19, 0
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v0, %v0, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v1, %v1, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v2, %v2, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v3, %v3, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v4, %v4, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v5, %v5, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v6, %v6, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v7, %v7, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v8, %v8, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 23b
	li %r4, 1504
	stxvd2x 32, %r3, %r4
	li %r4, 1520
	stxvd2x 33, %r3, %r4
	li %r4, 1536
	stxvd2x 34, %r3, %r4
	li %r4, 1552
	stxvd2x 35, %r3, %r4
	li %r4, 1568
	stxvd2x 36, %r3, %r4
	li %r4, 1584
	stxvd2x 37, %r3, %r4
	li %r4, 1600
	stxvd2x 38, %r3, %r4
	li %r4, 1616
	stxvd2x 39, %r3, %r4
	li %r4, 1632
	stxvd2x 40, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1648(%r3)
	lis %r11, 128
	ori %r11, %r11, 0
	stw %r11, 1652(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1656(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1660(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1664(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1668(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1672(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1676(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1680(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1684(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1688(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1692(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1696(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1700(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1704(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1708(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1712(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1716(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1576(%r3)
	ld %r5, 1648(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1656(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1664(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1672(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1680(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1688(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1696(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1704(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1712(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	ld %r4, 1648(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1648(%r3)
	ld %r4, 1656(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1656(%r3)
	ld %r4, 1664(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1664(%r3)
	ld %r4, 1672(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1672(%r3)
	ld %r4, 1680(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1680(%r3)
	ld %r4, 1688(%r3)
	ld %r5, 320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1688(%r3)
	ld %r4, 1696(%r3)
	ld %r5, 328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1696(%r3)
	ld %r4, 1704(%r3)
	ld %r5, 336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1704(%r3)
	ld %r4, 1712(%r3)
	ld %r5, 344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1712(%r3)
	li %r4, 1288
	li %r5, 280
	li %r6, 1576
	bl {vg_p521_sub_mod_p}
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6411(%r4)
	addi %r10, %r4, -1
	ld %r4, 1576(%r3)
	ld %r5, 1288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1352(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	li %r4, 1720
	li %r5, 1504
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1576
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 1720
	li %r5, 1720
	li %r6, 1072
	bl {vg_p521_sub_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1144
	bl {vg_p521_sub_mod_p}
	li %r4, 1864
	li %r5, 1720
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1720
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 1072
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 1432
	li %r5, 1216
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 1648
	li %r5, 2080
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1288
	li %r5, 1792
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
	li %r4, 2008
	li %r5, 2008
	li %r6, 1288
	bl {vg_p521_sub_mod_p}
	li %r4, 2008
	li %r5, 1792
	li %r6, 2008
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1144
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1360
	li %r5, 2008
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	ld %r4, 1288(%r3)
	std %r4, 1072(%r3)
	ld %r4, 1296(%r3)
	std %r4, 1080(%r3)
	ld %r4, 1304(%r3)
	std %r4, 1088(%r3)
	ld %r4, 1312(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1320(%r3)
	std %r4, 1104(%r3)
	ld %r4, 1328(%r3)
	std %r4, 1112(%r3)
	ld %r4, 1336(%r3)
	std %r4, 1120(%r3)
	ld %r4, 1344(%r3)
	std %r4, 1128(%r3)
	ld %r4, 1352(%r3)
	std %r4, 1136(%r3)
	ld %r4, 1360(%r3)
	std %r4, 1144(%r3)
	ld %r4, 1368(%r3)
	std %r4, 1152(%r3)
	ld %r4, 1376(%r3)
	std %r4, 1160(%r3)
	ld %r4, 1384(%r3)
	std %r4, 1168(%r3)
	ld %r4, 1392(%r3)
	std %r4, 1176(%r3)
	ld %r4, 1400(%r3)
	std %r4, 1184(%r3)
	ld %r4, 1408(%r3)
	std %r4, 1192(%r3)
	ld %r4, 1416(%r3)
	std %r4, 1200(%r3)
	ld %r4, 1424(%r3)
	std %r4, 1208(%r3)
	ld %r4, 1432(%r3)
	std %r4, 1216(%r3)
	ld %r4, 1440(%r3)
	std %r4, 1224(%r3)
	ld %r4, 1448(%r3)
	std %r4, 1232(%r3)
	ld %r4, 1456(%r3)
	std %r4, 1240(%r3)
	ld %r4, 1464(%r3)
	std %r4, 1248(%r3)
	ld %r4, 1472(%r3)
	std %r4, 1256(%r3)
	ld %r4, 1480(%r3)
	std %r4, 1264(%r3)
	ld %r4, 1488(%r3)
	std %r4, 1272(%r3)
	ld %r4, 1496(%r3)
	std %r4, 1280(%r3)
	ld %r4, 1648(%r3)
	std %r4, 2080(%r3)
	ld %r4, 1656(%r3)
	std %r4, 2088(%r3)
	ld %r4, 1664(%r3)
	std %r4, 2096(%r3)
	ld %r4, 1672(%r3)
	std %r4, 2104(%r3)
	ld %r4, 1680(%r3)
	std %r4, 2112(%r3)
	ld %r4, 1688(%r3)
	std %r4, 2120(%r3)
	ld %r4, 1696(%r3)
	std %r4, 2128(%r3)
	ld %r4, 1704(%r3)
	std %r4, 2136(%r3)
	ld %r4, 1712(%r3)
	std %r4, 2144(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	li %r4, 1720
	li %r5, 1144
	li %r6, 1144
	bl {vg_p521_add_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 1720
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1072
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 1072
	li %r6, 1216
	bl {vg_p521_sub_mod_p}
	li %r4, 1288
	li %r5, 1072
	li %r6, 1216
	bl {vg_p521_add_mod_p}
	li %r4, 2008
	li %r5, 2008
	li %r6, 1288
	bl {vg_p521_mul_mod_p}
	li %r4, 1288
	li %r5, 2008
	li %r6, 2008
	bl {vg_p521_add_mod_p}
	li %r4, 2008
	li %r5, 1288
	li %r6, 2008
	bl {vg_p521_add_mod_p}
	li %r4, 1432
	li %r5, 1792
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1648
	li %r5, 1864
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 1288
	li %r5, 2008
	li %r6, 2008
	bl {vg_p521_mul_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 1288
	bl {vg_p521_sub_mod_p}
	li %r4, 1936
	li %r5, 2008
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 1864
	li %r6, 1144
	bl {vg_p521_mul_mod_p}
	li %r4, 1360
	li %r5, 1936
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	ld %r4, 1288(%r3)
	std %r4, 1072(%r3)
	ld %r4, 1296(%r3)
	std %r4, 1080(%r3)
	ld %r4, 1304(%r3)
	std %r4, 1088(%r3)
	ld %r4, 1312(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1320(%r3)
	std %r4, 1104(%r3)
	ld %r4, 1328(%r3)
	std %r4, 1112(%r3)
	ld %r4, 1336(%r3)
	std %r4, 1120(%r3)
	ld %r4, 1344(%r3)
	std %r4, 1128(%r3)
	ld %r4, 1352(%r3)
	std %r4, 1136(%r3)
	ld %r4, 1360(%r3)
	std %r4, 1144(%r3)
	ld %r4, 1368(%r3)
	std %r4, 1152(%r3)
	ld %r4, 1376(%r3)
	std %r4, 1160(%r3)
	ld %r4, 1384(%r3)
	std %r4, 1168(%r3)
	ld %r4, 1392(%r3)
	std %r4, 1176(%r3)
	ld %r4, 1400(%r3)
	std %r4, 1184(%r3)
	ld %r4, 1408(%r3)
	std %r4, 1192(%r3)
	ld %r4, 1416(%r3)
	std %r4, 1200(%r3)
	ld %r4, 1424(%r3)
	std %r4, 1208(%r3)
	ld %r4, 1432(%r3)
	std %r4, 1216(%r3)
	ld %r4, 1440(%r3)
	std %r4, 1224(%r3)
	ld %r4, 1448(%r3)
	std %r4, 1232(%r3)
	ld %r4, 1456(%r3)
	std %r4, 1240(%r3)
	ld %r4, 1464(%r3)
	std %r4, 1248(%r3)
	ld %r4, 1472(%r3)
	std %r4, 1256(%r3)
	ld %r4, 1480(%r3)
	std %r4, 1264(%r3)
	ld %r4, 1488(%r3)
	std %r4, 1272(%r3)
	ld %r4, 1496(%r3)
	std %r4, 1280(%r3)
	ld %r4, 1648(%r3)
	std %r4, 2080(%r3)
	ld %r4, 1656(%r3)
	std %r4, 2088(%r3)
	ld %r4, 1664(%r3)
	std %r4, 2096(%r3)
	ld %r4, 1672(%r3)
	std %r4, 2104(%r3)
	ld %r4, 1680(%r3)
	std %r4, 2112(%r3)
	ld %r4, 1688(%r3)
	std %r4, 2120(%r3)
	ld %r4, 1696(%r3)
	std %r4, 2128(%r3)
	ld %r4, 1704(%r3)
	std %r4, 2136(%r3)
	ld %r4, 1712(%r3)
	std %r4, 2144(%r3)
	li %r31, 44
24:
	addi %r31, %r31, -1
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6408(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6406(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6404(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6402(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6400(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6410(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P521_HCOMB}
	addi %r8, %r8, ({VG_P521_HCOMB}
	li %r4, 4608
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	li %r7, 1
25:
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	mtvsrd 51, %r10
	vspltw %v19, %v19, 0
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v0, %v0, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v1, %v1, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v2, %v2, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v3, %v3, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v4, %v4, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v5, %v5, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v6, %v6, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v7, %v7, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v8, %v8, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 25b
	li %r4, 1504
	stxvd2x 32, %r3, %r4
	li %r4, 1520
	stxvd2x 33, %r3, %r4
	li %r4, 1536
	stxvd2x 34, %r3, %r4
	li %r4, 1552
	stxvd2x 35, %r3, %r4
	li %r4, 1568
	stxvd2x 36, %r3, %r4
	li %r4, 1584
	stxvd2x 37, %r3, %r4
	li %r4, 1600
	stxvd2x 38, %r3, %r4
	li %r4, 1616
	stxvd2x 39, %r3, %r4
	li %r4, 1632
	stxvd2x 40, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1648(%r3)
	lis %r11, 128
	ori %r11, %r11, 0
	stw %r11, 1652(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1656(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1660(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1664(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1668(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1672(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1676(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1680(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1684(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1688(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1692(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1696(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1700(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1704(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1708(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1712(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1716(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1576(%r3)
	ld %r5, 1648(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1656(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1664(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1672(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1680(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1688(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1696(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1704(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1712(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	ld %r4, 1648(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1648(%r3)
	ld %r4, 1656(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1656(%r3)
	ld %r4, 1664(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1664(%r3)
	ld %r4, 1672(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1672(%r3)
	ld %r4, 1680(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1680(%r3)
	ld %r4, 1688(%r3)
	ld %r5, 320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1688(%r3)
	ld %r4, 1696(%r3)
	ld %r5, 328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1696(%r3)
	ld %r4, 1704(%r3)
	ld %r5, 336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1704(%r3)
	ld %r4, 1712(%r3)
	ld %r5, 344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1712(%r3)
	li %r4, 1288
	li %r5, 280
	li %r6, 1576
	bl {vg_p521_sub_mod_p}
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6410(%r4)
	addi %r10, %r4, -1
	ld %r4, 1576(%r3)
	ld %r5, 1288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1352(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	li %r4, 1720
	li %r5, 1504
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1576
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 1720
	li %r5, 1720
	li %r6, 1072
	bl {vg_p521_sub_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1144
	bl {vg_p521_sub_mod_p}
	li %r4, 1864
	li %r5, 1720
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1720
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 1072
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 1432
	li %r5, 1216
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 1648
	li %r5, 2080
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1288
	li %r5, 1792
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
	li %r4, 2008
	li %r5, 2008
	li %r6, 1288
	bl {vg_p521_sub_mod_p}
	li %r4, 2008
	li %r5, 1792
	li %r6, 2008
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1144
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1360
	li %r5, 2008
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	ld %r4, 1288(%r3)
	std %r4, 1072(%r3)
	ld %r4, 1296(%r3)
	std %r4, 1080(%r3)
	ld %r4, 1304(%r3)
	std %r4, 1088(%r3)
	ld %r4, 1312(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1320(%r3)
	std %r4, 1104(%r3)
	ld %r4, 1328(%r3)
	std %r4, 1112(%r3)
	ld %r4, 1336(%r3)
	std %r4, 1120(%r3)
	ld %r4, 1344(%r3)
	std %r4, 1128(%r3)
	ld %r4, 1352(%r3)
	std %r4, 1136(%r3)
	ld %r4, 1360(%r3)
	std %r4, 1144(%r3)
	ld %r4, 1368(%r3)
	std %r4, 1152(%r3)
	ld %r4, 1376(%r3)
	std %r4, 1160(%r3)
	ld %r4, 1384(%r3)
	std %r4, 1168(%r3)
	ld %r4, 1392(%r3)
	std %r4, 1176(%r3)
	ld %r4, 1400(%r3)
	std %r4, 1184(%r3)
	ld %r4, 1408(%r3)
	std %r4, 1192(%r3)
	ld %r4, 1416(%r3)
	std %r4, 1200(%r3)
	ld %r4, 1424(%r3)
	std %r4, 1208(%r3)
	ld %r4, 1432(%r3)
	std %r4, 1216(%r3)
	ld %r4, 1440(%r3)
	std %r4, 1224(%r3)
	ld %r4, 1448(%r3)
	std %r4, 1232(%r3)
	ld %r4, 1456(%r3)
	std %r4, 1240(%r3)
	ld %r4, 1464(%r3)
	std %r4, 1248(%r3)
	ld %r4, 1472(%r3)
	std %r4, 1256(%r3)
	ld %r4, 1480(%r3)
	std %r4, 1264(%r3)
	ld %r4, 1488(%r3)
	std %r4, 1272(%r3)
	ld %r4, 1496(%r3)
	std %r4, 1280(%r3)
	ld %r4, 1648(%r3)
	std %r4, 2080(%r3)
	ld %r4, 1656(%r3)
	std %r4, 2088(%r3)
	ld %r4, 1664(%r3)
	std %r4, 2096(%r3)
	ld %r4, 1672(%r3)
	std %r4, 2104(%r3)
	ld %r4, 1680(%r3)
	std %r4, 2112(%r3)
	ld %r4, 1688(%r3)
	std %r4, 2120(%r3)
	ld %r4, 1696(%r3)
	std %r4, 2128(%r3)
	ld %r4, 1704(%r3)
	std %r4, 2136(%r3)
	ld %r4, 1712(%r3)
	std %r4, 2144(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 24b
	li %r4, 1072
	li %r5, 1072
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	ld %r5, 1216(%r3)
	ld %r4, 1224(%r3)
	or %r5, %r5, %r4
	ld %r4, 1232(%r3)
	or %r5, %r5, %r4
	ld %r4, 1240(%r3)
	or %r5, %r5, %r4
	ld %r4, 1248(%r3)
	or %r5, %r5, %r4
	ld %r4, 1256(%r3)
	or %r5, %r5, %r4
	ld %r4, 1264(%r3)
	or %r5, %r5, %r4
	ld %r4, 1272(%r3)
	or %r5, %r5, %r4
	ld %r4, 1280(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	ld %r4, 424(%r3)
	ld %r5, 1144(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1144(%r3)
	ld %r4, 432(%r3)
	ld %r5, 1152(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1152(%r3)
	ld %r4, 440(%r3)
	ld %r5, 1160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1160(%r3)
	ld %r4, 448(%r3)
	ld %r5, 1168(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1168(%r3)
	ld %r4, 456(%r3)
	ld %r5, 1176(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1176(%r3)
	ld %r4, 464(%r3)
	ld %r5, 1184(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1184(%r3)
	ld %r4, 472(%r3)
	ld %r5, 1192(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1192(%r3)
	ld %r4, 480(%r3)
	ld %r5, 1200(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1200(%r3)
	ld %r4, 488(%r3)
	ld %r5, 1208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1208(%r3)
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	blr
	.p2align 6
