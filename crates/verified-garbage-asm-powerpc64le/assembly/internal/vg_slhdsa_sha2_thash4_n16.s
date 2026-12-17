// The functions of `src/internal/vg_slhdsa_sha2_thash4_n16.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_thash4_n16:
	mflr %r0
	std %r0, 920(%r7)
	std %r24, 880(%r7)
	std %r20, 888(%r7)
	std %r21, 896(%r7)
	std %r22, 904(%r7)
	std %r23, 912(%r7)
	addi %r24, %r7, 0
	addi %r20, %r3, 0
	addi %r21, %r4, 0
	addi %r22, %r5, 0
	addi %r23, %r5, 46
	rldicl %r23, %r23, 58, 6
	ld %r9, 0(%r20)
	std %r9, 640(%r24)
	ld %r9, 8(%r20)
	std %r9, 648(%r24)
	li %r9, 0
	std %r9, 656(%r24)
	std %r9, 664(%r24)
	std %r9, 672(%r24)
	std %r9, 680(%r24)
	std %r9, 688(%r24)
	std %r9, 696(%r24)
	lis %r9, 27145
	ori %r9, %r9, 58983
	stw %r9, 736(%r24)
	lis %r9, -17561
	ori %r9, %r9, 44677
	stw %r9, 740(%r24)
	lis %r9, 15470
	ori %r9, %r9, 62322
	stw %r9, 744(%r24)
	lis %r9, -23217
	ori %r9, %r9, 62778
	stw %r9, 748(%r24)
	lis %r9, 20750
	ori %r9, %r9, 21119
	stw %r9, 752(%r24)
	lis %r9, -25851
	ori %r9, %r9, 26764
	stw %r9, 756(%r24)
	lis %r9, 8067
	ori %r9, %r9, 55723
	stw %r9, 760(%r24)
	lis %r9, 23520
	ori %r9, %r9, 52505
	stw %r9, 764(%r24)
	addi %r3, %r24, 736
	addi %r4, %r24, 640
	li %r5, 1
	addi %r6, %r24, 768
	bl {vg_sha256_compress}
	li %r9, 0
	addi %r12, %r24, 0
	rldicr %r10, %r23, 3, 60
20:
	std %r9, 0(%r12)
	addi %r12, %r12, 8
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 20b
	add %r12, %r24, %r22
	addi %r12, %r12, -26
	li %r9, 128
	stb %r9, 0(%r12)
	rldicr %r12, %r23, 6, 57
	add %r12, %r24, %r12
	addi %r12, %r12, -8
	addi %r9, %r22, 38
	rldicr %r9, %r9, 3, 60
	li %r10, 0
	stdbrx %r9, %r12, %r10
	ld %r9, 736(%r24)
	std %r9, 704(%r24)
	ld %r9, 744(%r24)
	std %r9, 712(%r24)
	ld %r9, 752(%r24)
	std %r9, 720(%r24)
	ld %r9, 760(%r24)
	std %r9, 728(%r24)
	lbz %r9, 19(%r20)
	stb %r9, 0(%r24)
	lbz %r9, 24(%r20)
	stb %r9, 1(%r24)
	lbz %r9, 25(%r20)
	stb %r9, 2(%r24)
	lbz %r9, 26(%r20)
	stb %r9, 3(%r24)
	lbz %r9, 27(%r20)
	stb %r9, 4(%r24)
	lbz %r9, 28(%r20)
	stb %r9, 5(%r24)
	lbz %r9, 29(%r20)
	stb %r9, 6(%r24)
	lbz %r9, 30(%r20)
	stb %r9, 7(%r24)
	lbz %r9, 31(%r20)
	stb %r9, 8(%r24)
	lbz %r9, 35(%r20)
	stb %r9, 9(%r24)
	lbz %r9, 36(%r20)
	stb %r9, 10(%r24)
	lbz %r9, 37(%r20)
	stb %r9, 11(%r24)
	lbz %r9, 38(%r20)
	stb %r9, 12(%r24)
	lbz %r9, 39(%r20)
	stb %r9, 13(%r24)
	lbz %r9, 40(%r20)
	stb %r9, 14(%r24)
	lbz %r9, 41(%r20)
	stb %r9, 15(%r24)
	lbz %r9, 42(%r20)
	stb %r9, 16(%r24)
	lbz %r9, 43(%r20)
	stb %r9, 17(%r24)
	lbz %r9, 44(%r20)
	stb %r9, 18(%r24)
	lbz %r9, 45(%r20)
	stb %r9, 19(%r24)
	lbz %r9, 46(%r20)
	stb %r9, 20(%r24)
	lbz %r9, 47(%r20)
	stb %r9, 21(%r24)
	addi %r10, %r22, -48
	rldicl %r10, %r10, 61, 3
	addi %r11, %r20, 48
	addi %r12, %r24, 22
21:
	ld %r9, 0(%r11)
	std %r9, 0(%r12)
	addi %r11, %r11, 8
	addi %r12, %r12, 8
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 21b
	addi %r3, %r24, 704
	addi %r4, %r24, 0
	addi %r5, %r23, 0
	addi %r6, %r24, 768
	bl {vg_sha256_compress}
	lwz %r10, 704(%r24)
	li %r9, 48
	stwbrx %r10, %r20, %r9
	lwz %r10, 708(%r24)
	li %r9, 52
	stwbrx %r10, %r20, %r9
	lwz %r10, 712(%r24)
	li %r9, 56
	stwbrx %r10, %r20, %r9
	lwz %r10, 716(%r24)
	li %r9, 60
	stwbrx %r10, %r20, %r9
	add %r20, %r20, %r21
	ld %r9, 736(%r24)
	std %r9, 704(%r24)
	ld %r9, 744(%r24)
	std %r9, 712(%r24)
	ld %r9, 752(%r24)
	std %r9, 720(%r24)
	ld %r9, 760(%r24)
	std %r9, 728(%r24)
	lbz %r9, 19(%r20)
	stb %r9, 0(%r24)
	lbz %r9, 24(%r20)
	stb %r9, 1(%r24)
	lbz %r9, 25(%r20)
	stb %r9, 2(%r24)
	lbz %r9, 26(%r20)
	stb %r9, 3(%r24)
	lbz %r9, 27(%r20)
	stb %r9, 4(%r24)
	lbz %r9, 28(%r20)
	stb %r9, 5(%r24)
	lbz %r9, 29(%r20)
	stb %r9, 6(%r24)
	lbz %r9, 30(%r20)
	stb %r9, 7(%r24)
	lbz %r9, 31(%r20)
	stb %r9, 8(%r24)
	lbz %r9, 35(%r20)
	stb %r9, 9(%r24)
	lbz %r9, 36(%r20)
	stb %r9, 10(%r24)
	lbz %r9, 37(%r20)
	stb %r9, 11(%r24)
	lbz %r9, 38(%r20)
	stb %r9, 12(%r24)
	lbz %r9, 39(%r20)
	stb %r9, 13(%r24)
	lbz %r9, 40(%r20)
	stb %r9, 14(%r24)
	lbz %r9, 41(%r20)
	stb %r9, 15(%r24)
	lbz %r9, 42(%r20)
	stb %r9, 16(%r24)
	lbz %r9, 43(%r20)
	stb %r9, 17(%r24)
	lbz %r9, 44(%r20)
	stb %r9, 18(%r24)
	lbz %r9, 45(%r20)
	stb %r9, 19(%r24)
	lbz %r9, 46(%r20)
	stb %r9, 20(%r24)
	lbz %r9, 47(%r20)
	stb %r9, 21(%r24)
	addi %r10, %r22, -48
	rldicl %r10, %r10, 61, 3
	addi %r11, %r20, 48
	addi %r12, %r24, 22
22:
	ld %r9, 0(%r11)
	std %r9, 0(%r12)
	addi %r11, %r11, 8
	addi %r12, %r12, 8
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 22b
	addi %r3, %r24, 704
	addi %r4, %r24, 0
	addi %r5, %r23, 0
	addi %r6, %r24, 768
	bl {vg_sha256_compress}
	lwz %r10, 704(%r24)
	li %r9, 48
	stwbrx %r10, %r20, %r9
	lwz %r10, 708(%r24)
	li %r9, 52
	stwbrx %r10, %r20, %r9
	lwz %r10, 712(%r24)
	li %r9, 56
	stwbrx %r10, %r20, %r9
	lwz %r10, 716(%r24)
	li %r9, 60
	stwbrx %r10, %r20, %r9
	add %r20, %r20, %r21
	ld %r9, 736(%r24)
	std %r9, 704(%r24)
	ld %r9, 744(%r24)
	std %r9, 712(%r24)
	ld %r9, 752(%r24)
	std %r9, 720(%r24)
	ld %r9, 760(%r24)
	std %r9, 728(%r24)
	lbz %r9, 19(%r20)
	stb %r9, 0(%r24)
	lbz %r9, 24(%r20)
	stb %r9, 1(%r24)
	lbz %r9, 25(%r20)
	stb %r9, 2(%r24)
	lbz %r9, 26(%r20)
	stb %r9, 3(%r24)
	lbz %r9, 27(%r20)
	stb %r9, 4(%r24)
	lbz %r9, 28(%r20)
	stb %r9, 5(%r24)
	lbz %r9, 29(%r20)
	stb %r9, 6(%r24)
	lbz %r9, 30(%r20)
	stb %r9, 7(%r24)
	lbz %r9, 31(%r20)
	stb %r9, 8(%r24)
	lbz %r9, 35(%r20)
	stb %r9, 9(%r24)
	lbz %r9, 36(%r20)
	stb %r9, 10(%r24)
	lbz %r9, 37(%r20)
	stb %r9, 11(%r24)
	lbz %r9, 38(%r20)
	stb %r9, 12(%r24)
	lbz %r9, 39(%r20)
	stb %r9, 13(%r24)
	lbz %r9, 40(%r20)
	stb %r9, 14(%r24)
	lbz %r9, 41(%r20)
	stb %r9, 15(%r24)
	lbz %r9, 42(%r20)
	stb %r9, 16(%r24)
	lbz %r9, 43(%r20)
	stb %r9, 17(%r24)
	lbz %r9, 44(%r20)
	stb %r9, 18(%r24)
	lbz %r9, 45(%r20)
	stb %r9, 19(%r24)
	lbz %r9, 46(%r20)
	stb %r9, 20(%r24)
	lbz %r9, 47(%r20)
	stb %r9, 21(%r24)
	addi %r10, %r22, -48
	rldicl %r10, %r10, 61, 3
	addi %r11, %r20, 48
	addi %r12, %r24, 22
23:
	ld %r9, 0(%r11)
	std %r9, 0(%r12)
	addi %r11, %r11, 8
	addi %r12, %r12, 8
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 23b
	addi %r3, %r24, 704
	addi %r4, %r24, 0
	addi %r5, %r23, 0
	addi %r6, %r24, 768
	bl {vg_sha256_compress}
	lwz %r10, 704(%r24)
	li %r9, 48
	stwbrx %r10, %r20, %r9
	lwz %r10, 708(%r24)
	li %r9, 52
	stwbrx %r10, %r20, %r9
	lwz %r10, 712(%r24)
	li %r9, 56
	stwbrx %r10, %r20, %r9
	lwz %r10, 716(%r24)
	li %r9, 60
	stwbrx %r10, %r20, %r9
	add %r20, %r20, %r21
	ld %r9, 736(%r24)
	std %r9, 704(%r24)
	ld %r9, 744(%r24)
	std %r9, 712(%r24)
	ld %r9, 752(%r24)
	std %r9, 720(%r24)
	ld %r9, 760(%r24)
	std %r9, 728(%r24)
	lbz %r9, 19(%r20)
	stb %r9, 0(%r24)
	lbz %r9, 24(%r20)
	stb %r9, 1(%r24)
	lbz %r9, 25(%r20)
	stb %r9, 2(%r24)
	lbz %r9, 26(%r20)
	stb %r9, 3(%r24)
	lbz %r9, 27(%r20)
	stb %r9, 4(%r24)
	lbz %r9, 28(%r20)
	stb %r9, 5(%r24)
	lbz %r9, 29(%r20)
	stb %r9, 6(%r24)
	lbz %r9, 30(%r20)
	stb %r9, 7(%r24)
	lbz %r9, 31(%r20)
	stb %r9, 8(%r24)
	lbz %r9, 35(%r20)
	stb %r9, 9(%r24)
	lbz %r9, 36(%r20)
	stb %r9, 10(%r24)
	lbz %r9, 37(%r20)
	stb %r9, 11(%r24)
	lbz %r9, 38(%r20)
	stb %r9, 12(%r24)
	lbz %r9, 39(%r20)
	stb %r9, 13(%r24)
	lbz %r9, 40(%r20)
	stb %r9, 14(%r24)
	lbz %r9, 41(%r20)
	stb %r9, 15(%r24)
	lbz %r9, 42(%r20)
	stb %r9, 16(%r24)
	lbz %r9, 43(%r20)
	stb %r9, 17(%r24)
	lbz %r9, 44(%r20)
	stb %r9, 18(%r24)
	lbz %r9, 45(%r20)
	stb %r9, 19(%r24)
	lbz %r9, 46(%r20)
	stb %r9, 20(%r24)
	lbz %r9, 47(%r20)
	stb %r9, 21(%r24)
	addi %r10, %r22, -48
	rldicl %r10, %r10, 61, 3
	addi %r11, %r20, 48
	addi %r12, %r24, 22
24:
	ld %r9, 0(%r11)
	std %r9, 0(%r12)
	addi %r11, %r11, 8
	addi %r12, %r12, 8
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 24b
	addi %r3, %r24, 704
	addi %r4, %r24, 0
	addi %r5, %r23, 0
	addi %r6, %r24, 768
	bl {vg_sha256_compress}
	lwz %r10, 704(%r24)
	li %r9, 48
	stwbrx %r10, %r20, %r9
	lwz %r10, 708(%r24)
	li %r9, 52
	stwbrx %r10, %r20, %r9
	lwz %r10, 712(%r24)
	li %r9, 56
	stwbrx %r10, %r20, %r9
	lwz %r10, 716(%r24)
	li %r9, 60
	stwbrx %r10, %r20, %r9
	add %r20, %r20, %r21
	ld %r0, 920(%r24)
	mtlr %r0
	ld %r20, 888(%r24)
	ld %r21, 896(%r24)
	ld %r22, 904(%r24)
	ld %r23, 912(%r24)
	ld %r24, 880(%r24)
	blr
