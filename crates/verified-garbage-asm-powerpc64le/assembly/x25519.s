// The functions of `src/x25519.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x25519_exchange:
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r12, %r1, 0
	std %r3, 40(%r12)
	bl {vg_x25519}
	addi %r12, %r1, 0
	ld %r12, 40(%r12)
	li %r11, 0
	lbz %r10, 0(%r12)
	or %r11, %r11, %r10
	lbz %r10, 1(%r12)
	or %r11, %r11, %r10
	lbz %r10, 2(%r12)
	or %r11, %r11, %r10
	lbz %r10, 3(%r12)
	or %r11, %r11, %r10
	lbz %r10, 4(%r12)
	or %r11, %r11, %r10
	lbz %r10, 5(%r12)
	or %r11, %r11, %r10
	lbz %r10, 6(%r12)
	or %r11, %r11, %r10
	lbz %r10, 7(%r12)
	or %r11, %r11, %r10
	lbz %r10, 8(%r12)
	or %r11, %r11, %r10
	lbz %r10, 9(%r12)
	or %r11, %r11, %r10
	lbz %r10, 10(%r12)
	or %r11, %r11, %r10
	lbz %r10, 11(%r12)
	or %r11, %r11, %r10
	lbz %r10, 12(%r12)
	or %r11, %r11, %r10
	lbz %r10, 13(%r12)
	or %r11, %r11, %r10
	lbz %r10, 14(%r12)
	or %r11, %r11, %r10
	lbz %r10, 15(%r12)
	or %r11, %r11, %r10
	lbz %r10, 16(%r12)
	or %r11, %r11, %r10
	lbz %r10, 17(%r12)
	or %r11, %r11, %r10
	lbz %r10, 18(%r12)
	or %r11, %r11, %r10
	lbz %r10, 19(%r12)
	or %r11, %r11, %r10
	lbz %r10, 20(%r12)
	or %r11, %r11, %r10
	lbz %r10, 21(%r12)
	or %r11, %r11, %r10
	lbz %r10, 22(%r12)
	or %r11, %r11, %r10
	lbz %r10, 23(%r12)
	or %r11, %r11, %r10
	lbz %r10, 24(%r12)
	or %r11, %r11, %r10
	lbz %r10, 25(%r12)
	or %r11, %r11, %r10
	lbz %r10, 26(%r12)
	or %r11, %r11, %r10
	lbz %r10, 27(%r12)
	or %r11, %r11, %r10
	lbz %r10, 28(%r12)
	or %r11, %r11, %r10
	lbz %r10, 29(%r12)
	or %r11, %r11, %r10
	lbz %r10, 30(%r12)
	or %r11, %r11, %r10
	lbz %r10, 31(%r12)
	or %r11, %r11, %r10
	addi %r11, %r11, -1
	rldicl %r3, %r11, 1, 63
	li %r10, 1
	xor %r3, %r3, %r10
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
	li %r0, 0
	stdu %r1, -48(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	addi %r1, %r1, 48
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
	blr

vg_x25519_base:
	std %r14, 1024(%r5)
	std %r15, 1032(%r5)
	std %r16, 1040(%r5)
	std %r17, 1048(%r5)
	std %r18, 1056(%r5)
	std %r19, 1064(%r5)
	std %r26, 1072(%r5)
	std %r27, 1080(%r5)
	std %r28, 1088(%r5)
	std %r29, 1096(%r5)
	std %r30, 1104(%r5)
	std %r31, 1112(%r5)
	addi %r6, %r5, 0
	addi %r27, %r3, 0
	mflr %r7
	std %r7, 1120(%r6)
	addi %r14, %r4, 0
	li %r7, 0
	li %r8, 704
20:
	addi %r8, %r8, -32
	add %r9, %r6, %r8
	std %r7, 64(%r9)
	std %r7, 72(%r9)
	std %r7, 80(%r9)
	std %r7, 88(%r9)
	cmpldi %cr0, %r8, 0
	bne %cr0, 20b
	li %r7, 15
	lbz %r8, 0(%r14)
	and %r9, %r8, %r7
	stb %r9, 1152(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1153(%r6)
	lbz %r8, 1(%r14)
	and %r9, %r8, %r7
	stb %r9, 1154(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1155(%r6)
	lbz %r8, 2(%r14)
	and %r9, %r8, %r7
	stb %r9, 1156(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1157(%r6)
	lbz %r8, 3(%r14)
	and %r9, %r8, %r7
	stb %r9, 1158(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1159(%r6)
	lbz %r8, 4(%r14)
	and %r9, %r8, %r7
	stb %r9, 1160(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1161(%r6)
	lbz %r8, 5(%r14)
	and %r9, %r8, %r7
	stb %r9, 1162(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1163(%r6)
	lbz %r8, 6(%r14)
	and %r9, %r8, %r7
	stb %r9, 1164(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1165(%r6)
	lbz %r8, 7(%r14)
	and %r9, %r8, %r7
	stb %r9, 1166(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1167(%r6)
	lbz %r8, 8(%r14)
	and %r9, %r8, %r7
	stb %r9, 1168(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1169(%r6)
	lbz %r8, 9(%r14)
	and %r9, %r8, %r7
	stb %r9, 1170(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1171(%r6)
	lbz %r8, 10(%r14)
	and %r9, %r8, %r7
	stb %r9, 1172(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1173(%r6)
	lbz %r8, 11(%r14)
	and %r9, %r8, %r7
	stb %r9, 1174(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1175(%r6)
	lbz %r8, 12(%r14)
	and %r9, %r8, %r7
	stb %r9, 1176(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1177(%r6)
	lbz %r8, 13(%r14)
	and %r9, %r8, %r7
	stb %r9, 1178(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1179(%r6)
	lbz %r8, 14(%r14)
	and %r9, %r8, %r7
	stb %r9, 1180(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1181(%r6)
	lbz %r8, 15(%r14)
	and %r9, %r8, %r7
	stb %r9, 1182(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1183(%r6)
	lbz %r8, 16(%r14)
	and %r9, %r8, %r7
	stb %r9, 1184(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1185(%r6)
	lbz %r8, 17(%r14)
	and %r9, %r8, %r7
	stb %r9, 1186(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1187(%r6)
	lbz %r8, 18(%r14)
	and %r9, %r8, %r7
	stb %r9, 1188(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1189(%r6)
	lbz %r8, 19(%r14)
	and %r9, %r8, %r7
	stb %r9, 1190(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1191(%r6)
	lbz %r8, 20(%r14)
	and %r9, %r8, %r7
	stb %r9, 1192(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1193(%r6)
	lbz %r8, 21(%r14)
	and %r9, %r8, %r7
	stb %r9, 1194(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1195(%r6)
	lbz %r8, 22(%r14)
	and %r9, %r8, %r7
	stb %r9, 1196(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1197(%r6)
	lbz %r8, 23(%r14)
	and %r9, %r8, %r7
	stb %r9, 1198(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1199(%r6)
	lbz %r8, 24(%r14)
	and %r9, %r8, %r7
	stb %r9, 1200(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1201(%r6)
	lbz %r8, 25(%r14)
	and %r9, %r8, %r7
	stb %r9, 1202(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1203(%r6)
	lbz %r8, 26(%r14)
	and %r9, %r8, %r7
	stb %r9, 1204(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1205(%r6)
	lbz %r8, 27(%r14)
	and %r9, %r8, %r7
	stb %r9, 1206(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1207(%r6)
	lbz %r8, 28(%r14)
	and %r9, %r8, %r7
	stb %r9, 1208(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1209(%r6)
	lbz %r8, 29(%r14)
	and %r9, %r8, %r7
	stb %r9, 1210(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1211(%r6)
	lbz %r8, 30(%r14)
	and %r9, %r8, %r7
	stb %r9, 1212(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1213(%r6)
	lbz %r8, 31(%r14)
	and %r9, %r8, %r7
	stb %r9, 1214(%r6)
	rldicl %r9, %r8, 60, 4
	stb %r9, 1215(%r6)
	lbz %r7, 1152(%r6)
	li %r8, 8
	and %r7, %r7, %r8
	stb %r7, 1152(%r6)
	lbz %r7, 1215(%r6)
	li %r8, 7
	and %r7, %r7, %r8
	ori %r7, %r7, 4
	stb %r7, 1215(%r6)
	bl {vg_ed25519_comb}
	ld %r8, 128(%r6)
	ld %r4, 96(%r6)
	addc %r8, %r8, %r4
	ld %r9, 136(%r6)
	ld %r4, 104(%r6)
	adde %r9, %r9, %r4
	ld %r10, 144(%r6)
	ld %r4, 112(%r6)
	adde %r10, %r10, %r4
	ld %r11, 152(%r6)
	ld %r4, 120(%r6)
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	li %r5, 38
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 64(%r6)
	std %r9, 72(%r6)
	std %r10, 80(%r6)
	std %r11, 88(%r6)
	ld %r8, 128(%r6)
	ld %r4, 96(%r6)
	subfc %r8, %r4, %r8
	ld %r9, 136(%r6)
	ld %r4, 104(%r6)
	subfe %r9, %r4, %r9
	ld %r10, 144(%r6)
	ld %r4, 112(%r6)
	subfe %r10, %r4, %r10
	ld %r11, 152(%r6)
	ld %r4, 120(%r6)
	subfe %r11, %r4, %r11
	li %r5, 38
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	li %r7, 0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	li %r7, 0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	std %r8, 128(%r6)
	std %r9, 136(%r6)
	std %r10, 144(%r6)
	std %r11, 152(%r6)
	addi %r3, %r6, 0
	bl {vg_gf25519_r32_pow250}
	addi %r6, %r3, 0
	li %r12, 5
21:
	li %r8, 0
	li %r9, 0
	li %r10, 0
	ld %r4, 544(%r6)
	ld %r5, 544(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 864(%r6)
	li %r8, 0
	ld %r4, 552(%r6)
	ld %r5, 544(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 544(%r6)
	ld %r5, 552(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 872(%r6)
	li %r9, 0
	ld %r4, 560(%r6)
	ld %r5, 544(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 552(%r6)
	ld %r5, 552(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 544(%r6)
	ld %r5, 560(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 880(%r6)
	li %r10, 0
	ld %r4, 568(%r6)
	ld %r5, 544(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 560(%r6)
	ld %r5, 552(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 552(%r6)
	ld %r5, 560(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 544(%r6)
	ld %r5, 568(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 888(%r6)
	li %r8, 0
	ld %r4, 568(%r6)
	ld %r5, 552(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 560(%r6)
	ld %r5, 560(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 552(%r6)
	ld %r5, 568(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 896(%r6)
	li %r9, 0
	ld %r4, 568(%r6)
	ld %r5, 560(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 560(%r6)
	ld %r5, 568(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 904(%r6)
	li %r10, 0
	ld %r4, 568(%r6)
	ld %r5, 568(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 912(%r6)
	li %r8, 0
	std %r9, 920(%r6)
	li %r9, 0
	li %r5, 38
	ld %r8, 864(%r6)
	ld %r4, 896(%r6)
	mulld %r4, %r4, %r5
	addc %r8, %r8, %r4
	ld %r9, 872(%r6)
	ld %r4, 904(%r6)
	mulld %r4, %r4, %r5
	adde %r9, %r9, %r4
	ld %r10, 880(%r6)
	ld %r4, 912(%r6)
	mulld %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r11, 888(%r6)
	ld %r4, 920(%r6)
	mulld %r4, %r4, %r5
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	ld %r4, 896(%r6)
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r4
	ld %r4, 904(%r6)
	mulhdu %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r4, 912(%r6)
	mulhdu %r4, %r4, %r5
	adde %r11, %r11, %r4
	ld %r4, 920(%r6)
	mulhdu %r4, %r4, %r5
	adde %r7, %r7, %r4
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 544(%r6)
	std %r9, 552(%r6)
	std %r10, 560(%r6)
	std %r11, 568(%r6)
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 21b
	addi %r3, %r6, 0
	li %r4, 544
	li %r5, 544
	li %r6, 512
	bl {vg_gf25519_r32_mul}
	addi %r6, %r3, 0
	addi %r3, %r6, 0
	li %r4, 64
	li %r5, 64
	li %r6, 544
	bl {vg_gf25519_r32_mul}
	addi %r6, %r3, 0
	addi %r3, %r6, 0
	li %r4, 96
	li %r5, 96
	li %r6, 544
	bl {vg_gf25519_r32_mul}
	addi %r6, %r3, 0
	lwz %r7, 64(%r6)
	stw %r7, 864(%r6)
	lwz %r7, 68(%r6)
	stw %r7, 868(%r6)
	lwz %r7, 72(%r6)
	stw %r7, 872(%r6)
	lwz %r7, 76(%r6)
	stw %r7, 876(%r6)
	lwz %r7, 80(%r6)
	stw %r7, 880(%r6)
	lwz %r7, 84(%r6)
	stw %r7, 884(%r6)
	lwz %r7, 88(%r6)
	stw %r7, 888(%r6)
	lwz %r7, 92(%r6)
	stw %r7, 892(%r6)
	lwz %r7, 892(%r6)
	rldicl %r8, %r7, 33, 31
	rldicr %r7, %r7, 33, 30
	rldicl %r7, %r7, 31, 33
	stw %r7, 892(%r6)
	li %r5, 19
	mulld %r8, %r8, %r5
	lwz %r7, 864(%r6)
	add %r7, %r7, %r8
	stw %r7, 864(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 868(%r6)
	add %r7, %r7, %r8
	stw %r7, 868(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 872(%r6)
	add %r7, %r7, %r8
	stw %r7, 872(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 876(%r6)
	add %r7, %r7, %r8
	stw %r7, 876(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 880(%r6)
	add %r7, %r7, %r8
	stw %r7, 880(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 884(%r6)
	add %r7, %r7, %r8
	stw %r7, 884(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 888(%r6)
	add %r7, %r7, %r8
	stw %r7, 888(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 892(%r6)
	add %r7, %r7, %r8
	stw %r7, 892(%r6)
	rldicl %r8, %r7, 32, 32
	li %r8, 19
	lwz %r7, 864(%r6)
	add %r7, %r7, %r8
	stw %r7, 896(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 868(%r6)
	add %r7, %r7, %r8
	stw %r7, 900(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 872(%r6)
	add %r7, %r7, %r8
	stw %r7, 904(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 876(%r6)
	add %r7, %r7, %r8
	stw %r7, 908(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 880(%r6)
	add %r7, %r7, %r8
	stw %r7, 912(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 884(%r6)
	add %r7, %r7, %r8
	stw %r7, 916(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 888(%r6)
	add %r7, %r7, %r8
	stw %r7, 920(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 892(%r6)
	add %r7, %r7, %r8
	stw %r7, 924(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 924(%r6)
	rldicl %r11, %r7, 33, 31
	li %r4, 0
	subf %r11, %r11, %r4
	rldicr %r7, %r7, 33, 30
	rldicl %r7, %r7, 31, 33
	stw %r7, 924(%r6)
	lwz %r7, 864(%r6)
	lwz %r5, 896(%r6)
	xor %r5, %r5, %r7
	and %r5, %r5, %r11
	xor %r7, %r7, %r5
	stw %r7, 864(%r6)
	lwz %r7, 868(%r6)
	lwz %r5, 900(%r6)
	xor %r5, %r5, %r7
	and %r5, %r5, %r11
	xor %r7, %r7, %r5
	stw %r7, 868(%r6)
	lwz %r7, 872(%r6)
	lwz %r5, 904(%r6)
	xor %r5, %r5, %r7
	and %r5, %r5, %r11
	xor %r7, %r7, %r5
	stw %r7, 872(%r6)
	lwz %r7, 876(%r6)
	lwz %r5, 908(%r6)
	xor %r5, %r5, %r7
	and %r5, %r5, %r11
	xor %r7, %r7, %r5
	stw %r7, 876(%r6)
	lwz %r7, 880(%r6)
	lwz %r5, 912(%r6)
	xor %r5, %r5, %r7
	and %r5, %r5, %r11
	xor %r7, %r7, %r5
	stw %r7, 880(%r6)
	lwz %r7, 884(%r6)
	lwz %r5, 916(%r6)
	xor %r5, %r5, %r7
	and %r5, %r5, %r11
	xor %r7, %r7, %r5
	stw %r7, 884(%r6)
	lwz %r7, 888(%r6)
	lwz %r5, 920(%r6)
	xor %r5, %r5, %r7
	and %r5, %r5, %r11
	xor %r7, %r7, %r5
	stw %r7, 888(%r6)
	lwz %r7, 892(%r6)
	lwz %r5, 924(%r6)
	xor %r5, %r5, %r7
	and %r5, %r5, %r11
	xor %r7, %r7, %r5
	stw %r7, 892(%r6)
	ld %r7, 1120(%r6)
	mtlr %r7
	addi %r14, %r27, 0
	lwz %r7, 864(%r6)
	stw %r7, 0(%r14)
	lwz %r7, 868(%r6)
	stw %r7, 4(%r14)
	lwz %r7, 872(%r6)
	stw %r7, 8(%r14)
	lwz %r7, 876(%r6)
	stw %r7, 12(%r14)
	lwz %r7, 880(%r6)
	stw %r7, 16(%r14)
	lwz %r7, 884(%r6)
	stw %r7, 20(%r14)
	lwz %r7, 888(%r6)
	stw %r7, 24(%r14)
	lwz %r7, 892(%r6)
	stw %r7, 28(%r14)
	ld %r14, 1024(%r6)
	ld %r15, 1032(%r6)
	ld %r16, 1040(%r6)
	ld %r17, 1048(%r6)
	ld %r18, 1056(%r6)
	ld %r19, 1064(%r6)
	ld %r26, 1072(%r6)
	ld %r27, 1080(%r6)
	ld %r28, 1088(%r6)
	ld %r29, 1096(%r6)
	ld %r30, 1104(%r6)
	ld %r31, 1112(%r6)
	li %r0, 0
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
	blr
