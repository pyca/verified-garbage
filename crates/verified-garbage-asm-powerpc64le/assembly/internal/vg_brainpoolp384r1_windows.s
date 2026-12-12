// The functions of `src/internal/vg_brainpoolp384r1_windows.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_windows:
	std %r31, 2224(%r3)
	mflr %r0
	std %r0, 2232(%r3)
	ld %r4, 208(%r3)
	std %r4, 5248(%r3)
	ld %r4, 216(%r3)
	std %r4, 5256(%r3)
	ld %r4, 224(%r3)
	std %r4, 5264(%r3)
	ld %r4, 232(%r3)
	std %r4, 5272(%r3)
	ld %r4, 240(%r3)
	std %r4, 5280(%r3)
	ld %r4, 248(%r3)
	std %r4, 5288(%r3)
	ld %r4, 304(%r3)
	std %r4, 5296(%r3)
	ld %r4, 312(%r3)
	std %r4, 5304(%r3)
	ld %r4, 320(%r3)
	std %r4, 5312(%r3)
	ld %r4, 328(%r3)
	std %r4, 5320(%r3)
	ld %r4, 336(%r3)
	std %r4, 5328(%r3)
	ld %r4, 344(%r3)
	std %r4, 5336(%r3)
	ld %r4, 208(%r3)
	std %r4, 5344(%r3)
	ld %r4, 216(%r3)
	std %r4, 5352(%r3)
	ld %r4, 224(%r3)
	std %r4, 5360(%r3)
	ld %r4, 232(%r3)
	std %r4, 5368(%r3)
	ld %r4, 240(%r3)
	std %r4, 5376(%r3)
	ld %r4, 248(%r3)
	std %r4, 5384(%r3)
	ld %r4, 1888(%r3)
	std %r4, 5392(%r3)
	ld %r4, 1896(%r3)
	std %r4, 5400(%r3)
	ld %r4, 1904(%r3)
	std %r4, 5408(%r3)
	ld %r4, 1912(%r3)
	std %r4, 5416(%r3)
	ld %r4, 1920(%r3)
	std %r4, 5424(%r3)
	ld %r4, 1928(%r3)
	std %r4, 5432(%r3)
	ld %r4, 2128(%r3)
	std %r4, 5440(%r3)
	ld %r4, 2136(%r3)
	std %r4, 5448(%r3)
	ld %r4, 2144(%r3)
	std %r4, 5456(%r3)
	ld %r4, 2152(%r3)
	std %r4, 5464(%r3)
	ld %r4, 2160(%r3)
	std %r4, 5472(%r3)
	ld %r4, 2168(%r3)
	std %r4, 5480(%r3)
	ld %r4, 304(%r3)
	std %r4, 5488(%r3)
	ld %r4, 312(%r3)
	std %r4, 5496(%r3)
	ld %r4, 320(%r3)
	std %r4, 5504(%r3)
	ld %r4, 328(%r3)
	std %r4, 5512(%r3)
	ld %r4, 336(%r3)
	std %r4, 5520(%r3)
	ld %r4, 344(%r3)
	std %r4, 5528(%r3)
	ld %r4, 1888(%r3)
	std %r4, 880(%r3)
	ld %r4, 1896(%r3)
	std %r4, 888(%r3)
	ld %r4, 1904(%r3)
	std %r4, 896(%r3)
	ld %r4, 1912(%r3)
	std %r4, 904(%r3)
	ld %r4, 1920(%r3)
	std %r4, 912(%r3)
	ld %r4, 1928(%r3)
	std %r4, 920(%r3)
	ld %r4, 2128(%r3)
	std %r4, 928(%r3)
	ld %r4, 2136(%r3)
	std %r4, 936(%r3)
	ld %r4, 2144(%r3)
	std %r4, 944(%r3)
	ld %r4, 2152(%r3)
	std %r4, 952(%r3)
	ld %r4, 2160(%r3)
	std %r4, 960(%r3)
	ld %r4, 2168(%r3)
	std %r4, 968(%r3)
	ld %r4, 304(%r3)
	std %r4, 976(%r3)
	ld %r4, 312(%r3)
	std %r4, 984(%r3)
	ld %r4, 320(%r3)
	std %r4, 992(%r3)
	ld %r4, 328(%r3)
	std %r4, 1000(%r3)
	ld %r4, 336(%r3)
	std %r4, 1008(%r3)
	ld %r4, 344(%r3)
	std %r4, 1016(%r3)
	li %r31, 14
20:
	addi %r31, %r31, -1
	li %r4, 1168
	li %r5, 880
	li %r6, 1888
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1216
	li %r5, 928
	li %r6, 2128
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1264
	li %r5, 976
	li %r6, 304
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1312
	li %r5, 880
	li %r6, 928
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1888
	li %r6, 2128
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 1168
	li %r6, 1216
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1360
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1360
	li %r5, 880
	li %r6, 976
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1408
	li %r5, 1888
	li %r6, 304
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1408
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1408
	li %r5, 1168
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1408
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1408
	li %r5, 928
	li %r6, 976
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1024
	li %r5, 2128
	li %r6, 304
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1408
	li %r5, 1408
	li %r6, 1024
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1024
	li %r5, 1216
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1408
	li %r5, 1408
	li %r6, 1024
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1120
	li %r5, 352
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1024
	li %r5, 400
	li %r6, 1264
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1120
	li %r5, 1024
	li %r6, 1120
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1024
	li %r5, 1216
	li %r6, 1120
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1120
	li %r5, 1216
	li %r6, 1120
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1072
	li %r5, 1024
	li %r6, 1120
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1216
	li %r5, 1168
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 352
	li %r6, 1264
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 400
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 1168
	li %r6, 1264
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1264
	li %r5, 352
	li %r6, 1264
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1168
	li %r5, 1216
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1168
	li %r5, 1408
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1024
	li %r5, 1312
	li %r6, 1024
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1024
	li %r5, 1024
	li %r6, 1168
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1168
	li %r5, 1312
	li %r6, 1216
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1120
	li %r5, 1408
	li %r6, 1120
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1120
	li %r5, 1120
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r6, 144
	mulld %r6, %r6, %r31
	addi %r5, %r3, 7408
	subf %r5, %r6, %r5
	ld %r4, 1024(%r3)
	std %r4, 0(%r5)
	ld %r4, 1032(%r3)
	std %r4, 8(%r5)
	ld %r4, 1040(%r3)
	std %r4, 16(%r5)
	ld %r4, 1048(%r3)
	std %r4, 24(%r5)
	ld %r4, 1056(%r3)
	std %r4, 32(%r5)
	ld %r4, 1064(%r3)
	std %r4, 40(%r5)
	ld %r4, 1072(%r3)
	std %r4, 48(%r5)
	ld %r4, 1080(%r3)
	std %r4, 56(%r5)
	ld %r4, 1088(%r3)
	std %r4, 64(%r5)
	ld %r4, 1096(%r3)
	std %r4, 72(%r5)
	ld %r4, 1104(%r3)
	std %r4, 80(%r5)
	ld %r4, 1112(%r3)
	std %r4, 88(%r5)
	ld %r4, 1120(%r3)
	std %r4, 96(%r5)
	ld %r4, 1128(%r3)
	std %r4, 104(%r5)
	ld %r4, 1136(%r3)
	std %r4, 112(%r5)
	ld %r4, 1144(%r3)
	std %r4, 120(%r5)
	ld %r4, 1152(%r3)
	std %r4, 128(%r5)
	ld %r4, 1160(%r3)
	std %r4, 136(%r5)
	ld %r4, 1024(%r3)
	std %r4, 880(%r3)
	ld %r4, 1032(%r3)
	std %r4, 888(%r3)
	ld %r4, 1040(%r3)
	std %r4, 896(%r3)
	ld %r4, 1048(%r3)
	std %r4, 904(%r3)
	ld %r4, 1056(%r3)
	std %r4, 912(%r3)
	ld %r4, 1064(%r3)
	std %r4, 920(%r3)
	ld %r4, 1072(%r3)
	std %r4, 928(%r3)
	ld %r4, 1080(%r3)
	std %r4, 936(%r3)
	ld %r4, 1088(%r3)
	std %r4, 944(%r3)
	ld %r4, 1096(%r3)
	std %r4, 952(%r3)
	ld %r4, 1104(%r3)
	std %r4, 960(%r3)
	ld %r4, 1112(%r3)
	std %r4, 968(%r3)
	ld %r4, 1120(%r3)
	std %r4, 976(%r3)
	ld %r4, 1128(%r3)
	std %r4, 984(%r3)
	ld %r4, 1136(%r3)
	std %r4, 992(%r3)
	ld %r4, 1144(%r3)
	std %r4, 1000(%r3)
	ld %r4, 1152(%r3)
	std %r4, 1008(%r3)
	ld %r4, 1160(%r3)
	std %r4, 1016(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 208(%r3)
	std %r4, 736(%r3)
	ld %r4, 216(%r3)
	std %r4, 744(%r3)
	ld %r4, 224(%r3)
	std %r4, 752(%r3)
	ld %r4, 232(%r3)
	std %r4, 760(%r3)
	ld %r4, 240(%r3)
	std %r4, 768(%r3)
	ld %r4, 248(%r3)
	std %r4, 776(%r3)
	ld %r4, 304(%r3)
	std %r4, 784(%r3)
	ld %r4, 312(%r3)
	std %r4, 792(%r3)
	ld %r4, 320(%r3)
	std %r4, 800(%r3)
	ld %r4, 328(%r3)
	std %r4, 808(%r3)
	ld %r4, 336(%r3)
	std %r4, 816(%r3)
	ld %r4, 344(%r3)
	std %r4, 824(%r3)
	ld %r4, 208(%r3)
	std %r4, 832(%r3)
	ld %r4, 216(%r3)
	std %r4, 840(%r3)
	ld %r4, 224(%r3)
	std %r4, 848(%r3)
	ld %r4, 232(%r3)
	std %r4, 856(%r3)
	ld %r4, 240(%r3)
	std %r4, 864(%r3)
	ld %r4, 248(%r3)
	std %r4, 872(%r3)
	li %r31, 96
21:
	addi %r31, %r31, -1
	li %r4, 880
	li %r5, 736
	li %r6, 832
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1168
	li %r5, 832
	li %r6, 832
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 928
	li %r5, 784
	li %r6, 1168
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 976
	li %r5, 832
	li %r6, 208
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1168
	li %r5, 880
	li %r6, 880
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1216
	li %r5, 928
	li %r6, 928
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1264
	li %r5, 1216
	li %r6, 1216
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1312
	li %r5, 880
	li %r6, 1216
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1312
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1168
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1264
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1312
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 976
	li %r6, 976
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 352
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1408
	li %r5, 1168
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1408
	li %r5, 1408
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1408
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1120
	li %r5, 928
	li %r6, 976
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1120
	li %r5, 1120
	li %r6, 1120
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1024
	li %r5, 1360
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1024
	li %r5, 1024
	li %r6, 1312
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1024
	li %r5, 1024
	li %r6, 1312
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1072
	li %r5, 1312
	li %r6, 1024
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1072
	li %r5, 1360
	li %r6, 1072
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1264
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1168
	li %r5, 1024
	li %r6, 1024
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1216
	li %r5, 1072
	li %r6, 1072
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1264
	li %r5, 1216
	li %r6, 1216
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1312
	li %r5, 1024
	li %r6, 1216
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1312
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1168
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1264
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1312
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1120
	li %r6, 1120
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 352
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1408
	li %r5, 1168
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1408
	li %r5, 1408
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1408
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 976
	li %r5, 1072
	li %r6, 1120
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 976
	li %r5, 976
	li %r6, 976
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 880
	li %r5, 1360
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1312
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1312
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 928
	li %r5, 1312
	li %r6, 880
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 928
	li %r5, 1360
	li %r6, 928
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 1264
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1168
	li %r5, 880
	li %r6, 880
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1216
	li %r5, 928
	li %r6, 928
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1264
	li %r5, 1216
	li %r6, 1216
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1312
	li %r5, 880
	li %r6, 1216
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1312
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1168
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1264
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1312
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 976
	li %r6, 976
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 352
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1408
	li %r5, 1168
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1408
	li %r5, 1408
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1408
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1120
	li %r5, 928
	li %r6, 976
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1120
	li %r5, 1120
	li %r6, 1120
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1024
	li %r5, 1360
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1024
	li %r5, 1024
	li %r6, 1312
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1024
	li %r5, 1024
	li %r6, 1312
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1072
	li %r5, 1312
	li %r6, 1024
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1072
	li %r5, 1360
	li %r6, 1072
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1264
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1168
	li %r5, 1024
	li %r6, 1024
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1216
	li %r5, 1072
	li %r6, 1072
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1264
	li %r5, 1216
	li %r6, 1216
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1312
	li %r5, 1024
	li %r6, 1216
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1312
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1168
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1264
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1312
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1120
	li %r6, 1120
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 352
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1408
	li %r5, 1168
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1408
	li %r5, 1408
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1408
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 976
	li %r5, 1072
	li %r6, 1120
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 976
	li %r5, 976
	li %r6, 976
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 880
	li %r5, 1360
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1312
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1312
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 928
	li %r5, 1312
	li %r6, 880
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 928
	li %r5, 1360
	li %r6, 928
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 1264
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 736
	li %r5, 880
	li %r6, 976
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1168
	li %r5, 976
	li %r6, 976
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 832
	li %r5, 1168
	li %r6, 976
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 784
	li %r5, 928
	li %r6, 208
	bl {vg_brainpoolp384r1_add_mod_p}
	ld %r5, 832(%r3)
	ld %r4, 840(%r3)
	or %r5, %r5, %r4
	ld %r4, 848(%r3)
	or %r5, %r5, %r4
	ld %r4, 856(%r3)
	or %r5, %r5, %r4
	ld %r4, 864(%r3)
	or %r5, %r5, %r4
	ld %r4, 872(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	ld %r4, 304(%r3)
	ld %r5, 784(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 784(%r3)
	ld %r4, 312(%r3)
	ld %r5, 792(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 792(%r3)
	ld %r4, 320(%r3)
	ld %r5, 800(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 800(%r3)
	ld %r4, 328(%r3)
	ld %r5, 808(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 808(%r3)
	ld %r4, 336(%r3)
	ld %r5, 816(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 816(%r3)
	ld %r4, 344(%r3)
	ld %r5, 824(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 824(%r3)
	rldicr %r4, %r31, 2, 61
	add %r4, %r3, %r4
	lbz %r9, 4099(%r4)
	add %r9, %r9, %r9
	lbz %r5, 4098(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 4097(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 4096(%r4)
	add %r9, %r9, %r5
	li %r8, 16
	addi %r6, %r3, 7552
22:
	addi %r8, %r8, -1
	addi %r6, %r6, -144
	xor %r10, %r9, %r8
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 880(%r3)
	ld %r5, 0(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 880(%r3)
	ld %r4, 888(%r3)
	ld %r5, 8(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 888(%r3)
	ld %r4, 896(%r3)
	ld %r5, 16(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 896(%r3)
	ld %r4, 904(%r3)
	ld %r5, 24(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 904(%r3)
	ld %r4, 912(%r3)
	ld %r5, 32(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 912(%r3)
	ld %r4, 920(%r3)
	ld %r5, 40(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 920(%r3)
	ld %r4, 928(%r3)
	ld %r5, 48(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 928(%r3)
	ld %r4, 936(%r3)
	ld %r5, 56(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 936(%r3)
	ld %r4, 944(%r3)
	ld %r5, 64(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 944(%r3)
	ld %r4, 952(%r3)
	ld %r5, 72(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 952(%r3)
	ld %r4, 960(%r3)
	ld %r5, 80(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 960(%r3)
	ld %r4, 968(%r3)
	ld %r5, 88(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 968(%r3)
	ld %r4, 976(%r3)
	ld %r5, 96(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 976(%r3)
	ld %r4, 984(%r3)
	ld %r5, 104(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 984(%r3)
	ld %r4, 992(%r3)
	ld %r5, 112(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 992(%r3)
	ld %r4, 1000(%r3)
	ld %r5, 120(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1000(%r3)
	ld %r4, 1008(%r3)
	ld %r5, 128(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1008(%r3)
	ld %r4, 1016(%r3)
	ld %r5, 136(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1016(%r3)
	cmpldi %cr0, %r8, 0
	bne %cr0, 22b
	li %r4, 1168
	li %r5, 736
	li %r6, 880
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1216
	li %r5, 784
	li %r6, 928
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1264
	li %r5, 832
	li %r6, 976
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1312
	li %r5, 736
	li %r6, 784
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 880
	li %r6, 928
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 1168
	li %r6, 1216
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 1360
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1360
	li %r5, 736
	li %r6, 832
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1408
	li %r5, 880
	li %r6, 976
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1408
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1408
	li %r5, 1168
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1408
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1408
	li %r5, 784
	li %r6, 832
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1024
	li %r5, 928
	li %r6, 976
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1408
	li %r5, 1408
	li %r6, 1024
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1024
	li %r5, 1216
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1408
	li %r5, 1408
	li %r6, 1024
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1120
	li %r5, 352
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1024
	li %r5, 400
	li %r6, 1264
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1120
	li %r5, 1024
	li %r6, 1120
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1024
	li %r5, 1216
	li %r6, 1120
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1120
	li %r5, 1216
	li %r6, 1120
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1072
	li %r5, 1024
	li %r6, 1120
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1216
	li %r5, 1168
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 352
	li %r6, 1264
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 400
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1264
	li %r5, 1168
	li %r6, 1264
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1264
	li %r5, 352
	li %r6, 1264
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1264
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1168
	li %r5, 1216
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	li %r4, 1168
	li %r5, 1408
	li %r6, 1360
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1024
	li %r5, 1312
	li %r6, 1024
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1024
	li %r5, 1024
	li %r6, 1168
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 1168
	li %r5, 1312
	li %r6, 1216
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1120
	li %r5, 1408
	li %r6, 1120
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 1120
	li %r5, 1120
	li %r6, 1168
	bl {vg_brainpoolp384r1_add_mod_p}
	ld %r4, 1024(%r3)
	std %r4, 736(%r3)
	ld %r4, 1032(%r3)
	std %r4, 744(%r3)
	ld %r4, 1040(%r3)
	std %r4, 752(%r3)
	ld %r4, 1048(%r3)
	std %r4, 760(%r3)
	ld %r4, 1056(%r3)
	std %r4, 768(%r3)
	ld %r4, 1064(%r3)
	std %r4, 776(%r3)
	ld %r4, 1072(%r3)
	std %r4, 784(%r3)
	ld %r4, 1080(%r3)
	std %r4, 792(%r3)
	ld %r4, 1088(%r3)
	std %r4, 800(%r3)
	ld %r4, 1096(%r3)
	std %r4, 808(%r3)
	ld %r4, 1104(%r3)
	std %r4, 816(%r3)
	ld %r4, 1112(%r3)
	std %r4, 824(%r3)
	ld %r4, 1120(%r3)
	std %r4, 832(%r3)
	ld %r4, 1128(%r3)
	std %r4, 840(%r3)
	ld %r4, 1136(%r3)
	std %r4, 848(%r3)
	ld %r4, 1144(%r3)
	std %r4, 856(%r3)
	ld %r4, 1152(%r3)
	std %r4, 864(%r3)
	ld %r4, 1160(%r3)
	std %r4, 872(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	ld %r0, 2232(%r3)
	mtlr %r0
	ld %r31, 2224(%r3)
	blr
