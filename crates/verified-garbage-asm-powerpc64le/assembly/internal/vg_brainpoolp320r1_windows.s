// The functions of `src/internal/vg_brainpoolp320r1_windows.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_windows:
	std %r31, 1864(%r3)
	mflr %r0
	std %r0, 1872(%r3)
	ld %r4, 184(%r3)
	std %r4, 5056(%r3)
	ld %r4, 192(%r3)
	std %r4, 5064(%r3)
	ld %r4, 200(%r3)
	std %r4, 5072(%r3)
	ld %r4, 208(%r3)
	std %r4, 5080(%r3)
	ld %r4, 216(%r3)
	std %r4, 5088(%r3)
	ld %r4, 264(%r3)
	std %r4, 5096(%r3)
	ld %r4, 272(%r3)
	std %r4, 5104(%r3)
	ld %r4, 280(%r3)
	std %r4, 5112(%r3)
	ld %r4, 288(%r3)
	std %r4, 5120(%r3)
	ld %r4, 296(%r3)
	std %r4, 5128(%r3)
	ld %r4, 184(%r3)
	std %r4, 5136(%r3)
	ld %r4, 192(%r3)
	std %r4, 5144(%r3)
	ld %r4, 200(%r3)
	std %r4, 5152(%r3)
	ld %r4, 208(%r3)
	std %r4, 5160(%r3)
	ld %r4, 216(%r3)
	std %r4, 5168(%r3)
	ld %r4, 1584(%r3)
	std %r4, 5176(%r3)
	ld %r4, 1592(%r3)
	std %r4, 5184(%r3)
	ld %r4, 1600(%r3)
	std %r4, 5192(%r3)
	ld %r4, 1608(%r3)
	std %r4, 5200(%r3)
	ld %r4, 1616(%r3)
	std %r4, 5208(%r3)
	ld %r4, 1784(%r3)
	std %r4, 5216(%r3)
	ld %r4, 1792(%r3)
	std %r4, 5224(%r3)
	ld %r4, 1800(%r3)
	std %r4, 5232(%r3)
	ld %r4, 1808(%r3)
	std %r4, 5240(%r3)
	ld %r4, 1816(%r3)
	std %r4, 5248(%r3)
	ld %r4, 264(%r3)
	std %r4, 5256(%r3)
	ld %r4, 272(%r3)
	std %r4, 5264(%r3)
	ld %r4, 280(%r3)
	std %r4, 5272(%r3)
	ld %r4, 288(%r3)
	std %r4, 5280(%r3)
	ld %r4, 296(%r3)
	std %r4, 5288(%r3)
	ld %r4, 1584(%r3)
	std %r4, 744(%r3)
	ld %r4, 1592(%r3)
	std %r4, 752(%r3)
	ld %r4, 1600(%r3)
	std %r4, 760(%r3)
	ld %r4, 1608(%r3)
	std %r4, 768(%r3)
	ld %r4, 1616(%r3)
	std %r4, 776(%r3)
	ld %r4, 1784(%r3)
	std %r4, 784(%r3)
	ld %r4, 1792(%r3)
	std %r4, 792(%r3)
	ld %r4, 1800(%r3)
	std %r4, 800(%r3)
	ld %r4, 1808(%r3)
	std %r4, 808(%r3)
	ld %r4, 1816(%r3)
	std %r4, 816(%r3)
	ld %r4, 264(%r3)
	std %r4, 824(%r3)
	ld %r4, 272(%r3)
	std %r4, 832(%r3)
	ld %r4, 280(%r3)
	std %r4, 840(%r3)
	ld %r4, 288(%r3)
	std %r4, 848(%r3)
	ld %r4, 296(%r3)
	std %r4, 856(%r3)
	li %r31, 14
20:
	addi %r31, %r31, -1
	li %r4, 984
	li %r5, 744
	li %r6, 1584
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1024
	li %r5, 784
	li %r6, 1784
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1064
	li %r5, 824
	li %r6, 264
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1104
	li %r5, 744
	li %r6, 784
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 1584
	li %r6, 1784
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 984
	li %r6, 1024
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1144
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1144
	li %r5, 744
	li %r6, 824
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1184
	li %r5, 1584
	li %r6, 264
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1184
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1184
	li %r5, 984
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1184
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1184
	li %r5, 784
	li %r6, 824
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 864
	li %r5, 1784
	li %r6, 264
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1184
	li %r5, 1184
	li %r6, 864
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 864
	li %r5, 1024
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1184
	li %r5, 1184
	li %r6, 864
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 944
	li %r5, 304
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 864
	li %r5, 344
	li %r6, 1064
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 944
	li %r5, 864
	li %r6, 944
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 864
	li %r5, 1024
	li %r6, 944
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 944
	li %r5, 1024
	li %r6, 944
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 904
	li %r5, 864
	li %r6, 944
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1024
	li %r5, 984
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1024
	li %r5, 1024
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 304
	li %r6, 1064
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 344
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1024
	li %r5, 1024
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 984
	li %r6, 1064
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1064
	li %r5, 304
	li %r6, 1064
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 984
	li %r5, 1024
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 904
	li %r5, 904
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 984
	li %r5, 1184
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 864
	li %r5, 1104
	li %r6, 864
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 984
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 984
	li %r5, 1104
	li %r6, 1024
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 944
	li %r5, 1184
	li %r6, 944
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 944
	li %r5, 944
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r6, 120
	mulld %r6, %r6, %r31
	addi %r5, %r3, 6856
	subf %r5, %r6, %r5
	ld %r4, 864(%r3)
	std %r4, 0(%r5)
	ld %r4, 872(%r3)
	std %r4, 8(%r5)
	ld %r4, 880(%r3)
	std %r4, 16(%r5)
	ld %r4, 888(%r3)
	std %r4, 24(%r5)
	ld %r4, 896(%r3)
	std %r4, 32(%r5)
	ld %r4, 904(%r3)
	std %r4, 40(%r5)
	ld %r4, 912(%r3)
	std %r4, 48(%r5)
	ld %r4, 920(%r3)
	std %r4, 56(%r5)
	ld %r4, 928(%r3)
	std %r4, 64(%r5)
	ld %r4, 936(%r3)
	std %r4, 72(%r5)
	ld %r4, 944(%r3)
	std %r4, 80(%r5)
	ld %r4, 952(%r3)
	std %r4, 88(%r5)
	ld %r4, 960(%r3)
	std %r4, 96(%r5)
	ld %r4, 968(%r3)
	std %r4, 104(%r5)
	ld %r4, 976(%r3)
	std %r4, 112(%r5)
	ld %r4, 864(%r3)
	std %r4, 744(%r3)
	ld %r4, 872(%r3)
	std %r4, 752(%r3)
	ld %r4, 880(%r3)
	std %r4, 760(%r3)
	ld %r4, 888(%r3)
	std %r4, 768(%r3)
	ld %r4, 896(%r3)
	std %r4, 776(%r3)
	ld %r4, 904(%r3)
	std %r4, 784(%r3)
	ld %r4, 912(%r3)
	std %r4, 792(%r3)
	ld %r4, 920(%r3)
	std %r4, 800(%r3)
	ld %r4, 928(%r3)
	std %r4, 808(%r3)
	ld %r4, 936(%r3)
	std %r4, 816(%r3)
	ld %r4, 944(%r3)
	std %r4, 824(%r3)
	ld %r4, 952(%r3)
	std %r4, 832(%r3)
	ld %r4, 960(%r3)
	std %r4, 840(%r3)
	ld %r4, 968(%r3)
	std %r4, 848(%r3)
	ld %r4, 976(%r3)
	std %r4, 856(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 184(%r3)
	std %r4, 624(%r3)
	ld %r4, 192(%r3)
	std %r4, 632(%r3)
	ld %r4, 200(%r3)
	std %r4, 640(%r3)
	ld %r4, 208(%r3)
	std %r4, 648(%r3)
	ld %r4, 216(%r3)
	std %r4, 656(%r3)
	ld %r4, 264(%r3)
	std %r4, 664(%r3)
	ld %r4, 272(%r3)
	std %r4, 672(%r3)
	ld %r4, 280(%r3)
	std %r4, 680(%r3)
	ld %r4, 288(%r3)
	std %r4, 688(%r3)
	ld %r4, 296(%r3)
	std %r4, 696(%r3)
	ld %r4, 184(%r3)
	std %r4, 704(%r3)
	ld %r4, 192(%r3)
	std %r4, 712(%r3)
	ld %r4, 200(%r3)
	std %r4, 720(%r3)
	ld %r4, 208(%r3)
	std %r4, 728(%r3)
	ld %r4, 216(%r3)
	std %r4, 736(%r3)
	li %r31, 80
21:
	addi %r31, %r31, -1
	li %r4, 744
	li %r5, 624
	li %r6, 704
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 984
	li %r5, 704
	li %r6, 704
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 784
	li %r5, 664
	li %r6, 984
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 824
	li %r5, 704
	li %r6, 184
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 984
	li %r5, 744
	li %r6, 744
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1024
	li %r5, 784
	li %r6, 784
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1064
	li %r5, 1024
	li %r6, 1024
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1104
	li %r5, 744
	li %r6, 1024
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1104
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 984
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1064
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1104
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 824
	li %r6, 824
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 304
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1184
	li %r5, 984
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1184
	li %r5, 1184
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1184
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 944
	li %r5, 784
	li %r6, 824
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 944
	li %r5, 944
	li %r6, 944
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 864
	li %r5, 1144
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 1104
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 1104
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 904
	li %r5, 1104
	li %r6, 864
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 904
	li %r5, 1144
	li %r6, 904
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 904
	li %r5, 904
	li %r6, 1064
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 984
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1024
	li %r5, 904
	li %r6, 904
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1064
	li %r5, 1024
	li %r6, 1024
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1104
	li %r5, 864
	li %r6, 1024
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1104
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 984
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1064
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1104
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 944
	li %r6, 944
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 304
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1184
	li %r5, 984
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1184
	li %r5, 1184
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1184
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 824
	li %r5, 904
	li %r6, 944
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 824
	li %r5, 824
	li %r6, 824
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 744
	li %r5, 1144
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 744
	li %r5, 744
	li %r6, 1104
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 744
	li %r5, 744
	li %r6, 1104
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 784
	li %r5, 1104
	li %r6, 744
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 784
	li %r5, 1144
	li %r6, 784
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 784
	li %r5, 784
	li %r6, 1064
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 984
	li %r5, 744
	li %r6, 744
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1024
	li %r5, 784
	li %r6, 784
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1064
	li %r5, 1024
	li %r6, 1024
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1104
	li %r5, 744
	li %r6, 1024
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1104
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 984
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1064
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1104
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 824
	li %r6, 824
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 304
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1184
	li %r5, 984
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1184
	li %r5, 1184
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1184
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 944
	li %r5, 784
	li %r6, 824
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 944
	li %r5, 944
	li %r6, 944
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 864
	li %r5, 1144
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 1104
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 1104
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 904
	li %r5, 1104
	li %r6, 864
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 904
	li %r5, 1144
	li %r6, 904
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 904
	li %r5, 904
	li %r6, 1064
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 984
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1024
	li %r5, 904
	li %r6, 904
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1064
	li %r5, 1024
	li %r6, 1024
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1104
	li %r5, 864
	li %r6, 1024
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1104
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 984
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1064
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1104
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 944
	li %r6, 944
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 304
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1184
	li %r5, 984
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1184
	li %r5, 1184
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1184
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 824
	li %r5, 904
	li %r6, 944
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 824
	li %r5, 824
	li %r6, 824
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 744
	li %r5, 1144
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 744
	li %r5, 744
	li %r6, 1104
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 744
	li %r5, 744
	li %r6, 1104
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 784
	li %r5, 1104
	li %r6, 744
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 784
	li %r5, 1144
	li %r6, 784
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 1064
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 784
	li %r5, 784
	li %r6, 1064
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 624
	li %r5, 744
	li %r6, 824
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 984
	li %r5, 824
	li %r6, 824
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 704
	li %r5, 984
	li %r6, 824
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 664
	li %r5, 784
	li %r6, 184
	bl {vg_brainpoolp320r1_add_mod_p}
	ld %r5, 704(%r3)
	ld %r4, 712(%r3)
	or %r5, %r5, %r4
	ld %r4, 720(%r3)
	or %r5, %r5, %r4
	ld %r4, 728(%r3)
	or %r5, %r5, %r4
	ld %r4, 736(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	ld %r4, 264(%r3)
	ld %r5, 664(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 664(%r3)
	ld %r4, 272(%r3)
	ld %r5, 672(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 672(%r3)
	ld %r4, 280(%r3)
	ld %r5, 680(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 680(%r3)
	ld %r4, 288(%r3)
	ld %r5, 688(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 688(%r3)
	ld %r4, 296(%r3)
	ld %r5, 696(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 696(%r3)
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
	addi %r6, %r3, 6976
22:
	addi %r8, %r8, -1
	addi %r6, %r6, -120
	xor %r10, %r9, %r8
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 744(%r3)
	ld %r5, 0(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 744(%r3)
	ld %r4, 752(%r3)
	ld %r5, 8(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 752(%r3)
	ld %r4, 760(%r3)
	ld %r5, 16(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 760(%r3)
	ld %r4, 768(%r3)
	ld %r5, 24(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 768(%r3)
	ld %r4, 776(%r3)
	ld %r5, 32(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 776(%r3)
	ld %r4, 784(%r3)
	ld %r5, 40(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 784(%r3)
	ld %r4, 792(%r3)
	ld %r5, 48(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 792(%r3)
	ld %r4, 800(%r3)
	ld %r5, 56(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 800(%r3)
	ld %r4, 808(%r3)
	ld %r5, 64(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 808(%r3)
	ld %r4, 816(%r3)
	ld %r5, 72(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 816(%r3)
	ld %r4, 824(%r3)
	ld %r5, 80(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 824(%r3)
	ld %r4, 832(%r3)
	ld %r5, 88(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 832(%r3)
	ld %r4, 840(%r3)
	ld %r5, 96(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 840(%r3)
	ld %r4, 848(%r3)
	ld %r5, 104(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 848(%r3)
	ld %r4, 856(%r3)
	ld %r5, 112(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 856(%r3)
	cmpldi %cr0, %r8, 0
	bne %cr0, 22b
	li %r4, 984
	li %r5, 624
	li %r6, 744
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1024
	li %r5, 664
	li %r6, 784
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1064
	li %r5, 704
	li %r6, 824
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1104
	li %r5, 624
	li %r6, 664
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 744
	li %r6, 784
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 984
	li %r6, 1024
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1104
	li %r5, 1104
	li %r6, 1144
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1144
	li %r5, 624
	li %r6, 704
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1184
	li %r5, 744
	li %r6, 824
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1184
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1184
	li %r5, 984
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1184
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1184
	li %r5, 664
	li %r6, 704
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 864
	li %r5, 784
	li %r6, 824
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1184
	li %r5, 1184
	li %r6, 864
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 864
	li %r5, 1024
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1184
	li %r5, 1184
	li %r6, 864
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 944
	li %r5, 304
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 864
	li %r5, 344
	li %r6, 1064
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 944
	li %r5, 864
	li %r6, 944
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 864
	li %r5, 1024
	li %r6, 944
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 944
	li %r5, 1024
	li %r6, 944
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 904
	li %r5, 864
	li %r6, 944
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1024
	li %r5, 984
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1024
	li %r5, 1024
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 304
	li %r6, 1064
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 344
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1024
	li %r5, 1024
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 1064
	li %r5, 984
	li %r6, 1064
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 1064
	li %r5, 304
	li %r6, 1064
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 1064
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 984
	li %r5, 1024
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 904
	li %r5, 904
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	li %r4, 984
	li %r5, 1184
	li %r6, 1144
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 864
	li %r5, 1104
	li %r6, 864
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 984
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 984
	li %r5, 1104
	li %r6, 1024
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 944
	li %r5, 1184
	li %r6, 944
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 944
	li %r5, 944
	li %r6, 984
	bl {vg_brainpoolp320r1_add_mod_p}
	ld %r4, 864(%r3)
	std %r4, 624(%r3)
	ld %r4, 872(%r3)
	std %r4, 632(%r3)
	ld %r4, 880(%r3)
	std %r4, 640(%r3)
	ld %r4, 888(%r3)
	std %r4, 648(%r3)
	ld %r4, 896(%r3)
	std %r4, 656(%r3)
	ld %r4, 904(%r3)
	std %r4, 664(%r3)
	ld %r4, 912(%r3)
	std %r4, 672(%r3)
	ld %r4, 920(%r3)
	std %r4, 680(%r3)
	ld %r4, 928(%r3)
	std %r4, 688(%r3)
	ld %r4, 936(%r3)
	std %r4, 696(%r3)
	ld %r4, 944(%r3)
	std %r4, 704(%r3)
	ld %r4, 952(%r3)
	std %r4, 712(%r3)
	ld %r4, 960(%r3)
	std %r4, 720(%r3)
	ld %r4, 968(%r3)
	std %r4, 728(%r3)
	ld %r4, 976(%r3)
	std %r4, 736(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	ld %r0, 1872(%r3)
	mtlr %r0
	ld %r31, 1864(%r3)
	blr
