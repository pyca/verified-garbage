// The functions of `src/internal/vg_mlkem_multiply_add_ntts.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_multiply_add_ntts:
	li %r12, 17
	stw %r12, 0(%r6)
	li %r12, 3312
	stw %r12, 4(%r6)
	li %r12, 2761
	stw %r12, 8(%r6)
	li %r12, 568
	stw %r12, 12(%r6)
	li %r12, 583
	stw %r12, 16(%r6)
	li %r12, 2746
	stw %r12, 20(%r6)
	li %r12, 2649
	stw %r12, 24(%r6)
	li %r12, 680
	stw %r12, 28(%r6)
	li %r12, 1637
	stw %r12, 32(%r6)
	li %r12, 1692
	stw %r12, 36(%r6)
	li %r12, 723
	stw %r12, 40(%r6)
	li %r12, 2606
	stw %r12, 44(%r6)
	li %r12, 2288
	stw %r12, 48(%r6)
	li %r12, 1041
	stw %r12, 52(%r6)
	li %r12, 1100
	stw %r12, 56(%r6)
	li %r12, 2229
	stw %r12, 60(%r6)
	li %r12, 1409
	stw %r12, 64(%r6)
	li %r12, 1920
	stw %r12, 68(%r6)
	li %r12, 2662
	stw %r12, 72(%r6)
	li %r12, 667
	stw %r12, 76(%r6)
	li %r12, 3281
	stw %r12, 80(%r6)
	li %r12, 48
	stw %r12, 84(%r6)
	li %r12, 233
	stw %r12, 88(%r6)
	li %r12, 3096
	stw %r12, 92(%r6)
	li %r12, 756
	stw %r12, 96(%r6)
	li %r12, 2573
	stw %r12, 100(%r6)
	li %r12, 2156
	stw %r12, 104(%r6)
	li %r12, 1173
	stw %r12, 108(%r6)
	li %r12, 3015
	stw %r12, 112(%r6)
	li %r12, 314
	stw %r12, 116(%r6)
	li %r12, 3050
	stw %r12, 120(%r6)
	li %r12, 279
	stw %r12, 124(%r6)
	li %r12, 1703
	stw %r12, 128(%r6)
	li %r12, 1626
	stw %r12, 132(%r6)
	li %r12, 1651
	stw %r12, 136(%r6)
	li %r12, 1678
	stw %r12, 140(%r6)
	li %r12, 2789
	stw %r12, 144(%r6)
	li %r12, 540
	stw %r12, 148(%r6)
	li %r12, 1789
	stw %r12, 152(%r6)
	li %r12, 1540
	stw %r12, 156(%r6)
	li %r12, 1847
	stw %r12, 160(%r6)
	li %r12, 1482
	stw %r12, 164(%r6)
	li %r12, 952
	stw %r12, 168(%r6)
	li %r12, 2377
	stw %r12, 172(%r6)
	li %r12, 1461
	stw %r12, 176(%r6)
	li %r12, 1868
	stw %r12, 180(%r6)
	li %r12, 2687
	stw %r12, 184(%r6)
	li %r12, 642
	stw %r12, 188(%r6)
	li %r12, 939
	stw %r12, 192(%r6)
	li %r12, 2390
	stw %r12, 196(%r6)
	li %r12, 2308
	stw %r12, 200(%r6)
	li %r12, 1021
	stw %r12, 204(%r6)
	li %r12, 2437
	stw %r12, 208(%r6)
	li %r12, 892
	stw %r12, 212(%r6)
	li %r12, 2388
	stw %r12, 216(%r6)
	li %r12, 941
	stw %r12, 220(%r6)
	li %r12, 733
	stw %r12, 224(%r6)
	li %r12, 2596
	stw %r12, 228(%r6)
	li %r12, 2337
	stw %r12, 232(%r6)
	li %r12, 992
	stw %r12, 236(%r6)
	li %r12, 268
	stw %r12, 240(%r6)
	li %r12, 3061
	stw %r12, 244(%r6)
	li %r12, 641
	stw %r12, 248(%r6)
	li %r12, 2688
	stw %r12, 252(%r6)
	li %r12, 1584
	stw %r12, 256(%r6)
	li %r12, 1745
	stw %r12, 260(%r6)
	li %r12, 2298
	stw %r12, 264(%r6)
	li %r12, 1031
	stw %r12, 268(%r6)
	li %r12, 2037
	stw %r12, 272(%r6)
	li %r12, 1292
	stw %r12, 276(%r6)
	li %r12, 3220
	stw %r12, 280(%r6)
	li %r12, 109
	stw %r12, 284(%r6)
	li %r12, 375
	stw %r12, 288(%r6)
	li %r12, 2954
	stw %r12, 292(%r6)
	li %r12, 2549
	stw %r12, 296(%r6)
	li %r12, 780
	stw %r12, 300(%r6)
	li %r12, 2090
	stw %r12, 304(%r6)
	li %r12, 1239
	stw %r12, 308(%r6)
	li %r12, 1645
	stw %r12, 312(%r6)
	li %r12, 1684
	stw %r12, 316(%r6)
	li %r12, 1063
	stw %r12, 320(%r6)
	li %r12, 2266
	stw %r12, 324(%r6)
	li %r12, 319
	stw %r12, 328(%r6)
	li %r12, 3010
	stw %r12, 332(%r6)
	li %r12, 2773
	stw %r12, 336(%r6)
	li %r12, 556
	stw %r12, 340(%r6)
	li %r12, 757
	stw %r12, 344(%r6)
	li %r12, 2572
	stw %r12, 348(%r6)
	li %r12, 2099
	stw %r12, 352(%r6)
	li %r12, 1230
	stw %r12, 356(%r6)
	li %r12, 561
	stw %r12, 360(%r6)
	li %r12, 2768
	stw %r12, 364(%r6)
	li %r12, 2466
	stw %r12, 368(%r6)
	li %r12, 863
	stw %r12, 372(%r6)
	li %r12, 2594
	stw %r12, 376(%r6)
	li %r12, 735
	stw %r12, 380(%r6)
	li %r12, 2804
	stw %r12, 384(%r6)
	li %r12, 525
	stw %r12, 388(%r6)
	li %r12, 1092
	stw %r12, 392(%r6)
	li %r12, 2237
	stw %r12, 396(%r6)
	li %r12, 403
	stw %r12, 400(%r6)
	li %r12, 2926
	stw %r12, 404(%r6)
	li %r12, 1026
	stw %r12, 408(%r6)
	li %r12, 2303
	stw %r12, 412(%r6)
	li %r12, 1143
	stw %r12, 416(%r6)
	li %r12, 2186
	stw %r12, 420(%r6)
	li %r12, 2150
	stw %r12, 424(%r6)
	li %r12, 1179
	stw %r12, 428(%r6)
	li %r12, 2775
	stw %r12, 432(%r6)
	li %r12, 554
	stw %r12, 436(%r6)
	li %r12, 886
	stw %r12, 440(%r6)
	li %r12, 2443
	stw %r12, 444(%r6)
	li %r12, 1722
	stw %r12, 448(%r6)
	li %r12, 1607
	stw %r12, 452(%r6)
	li %r12, 1212
	stw %r12, 456(%r6)
	li %r12, 2117
	stw %r12, 460(%r6)
	li %r12, 1874
	stw %r12, 464(%r6)
	li %r12, 1455
	stw %r12, 468(%r6)
	li %r12, 1029
	stw %r12, 472(%r6)
	li %r12, 2300
	stw %r12, 476(%r6)
	li %r12, 2110
	stw %r12, 480(%r6)
	li %r12, 1219
	stw %r12, 484(%r6)
	li %r12, 2935
	stw %r12, 488(%r6)
	li %r12, 394
	stw %r12, 492(%r6)
	li %r12, 885
	stw %r12, 496(%r6)
	li %r12, 2444
	stw %r12, 500(%r6)
	li %r12, 2154
	stw %r12, 504(%r6)
	li %r12, 1175
	stw %r12, 508(%r6)
	vspltisw %v14, 0
	lis %r11, 0
	ori %r11, %r11, 3329
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 0
	ori %r11, %r11, 3329
	lis %r12, 0
	ori %r12, %r12, 3329
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 0
	ori %r12, %r12, 3329
	mtvsrd 32, %r11
	mtvsrd 47, %r12
	vsldoi %v0, %v14, %v0, 8
	vsldoi %v0, %v0, %v15, 8
	lis %r11, 1
	ori %r11, %r11, 515
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 4113
	ori %r11, %r11, 4627
	lis %r12, 2057
	ori %r12, %r12, 2571
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 6169
	ori %r12, %r12, 6683
	mtvsrd 33, %r11
	mtvsrd 47, %r12
	vsldoi %v1, %v14, %v1, 8
	vsldoi %v1, %v1, %v15, 8
	lis %r11, 19
	ori %r11, %r11, 44983
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 19
	ori %r11, %r11, 44983
	lis %r12, 19
	ori %r12, %r12, 44983
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 19
	ori %r12, %r12, 44983
	mtvsrd 34, %r11
	mtvsrd 47, %r12
	vsldoi %v2, %v14, %v2, 8
	vsldoi %v2, %v2, %v15, 8
	lis %r11, 3085
	ori %r11, %r11, 3599
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 1029
	ori %r11, %r11, 1543
	lis %r12, 7197
	ori %r12, %r12, 7711
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 5141
	ori %r12, %r12, 5655
	mtvsrd 35, %r11
	mtvsrd 47, %r12
	vsldoi %v3, %v14, %v3, 8
	vsldoi %v3, %v3, %v15, 8
	lis %r11, 2057
	ori %r11, %r11, 2571
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 1
	ori %r11, %r11, 515
	lis %r12, 6169
	ori %r12, %r12, 6683
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 4113
	ori %r12, %r12, 4627
	mtvsrd 36, %r11
	mtvsrd 47, %r12
	vsldoi %v4, %v14, %v4, 8
	vsldoi %v4, %v4, %v15, 8
	lis %r11, 5141
	ori %r11, %r11, 5655
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 1029
	ori %r11, %r11, 1543
	lis %r12, 4113
	ori %r12, %r12, 4627
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 1
	ori %r12, %r12, 515
	mtvsrd 37, %r11
	mtvsrd 47, %r12
	vsldoi %v5, %v14, %v5, 8
	vsldoi %v5, %v5, %v15, 8
	lis %r11, 7197
	ori %r11, %r11, 7711
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 3085
	ori %r11, %r11, 3599
	lis %r12, 6169
	ori %r12, %r12, 6683
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 2057
	ori %r12, %r12, 2571
	mtvsrd 38, %r11
	mtvsrd 47, %r12
	vsldoi %v6, %v14, %v6, 8
	vsldoi %v6, %v6, %v15, 8
	li %r7, 0
	li %r8, 16
	li %r9, 0
	li %r10, 32
20:
	lxvd2x 39, %r4, %r7
	lxvd2x 40, %r4, %r8
	lxvd2x 41, %r5, %r7
	lxvd2x 42, %r5, %r8
	lxvd2x 43, %r6, %r9
	vperm %v12, %v7, %v8, %v3
	vperm %v13, %v7, %v8, %v4
	vperm %v7, %v9, %v10, %v3
	vperm %v8, %v9, %v10, %v4
	lxvd2x 41, %r3, %r7
	lxvd2x 42, %r3, %r8
	vperm %v14, %v9, %v10, %v3
	vperm %v15, %v9, %v10, %v4
	vmuluwm %v9, %v12, %v8
	vmuluwm %v10, %v13, %v7
	vadduwm %v9, %v9, %v10
	vadduwm %v9, %v9, %v15
	vmuleuw %v10, %v9, %v2
	vmulouw %v15, %v9, %v2
	vperm %v10, %v10, %v15, %v1
	vmuluwm %v10, %v10, %v0
	vsubuwm %v9, %v9, %v10
	vsubuwm %v10, %v9, %v0
	vminuw %v9, %v9, %v10
	vmuluwm %v10, %v13, %v8
	vmuleuw %v15, %v10, %v2
	vmulouw %v13, %v10, %v2
	vperm %v15, %v15, %v13, %v1
	vmuluwm %v15, %v15, %v0
	vsubuwm %v10, %v10, %v15
	vmuluwm %v10, %v10, %v11
	vmuluwm %v15, %v12, %v7
	vadduwm %v10, %v10, %v15
	vadduwm %v10, %v10, %v14
	vmuleuw %v15, %v10, %v2
	vmulouw %v14, %v10, %v2
	vperm %v15, %v15, %v14, %v1
	vmuluwm %v15, %v15, %v0
	vsubuwm %v10, %v10, %v15
	vsubuwm %v15, %v10, %v0
	vminuw %v10, %v10, %v15
	vperm %v11, %v10, %v9, %v5
	vperm %v12, %v10, %v9, %v6
	stxvd2x 43, %r3, %r7
	stxvd2x 44, %r3, %r8
	addi %r7, %r7, 32
	addi %r8, %r8, 32
	addi %r9, %r9, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 20b
	blr
	.p2align 6
