// The functions of `src/ec_brainpoolp224r1_compressed.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp224r1_compress_public_key:
	.option push
	.option arch, +m, +c
	sd s0, 0(a2)
	sd s1, 8(a2)
	sd s2, 16(a2)
	sd ra, 24(a2)
	sd s3, 32(a2)
	addi s0, a2, 0
	addi s3, a2, 0
	addi s2, a0, 0
	addi a4, a1, 1
	addi a3, s0, 1120
	call {vg_ec_load_be28}
	addi a4, a1, 29
	addi a3, s0, 1216
	call {vg_ec_load_be28}
	lbu t0, 0(a1)
	xori t0, t0, 4
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	sd a7, 1472(s0)
	lui t0, 621993
	addiw t0, t0, -1547
	slli t0, t0, 32
	lui t1, 519308
	addiw t1, t1, 255
	add t0, t0, t1
	sd t0, 64(s0)
	lui t0, 482589
	addiw t0, t0, 1928
	slli t0, t0, 32
	lui t1, 723440
	addiw t1, t1, 1879
	add t0, t0, t1
	sd t0, 72(s0)
	lui t0, 156726
	addiw t0, t0, 1670
	slli t0, t0, 32
	lui t1, 172419
	addiw t1, t1, 37
	add t0, t0, t1
	sd t0, 80(s0)
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 883731
	addiw t1, t1, 1194
	add t0, t0, t1
	sd t0, 88(s0)
	lui t0, 450028
	addiw t0, t0, -860
	slli t0, t0, 32
	lui t1, 678521
	addiw t1, t1, 927
	add t0, t0, t1
	sd t0, 96(s0)
	lui t0, 482576
	addiw t0, t0, -1127
	slli t0, t0, 32
	lui t1, 856428
	addiw t1, t1, -949
	add t0, t0, t1
	sd t0, 104(s0)
	lui t0, 156726
	addiw t0, t0, 1670
	slli t0, t0, 32
	lui t1, 172419
	addiw t1, t1, 37
	add t0, t0, t1
	sd t0, 112(s0)
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 883731
	addiw t1, t1, 1194
	add t0, t0, t1
	sd t0, 120(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 160(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 168(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 176(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 184(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	sd t0, 192(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 200(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 208(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 216(s0)
	lui t0, 878632
	addiw t0, t0, -1954
	slli t0, t0, 32
	lui t1, 133974
	addiw t1, t1, 759
	add t0, t0, t1
	sd t0, 224(s0)
	lui t0, 691844
	addiw t0, t0, 655
	slli t0, t0, 32
	lui t1, 379888
	addiw t1, t1, 905
	add t0, t0, t1
	sd t0, 232(s0)
	lui t0, 115707
	addiw t0, t0, 580
	slli t0, t0, 32
	lui t1, 505207
	addiw t1, t1, -779
	add t0, t0, t1
	sd t0, 240(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 496480
	addiw t1, t1, 1553
	add t0, t0, t1
	sd t0, 248(s0)
	lui t0, 148564
	addiw t0, t0, -1965
	slli t0, t0, 32
	lui t1, 339203
	addiw t1, t1, -1410
	add t0, t0, t1
	sd t0, 256(s0)
	lui t0, 79905
	addiw t0, t0, 241
	slli t0, t0, 32
	lui t1, 493623
	addiw t1, t1, -1163
	add t0, t0, t1
	sd t0, 264(s0)
	lui t0, 281784
	addiw t0, t0, -1992
	slli t0, t0, 32
	lui t1, 803709
	addiw t1, t1, 871
	add t0, t0, t1
	sd t0, 272(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 306362
	addiw t1, t1, 286
	add t0, t0, t1
	sd t0, 280(s0)
	lui t0, 410406
	addiw t0, t0, -406
	slli t0, t0, 32
	lui t1, 393337
	addiw t1, t1, -367
	add t0, t0, t1
	sd t0, 288(s0)
	lui t0, 478083
	addiw t0, t0, -35
	slli t0, t0, 32
	lui t1, 910537
	addiw t1, t1, -966
	add t0, t0, t1
	sd t0, 296(s0)
	lui t0, 753441
	addiw t0, t0, -1619
	slli t0, t0, 32
	lui t1, 267027
	addiw t1, t1, 1972
	add t0, t0, t1
	sd t0, 304(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 106203
	addiw t1, t1, -216
	add t0, t0, t1
	sd t0, 312(s0)
	lui t0, 497983
	addiw t0, t0, -1423
	slli t0, t0, 32
	lui t1, 437546
	addiw t1, t1, -741
	add t0, t0, t1
	sd t0, 320(s0)
	lui t0, 316418
	addiw t0, t0, 266
	slli t0, t0, 32
	lui t1, 850343
	addiw t1, t1, 1089
	add t0, t0, t1
	sd t0, 328(s0)
	lui t0, 384454
	addiw t0, t0, 851
	slli t0, t0, 32
	lui t1, 781270
	addiw t1, t1, 847
	add t0, t0, t1
	sd t0, 336(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 8477
	addiw t1, t1, -1320
	add t0, t0, t1
	sd t0, 344(s0)
	lui t0, 806519
	addiw t0, t0, -895
	slli t0, t0, 32
	lui t1, 584023
	addiw t1, t1, -431
	add t0, t0, t1
	sd t0, 352(s0)
	lui t0, 586723
	addiw t0, t0, -1066
	slli t0, t0, 32
	lui t1, 1020987
	addiw t1, t1, 865
	add t0, t0, t1
	sd t0, 360(s0)
	lui t0, 830592
	addiw t0, t0, -1043
	slli t0, t0, 32
	lui t1, 1022098
	addiw t1, t1, -1542
	add t0, t0, t1
	sd t0, 368(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 165303
	addiw t1, t1, -413
	add t0, t0, t1
	sd t0, 376(s0)
	lui t0, 621993
	addiw t0, t0, -1547
	slli t0, t0, 32
	lui t1, 519308
	addiw t1, t1, 253
	add t0, t0, t1
	sd t0, 448(s0)
	lui t0, 482589
	addiw t0, t0, 1928
	slli t0, t0, 32
	lui t1, 723440
	addiw t1, t1, 1879
	add t0, t0, t1
	sd t0, 456(s0)
	lui t0, 156726
	addiw t0, t0, 1670
	slli t0, t0, 32
	lui t1, 172419
	addiw t1, t1, 37
	add t0, t0, t1
	sd t0, 464(s0)
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 883731
	addiw t1, t1, 1194
	add t0, t0, t1
	sd t0, 472(s0)
	lui t0, 245693
	addiw t0, t0, -1601
	slli t0, t0, 32
	lui t1, 439254
	addiw t1, t1, -1793
	add t0, t0, t1
	sd t0, 1312(s0)
	lui t0, 487327
	addiw t0, t0, -441
	slli t0, t0, 32
	lui t1, 1009949
	addiw t1, t1, 261
	add t0, t0, t1
	sd t0, 1320(s0)
	lui t0, 518741
	addiw t0, t0, 1916
	slli t0, t0, 32
	lui t1, 491069
	addiw t1, t1, 2020
	add t0, t0, t1
	sd t0, 1328(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 177108
	addiw t1, t1, 221
	add t0, t0, t1
	sd t0, 1336(s0)
	lui t0, 693658
	addiw t0, t0, 715
	slli t0, t0, 32
	lui t1, 653740
	addiw t1, t1, 1328
	add t0, t0, t1
	sd t0, 1344(s0)
	lui t0, 1019275
	addiw t0, t0, -734
	slli t0, t0, 32
	lui t1, 544659
	addiw t1, t1, 304
	add t0, t0, t1
	sd t0, 1352(s0)
	lui t0, 303389
	addiw t0, t0, 17
	slli t0, t0, 32
	lui t1, 146482
	addiw t1, t1, 669
	add t0, t0, t1
	sd t0, 1360(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 329978
	addiw t1, t1, 326
	add t0, t0, t1
	sd t0, 1368(s0)
	addi a0, s0, 0
	call {vg_brainpoolp224r1_check_point}
	addi s0, s3, 0
	ld a7, 1472(s0)
	ld t0, 1216(s0)
	andi t0, t0, 1
	addi t0, t0, 2
	and t0, t0, a7
	sb t0, 0(s2)
	addi a4, s2, 1
	addi a3, s0, 1120
	call {vg_ec_store_be28}
	ld a0, 1472(s0)
	andi a0, a0, 1
	ld ra, 24(s0)
	ld s2, 16(s0)
	ld s1, 8(s0)
	ld s3, 32(s0)
	ld s0, 0(s0)
	addi t0, zero, 0
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ret
	.p2align 6
	.option pop

vg_ec_brainpoolp224r1_decompress_public_key:
	.option push
	.option arch, +m, +c
	sd s0, 0(a2)
	sd s1, 8(a2)
	sd s2, 16(a2)
	sd ra, 24(a2)
	sd s3, 32(a2)
	addi s0, a2, 0
	addi s3, a2, 0
	addi s2, a0, 0
	addi a4, a1, 1
	addi a3, s0, 1120
	call {vg_ec_load_be28}
	lbu t0, 0(a1)
	andi t0, t0, 1
	sd t0, 384(s0)
	lbu t0, 0(a1)
	xori t0, t0, 2
	srli t0, t0, 1
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	sd a7, 1472(s0)
	call {vg_brainpoolp224r1_consts}
	lui t0, 941930
	addiw t0, t0, 637
	slli t0, t0, 32
	lui t1, 391971
	addiw t1, t1, 64
	add t0, t0, t1
	sd t0, 416(s0)
	lui t0, 382791
	addiw t0, t0, 1506
	slli t0, t0, 32
	lui t1, 967292
	addiw t1, t1, 469
	add t0, t0, t1
	sd t0, 424(s0)
	lui t0, 563470
	addiw t0, t0, -1630
	slli t0, t0, 32
	lui t1, 567393
	addiw t1, t1, -1015
	add t0, t0, t1
	sd t0, 432(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 220933
	addiw t1, t1, -726
	add t0, t0, t1
	sd t0, 440(s0)
	addi t5, zero, 0
	ld t3, 1120(s0)
	ld t4, 64(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1128(s0)
	ld t4, 72(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1136(s0)
	ld t4, 80(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1144(s0)
	ld t4, 88(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t6, zero, 0
	sub a7, t6, t5
	ld t0, 1472(s0)
	and t0, t0, a7
	sd t0, 1472(s0)
	addi a0, s0, 0
	addi a1, zero, 1152
	addi a2, zero, 1120
	addi a3, zero, 1312
	call {vg_brainpoolp224r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 1152
	addi a3, zero, 1152
	call {vg_brainpoolp224r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 800
	addi a3, zero, 1152
	call {vg_brainpoolp224r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 256
	addi a3, zero, 1152
	call {vg_brainpoolp224r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp224r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 800
	addi a3, zero, 1344
	call {vg_brainpoolp224r1_add_mod_p}
	ld t0, 224(s0)
	sd t0, 992(s0)
	ld t0, 232(s0)
	sd t0, 1000(s0)
	ld t0, 240(s0)
	sd t0, 1008(s0)
	ld t0, 248(s0)
	sd t0, 1016(s0)
	addi s1, zero, 256
20:
	addi s1, s1, -1
	addi a0, s0, 0
	addi a1, zero, 992
	addi a2, zero, 992
	addi a3, zero, 992
	call {vg_brainpoolp224r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 800
	addi a3, zero, 992
	call {vg_brainpoolp224r1_mul_mod_p}
	srli t0, s1, 6
	slli t0, t0, 3
	add t0, t0, s0
	ld t1, 416(t0)
	srl t1, t1, s1
	andi t1, t1, 1
	addi t2, zero, 0
	sub a7, t2, t1
	ld t0, 992(s0)
	ld t1, 1024(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 992(s0)
	ld t0, 1000(s0)
	ld t1, 1032(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1000(s0)
	ld t0, 1008(s0)
	ld t1, 1040(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1008(s0)
	ld t0, 1016(s0)
	ld t1, 1048(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1016(s0)
	bnez s1, 20b
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 992
	addi a3, zero, 992
	call {vg_brainpoolp224r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 864
	addi a3, zero, 800
	call {vg_brainpoolp224r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 672
	addi a2, zero, 992
	addi a3, zero, 192
	call {vg_brainpoolp224r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 160
	addi a3, zero, 672
	call {vg_brainpoolp224r1_sub_mod_p}
	addi t3, zero, 0
	ld t4, 896(s0)
	or t3, t3, t4
	ld t4, 904(s0)
	or t3, t3, t4
	ld t4, 912(s0)
	or t3, t3, t4
	ld t4, 920(s0)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 1472(s0)
	and t0, t0, a7
	sd t0, 1472(s0)
	ld t0, 672(s0)
	ld t1, 384(s0)
	xor t0, t0, t1
	andi t0, t0, 1
	addi t1, zero, 0
	sub a7, t1, t0
	ld t0, 672(s0)
	ld t1, 704(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 736(s0)
	ld t0, 680(s0)
	ld t1, 712(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 744(s0)
	ld t0, 688(s0)
	ld t1, 720(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 752(s0)
	ld t0, 696(s0)
	ld t1, 728(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 760(s0)
	ld t0, 736(s0)
	ld t1, 384(s0)
	xor t0, t0, t1
	andi t0, t0, 1
	addi a7, t0, -1
	ld t0, 1472(s0)
	and t0, t0, a7
	sd t0, 1472(s0)
	ld a7, 1472(s0)
	addi t0, zero, 4
	and t0, t0, a7
	sb t0, 0(s2)
	addi a4, s2, 1
	addi a3, s0, 1120
	call {vg_ec_store_be28}
	addi a4, s2, 29
	addi a3, s0, 736
	call {vg_ec_store_be28}
	ld a0, 1472(s0)
	andi a0, a0, 1
	ld ra, 24(s0)
	ld s2, 16(s0)
	ld s1, 8(s0)
	ld s3, 32(s0)
	ld s0, 0(s0)
	addi t0, zero, 0
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ret
	.p2align 6
	.option pop
