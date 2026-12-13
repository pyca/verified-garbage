// The functions of `src/internal/vg_ecdsa_brainpoolp224r1_sign_k.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp224r1_sign_k:
	.option push
	.option arch, +m, +c
	sd s0, 0(a4)
	sd s1, 8(a4)
	sd s2, 16(a4)
	sd ra, 24(a4)
	sd s3, 32(a4)
	addi s0, a4, 0
	addi s3, a4, 0
	addi s2, a0, 0
	addi t0, zero, 0
	slli t0, t0, 8
	lbu t1, 0(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 1(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 2(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 3(a3)
	or t0, t0, t1
	sd t0, 1080(s0)
	lbu t0, 4(a3)
	slli t0, t0, 8
	lbu t1, 5(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 6(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 7(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 8(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 9(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 10(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 11(a3)
	or t0, t0, t1
	sd t0, 1072(s0)
	lbu t0, 12(a3)
	slli t0, t0, 8
	lbu t1, 13(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 14(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 15(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 16(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 17(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 18(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 19(a3)
	or t0, t0, t1
	sd t0, 1064(s0)
	lbu t0, 20(a3)
	slli t0, t0, 8
	lbu t1, 21(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 22(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 23(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 24(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 25(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 26(a3)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 27(a3)
	or t0, t0, t1
	sd t0, 1056(s0)
	addi t0, zero, 0
	slli t0, t0, 8
	lbu t1, 0(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 1(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 2(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 3(a1)
	or t0, t0, t1
	sd t0, 1144(s0)
	lbu t0, 4(a1)
	slli t0, t0, 8
	lbu t1, 5(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 6(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 7(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 8(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 9(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 10(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 11(a1)
	or t0, t0, t1
	sd t0, 1136(s0)
	lbu t0, 12(a1)
	slli t0, t0, 8
	lbu t1, 13(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 14(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 15(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 16(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 17(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 18(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 19(a1)
	or t0, t0, t1
	sd t0, 1128(s0)
	lbu t0, 20(a1)
	slli t0, t0, 8
	lbu t1, 21(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 22(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 23(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 24(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 25(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 26(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 27(a1)
	or t0, t0, t1
	sd t0, 1120(s0)
	addi t0, zero, 0
	slli t0, t0, 8
	lbu t1, 0(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 1(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 2(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 3(a2)
	or t0, t0, t1
	sd t0, 1176(s0)
	lbu t0, 4(a2)
	slli t0, t0, 8
	lbu t1, 5(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 6(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 7(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 8(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 9(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 10(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 11(a2)
	or t0, t0, t1
	sd t0, 1168(s0)
	lbu t0, 12(a2)
	slli t0, t0, 8
	lbu t1, 13(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 14(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 15(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 16(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 17(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 18(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 19(a2)
	or t0, t0, t1
	sd t0, 1160(s0)
	lbu t0, 20(a2)
	slli t0, t0, 8
	lbu t1, 21(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 22(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 23(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 24(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 25(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 26(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 27(a2)
	or t0, t0, t1
	sd t0, 1152(s0)
	addi t0, zero, 0
	addi t0, t0, -1
	sd t0, 1472(s0)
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
	lui t0, 998759
	addiw t0, t0, 1542
	slli t0, t0, 32
	lui t1, 920967
	addiw t1, t1, -1207
	add t0, t0, t1
	sd t0, 1184(s0)
	lui t0, 986945
	addiw t0, t0, -1528
	slli t0, t0, 32
	lui t1, 764823
	addiw t1, t1, -1247
	add t0, t0, t1
	sd t0, 1192(s0)
	lui t0, 738689
	addiw t0, t0, 808
	slli t0, t0, 32
	lui t1, 668983
	addiw t1, t1, 481
	add t0, t0, t1
	sd t0, 1200(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 336720
	addiw t1, t1, -489
	add t0, t0, t1
	sd t0, 1208(s0)
	lui t0, 735434
	addiw t0, t0, -1358
	slli t0, t0, 32
	lui t1, 114025
	addiw t1, t1, -1385
	add t0, t0, t1
	sd t0, 1216(s0)
	lui t0, 896643
	addiw t0, t0, 173
	slli t0, t0, 32
	lui t1, 183971
	addiw t1, t1, 1595
	add t0, t0, t1
	sd t0, 1224(s0)
	lui t0, 115707
	addiw t0, t0, 580
	slli t0, t0, 32
	lui t1, 505223
	addiw t1, t1, 490
	add t0, t0, t1
	sd t0, 1232(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 496480
	addiw t1, t1, 1553
	add t0, t0, t1
	sd t0, 1240(s0)
	lui t0, 450028
	addiw t0, t0, -860
	slli t0, t0, 32
	lui t1, 678521
	addiw t1, t1, 925
	add t0, t0, t1
	sd t0, 1248(s0)
	lui t0, 482576
	addiw t0, t0, -1127
	slli t0, t0, 32
	lui t1, 856428
	addiw t1, t1, -949
	add t0, t0, t1
	sd t0, 1256(s0)
	lui t0, 156726
	addiw t0, t0, 1670
	slli t0, t0, 32
	lui t1, 172419
	addiw t1, t1, 37
	add t0, t0, t1
	sd t0, 1264(s0)
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 883731
	addiw t1, t1, 1194
	add t0, t0, t1
	sd t0, 1272(s0)
	addi t5, zero, 0
	ld t3, 1120(s0)
	ld t4, 96(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1128(s0)
	ld t4, 104(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1136(s0)
	ld t4, 112(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1144(s0)
	ld t4, 120(s0)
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
	addi t3, zero, 0
	ld t4, 1120(s0)
	or t3, t3, t4
	ld t4, 1128(s0)
	or t3, t3, t4
	ld t4, 1136(s0)
	or t3, t3, t4
	ld t4, 1144(s0)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	ld t0, 1472(s0)
	and t0, t0, a7
	sd t0, 1472(s0)
	ld t0, 320(s0)
	sd t0, 512(s0)
	ld t0, 328(s0)
	sd t0, 520(s0)
	ld t0, 336(s0)
	sd t0, 528(s0)
	ld t0, 344(s0)
	sd t0, 536(s0)
	ld t0, 352(s0)
	sd t0, 544(s0)
	ld t0, 360(s0)
	sd t0, 552(s0)
	ld t0, 368(s0)
	sd t0, 560(s0)
	ld t0, 376(s0)
	sd t0, 568(s0)
	addi t5, zero, 0
	ld t3, 1056(s0)
	ld t4, 96(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1064(s0)
	ld t4, 104(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1072(s0)
	ld t4, 112(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1080(s0)
	ld t4, 120(s0)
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
	addi t3, zero, 0
	ld t4, 1056(s0)
	or t3, t3, t4
	ld t4, 1064(s0)
	or t3, t3, t4
	ld t4, 1072(s0)
	or t3, t3, t4
	ld t4, 1080(s0)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	ld t0, 1472(s0)
	and t0, t0, a7
	sd t0, 1472(s0)
	addi a0, s0, 0
	call {vg_brainpoolp224r1_mul_g}
	addi s0, s3, 0
	call {vg_brainpoolp224r1_inv_mod_p}
	addi a0, s0, 0
	addi a1, zero, 608
	addi a2, zero, 512
	addi a3, zero, 992
	call {vg_brainpoolp224r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 640
	addi a2, zero, 608
	addi a3, zero, 192
	call {vg_brainpoolp224r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 672
	addi a2, zero, 640
	addi a3, zero, 160
	call {vg_brainpoolp224r1_add_mod_n}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 1056
	addi a3, zero, 1184
	call {vg_brainpoolp224r1_mul_mod_n}
	call {vg_brainpoolp224r1_inv_mod_n}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 1152
	addi a3, zero, 1184
	call {vg_brainpoolp224r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 672
	addi a3, zero, 1184
	call {vg_brainpoolp224r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 1120
	addi a3, zero, 1184
	call {vg_brainpoolp224r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp224r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 736
	addi a3, zero, 832
	call {vg_brainpoolp224r1_add_mod_n}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 992
	addi a3, zero, 864
	call {vg_brainpoolp224r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 896
	addi a3, zero, 192
	call {vg_brainpoolp224r1_mul_mod_n}
	addi t3, zero, 0
	ld t4, 672(s0)
	or t3, t3, t4
	ld t4, 680(s0)
	or t3, t3, t4
	ld t4, 688(s0)
	or t3, t3, t4
	ld t4, 696(s0)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	ld t0, 1472(s0)
	and t0, t0, a7
	sd t0, 1472(s0)
	addi t3, zero, 0
	ld t4, 928(s0)
	or t3, t3, t4
	ld t4, 936(s0)
	or t3, t3, t4
	ld t4, 944(s0)
	or t3, t3, t4
	ld t4, 952(s0)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	ld t0, 1472(s0)
	and t0, t0, a7
	sd t0, 1472(s0)
	ld a7, 1472(s0)
	ld t0, 696(s0)
	and t0, t0, a7
	srli t1, t0, 24
	sb t1, 0(s2)
	srli t1, t0, 16
	sb t1, 1(s2)
	srli t1, t0, 8
	sb t1, 2(s2)
	srli t1, t0, 0
	sb t1, 3(s2)
	ld t0, 688(s0)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 4(s2)
	srli t1, t0, 48
	sb t1, 5(s2)
	srli t1, t0, 40
	sb t1, 6(s2)
	srli t1, t0, 32
	sb t1, 7(s2)
	srli t1, t0, 24
	sb t1, 8(s2)
	srli t1, t0, 16
	sb t1, 9(s2)
	srli t1, t0, 8
	sb t1, 10(s2)
	srli t1, t0, 0
	sb t1, 11(s2)
	ld t0, 680(s0)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 12(s2)
	srli t1, t0, 48
	sb t1, 13(s2)
	srli t1, t0, 40
	sb t1, 14(s2)
	srli t1, t0, 32
	sb t1, 15(s2)
	srli t1, t0, 24
	sb t1, 16(s2)
	srli t1, t0, 16
	sb t1, 17(s2)
	srli t1, t0, 8
	sb t1, 18(s2)
	srli t1, t0, 0
	sb t1, 19(s2)
	ld t0, 672(s0)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 20(s2)
	srli t1, t0, 48
	sb t1, 21(s2)
	srli t1, t0, 40
	sb t1, 22(s2)
	srli t1, t0, 32
	sb t1, 23(s2)
	srli t1, t0, 24
	sb t1, 24(s2)
	srli t1, t0, 16
	sb t1, 25(s2)
	srli t1, t0, 8
	sb t1, 26(s2)
	srli t1, t0, 0
	sb t1, 27(s2)
	ld t0, 952(s0)
	and t0, t0, a7
	srli t1, t0, 24
	sb t1, 28(s2)
	srli t1, t0, 16
	sb t1, 29(s2)
	srli t1, t0, 8
	sb t1, 30(s2)
	srli t1, t0, 0
	sb t1, 31(s2)
	ld t0, 944(s0)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 32(s2)
	srli t1, t0, 48
	sb t1, 33(s2)
	srli t1, t0, 40
	sb t1, 34(s2)
	srli t1, t0, 32
	sb t1, 35(s2)
	srli t1, t0, 24
	sb t1, 36(s2)
	srli t1, t0, 16
	sb t1, 37(s2)
	srli t1, t0, 8
	sb t1, 38(s2)
	srli t1, t0, 0
	sb t1, 39(s2)
	ld t0, 936(s0)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 40(s2)
	srli t1, t0, 48
	sb t1, 41(s2)
	srli t1, t0, 40
	sb t1, 42(s2)
	srli t1, t0, 32
	sb t1, 43(s2)
	srli t1, t0, 24
	sb t1, 44(s2)
	srli t1, t0, 16
	sb t1, 45(s2)
	srli t1, t0, 8
	sb t1, 46(s2)
	srli t1, t0, 0
	sb t1, 47(s2)
	ld t0, 928(s0)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 48(s2)
	srli t1, t0, 48
	sb t1, 49(s2)
	srli t1, t0, 40
	sb t1, 50(s2)
	srli t1, t0, 32
	sb t1, 51(s2)
	srli t1, t0, 24
	sb t1, 52(s2)
	srli t1, t0, 16
	sb t1, 53(s2)
	srli t1, t0, 8
	sb t1, 54(s2)
	srli t1, t0, 0
	sb t1, 55(s2)
	ld a0, 1472(s0)
	andi a0, a0, 1
	ld ra, 24(s0)
	ld s2, 16(s0)
	ld s1, 8(s0)
	ld s3, 32(s0)
	ld s0, 0(s0)
	ret
	.p2align 6
	.option pop
