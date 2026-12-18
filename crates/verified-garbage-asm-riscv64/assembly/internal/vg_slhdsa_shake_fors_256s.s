// The functions of `src/internal/vg_slhdsa_shake_fors_256s.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_fors_256s:
	.option push
	.option arch, +m, +c
	sd s2, 256(a0)
	sd s3, 264(a0)
	sd s4, 272(a0)
	sd s5, 280(a0)
	sd s6, 288(a0)
	sd s7, 296(a0)
	sd s8, 304(a0)
	sd s9, 312(a0)
	sd ra, 320(a0)
	addi s2, a0, 0
	addi s6, a1, 0
	addi s3, a2, 0
	lbu t0, 768(s2)
	slli t0, t0, 16
	lbu t2, 769(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 770(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1536(s2)
	lbu t0, 769(s2)
	slli t0, t0, 16
	lbu t2, 770(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 771(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1544(s2)
	lbu t0, 771(s2)
	slli t0, t0, 16
	lbu t2, 772(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 773(s2)
	or t0, t0, t2
	srli t0, t0, 6
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1552(s2)
	lbu t0, 773(s2)
	slli t0, t0, 16
	lbu t2, 774(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 775(s2)
	or t0, t0, t2
	srli t0, t0, 8
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1560(s2)
	lbu t0, 775(s2)
	slli t0, t0, 16
	lbu t2, 776(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 777(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1568(s2)
	lbu t0, 776(s2)
	slli t0, t0, 16
	lbu t2, 777(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 778(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1576(s2)
	lbu t0, 778(s2)
	slli t0, t0, 16
	lbu t2, 779(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 780(s2)
	or t0, t0, t2
	srli t0, t0, 6
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1584(s2)
	lbu t0, 780(s2)
	slli t0, t0, 16
	lbu t2, 781(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 782(s2)
	or t0, t0, t2
	srli t0, t0, 8
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1592(s2)
	lbu t0, 782(s2)
	slli t0, t0, 16
	lbu t2, 783(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 784(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1600(s2)
	lbu t0, 783(s2)
	slli t0, t0, 16
	lbu t2, 784(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 785(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1608(s2)
	lbu t0, 785(s2)
	slli t0, t0, 16
	lbu t2, 786(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 787(s2)
	or t0, t0, t2
	srli t0, t0, 6
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1616(s2)
	lbu t0, 787(s2)
	slli t0, t0, 16
	lbu t2, 788(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 789(s2)
	or t0, t0, t2
	srli t0, t0, 8
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1624(s2)
	lbu t0, 789(s2)
	slli t0, t0, 16
	lbu t2, 790(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 791(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1632(s2)
	lbu t0, 790(s2)
	slli t0, t0, 16
	lbu t2, 791(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 792(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1640(s2)
	lbu t0, 792(s2)
	slli t0, t0, 16
	lbu t2, 793(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 794(s2)
	or t0, t0, t2
	srli t0, t0, 6
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1648(s2)
	lbu t0, 794(s2)
	slli t0, t0, 16
	lbu t2, 795(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 796(s2)
	or t0, t0, t2
	srli t0, t0, 8
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1656(s2)
	lbu t0, 796(s2)
	slli t0, t0, 16
	lbu t2, 797(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 798(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1664(s2)
	lbu t0, 797(s2)
	slli t0, t0, 16
	lbu t2, 798(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 799(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1672(s2)
	lbu t0, 799(s2)
	slli t0, t0, 16
	lbu t2, 800(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 801(s2)
	or t0, t0, t2
	srli t0, t0, 6
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1680(s2)
	lbu t0, 801(s2)
	slli t0, t0, 16
	lbu t2, 802(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 803(s2)
	or t0, t0, t2
	srli t0, t0, 8
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1688(s2)
	lbu t0, 803(s2)
	slli t0, t0, 16
	lbu t2, 804(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 805(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1696(s2)
	lbu t0, 804(s2)
	slli t0, t0, 16
	lbu t2, 805(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 806(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1704(s2)
	addi s5, zero, 0
	addi s9, zero, 0
20:
	slli t0, s5, 3
	add t0, t0, s2
	ld s4, 1536(t0)
	addi a5, zero, 0
	sb a5, 0(s6)
	sb a5, 1(s6)
	sb a5, 2(s6)
	sb a5, 3(s6)
	sb a5, 4(s6)
	sb a5, 5(s6)
	sb a5, 6(s6)
	sb a5, 7(s6)
	sb a5, 8(s6)
	sb a5, 9(s6)
	sb a5, 10(s6)
	sb a5, 11(s6)
	sb a5, 12(s6)
	sb a5, 13(s6)
	sb a5, 14(s6)
	sb a5, 15(s6)
	sb a5, 16(s6)
	sb a5, 17(s6)
	sb a5, 18(s6)
	sb a5, 19(s6)
	sb a5, 20(s6)
	sb a5, 21(s6)
	sb a5, 22(s6)
	sb a5, 23(s6)
	sb a5, 24(s6)
	sb a5, 25(s6)
	sb a5, 26(s6)
	sb a5, 27(s6)
	sb a5, 28(s6)
	sb a5, 29(s6)
	sb a5, 30(s6)
	sb a5, 31(s6)
	sb a5, 32(s6)
	sb a5, 33(s6)
	sb a5, 34(s6)
	sb a5, 35(s6)
	sb a5, 36(s6)
	sb a5, 37(s6)
	sb a5, 38(s6)
	sb a5, 39(s6)
	sb a5, 40(s6)
	sb a5, 41(s6)
	sb a5, 42(s6)
	sb a5, 43(s6)
	sb a5, 44(s6)
	sb a5, 45(s6)
	sb a5, 46(s6)
	sb a5, 47(s6)
	sb a5, 48(s6)
	sb a5, 49(s6)
	sb a5, 50(s6)
	sb a5, 51(s6)
	sb a5, 52(s6)
	sb a5, 53(s6)
	sb a5, 54(s6)
	sb a5, 55(s6)
	sb a5, 56(s6)
	sb a5, 57(s6)
	sb a5, 58(s6)
	sb a5, 59(s6)
	sb a5, 60(s6)
	sb a5, 61(s6)
	sb a5, 62(s6)
	sb a5, 63(s6)
	sb a5, 64(s6)
	sb a5, 65(s6)
	sb a5, 66(s6)
	sb a5, 67(s6)
	sb a5, 68(s6)
	sb a5, 69(s6)
	sb a5, 70(s6)
	sb a5, 71(s6)
	sb a5, 72(s6)
	sb a5, 73(s6)
	sb a5, 74(s6)
	sb a5, 75(s6)
	sb a5, 76(s6)
	sb a5, 77(s6)
	sb a5, 78(s6)
	sb a5, 79(s6)
	sb a5, 80(s6)
	sb a5, 81(s6)
	sb a5, 82(s6)
	sb a5, 83(s6)
	sb a5, 84(s6)
	sb a5, 85(s6)
	sb a5, 86(s6)
	sb a5, 87(s6)
	sb a5, 88(s6)
	sb a5, 89(s6)
	sb a5, 90(s6)
	sb a5, 91(s6)
	sb a5, 92(s6)
	sb a5, 93(s6)
	sb a5, 94(s6)
	sb a5, 95(s6)
	sb a5, 96(s6)
	sb a5, 97(s6)
	sb a5, 98(s6)
	sb a5, 99(s6)
	sb a5, 100(s6)
	sb a5, 101(s6)
	sb a5, 102(s6)
	sb a5, 103(s6)
	sb a5, 104(s6)
	sb a5, 105(s6)
	sb a5, 106(s6)
	sb a5, 107(s6)
	sb a5, 108(s6)
	sb a5, 109(s6)
	sb a5, 110(s6)
	sb a5, 111(s6)
	sb a5, 112(s6)
	sb a5, 113(s6)
	sb a5, 114(s6)
	sb a5, 115(s6)
	sb a5, 116(s6)
	sb a5, 117(s6)
	sb a5, 118(s6)
	sb a5, 119(s6)
	sb a5, 120(s6)
	sb a5, 121(s6)
	sb a5, 122(s6)
	sb a5, 123(s6)
	sb a5, 124(s6)
	sb a5, 125(s6)
	sb a5, 126(s6)
	sb a5, 127(s6)
	sb a5, 128(s6)
	sb a5, 129(s6)
	sb a5, 130(s6)
	sb a5, 131(s6)
	sb a5, 132(s6)
	sb a5, 133(s6)
	sb a5, 134(s6)
	sb a5, 135(s6)
	sb a5, 136(s6)
	sb a5, 137(s6)
	sb a5, 138(s6)
	sb a5, 139(s6)
	sb a5, 140(s6)
	sb a5, 141(s6)
	sb a5, 142(s6)
	sb a5, 143(s6)
	sb a5, 144(s6)
	sb a5, 145(s6)
	sb a5, 146(s6)
	sb a5, 147(s6)
	sb a5, 148(s6)
	sb a5, 149(s6)
	sb a5, 150(s6)
	sb a5, 151(s6)
	sb a5, 152(s6)
	sb a5, 153(s6)
	sb a5, 154(s6)
	sb a5, 155(s6)
	sb a5, 156(s6)
	sb a5, 157(s6)
	sb a5, 158(s6)
	sb a5, 159(s6)
	sb a5, 160(s6)
	sb a5, 161(s6)
	sb a5, 162(s6)
	sb a5, 163(s6)
	sb a5, 164(s6)
	sb a5, 165(s6)
	sb a5, 166(s6)
	sb a5, 167(s6)
	sb a5, 168(s6)
	sb a5, 169(s6)
	sb a5, 170(s6)
	sb a5, 171(s6)
	sb a5, 172(s6)
	sb a5, 173(s6)
	sb a5, 174(s6)
	sb a5, 175(s6)
	sb a5, 176(s6)
	sb a5, 177(s6)
	sb a5, 178(s6)
	sb a5, 179(s6)
	sb a5, 180(s6)
	sb a5, 181(s6)
	sb a5, 182(s6)
	sb a5, 183(s6)
	sb a5, 184(s6)
	sb a5, 185(s6)
	sb a5, 186(s6)
	sb a5, 187(s6)
	sb a5, 188(s6)
	sb a5, 189(s6)
	sb a5, 190(s6)
	sb a5, 191(s6)
	sb a5, 192(s6)
	sb a5, 193(s6)
	sb a5, 194(s6)
	sb a5, 195(s6)
	sb a5, 196(s6)
	sb a5, 197(s6)
	sb a5, 198(s6)
	sb a5, 199(s6)
	sb a5, 200(s6)
	sb a5, 201(s6)
	sb a5, 202(s6)
	sb a5, 203(s6)
	sb a5, 204(s6)
	sb a5, 205(s6)
	sb a5, 206(s6)
	sb a5, 207(s6)
	sb a5, 208(s6)
	sb a5, 209(s6)
	sb a5, 210(s6)
	sb a5, 211(s6)
	sb a5, 212(s6)
	sb a5, 213(s6)
	sb a5, 214(s6)
	sb a5, 215(s6)
	sb a5, 216(s6)
	sb a5, 217(s6)
	sb a5, 218(s6)
	sb a5, 219(s6)
	sb a5, 220(s6)
	sb a5, 221(s6)
	sb a5, 222(s6)
	sb a5, 223(s6)
	sb a5, 224(s6)
	sb a5, 225(s6)
	sb a5, 226(s6)
	sb a5, 227(s6)
	sb a5, 228(s6)
	sb a5, 229(s6)
	sb a5, 230(s6)
	sb a5, 231(s6)
	sb a5, 232(s6)
	sb a5, 233(s6)
	sb a5, 234(s6)
	sb a5, 235(s6)
	sb a5, 236(s6)
	sb a5, 237(s6)
	sb a5, 238(s6)
	sb a5, 239(s6)
	sb a5, 240(s6)
	sb a5, 241(s6)
	sb a5, 242(s6)
	sb a5, 243(s6)
	sb a5, 244(s6)
	sb a5, 245(s6)
	sb a5, 246(s6)
	sb a5, 247(s6)
	sb a5, 248(s6)
	sb a5, 249(s6)
	sb a5, 250(s6)
	sb a5, 251(s6)
	sb a5, 252(s6)
	sb a5, 253(s6)
	sb a5, 254(s6)
	sb a5, 255(s6)
	sb a5, 256(s6)
	sb a5, 257(s6)
	sb a5, 258(s6)
	sb a5, 259(s6)
	sb a5, 260(s6)
	sb a5, 261(s6)
	sb a5, 262(s6)
	sb a5, 263(s6)
	sb a5, 264(s6)
	sb a5, 265(s6)
	sb a5, 266(s6)
	sb a5, 267(s6)
	sb a5, 268(s6)
	sb a5, 269(s6)
	sb a5, 270(s6)
	sb a5, 271(s6)
	sb a5, 272(s6)
	sb a5, 273(s6)
	sb a5, 274(s6)
	sb a5, 275(s6)
	sb a5, 276(s6)
	sb a5, 277(s6)
	sb a5, 278(s6)
	sb a5, 279(s6)
	sb a5, 280(s6)
	sb a5, 281(s6)
	sb a5, 282(s6)
	sb a5, 283(s6)
	sb a5, 284(s6)
	sb a5, 285(s6)
	sb a5, 286(s6)
	sb a5, 287(s6)
	sb a5, 288(s6)
	sb a5, 289(s6)
	sb a5, 290(s6)
	sb a5, 291(s6)
	sb a5, 292(s6)
	sb a5, 293(s6)
	sb a5, 294(s6)
	sb a5, 295(s6)
	sb a5, 296(s6)
	sb a5, 297(s6)
	sb a5, 298(s6)
	sb a5, 299(s6)
	sb a5, 300(s6)
	sb a5, 301(s6)
	sb a5, 302(s6)
	sb a5, 303(s6)
	sb a5, 304(s6)
	sb a5, 305(s6)
	sb a5, 306(s6)
	sb a5, 307(s6)
	sb a5, 308(s6)
	sb a5, 309(s6)
	sb a5, 310(s6)
	sb a5, 311(s6)
	sb a5, 312(s6)
	sb a5, 313(s6)
	sb a5, 314(s6)
	sb a5, 315(s6)
	sb a5, 316(s6)
	sb a5, 317(s6)
	sb a5, 318(s6)
	sb a5, 319(s6)
	sb a5, 320(s6)
	sb a5, 321(s6)
	sb a5, 322(s6)
	sb a5, 323(s6)
	sb a5, 324(s6)
	sb a5, 325(s6)
	sb a5, 326(s6)
	sb a5, 327(s6)
	sb a5, 328(s6)
	sb a5, 329(s6)
	sb a5, 330(s6)
	sb a5, 331(s6)
	sb a5, 332(s6)
	sb a5, 333(s6)
	sb a5, 334(s6)
	sb a5, 335(s6)
	sb a5, 336(s6)
	sb a5, 337(s6)
	sb a5, 338(s6)
	sb a5, 339(s6)
	sb a5, 340(s6)
	sb a5, 341(s6)
	sb a5, 342(s6)
	sb a5, 343(s6)
	sb a5, 344(s6)
	sb a5, 345(s6)
	sb a5, 346(s6)
	sb a5, 347(s6)
	sb a5, 348(s6)
	sb a5, 349(s6)
	sb a5, 350(s6)
	sb a5, 351(s6)
	sb a5, 352(s6)
	sb a5, 353(s6)
	sb a5, 354(s6)
	sb a5, 355(s6)
	sb a5, 356(s6)
	sb a5, 357(s6)
	sb a5, 358(s6)
	sb a5, 359(s6)
	sb a5, 360(s6)
	sb a5, 361(s6)
	sb a5, 362(s6)
	sb a5, 363(s6)
	sb a5, 364(s6)
	sb a5, 365(s6)
	sb a5, 366(s6)
	sb a5, 367(s6)
	sb a5, 368(s6)
	sb a5, 369(s6)
	sb a5, 370(s6)
	sb a5, 371(s6)
	sb a5, 372(s6)
	sb a5, 373(s6)
	sb a5, 374(s6)
	sb a5, 375(s6)
	sb a5, 376(s6)
	sb a5, 377(s6)
	sb a5, 378(s6)
	sb a5, 379(s6)
	sb a5, 380(s6)
	sb a5, 381(s6)
	sb a5, 382(s6)
	sb a5, 383(s6)
	sb a5, 384(s6)
	sb a5, 385(s6)
	sb a5, 386(s6)
	sb a5, 387(s6)
	sb a5, 388(s6)
	sb a5, 389(s6)
	sb a5, 390(s6)
	sb a5, 391(s6)
	sb a5, 392(s6)
	sb a5, 393(s6)
	sb a5, 394(s6)
	sb a5, 395(s6)
	sb a5, 396(s6)
	sb a5, 397(s6)
	sb a5, 398(s6)
	sb a5, 399(s6)
	sb a5, 400(s6)
	sb a5, 401(s6)
	sb a5, 402(s6)
	sb a5, 403(s6)
	sb a5, 404(s6)
	sb a5, 405(s6)
	sb a5, 406(s6)
	sb a5, 407(s6)
	sb a5, 408(s6)
	sb a5, 409(s6)
	sb a5, 410(s6)
	sb a5, 411(s6)
	sb a5, 412(s6)
	sb a5, 413(s6)
	sb a5, 414(s6)
	sb a5, 415(s6)
	sb a5, 416(s6)
	sb a5, 417(s6)
	sb a5, 418(s6)
	sb a5, 419(s6)
	sb a5, 420(s6)
	sb a5, 421(s6)
	sb a5, 422(s6)
	sb a5, 423(s6)
	sb a5, 424(s6)
	sb a5, 425(s6)
	sb a5, 426(s6)
	sb a5, 427(s6)
	sb a5, 428(s6)
	sb a5, 429(s6)
	sb a5, 430(s6)
	sb a5, 431(s6)
	sb a5, 432(s6)
	sb a5, 433(s6)
	sb a5, 434(s6)
	sb a5, 435(s6)
	sb a5, 436(s6)
	sb a5, 437(s6)
	sb a5, 438(s6)
	sb a5, 439(s6)
	sb a5, 440(s6)
	sb a5, 441(s6)
	sb a5, 442(s6)
	sb a5, 443(s6)
	sb a5, 444(s6)
	sb a5, 445(s6)
	sb a5, 446(s6)
	sb a5, 447(s6)
	sb a5, 448(s6)
	sb a5, 449(s6)
	sb a5, 450(s6)
	sb a5, 451(s6)
	sb a5, 452(s6)
	sb a5, 453(s6)
	sb a5, 454(s6)
	sb a5, 455(s6)
	sb a5, 456(s6)
	sb a5, 457(s6)
	sb a5, 458(s6)
	sb a5, 459(s6)
	sb a5, 460(s6)
	sb a5, 461(s6)
	sb a5, 462(s6)
	sb a5, 463(s6)
	sb a5, 464(s6)
	sb a5, 465(s6)
	sb a5, 466(s6)
	sb a5, 467(s6)
	sb a5, 468(s6)
	sb a5, 469(s6)
	sb a5, 470(s6)
	sb a5, 471(s6)
	sb a5, 472(s6)
	sb a5, 473(s6)
	sb a5, 474(s6)
	sb a5, 475(s6)
	sb a5, 476(s6)
	sb a5, 477(s6)
	sb a5, 478(s6)
	sb a5, 479(s6)
	addi s7, zero, 0
21:
	addi s8, zero, 0
22:
	add t2, s9, s7
	add t2, t2, s8
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1072(s2)
	srli t0, s3, 24
	sb t0, 1076(s2)
	srli t0, s3, 16
	sb t0, 1077(s2)
	srli t0, s3, 8
	sb t0, 1078(s2)
	srli t0, s3, 0
	sb t0, 1079(s2)
	addi t0, zero, 0
	sw t0, 1080(s2)
	addi t3, t2, 0
	srli t0, t3, 24
	sb t0, 1084(s2)
	srli t0, t3, 16
	sb t0, 1085(s2)
	srli t0, t3, 8
	sb t0, 1086(s2)
	srli t0, t3, 0
	sb t0, 1087(s2)
	ld t6, 640(s2)
	sd t6, 1088(s2)
	ld t6, 648(s2)
	sd t6, 1096(s2)
	ld t6, 656(s2)
	sd t6, 1104(s2)
	ld t6, 664(s2)
	sd t6, 1112(s2)
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1200(s2)
	srli t0, s3, 24
	sb t0, 1204(s2)
	srli t0, s3, 16
	sb t0, 1205(s2)
	srli t0, s3, 8
	sb t0, 1206(s2)
	srli t0, s3, 0
	sb t0, 1207(s2)
	addi t0, zero, 0
	sw t0, 1208(s2)
	addi t3, t2, 1
	srli t0, t3, 24
	sb t0, 1212(s2)
	srli t0, t3, 16
	sb t0, 1213(s2)
	srli t0, t3, 8
	sb t0, 1214(s2)
	srli t0, t3, 0
	sb t0, 1215(s2)
	ld t6, 640(s2)
	sd t6, 1216(s2)
	ld t6, 648(s2)
	sd t6, 1224(s2)
	ld t6, 656(s2)
	sd t6, 1232(s2)
	ld t6, 664(s2)
	sd t6, 1240(s2)
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1328(s2)
	srli t0, s3, 24
	sb t0, 1332(s2)
	srli t0, s3, 16
	sb t0, 1333(s2)
	srli t0, s3, 8
	sb t0, 1334(s2)
	srli t0, s3, 0
	sb t0, 1335(s2)
	addi t0, zero, 0
	sw t0, 1336(s2)
	addi t3, t2, 2
	srli t0, t3, 24
	sb t0, 1340(s2)
	srli t0, t3, 16
	sb t0, 1341(s2)
	srli t0, t3, 8
	sb t0, 1342(s2)
	srli t0, t3, 0
	sb t0, 1343(s2)
	ld t6, 640(s2)
	sd t6, 1344(s2)
	ld t6, 648(s2)
	sd t6, 1352(s2)
	ld t6, 656(s2)
	sd t6, 1360(s2)
	ld t6, 664(s2)
	sd t6, 1368(s2)
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1456(s2)
	srli t0, s3, 24
	sb t0, 1460(s2)
	srli t0, s3, 16
	sb t0, 1461(s2)
	srli t0, s3, 8
	sb t0, 1462(s2)
	srli t0, s3, 0
	sb t0, 1463(s2)
	addi t0, zero, 0
	sw t0, 1464(s2)
	addi t3, t2, 3
	srli t0, t3, 24
	sb t0, 1468(s2)
	srli t0, t3, 16
	sb t0, 1469(s2)
	srli t0, t3, 8
	sb t0, 1470(s2)
	srli t0, t3, 0
	sb t0, 1471(s2)
	ld t6, 640(s2)
	sd t6, 1472(s2)
	ld t6, 648(s2)
	sd t6, 1480(s2)
	ld t6, 656(s2)
	sd t6, 1488(s2)
	ld t6, 664(s2)
	sd t6, 1496(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 96
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n32}
	add t3, s7, s8
	addi t4, t3, 0
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1088(s2)
	and t6, t6, t4
	lbu a5, 0(s6)
	lbu a6, 1(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s6)
	lbu a6, 5(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 0(s6)
	srli a6, a5, 8
	sb a6, 1(s6)
	srli a6, a5, 16
	sb a6, 2(s6)
	srli a6, a5, 24
	sb a6, 3(s6)
	srli a6, a5, 32
	sb a6, 4(s6)
	srli a7, a6, 8
	sb a7, 5(s6)
	srli a7, a6, 16
	sb a7, 6(s6)
	srli a7, a6, 24
	sb a7, 7(s6)
	ld t6, 1096(s2)
	and t6, t6, t4
	lbu a5, 8(s6)
	lbu a6, 9(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s6)
	lbu a6, 13(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 8(s6)
	srli a6, a5, 8
	sb a6, 9(s6)
	srli a6, a5, 16
	sb a6, 10(s6)
	srli a6, a5, 24
	sb a6, 11(s6)
	srli a6, a5, 32
	sb a6, 12(s6)
	srli a7, a6, 8
	sb a7, 13(s6)
	srli a7, a6, 16
	sb a7, 14(s6)
	srli a7, a6, 24
	sb a7, 15(s6)
	ld t6, 1104(s2)
	and t6, t6, t4
	lbu a5, 16(s6)
	lbu a6, 17(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(s6)
	lbu a6, 21(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 16(s6)
	srli a6, a5, 8
	sb a6, 17(s6)
	srli a6, a5, 16
	sb a6, 18(s6)
	srli a6, a5, 24
	sb a6, 19(s6)
	srli a6, a5, 32
	sb a6, 20(s6)
	srli a7, a6, 8
	sb a7, 21(s6)
	srli a7, a6, 16
	sb a7, 22(s6)
	srli a7, a6, 24
	sb a7, 23(s6)
	ld t6, 1112(s2)
	and t6, t6, t4
	lbu a5, 24(s6)
	lbu a6, 25(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(s6)
	lbu a6, 29(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 24(s6)
	srli a6, a5, 8
	sb a6, 25(s6)
	srli a6, a5, 16
	sb a6, 26(s6)
	srli a6, a5, 24
	sb a6, 27(s6)
	srli a6, a5, 32
	sb a6, 28(s6)
	srli a7, a6, 8
	sb a7, 29(s6)
	srli a7, a6, 16
	sb a7, 30(s6)
	srli a7, a6, 24
	sb a7, 31(s6)
	addi t4, t3, 1
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1216(s2)
	and t6, t6, t4
	lbu a5, 0(s6)
	lbu a6, 1(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s6)
	lbu a6, 5(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 0(s6)
	srli a6, a5, 8
	sb a6, 1(s6)
	srli a6, a5, 16
	sb a6, 2(s6)
	srli a6, a5, 24
	sb a6, 3(s6)
	srli a6, a5, 32
	sb a6, 4(s6)
	srli a7, a6, 8
	sb a7, 5(s6)
	srli a7, a6, 16
	sb a7, 6(s6)
	srli a7, a6, 24
	sb a7, 7(s6)
	ld t6, 1224(s2)
	and t6, t6, t4
	lbu a5, 8(s6)
	lbu a6, 9(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s6)
	lbu a6, 13(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 8(s6)
	srli a6, a5, 8
	sb a6, 9(s6)
	srli a6, a5, 16
	sb a6, 10(s6)
	srli a6, a5, 24
	sb a6, 11(s6)
	srli a6, a5, 32
	sb a6, 12(s6)
	srli a7, a6, 8
	sb a7, 13(s6)
	srli a7, a6, 16
	sb a7, 14(s6)
	srli a7, a6, 24
	sb a7, 15(s6)
	ld t6, 1232(s2)
	and t6, t6, t4
	lbu a5, 16(s6)
	lbu a6, 17(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(s6)
	lbu a6, 21(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 16(s6)
	srli a6, a5, 8
	sb a6, 17(s6)
	srli a6, a5, 16
	sb a6, 18(s6)
	srli a6, a5, 24
	sb a6, 19(s6)
	srli a6, a5, 32
	sb a6, 20(s6)
	srli a7, a6, 8
	sb a7, 21(s6)
	srli a7, a6, 16
	sb a7, 22(s6)
	srli a7, a6, 24
	sb a7, 23(s6)
	ld t6, 1240(s2)
	and t6, t6, t4
	lbu a5, 24(s6)
	lbu a6, 25(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(s6)
	lbu a6, 29(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 24(s6)
	srli a6, a5, 8
	sb a6, 25(s6)
	srli a6, a5, 16
	sb a6, 26(s6)
	srli a6, a5, 24
	sb a6, 27(s6)
	srli a6, a5, 32
	sb a6, 28(s6)
	srli a7, a6, 8
	sb a7, 29(s6)
	srli a7, a6, 16
	sb a7, 30(s6)
	srli a7, a6, 24
	sb a7, 31(s6)
	addi t4, t3, 2
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1344(s2)
	and t6, t6, t4
	lbu a5, 0(s6)
	lbu a6, 1(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s6)
	lbu a6, 5(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 0(s6)
	srli a6, a5, 8
	sb a6, 1(s6)
	srli a6, a5, 16
	sb a6, 2(s6)
	srli a6, a5, 24
	sb a6, 3(s6)
	srli a6, a5, 32
	sb a6, 4(s6)
	srli a7, a6, 8
	sb a7, 5(s6)
	srli a7, a6, 16
	sb a7, 6(s6)
	srli a7, a6, 24
	sb a7, 7(s6)
	ld t6, 1352(s2)
	and t6, t6, t4
	lbu a5, 8(s6)
	lbu a6, 9(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s6)
	lbu a6, 13(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 8(s6)
	srli a6, a5, 8
	sb a6, 9(s6)
	srli a6, a5, 16
	sb a6, 10(s6)
	srli a6, a5, 24
	sb a6, 11(s6)
	srli a6, a5, 32
	sb a6, 12(s6)
	srli a7, a6, 8
	sb a7, 13(s6)
	srli a7, a6, 16
	sb a7, 14(s6)
	srli a7, a6, 24
	sb a7, 15(s6)
	ld t6, 1360(s2)
	and t6, t6, t4
	lbu a5, 16(s6)
	lbu a6, 17(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(s6)
	lbu a6, 21(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 16(s6)
	srli a6, a5, 8
	sb a6, 17(s6)
	srli a6, a5, 16
	sb a6, 18(s6)
	srli a6, a5, 24
	sb a6, 19(s6)
	srli a6, a5, 32
	sb a6, 20(s6)
	srli a7, a6, 8
	sb a7, 21(s6)
	srli a7, a6, 16
	sb a7, 22(s6)
	srli a7, a6, 24
	sb a7, 23(s6)
	ld t6, 1368(s2)
	and t6, t6, t4
	lbu a5, 24(s6)
	lbu a6, 25(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(s6)
	lbu a6, 29(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 24(s6)
	srli a6, a5, 8
	sb a6, 25(s6)
	srli a6, a5, 16
	sb a6, 26(s6)
	srli a6, a5, 24
	sb a6, 27(s6)
	srli a6, a5, 32
	sb a6, 28(s6)
	srli a7, a6, 8
	sb a7, 29(s6)
	srli a7, a6, 16
	sb a7, 30(s6)
	srli a7, a6, 24
	sb a7, 31(s6)
	addi t4, t3, 3
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1472(s2)
	and t6, t6, t4
	lbu a5, 0(s6)
	lbu a6, 1(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s6)
	lbu a6, 5(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 0(s6)
	srli a6, a5, 8
	sb a6, 1(s6)
	srli a6, a5, 16
	sb a6, 2(s6)
	srli a6, a5, 24
	sb a6, 3(s6)
	srli a6, a5, 32
	sb a6, 4(s6)
	srli a7, a6, 8
	sb a7, 5(s6)
	srli a7, a6, 16
	sb a7, 6(s6)
	srli a7, a6, 24
	sb a7, 7(s6)
	ld t6, 1480(s2)
	and t6, t6, t4
	lbu a5, 8(s6)
	lbu a6, 9(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s6)
	lbu a6, 13(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 8(s6)
	srli a6, a5, 8
	sb a6, 9(s6)
	srli a6, a5, 16
	sb a6, 10(s6)
	srli a6, a5, 24
	sb a6, 11(s6)
	srli a6, a5, 32
	sb a6, 12(s6)
	srli a7, a6, 8
	sb a7, 13(s6)
	srli a7, a6, 16
	sb a7, 14(s6)
	srli a7, a6, 24
	sb a7, 15(s6)
	ld t6, 1488(s2)
	and t6, t6, t4
	lbu a5, 16(s6)
	lbu a6, 17(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(s6)
	lbu a6, 21(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 16(s6)
	srli a6, a5, 8
	sb a6, 17(s6)
	srli a6, a5, 16
	sb a6, 18(s6)
	srli a6, a5, 24
	sb a6, 19(s6)
	srli a6, a5, 32
	sb a6, 20(s6)
	srli a7, a6, 8
	sb a7, 21(s6)
	srli a7, a6, 16
	sb a7, 22(s6)
	srli a7, a6, 24
	sb a7, 23(s6)
	ld t6, 1496(s2)
	and t6, t6, t4
	lbu a5, 24(s6)
	lbu a6, 25(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(s6)
	lbu a6, 29(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 24(s6)
	srli a6, a5, 8
	sb a6, 25(s6)
	srli a6, a5, 16
	sb a6, 26(s6)
	srli a6, a5, 24
	sb a6, 27(s6)
	srli a6, a5, 32
	sb a6, 28(s6)
	srli a7, a6, 8
	sb a7, 29(s6)
	srli a7, a6, 16
	sb a7, 30(s6)
	srli a7, a6, 24
	sb a7, 31(s6)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1072(s2)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1200(s2)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1328(s2)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1456(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 96
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n32}
	addi t2, s8, 0
	slli t2, t2, 5
	add t2, t2, s2
	lui t3, 3
	addiw t3, t3, 32
	add t3, t2, t3
	ld t6, 1088(s2)
	sd t6, 0(t3)
	ld t6, 1096(s2)
	sd t6, 8(t3)
	ld t6, 1104(s2)
	sd t6, 16(t3)
	ld t6, 1112(s2)
	sd t6, 24(t3)
	ld t6, 1216(s2)
	sd t6, 32(t3)
	ld t6, 1224(s2)
	sd t6, 40(t3)
	ld t6, 1232(s2)
	sd t6, 48(t3)
	ld t6, 1240(s2)
	sd t6, 56(t3)
	ld t6, 1344(s2)
	sd t6, 64(t3)
	ld t6, 1352(s2)
	sd t6, 72(t3)
	ld t6, 1360(s2)
	sd t6, 80(t3)
	ld t6, 1368(s2)
	sd t6, 88(t3)
	ld t6, 1472(s2)
	sd t6, 96(t3)
	ld t6, 1480(s2)
	sd t6, 104(t3)
	ld t6, 1488(s2)
	sd t6, 112(t3)
	ld t6, 1496(s2)
	sd t6, 120(t3)
	addi s8, s8, 4
	addi t0, s8, -512
	bnez t0, 22b
	addi t2, s6, 32
	add t3, s9, s7
	addi t0, s7, 0
	sd t0, 472(s2)
	addi t0, t3, 0
	sd t0, 480(s2)
	addi t0, zero, 3
	sd t0, 488(s2)
	addi t0, s3, 0
	sd t0, 496(s2)
	addi a0, s2, 0
	lui a1, 3
	addiw a1, a1, 32
	add a1, s2, a1
	addi a2, zero, 512
	addi a3, zero, 0
	addi a4, t2, 0
	addi a5, s4, 0
	call {vg_slhdsa_shake_levels_n32}
	srli t2, s7, 9
	slli t2, t2, 5
	add t2, t2, s2
	lui t3, 7
	addiw t3, t3, 288
	add t3, t2, t3
	lui t4, 3
	addiw t4, t4, 32
	add t4, s2, t4
	ld t6, 0(t4)
	sd t6, 0(t3)
	ld t6, 8(t4)
	sd t6, 8(t3)
	ld t6, 16(t4)
	sd t6, 16(t3)
	ld t6, 24(t4)
	sd t6, 24(t3)
	addi s7, s7, 512
	lui t2, 4
	addiw t2, t2, 0
	sub t0, s7, t2
	bnez t0, 21b
	lui t3, 3
	addiw t3, t3, 32
	add t3, s2, t3
	lui t4, 7
	addiw t4, t4, 288
	add t4, s2, t4
	ld t6, 0(t4)
	sd t6, 0(t3)
	ld t6, 8(t4)
	sd t6, 8(t3)
	ld t6, 16(t4)
	sd t6, 16(t3)
	ld t6, 24(t4)
	sd t6, 24(t3)
	ld t6, 32(t4)
	sd t6, 32(t3)
	ld t6, 40(t4)
	sd t6, 40(t3)
	ld t6, 48(t4)
	sd t6, 48(t3)
	ld t6, 56(t4)
	sd t6, 56(t3)
	ld t6, 64(t4)
	sd t6, 64(t3)
	ld t6, 72(t4)
	sd t6, 72(t3)
	ld t6, 80(t4)
	sd t6, 80(t3)
	ld t6, 88(t4)
	sd t6, 88(t3)
	ld t6, 96(t4)
	sd t6, 96(t3)
	ld t6, 104(t4)
	sd t6, 104(t3)
	ld t6, 112(t4)
	sd t6, 112(t3)
	ld t6, 120(t4)
	sd t6, 120(t3)
	ld t6, 128(t4)
	sd t6, 128(t3)
	ld t6, 136(t4)
	sd t6, 136(t3)
	ld t6, 144(t4)
	sd t6, 144(t3)
	ld t6, 152(t4)
	sd t6, 152(t3)
	ld t6, 160(t4)
	sd t6, 160(t3)
	ld t6, 168(t4)
	sd t6, 168(t3)
	ld t6, 176(t4)
	sd t6, 176(t3)
	ld t6, 184(t4)
	sd t6, 184(t3)
	ld t6, 192(t4)
	sd t6, 192(t3)
	ld t6, 200(t4)
	sd t6, 200(t3)
	ld t6, 208(t4)
	sd t6, 208(t3)
	ld t6, 216(t4)
	sd t6, 216(t3)
	ld t6, 224(t4)
	sd t6, 224(t3)
	ld t6, 232(t4)
	sd t6, 232(t3)
	ld t6, 240(t4)
	sd t6, 240(t3)
	ld t6, 248(t4)
	sd t6, 248(t3)
	ld t6, 256(t4)
	sd t6, 256(t3)
	ld t6, 264(t4)
	sd t6, 264(t3)
	ld t6, 272(t4)
	sd t6, 272(t3)
	ld t6, 280(t4)
	sd t6, 280(t3)
	ld t6, 288(t4)
	sd t6, 288(t3)
	ld t6, 296(t4)
	sd t6, 296(t3)
	ld t6, 304(t4)
	sd t6, 304(t3)
	ld t6, 312(t4)
	sd t6, 312(t3)
	ld t6, 320(t4)
	sd t6, 320(t3)
	ld t6, 328(t4)
	sd t6, 328(t3)
	ld t6, 336(t4)
	sd t6, 336(t3)
	ld t6, 344(t4)
	sd t6, 344(t3)
	ld t6, 352(t4)
	sd t6, 352(t3)
	ld t6, 360(t4)
	sd t6, 360(t3)
	ld t6, 368(t4)
	sd t6, 368(t3)
	ld t6, 376(t4)
	sd t6, 376(t3)
	ld t6, 384(t4)
	sd t6, 384(t3)
	ld t6, 392(t4)
	sd t6, 392(t3)
	ld t6, 400(t4)
	sd t6, 400(t3)
	ld t6, 408(t4)
	sd t6, 408(t3)
	ld t6, 416(t4)
	sd t6, 416(t3)
	ld t6, 424(t4)
	sd t6, 424(t3)
	ld t6, 432(t4)
	sd t6, 432(t3)
	ld t6, 440(t4)
	sd t6, 440(t3)
	ld t6, 448(t4)
	sd t6, 448(t3)
	ld t6, 456(t4)
	sd t6, 456(t3)
	ld t6, 464(t4)
	sd t6, 464(t3)
	ld t6, 472(t4)
	sd t6, 472(t3)
	ld t6, 480(t4)
	sd t6, 480(t3)
	ld t6, 488(t4)
	sd t6, 488(t3)
	ld t6, 496(t4)
	sd t6, 496(t3)
	ld t6, 504(t4)
	sd t6, 504(t3)
	ld t6, 512(t4)
	sd t6, 512(t3)
	ld t6, 520(t4)
	sd t6, 520(t3)
	ld t6, 528(t4)
	sd t6, 528(t3)
	ld t6, 536(t4)
	sd t6, 536(t3)
	ld t6, 544(t4)
	sd t6, 544(t3)
	ld t6, 552(t4)
	sd t6, 552(t3)
	ld t6, 560(t4)
	sd t6, 560(t3)
	ld t6, 568(t4)
	sd t6, 568(t3)
	ld t6, 576(t4)
	sd t6, 576(t3)
	ld t6, 584(t4)
	sd t6, 584(t3)
	ld t6, 592(t4)
	sd t6, 592(t3)
	ld t6, 600(t4)
	sd t6, 600(t3)
	ld t6, 608(t4)
	sd t6, 608(t3)
	ld t6, 616(t4)
	sd t6, 616(t3)
	ld t6, 624(t4)
	sd t6, 624(t3)
	ld t6, 632(t4)
	sd t6, 632(t3)
	ld t6, 640(t4)
	sd t6, 640(t3)
	ld t6, 648(t4)
	sd t6, 648(t3)
	ld t6, 656(t4)
	sd t6, 656(t3)
	ld t6, 664(t4)
	sd t6, 664(t3)
	ld t6, 672(t4)
	sd t6, 672(t3)
	ld t6, 680(t4)
	sd t6, 680(t3)
	ld t6, 688(t4)
	sd t6, 688(t3)
	ld t6, 696(t4)
	sd t6, 696(t3)
	ld t6, 704(t4)
	sd t6, 704(t3)
	ld t6, 712(t4)
	sd t6, 712(t3)
	ld t6, 720(t4)
	sd t6, 720(t3)
	ld t6, 728(t4)
	sd t6, 728(t3)
	ld t6, 736(t4)
	sd t6, 736(t3)
	ld t6, 744(t4)
	sd t6, 744(t3)
	ld t6, 752(t4)
	sd t6, 752(t3)
	ld t6, 760(t4)
	sd t6, 760(t3)
	ld t6, 768(t4)
	sd t6, 768(t3)
	ld t6, 776(t4)
	sd t6, 776(t3)
	ld t6, 784(t4)
	sd t6, 784(t3)
	ld t6, 792(t4)
	sd t6, 792(t3)
	ld t6, 800(t4)
	sd t6, 800(t3)
	ld t6, 808(t4)
	sd t6, 808(t3)
	ld t6, 816(t4)
	sd t6, 816(t3)
	ld t6, 824(t4)
	sd t6, 824(t3)
	ld t6, 832(t4)
	sd t6, 832(t3)
	ld t6, 840(t4)
	sd t6, 840(t3)
	ld t6, 848(t4)
	sd t6, 848(t3)
	ld t6, 856(t4)
	sd t6, 856(t3)
	ld t6, 864(t4)
	sd t6, 864(t3)
	ld t6, 872(t4)
	sd t6, 872(t3)
	ld t6, 880(t4)
	sd t6, 880(t3)
	ld t6, 888(t4)
	sd t6, 888(t3)
	ld t6, 896(t4)
	sd t6, 896(t3)
	ld t6, 904(t4)
	sd t6, 904(t3)
	ld t6, 912(t4)
	sd t6, 912(t3)
	ld t6, 920(t4)
	sd t6, 920(t3)
	ld t6, 928(t4)
	sd t6, 928(t3)
	ld t6, 936(t4)
	sd t6, 936(t3)
	ld t6, 944(t4)
	sd t6, 944(t3)
	ld t6, 952(t4)
	sd t6, 952(t3)
	ld t6, 960(t4)
	sd t6, 960(t3)
	ld t6, 968(t4)
	sd t6, 968(t3)
	ld t6, 976(t4)
	sd t6, 976(t3)
	ld t6, 984(t4)
	sd t6, 984(t3)
	ld t6, 992(t4)
	sd t6, 992(t3)
	ld t6, 1000(t4)
	sd t6, 1000(t3)
	ld t6, 1008(t4)
	sd t6, 1008(t3)
	ld t6, 1016(t4)
	sd t6, 1016(t3)
	addi t2, s6, 320
	addi t0, zero, 0
	sd t0, 472(s2)
	addi t0, s9, 0
	sd t0, 480(s2)
	addi t0, zero, 3
	sd t0, 488(s2)
	addi t0, s3, 0
	sd t0, 496(s2)
	addi a0, s2, 0
	lui a1, 3
	addiw a1, a1, 32
	add a1, s2, a1
	addi a2, zero, 32
	addi a3, zero, 9
	addi a4, t2, 0
	addi a5, s4, 0
	call {vg_slhdsa_shake_levels_n32}
	addi t2, s5, 0
	slli t2, t2, 5
	add t2, t2, s2
	lui t3, 1
	addiw t3, t3, -544
	add t3, t2, t3
	lui t4, 3
	addiw t4, t4, 32
	add t4, s2, t4
	ld t6, 0(t4)
	sd t6, 0(t3)
	ld t6, 8(t4)
	sd t6, 8(t3)
	ld t6, 16(t4)
	sd t6, 16(t3)
	ld t6, 24(t4)
	sd t6, 24(t3)
	addi t2, s6, 480
	addi s6, t2, 0
	lui t2, 4
	addiw t2, t2, 0
	add s9, s9, t2
	addi s5, s5, 1
	addi t0, s5, -22
	bnez t0, 20b
	lui t2, 1
	addiw t2, t2, -576
	add t2, s2, t2
	lui t0, 16384
	addiw t0, t0, 0
	sw t0, 16(t2)
	srli t0, s3, 24
	sb t0, 20(t2)
	srli t0, s3, 16
	sb t0, 21(t2)
	srli t0, s3, 8
	sb t0, 22(t2)
	srli t0, s3, 0
	sb t0, 23(t2)
	addi t0, zero, 0
	sw t0, 24(t2)
	addi t0, zero, 0
	sw t0, 28(t2)
	lui a0, 1
	addiw a0, a0, -608
	add a0, s2, a0
	lui a1, 1
	addiw a1, a1, -1888
	addi a2, zero, 768
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash1_n32}
	lui t2, 1
	addiw t2, t2, -544
	add t2, s2, t2
	ld t6, 0(t2)
	sd t6, 960(s2)
	ld t6, 8(t2)
	sd t6, 968(s2)
	ld t6, 16(t2)
	sd t6, 976(s2)
	ld t6, 24(t2)
	sd t6, 984(s2)
	ld s3, 264(s2)
	ld s4, 272(s2)
	ld s5, 280(s2)
	ld s6, 288(s2)
	ld s7, 296(s2)
	ld s8, 304(s2)
	ld s9, 312(s2)
	ld ra, 320(s2)
	ld s2, 256(s2)
	ret
	.p2align 6
	.option pop
