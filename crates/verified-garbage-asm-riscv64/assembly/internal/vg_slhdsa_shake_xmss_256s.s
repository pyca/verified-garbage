// The functions of `src/internal/vg_slhdsa_shake_xmss_256s.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmss_256s:
	.option push
	.option arch, +m, +c
	sd s2, 128(a0)
	sd s3, 136(a0)
	sd s4, 144(a0)
	sd s5, 152(a0)
	sd ra, 160(a0)
	addi s2, a0, 0
	addi s3, a1, 0
	addi s4, a2, 0
	addi t4, zero, 0
	addi t3, zero, 15
	lbu t0, 960(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 832(s2)
	sb t0, 833(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 961(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 834(s2)
	sb t0, 835(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 962(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 836(s2)
	sb t0, 837(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 963(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 838(s2)
	sb t0, 839(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 964(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 840(s2)
	sb t0, 841(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 965(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 842(s2)
	sb t0, 843(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 966(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 844(s2)
	sb t0, 845(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 967(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 846(s2)
	sb t0, 847(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 968(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 848(s2)
	sb t0, 849(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 969(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 850(s2)
	sb t0, 851(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 970(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 852(s2)
	sb t0, 853(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 971(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 854(s2)
	sb t0, 855(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 972(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 856(s2)
	sb t0, 857(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 973(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 858(s2)
	sb t0, 859(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 974(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 860(s2)
	sb t0, 861(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 975(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 862(s2)
	sb t0, 863(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 976(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 864(s2)
	sb t0, 865(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 977(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 866(s2)
	sb t0, 867(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 978(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 868(s2)
	sb t0, 869(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 979(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 870(s2)
	sb t0, 871(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 980(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 872(s2)
	sb t0, 873(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 981(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 874(s2)
	sb t0, 875(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 982(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 876(s2)
	sb t0, 877(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 983(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 878(s2)
	sb t0, 879(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 984(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 880(s2)
	sb t0, 881(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 985(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 882(s2)
	sb t0, 883(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 986(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 884(s2)
	sb t0, 885(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 987(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 886(s2)
	sb t0, 887(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 988(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 888(s2)
	sb t0, 889(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 989(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 890(s2)
	sb t0, 891(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 990(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 892(s2)
	sb t0, 893(s2)
	add t4, t4, t2
	add t4, t4, t0
	lbu t0, 991(s2)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 894(s2)
	sb t0, 895(s2)
	add t4, t4, t2
	add t4, t4, t0
	addi t5, zero, 960
	sub t5, t5, t4
	srli t2, t5, 8
	and t2, t2, t3
	sb t2, 896(s2)
	srli t2, t5, 4
	and t2, t2, t3
	sb t2, 897(s2)
	and t2, t5, t3
	sb t2, 898(s2)
	addi s5, zero, 0
20:
	addi a0, s2, 0
	addi a1, s5, 0
	addi a2, s3, 0
	addi a3, s4, 0
	call {vg_slhdsa_shake_wots4_n32}
	addi s5, s5, 4
	addi t0, s5, -256
	bnez t0, 20b
	lui t2, 1
	addiw t2, t2, -1952
	add t2, s4, t2
	addi a5, zero, 0
	sb a5, 0(t2)
	sb a5, 1(t2)
	sb a5, 2(t2)
	sb a5, 3(t2)
	sb a5, 4(t2)
	sb a5, 5(t2)
	sb a5, 6(t2)
	sb a5, 7(t2)
	sb a5, 8(t2)
	sb a5, 9(t2)
	sb a5, 10(t2)
	sb a5, 11(t2)
	sb a5, 12(t2)
	sb a5, 13(t2)
	sb a5, 14(t2)
	sb a5, 15(t2)
	sb a5, 16(t2)
	sb a5, 17(t2)
	sb a5, 18(t2)
	sb a5, 19(t2)
	sb a5, 20(t2)
	sb a5, 21(t2)
	sb a5, 22(t2)
	sb a5, 23(t2)
	sb a5, 24(t2)
	sb a5, 25(t2)
	sb a5, 26(t2)
	sb a5, 27(t2)
	sb a5, 28(t2)
	sb a5, 29(t2)
	sb a5, 30(t2)
	sb a5, 31(t2)
	sb a5, 32(t2)
	sb a5, 33(t2)
	sb a5, 34(t2)
	sb a5, 35(t2)
	sb a5, 36(t2)
	sb a5, 37(t2)
	sb a5, 38(t2)
	sb a5, 39(t2)
	sb a5, 40(t2)
	sb a5, 41(t2)
	sb a5, 42(t2)
	sb a5, 43(t2)
	sb a5, 44(t2)
	sb a5, 45(t2)
	sb a5, 46(t2)
	sb a5, 47(t2)
	sb a5, 48(t2)
	sb a5, 49(t2)
	sb a5, 50(t2)
	sb a5, 51(t2)
	sb a5, 52(t2)
	sb a5, 53(t2)
	sb a5, 54(t2)
	sb a5, 55(t2)
	sb a5, 56(t2)
	sb a5, 57(t2)
	sb a5, 58(t2)
	sb a5, 59(t2)
	sb a5, 60(t2)
	sb a5, 61(t2)
	sb a5, 62(t2)
	sb a5, 63(t2)
	sb a5, 64(t2)
	sb a5, 65(t2)
	sb a5, 66(t2)
	sb a5, 67(t2)
	sb a5, 68(t2)
	sb a5, 69(t2)
	sb a5, 70(t2)
	sb a5, 71(t2)
	sb a5, 72(t2)
	sb a5, 73(t2)
	sb a5, 74(t2)
	sb a5, 75(t2)
	sb a5, 76(t2)
	sb a5, 77(t2)
	sb a5, 78(t2)
	sb a5, 79(t2)
	sb a5, 80(t2)
	sb a5, 81(t2)
	sb a5, 82(t2)
	sb a5, 83(t2)
	sb a5, 84(t2)
	sb a5, 85(t2)
	sb a5, 86(t2)
	sb a5, 87(t2)
	sb a5, 88(t2)
	sb a5, 89(t2)
	sb a5, 90(t2)
	sb a5, 91(t2)
	sb a5, 92(t2)
	sb a5, 93(t2)
	sb a5, 94(t2)
	sb a5, 95(t2)
	sb a5, 96(t2)
	sb a5, 97(t2)
	sb a5, 98(t2)
	sb a5, 99(t2)
	sb a5, 100(t2)
	sb a5, 101(t2)
	sb a5, 102(t2)
	sb a5, 103(t2)
	sb a5, 104(t2)
	sb a5, 105(t2)
	sb a5, 106(t2)
	sb a5, 107(t2)
	sb a5, 108(t2)
	sb a5, 109(t2)
	sb a5, 110(t2)
	sb a5, 111(t2)
	sb a5, 112(t2)
	sb a5, 113(t2)
	sb a5, 114(t2)
	sb a5, 115(t2)
	sb a5, 116(t2)
	sb a5, 117(t2)
	sb a5, 118(t2)
	sb a5, 119(t2)
	sb a5, 120(t2)
	sb a5, 121(t2)
	sb a5, 122(t2)
	sb a5, 123(t2)
	sb a5, 124(t2)
	sb a5, 125(t2)
	sb a5, 126(t2)
	sb a5, 127(t2)
	sb a5, 128(t2)
	sb a5, 129(t2)
	sb a5, 130(t2)
	sb a5, 131(t2)
	sb a5, 132(t2)
	sb a5, 133(t2)
	sb a5, 134(t2)
	sb a5, 135(t2)
	sb a5, 136(t2)
	sb a5, 137(t2)
	sb a5, 138(t2)
	sb a5, 139(t2)
	sb a5, 140(t2)
	sb a5, 141(t2)
	sb a5, 142(t2)
	sb a5, 143(t2)
	sb a5, 144(t2)
	sb a5, 145(t2)
	sb a5, 146(t2)
	sb a5, 147(t2)
	sb a5, 148(t2)
	sb a5, 149(t2)
	sb a5, 150(t2)
	sb a5, 151(t2)
	sb a5, 152(t2)
	sb a5, 153(t2)
	sb a5, 154(t2)
	sb a5, 155(t2)
	sb a5, 156(t2)
	sb a5, 157(t2)
	sb a5, 158(t2)
	sb a5, 159(t2)
	sb a5, 160(t2)
	sb a5, 161(t2)
	sb a5, 162(t2)
	sb a5, 163(t2)
	sb a5, 164(t2)
	sb a5, 165(t2)
	sb a5, 166(t2)
	sb a5, 167(t2)
	sb a5, 168(t2)
	sb a5, 169(t2)
	sb a5, 170(t2)
	sb a5, 171(t2)
	sb a5, 172(t2)
	sb a5, 173(t2)
	sb a5, 174(t2)
	sb a5, 175(t2)
	sb a5, 176(t2)
	sb a5, 177(t2)
	sb a5, 178(t2)
	sb a5, 179(t2)
	sb a5, 180(t2)
	sb a5, 181(t2)
	sb a5, 182(t2)
	sb a5, 183(t2)
	sb a5, 184(t2)
	sb a5, 185(t2)
	sb a5, 186(t2)
	sb a5, 187(t2)
	sb a5, 188(t2)
	sb a5, 189(t2)
	sb a5, 190(t2)
	sb a5, 191(t2)
	sb a5, 192(t2)
	sb a5, 193(t2)
	sb a5, 194(t2)
	sb a5, 195(t2)
	sb a5, 196(t2)
	sb a5, 197(t2)
	sb a5, 198(t2)
	sb a5, 199(t2)
	sb a5, 200(t2)
	sb a5, 201(t2)
	sb a5, 202(t2)
	sb a5, 203(t2)
	sb a5, 204(t2)
	sb a5, 205(t2)
	sb a5, 206(t2)
	sb a5, 207(t2)
	sb a5, 208(t2)
	sb a5, 209(t2)
	sb a5, 210(t2)
	sb a5, 211(t2)
	sb a5, 212(t2)
	sb a5, 213(t2)
	sb a5, 214(t2)
	sb a5, 215(t2)
	sb a5, 216(t2)
	sb a5, 217(t2)
	sb a5, 218(t2)
	sb a5, 219(t2)
	sb a5, 220(t2)
	sb a5, 221(t2)
	sb a5, 222(t2)
	sb a5, 223(t2)
	sb a5, 224(t2)
	sb a5, 225(t2)
	sb a5, 226(t2)
	sb a5, 227(t2)
	sb a5, 228(t2)
	sb a5, 229(t2)
	sb a5, 230(t2)
	sb a5, 231(t2)
	sb a5, 232(t2)
	sb a5, 233(t2)
	sb a5, 234(t2)
	sb a5, 235(t2)
	sb a5, 236(t2)
	sb a5, 237(t2)
	sb a5, 238(t2)
	sb a5, 239(t2)
	sb a5, 240(t2)
	sb a5, 241(t2)
	sb a5, 242(t2)
	sb a5, 243(t2)
	sb a5, 244(t2)
	sb a5, 245(t2)
	sb a5, 246(t2)
	sb a5, 247(t2)
	sb a5, 248(t2)
	sb a5, 249(t2)
	sb a5, 250(t2)
	sb a5, 251(t2)
	sb a5, 252(t2)
	sb a5, 253(t2)
	sb a5, 254(t2)
	sb a5, 255(t2)
	addi t0, zero, 0
	sd t0, 472(s2)
	addi t0, zero, 0
	sd t0, 480(s2)
	addi t0, zero, 2
	sd t0, 488(s2)
	addi t0, zero, 0
	sd t0, 496(s2)
	addi a0, s2, 0
	lui a1, 3
	addiw a1, a1, 32
	add a1, s2, a1
	addi a2, zero, 256
	addi a3, zero, 0
	addi a4, t2, 0
	addi a5, s3, 0
	call {vg_slhdsa_shake_levels_n32}
	lui t2, 3
	addiw t2, t2, 32
	add t2, s2, t2
	ld t6, 0(t2)
	sd t6, 960(s2)
	ld t6, 8(t2)
	sd t6, 968(s2)
	ld t6, 16(t2)
	sd t6, 976(s2)
	ld t6, 24(t2)
	sd t6, 984(s2)
	ld s3, 136(s2)
	ld s4, 144(s2)
	ld s5, 152(s2)
	ld ra, 160(s2)
	ld s2, 128(s2)
	ret
	.p2align 6
	.option pop
