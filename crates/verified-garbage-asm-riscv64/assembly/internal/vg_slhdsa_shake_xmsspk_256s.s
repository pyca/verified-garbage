// The functions of `src/internal/vg_slhdsa_shake_xmsspk_256s.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmsspk_256s:
	.option push
	.option arch, +m, +c
	sd s2, 128(a0)
	sd s3, 136(a0)
	sd s4, 144(a0)
	sd s5, 152(a0)
	sd s6, 160(a0)
	sd s7, 168(a0)
	sd s8, 176(a0)
	sd s9, 184(a0)
	sd ra, 192(a0)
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
	add t3, s2, s5
	lbu s6, 832(t3)
	addi t0, zero, 0
	sw t0, 1072(s2)
	srli t0, s3, 24
	sb t0, 1076(s2)
	srli t0, s3, 16
	sb t0, 1077(s2)
	srli t0, s3, 8
	sb t0, 1078(s2)
	srli t0, s3, 0
	sb t0, 1079(s2)
	srli t0, s5, 24
	sb t0, 1080(s2)
	srli t0, s5, 16
	sb t0, 1081(s2)
	srli t0, s5, 8
	sb t0, 1082(s2)
	srli t0, s5, 0
	sb t0, 1083(s2)
	addi t4, s5, 0
	slli t4, t4, 5
	add t4, t4, s4
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1088(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1096(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1104(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1112(s2)
	addi t0, s6, -15
	beqz t0, 21f
22:
	srli t0, s6, 24
	sb t0, 1084(s2)
	srli t0, s6, 16
	sb t0, 1085(s2)
	srli t0, s6, 8
	sb t0, 1086(s2)
	srli t0, s6, 0
	sb t0, 1087(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 96
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash1_n32}
	addi s6, s6, 1
	addi t0, s6, -15
	bnez t0, 22b
21:
	addi t4, s5, 0
	slli t4, t4, 5
	add t4, t4, s2
	lui a4, 1
	addiw a4, a4, -544
	add a4, t4, a4
	ld t6, 1088(s2)
	sd t6, 0(a4)
	ld t6, 1096(s2)
	sd t6, 8(a4)
	ld t6, 1104(s2)
	sd t6, 16(a4)
	ld t6, 1112(s2)
	sd t6, 24(a4)
	addi s5, s5, 1
	addi t0, s5, -67
	bnez t0, 20b
	lui t2, 1
	addiw t2, t2, -576
	add t2, s2, t2
	lui t0, 4096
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
	lui a2, 1
	addiw a2, a2, -1888
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash1_n32}
	lui t2, 1
	addiw t2, t2, -544
	add t2, s2, t2
	ld t6, 0(t2)
	sd t6, 1088(s2)
	ld t6, 8(t2)
	sd t6, 1096(s2)
	ld t6, 16(t2)
	sd t6, 1104(s2)
	ld t6, 24(t2)
	sd t6, 1112(s2)
	addi s8, zero, 0
	addi s9, s3, 0
23:
	addi t4, s8, 0
	slli t4, t4, 5
	add t4, t4, s4
	lui t5, 1
	addiw t5, t5, -1952
	add t4, t4, t5
	addi t0, zero, 1
	and t0, s9, t0
	beqz t0, 24f
	ld t6, 1088(s2)
	sd t6, 1120(s2)
	ld t6, 1096(s2)
	sd t6, 1128(s2)
	ld t6, 1104(s2)
	sd t6, 1136(s2)
	ld t6, 1112(s2)
	sd t6, 1144(s2)
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1088(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1096(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1104(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1112(s2)
	j 25f
24:
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1120(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1128(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1136(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1144(s2)
25:
	lui t0, 8192
	addiw t0, t0, 0
	sw t0, 1072(s2)
	addi t0, zero, 0
	sw t0, 1076(s2)
	addi t2, s8, 1
	srli t0, t2, 24
	sb t0, 1080(s2)
	srli t0, t2, 16
	sb t0, 1081(s2)
	srli t0, t2, 8
	sb t0, 1082(s2)
	srli t0, t2, 0
	sb t0, 1083(s2)
	srli s9, s9, 1
	srli t0, s9, 24
	sb t0, 1084(s2)
	srli t0, s9, 16
	sb t0, 1085(s2)
	srli t0, s9, 8
	sb t0, 1086(s2)
	srli t0, s9, 0
	sb t0, 1087(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 128
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash1_n32}
	addi s8, s8, 1
	addi t0, s8, -8
	bnez t0, 23b
	ld t6, 1088(s2)
	sd t6, 960(s2)
	ld t6, 1096(s2)
	sd t6, 968(s2)
	ld t6, 1104(s2)
	sd t6, 976(s2)
	ld t6, 1112(s2)
	sd t6, 984(s2)
	ld s3, 136(s2)
	ld s4, 144(s2)
	ld s5, 152(s2)
	ld s6, 160(s2)
	ld s7, 168(s2)
	ld s8, 176(s2)
	ld s9, 184(s2)
	ld ra, 192(s2)
	ld s2, 128(s2)
	ret
	.p2align 6
	.option pop
