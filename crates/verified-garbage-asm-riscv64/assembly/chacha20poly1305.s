// The functions of `src/chacha20poly1305.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_seal:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -624
	ld zero, 0(sp)
	addi a7, sp, 0
	addi t6, a4, 0
	addi t0, a7, 7
	andi t0, t0, -8
	sd s7, 560(t0)
	sd s8, 568(t0)
	sd s9, 576(t0)
	sd s10, 584(t0)
	sd s11, 592(t0)
	sd ra, 600(t0)
	sd s6, 608(t0)
	addi s7, a2, 0
	addi s8, a3, 0
	addi s9, a4, 0
	addi s10, a5, 0
	addi s11, a6, 0
	addi s6, t6, 0
	addi t1, zero, 101
	sb t1, 0(t0)
	addi t1, zero, 120
	sb t1, 1(t0)
	addi t1, zero, 112
	sb t1, 2(t0)
	addi t1, zero, 97
	sb t1, 3(t0)
	addi t1, zero, 110
	sb t1, 4(t0)
	addi t1, zero, 100
	sb t1, 5(t0)
	addi t1, zero, 32
	sb t1, 6(t0)
	addi t1, zero, 51
	sb t1, 7(t0)
	addi t1, zero, 50
	sb t1, 8(t0)
	addi t1, zero, 45
	sb t1, 9(t0)
	addi t1, zero, 98
	sb t1, 10(t0)
	addi t1, zero, 121
	sb t1, 11(t0)
	addi t1, zero, 116
	sb t1, 12(t0)
	addi t1, zero, 101
	sb t1, 13(t0)
	addi t1, zero, 32
	sb t1, 14(t0)
	addi t1, zero, 107
	sb t1, 15(t0)
	lbu t1, 0(a0)
	sb t1, 16(t0)
	lbu t1, 1(a0)
	sb t1, 17(t0)
	lbu t1, 2(a0)
	sb t1, 18(t0)
	lbu t1, 3(a0)
	sb t1, 19(t0)
	lbu t1, 4(a0)
	sb t1, 20(t0)
	lbu t1, 5(a0)
	sb t1, 21(t0)
	lbu t1, 6(a0)
	sb t1, 22(t0)
	lbu t1, 7(a0)
	sb t1, 23(t0)
	lbu t1, 8(a0)
	sb t1, 24(t0)
	lbu t1, 9(a0)
	sb t1, 25(t0)
	lbu t1, 10(a0)
	sb t1, 26(t0)
	lbu t1, 11(a0)
	sb t1, 27(t0)
	lbu t1, 12(a0)
	sb t1, 28(t0)
	lbu t1, 13(a0)
	sb t1, 29(t0)
	lbu t1, 14(a0)
	sb t1, 30(t0)
	lbu t1, 15(a0)
	sb t1, 31(t0)
	lbu t1, 16(a0)
	sb t1, 32(t0)
	lbu t1, 17(a0)
	sb t1, 33(t0)
	lbu t1, 18(a0)
	sb t1, 34(t0)
	lbu t1, 19(a0)
	sb t1, 35(t0)
	lbu t1, 20(a0)
	sb t1, 36(t0)
	lbu t1, 21(a0)
	sb t1, 37(t0)
	lbu t1, 22(a0)
	sb t1, 38(t0)
	lbu t1, 23(a0)
	sb t1, 39(t0)
	lbu t1, 24(a0)
	sb t1, 40(t0)
	lbu t1, 25(a0)
	sb t1, 41(t0)
	lbu t1, 26(a0)
	sb t1, 42(t0)
	lbu t1, 27(a0)
	sb t1, 43(t0)
	lbu t1, 28(a0)
	sb t1, 44(t0)
	lbu t1, 29(a0)
	sb t1, 45(t0)
	lbu t1, 30(a0)
	sb t1, 46(t0)
	lbu t1, 31(a0)
	sb t1, 47(t0)
	addi t1, zero, 0
	sb t1, 48(t0)
	addi t1, zero, 0
	sb t1, 49(t0)
	addi t1, zero, 0
	sb t1, 50(t0)
	addi t1, zero, 0
	sb t1, 51(t0)
	lbu t1, 0(a1)
	sb t1, 52(t0)
	lbu t1, 1(a1)
	sb t1, 53(t0)
	lbu t1, 2(a1)
	sb t1, 54(t0)
	lbu t1, 3(a1)
	sb t1, 55(t0)
	lbu t1, 4(a1)
	sb t1, 56(t0)
	lbu t1, 5(a1)
	sb t1, 57(t0)
	lbu t1, 6(a1)
	sb t1, 58(t0)
	lbu t1, 7(a1)
	sb t1, 59(t0)
	lbu t1, 8(a1)
	sb t1, 60(t0)
	lbu t1, 9(a1)
	sb t1, 61(t0)
	lbu t1, 10(a1)
	sb t1, 62(t0)
	lbu t1, 11(a1)
	sb t1, 63(t0)
	addi t1, zero, 0
	sd t1, 512(t0)
	sd t1, 520(t0)
	sd s8, 528(t0)
	sd s10, 536(t0)
	addi a0, t0, 0
	addi a1, a0, 64
	call {vg_chacha20_block}
	addi a1, a0, 64
	addi a0, a0, 384
	call {vg_poly1305_init_core}
	addi a1, zero, 0
	addi a2, s7, 0
	addi a3, s8, 0
	call {vg_poly1305_update_core}
	addi a1, s8, 0
	addi a3, zero, 0
	sub a3, a3, s8
	andi a3, a3, 15
	addi a2, a0, 128
	call {vg_poly1305_update_core}
	addi a0, a0, -384
	addi t0, zero, 1
	sb t0, 48(a0)
	addi a1, s9, 0
	addi a2, s10, 0
	addi a3, a0, 64
	addi a4, s6, 0
	call {vg_chacha20_xor}
	addi a0, a0, 384
	addi a1, s8, 15
	andi a1, a1, -16
	addi a2, s9, 0
	addi a3, s10, 0
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	add a1, a1, s10
	addi a3, zero, 0
	sub a3, a3, s10
	andi a3, a3, 15
	addi a2, a0, 128
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	addi t0, s10, 15
	andi t0, t0, -16
	add a1, a1, t0
	addi a2, a0, 144
	addi a3, zero, 16
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	addi t0, s10, 15
	andi t0, t0, -16
	add a1, a1, t0
	addi a1, a1, 16
	addi a2, s11, 0
	call {vg_poly1305_finalize_core}
	addi t0, a0, -384
	ld s7, 560(t0)
	ld s8, 568(t0)
	ld s9, 576(t0)
	ld s10, 584(t0)
	ld s11, 592(t0)
	ld ra, 600(t0)
	ld s6, 608(t0)
	addi t5, sp, 0
	addi t6, zero, 0
	addi t4, t5, 576
20:
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	sd t6, 32(t5)
	sd t6, 40(t5)
	sd t6, 48(t5)
	sd t6, 56(t5)
	addi t5, t5, 64
	bne t5, t4, 20b
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	sd t6, 32(t5)
	sd t6, 40(t5)
	addi sp, sp, 624
	addi t0, zero, 0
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
	addi a0, zero, 0
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop

vg_chacha20_poly1305_open:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -624
	ld zero, 0(sp)
	addi a7, sp, 0
	addi t6, a4, 0
	addi t0, a7, 7
	andi t0, t0, -8
	sd s7, 560(t0)
	sd s8, 568(t0)
	sd s9, 576(t0)
	sd s10, 584(t0)
	sd s11, 592(t0)
	sd ra, 600(t0)
	sd s6, 608(t0)
	addi s7, a2, 0
	addi s8, a3, 0
	addi s9, a4, 0
	addi s10, a5, 0
	addi s11, a6, 0
	addi s6, t6, 0
	addi t1, zero, 101
	sb t1, 0(t0)
	addi t1, zero, 120
	sb t1, 1(t0)
	addi t1, zero, 112
	sb t1, 2(t0)
	addi t1, zero, 97
	sb t1, 3(t0)
	addi t1, zero, 110
	sb t1, 4(t0)
	addi t1, zero, 100
	sb t1, 5(t0)
	addi t1, zero, 32
	sb t1, 6(t0)
	addi t1, zero, 51
	sb t1, 7(t0)
	addi t1, zero, 50
	sb t1, 8(t0)
	addi t1, zero, 45
	sb t1, 9(t0)
	addi t1, zero, 98
	sb t1, 10(t0)
	addi t1, zero, 121
	sb t1, 11(t0)
	addi t1, zero, 116
	sb t1, 12(t0)
	addi t1, zero, 101
	sb t1, 13(t0)
	addi t1, zero, 32
	sb t1, 14(t0)
	addi t1, zero, 107
	sb t1, 15(t0)
	lbu t1, 0(a0)
	sb t1, 16(t0)
	lbu t1, 1(a0)
	sb t1, 17(t0)
	lbu t1, 2(a0)
	sb t1, 18(t0)
	lbu t1, 3(a0)
	sb t1, 19(t0)
	lbu t1, 4(a0)
	sb t1, 20(t0)
	lbu t1, 5(a0)
	sb t1, 21(t0)
	lbu t1, 6(a0)
	sb t1, 22(t0)
	lbu t1, 7(a0)
	sb t1, 23(t0)
	lbu t1, 8(a0)
	sb t1, 24(t0)
	lbu t1, 9(a0)
	sb t1, 25(t0)
	lbu t1, 10(a0)
	sb t1, 26(t0)
	lbu t1, 11(a0)
	sb t1, 27(t0)
	lbu t1, 12(a0)
	sb t1, 28(t0)
	lbu t1, 13(a0)
	sb t1, 29(t0)
	lbu t1, 14(a0)
	sb t1, 30(t0)
	lbu t1, 15(a0)
	sb t1, 31(t0)
	lbu t1, 16(a0)
	sb t1, 32(t0)
	lbu t1, 17(a0)
	sb t1, 33(t0)
	lbu t1, 18(a0)
	sb t1, 34(t0)
	lbu t1, 19(a0)
	sb t1, 35(t0)
	lbu t1, 20(a0)
	sb t1, 36(t0)
	lbu t1, 21(a0)
	sb t1, 37(t0)
	lbu t1, 22(a0)
	sb t1, 38(t0)
	lbu t1, 23(a0)
	sb t1, 39(t0)
	lbu t1, 24(a0)
	sb t1, 40(t0)
	lbu t1, 25(a0)
	sb t1, 41(t0)
	lbu t1, 26(a0)
	sb t1, 42(t0)
	lbu t1, 27(a0)
	sb t1, 43(t0)
	lbu t1, 28(a0)
	sb t1, 44(t0)
	lbu t1, 29(a0)
	sb t1, 45(t0)
	lbu t1, 30(a0)
	sb t1, 46(t0)
	lbu t1, 31(a0)
	sb t1, 47(t0)
	addi t1, zero, 0
	sb t1, 48(t0)
	addi t1, zero, 0
	sb t1, 49(t0)
	addi t1, zero, 0
	sb t1, 50(t0)
	addi t1, zero, 0
	sb t1, 51(t0)
	lbu t1, 0(a1)
	sb t1, 52(t0)
	lbu t1, 1(a1)
	sb t1, 53(t0)
	lbu t1, 2(a1)
	sb t1, 54(t0)
	lbu t1, 3(a1)
	sb t1, 55(t0)
	lbu t1, 4(a1)
	sb t1, 56(t0)
	lbu t1, 5(a1)
	sb t1, 57(t0)
	lbu t1, 6(a1)
	sb t1, 58(t0)
	lbu t1, 7(a1)
	sb t1, 59(t0)
	lbu t1, 8(a1)
	sb t1, 60(t0)
	lbu t1, 9(a1)
	sb t1, 61(t0)
	lbu t1, 10(a1)
	sb t1, 62(t0)
	lbu t1, 11(a1)
	sb t1, 63(t0)
	addi t1, zero, 0
	sd t1, 512(t0)
	sd t1, 520(t0)
	sd s8, 528(t0)
	sd s10, 536(t0)
	addi a0, t0, 0
	addi a1, a0, 64
	call {vg_chacha20_block}
	addi a1, a0, 64
	addi a0, a0, 384
	call {vg_poly1305_init_core}
	addi a1, zero, 0
	addi a2, s7, 0
	addi a3, s8, 0
	call {vg_poly1305_update_core}
	addi a1, s8, 0
	addi a3, zero, 0
	sub a3, a3, s8
	andi a3, a3, 15
	addi a2, a0, 128
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	addi a2, s9, 0
	addi a3, s10, 0
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	add a1, a1, s10
	addi a3, zero, 0
	sub a3, a3, s10
	andi a3, a3, 15
	addi a2, a0, 128
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	addi t0, s10, 15
	andi t0, t0, -16
	add a1, a1, t0
	addi a2, a0, 144
	addi a3, zero, 16
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	addi t0, s10, 15
	andi t0, t0, -16
	add a1, a1, t0
	addi a1, a1, 16
	addi a2, a0, 160
	call {vg_poly1305_finalize_core}
	addi a0, a0, -384
	addi t0, zero, 1
	sb t0, 48(a0)
	addi a1, s9, 0
	addi a2, s10, 0
	addi a3, a0, 64
	addi a4, s6, 0
	call {vg_chacha20_xor}
	addi a0, a0, 384
	addi t0, a0, -384
	addi t1, zero, 0
	lbu t2, 544(t0)
	lbu t3, 0(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 545(t0)
	lbu t3, 1(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 546(t0)
	lbu t3, 2(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 547(t0)
	lbu t3, 3(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 548(t0)
	lbu t3, 4(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 549(t0)
	lbu t3, 5(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 550(t0)
	lbu t3, 6(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 551(t0)
	lbu t3, 7(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 552(t0)
	lbu t3, 8(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 553(t0)
	lbu t3, 9(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 554(t0)
	lbu t3, 10(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 555(t0)
	lbu t3, 11(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 556(t0)
	lbu t3, 12(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 557(t0)
	lbu t3, 13(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 558(t0)
	lbu t3, 14(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 559(t0)
	lbu t3, 15(s11)
	xor t2, t2, t3
	or t1, t1, t2
	addi t2, zero, 1
	sltu t1, t1, t2
	beqz t1, 20f
	j 21f
20:
	addi t2, s6, 0
	addi t3, s10, 0
	beqz t3, 22f
23:
	sb t1, 0(t2)
	addi t2, t2, 1
	addi t3, t3, -1
	bnez t3, 23b
22:
21:
	ld s7, 560(t0)
	ld s8, 568(t0)
	ld s9, 576(t0)
	ld s10, 584(t0)
	ld s11, 592(t0)
	ld ra, 600(t0)
	ld s6, 608(t0)
	addi a0, t1, 0
	addi t5, sp, 0
	addi t6, zero, 0
	addi t4, t5, 576
24:
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	sd t6, 32(t5)
	sd t6, 40(t5)
	sd t6, 48(t5)
	sd t6, 56(t5)
	addi t5, t5, 64
	bne t5, t4, 24b
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	sd t6, 32(t5)
	sd t6, 40(t5)
	addi sp, sp, 624
	addi t0, zero, 0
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
	addiw a0, a0, 0
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop

vg_chacha20_poly1305_open_to:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t0, sp, 0
	ld t1, 32(t0)
	sd t1, 0(t0)
	addi sp, sp, -640
	ld zero, 0(sp)
	addi t0, sp, 0
	addi t1, t0, 640
	ld t1, 0(t1)
	sd t1, 0(t0)
	addi t1, t0, 16
	sd t1, 8(t0)
	addi t6, a6, 0
	addi t0, sp, 0
	ld a6, 0(t0)
	ld a7, 8(t0)
	addi t0, a7, 7
	andi t0, t0, -8
	sd s7, 560(t0)
	sd s8, 568(t0)
	sd s9, 576(t0)
	sd s10, 584(t0)
	sd s11, 592(t0)
	sd ra, 600(t0)
	sd s6, 608(t0)
	addi s7, a2, 0
	addi s8, a3, 0
	addi s9, a4, 0
	addi s10, a5, 0
	addi s11, a6, 0
	addi s6, t6, 0
	addi t1, zero, 101
	sb t1, 0(t0)
	addi t1, zero, 120
	sb t1, 1(t0)
	addi t1, zero, 112
	sb t1, 2(t0)
	addi t1, zero, 97
	sb t1, 3(t0)
	addi t1, zero, 110
	sb t1, 4(t0)
	addi t1, zero, 100
	sb t1, 5(t0)
	addi t1, zero, 32
	sb t1, 6(t0)
	addi t1, zero, 51
	sb t1, 7(t0)
	addi t1, zero, 50
	sb t1, 8(t0)
	addi t1, zero, 45
	sb t1, 9(t0)
	addi t1, zero, 98
	sb t1, 10(t0)
	addi t1, zero, 121
	sb t1, 11(t0)
	addi t1, zero, 116
	sb t1, 12(t0)
	addi t1, zero, 101
	sb t1, 13(t0)
	addi t1, zero, 32
	sb t1, 14(t0)
	addi t1, zero, 107
	sb t1, 15(t0)
	lbu t1, 0(a0)
	sb t1, 16(t0)
	lbu t1, 1(a0)
	sb t1, 17(t0)
	lbu t1, 2(a0)
	sb t1, 18(t0)
	lbu t1, 3(a0)
	sb t1, 19(t0)
	lbu t1, 4(a0)
	sb t1, 20(t0)
	lbu t1, 5(a0)
	sb t1, 21(t0)
	lbu t1, 6(a0)
	sb t1, 22(t0)
	lbu t1, 7(a0)
	sb t1, 23(t0)
	lbu t1, 8(a0)
	sb t1, 24(t0)
	lbu t1, 9(a0)
	sb t1, 25(t0)
	lbu t1, 10(a0)
	sb t1, 26(t0)
	lbu t1, 11(a0)
	sb t1, 27(t0)
	lbu t1, 12(a0)
	sb t1, 28(t0)
	lbu t1, 13(a0)
	sb t1, 29(t0)
	lbu t1, 14(a0)
	sb t1, 30(t0)
	lbu t1, 15(a0)
	sb t1, 31(t0)
	lbu t1, 16(a0)
	sb t1, 32(t0)
	lbu t1, 17(a0)
	sb t1, 33(t0)
	lbu t1, 18(a0)
	sb t1, 34(t0)
	lbu t1, 19(a0)
	sb t1, 35(t0)
	lbu t1, 20(a0)
	sb t1, 36(t0)
	lbu t1, 21(a0)
	sb t1, 37(t0)
	lbu t1, 22(a0)
	sb t1, 38(t0)
	lbu t1, 23(a0)
	sb t1, 39(t0)
	lbu t1, 24(a0)
	sb t1, 40(t0)
	lbu t1, 25(a0)
	sb t1, 41(t0)
	lbu t1, 26(a0)
	sb t1, 42(t0)
	lbu t1, 27(a0)
	sb t1, 43(t0)
	lbu t1, 28(a0)
	sb t1, 44(t0)
	lbu t1, 29(a0)
	sb t1, 45(t0)
	lbu t1, 30(a0)
	sb t1, 46(t0)
	lbu t1, 31(a0)
	sb t1, 47(t0)
	addi t1, zero, 0
	sb t1, 48(t0)
	addi t1, zero, 0
	sb t1, 49(t0)
	addi t1, zero, 0
	sb t1, 50(t0)
	addi t1, zero, 0
	sb t1, 51(t0)
	lbu t1, 0(a1)
	sb t1, 52(t0)
	lbu t1, 1(a1)
	sb t1, 53(t0)
	lbu t1, 2(a1)
	sb t1, 54(t0)
	lbu t1, 3(a1)
	sb t1, 55(t0)
	lbu t1, 4(a1)
	sb t1, 56(t0)
	lbu t1, 5(a1)
	sb t1, 57(t0)
	lbu t1, 6(a1)
	sb t1, 58(t0)
	lbu t1, 7(a1)
	sb t1, 59(t0)
	lbu t1, 8(a1)
	sb t1, 60(t0)
	lbu t1, 9(a1)
	sb t1, 61(t0)
	lbu t1, 10(a1)
	sb t1, 62(t0)
	lbu t1, 11(a1)
	sb t1, 63(t0)
	addi t1, zero, 0
	sd t1, 512(t0)
	sd t1, 520(t0)
	sd s8, 528(t0)
	sd s10, 536(t0)
	addi a0, t0, 0
	addi a1, a0, 64
	call {vg_chacha20_block}
	addi a1, a0, 64
	addi a0, a0, 384
	call {vg_poly1305_init_core}
	addi a1, zero, 0
	addi a2, s7, 0
	addi a3, s8, 0
	call {vg_poly1305_update_core}
	addi a1, s8, 0
	addi a3, zero, 0
	sub a3, a3, s8
	andi a3, a3, 15
	addi a2, a0, 128
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	addi a2, s9, 0
	addi a3, s10, 0
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	add a1, a1, s10
	addi a3, zero, 0
	sub a3, a3, s10
	andi a3, a3, 15
	addi a2, a0, 128
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	addi t0, s10, 15
	andi t0, t0, -16
	add a1, a1, t0
	addi a2, a0, 144
	addi a3, zero, 16
	call {vg_poly1305_update_core}
	addi a1, s8, 15
	andi a1, a1, -16
	addi t0, s10, 15
	andi t0, t0, -16
	add a1, a1, t0
	addi a1, a1, 16
	addi a2, a0, 160
	call {vg_poly1305_finalize_core}
	addi a0, a0, -384
	addi t0, zero, 1
	sb t0, 48(a0)
	addi a1, s9, 0
	addi a2, s10, 0
	addi a3, a0, 64
	addi a4, s6, 0
	call {vg_chacha20_xor}
	addi a0, a0, 384
	addi t0, a0, -384
	addi t1, zero, 0
	lbu t2, 544(t0)
	lbu t3, 0(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 545(t0)
	lbu t3, 1(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 546(t0)
	lbu t3, 2(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 547(t0)
	lbu t3, 3(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 548(t0)
	lbu t3, 4(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 549(t0)
	lbu t3, 5(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 550(t0)
	lbu t3, 6(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 551(t0)
	lbu t3, 7(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 552(t0)
	lbu t3, 8(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 553(t0)
	lbu t3, 9(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 554(t0)
	lbu t3, 10(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 555(t0)
	lbu t3, 11(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 556(t0)
	lbu t3, 12(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 557(t0)
	lbu t3, 13(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 558(t0)
	lbu t3, 14(s11)
	xor t2, t2, t3
	or t1, t1, t2
	lbu t2, 559(t0)
	lbu t3, 15(s11)
	xor t2, t2, t3
	or t1, t1, t2
	addi t2, zero, 1
	sltu t1, t1, t2
	beqz t1, 20f
	j 21f
20:
	addi t2, s6, 0
	addi t3, s10, 0
	beqz t3, 22f
23:
	sb t1, 0(t2)
	addi t2, t2, 1
	addi t3, t3, -1
	bnez t3, 23b
22:
21:
	ld s7, 560(t0)
	ld s8, 568(t0)
	ld s9, 576(t0)
	ld s10, 584(t0)
	ld s11, 592(t0)
	ld ra, 600(t0)
	ld s6, 608(t0)
	addi a0, t1, 0
	addi t5, sp, 16
	addi t6, zero, 0
	addi t4, t5, 576
24:
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	sd t6, 32(t5)
	sd t6, 40(t5)
	sd t6, 48(t5)
	sd t6, 56(t5)
	addi t5, t5, 64
	bne t5, t4, 24b
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	sd t6, 32(t5)
	sd t6, 40(t5)
	addi sp, sp, 640
	addi t0, zero, 0
	addi sp, sp, -640
	ld zero, 0(sp)
	addi t1, sp, 0
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 640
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
	addiw a0, a0, 0
	addi sp, sp, 16
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop

vg_chacha20_poly1305_seal_gather:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t0, sp, 0
	ld t1, 32(t0)
	sd t1, 0(t0)
	addi sp, sp, -16
	sd ra, 8(sp)
	addi t5, sp, 16
	ld t5, 0(t5)
	addi t6, a6, 0
	beqz a5, 20f
21:
	lbu t0, 0(a4)
	lbu t3, 1(a4)
	slli t3, t3, 8
	or t0, t0, t3
	lbu t3, 2(a4)
	slli t3, t3, 16
	or t0, t0, t3
	lbu t3, 3(a4)
	slli t3, t3, 24
	or t0, t0, t3
	lbu t4, 4(a4)
	lbu t3, 5(a4)
	slli t3, t3, 8
	or t4, t4, t3
	lbu t3, 6(a4)
	slli t3, t3, 16
	or t4, t4, t3
	lbu t3, 7(a4)
	slli t3, t3, 24
	or t4, t4, t3
	slli t4, t4, 32
	or t0, t0, t4
	lbu t1, 8(a4)
	lbu t3, 9(a4)
	slli t3, t3, 8
	or t1, t1, t3
	lbu t3, 10(a4)
	slli t3, t3, 16
	or t1, t1, t3
	lbu t3, 11(a4)
	slli t3, t3, 24
	or t1, t1, t3
	lbu t4, 12(a4)
	lbu t3, 13(a4)
	slli t3, t3, 8
	or t4, t4, t3
	lbu t3, 14(a4)
	slli t3, t3, 16
	or t4, t4, t3
	lbu t3, 15(a4)
	slli t3, t3, 24
	or t4, t4, t3
	slli t4, t4, 32
	or t1, t1, t4
	addi a4, a4, 16
	beqz t1, 22f
23:
	lbu t2, 0(t0)
	sb t2, 0(a6)
	addi t0, t0, 1
	addi a6, a6, 1
	addi t1, t1, -1
	bnez t1, 23b
22:
	addi a5, a5, -1
	bnez a5, 21b
20:
	addi a4, t6, 0
	addi a5, a7, 0
	addi a6, t5, 0
	call {vg_chacha20_poly1305_seal_core}
	ld ra, 8(sp)
	addi sp, sp, 16
	addi t0, zero, 0
	addi sp, sp, -640
	ld zero, 0(sp)
	addi t1, sp, 0
	sd t0, 624(t1)
	sd t0, 632(t1)
	addi sp, sp, 640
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
	addi a0, zero, 0
	addi sp, sp, 16
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
