// The functions of `src/internal/vg_chacha20_poly1305_seal_core.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_seal_core:
	.option push
	.option arch, +m, +c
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
	ret
	.p2align 6
	.option pop
