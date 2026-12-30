// The functions of `src/internal/vg_x448_chain223.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x448_chain223:
	.option push
	.option arch, +m, +c
	ld t2, 952(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 112
	call {vg_x448_square}
	sd t3, 616(a3)
	sd t4, 624(a3)
	sd t5, 632(a3)
	sd t6, 640(a3)
	sd a1, 648(a3)
	sd a2, 656(a3)
	sd a4, 664(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 616
	addi a5, a3, 112
	call {vg_x448_mul}
	sd t3, 616(a3)
	sd t4, 624(a3)
	sd t5, 632(a3)
	sd t6, 640(a3)
	sd a1, 648(a3)
	sd a2, 656(a3)
	sd a4, 664(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 616
	call {vg_x448_square}
	sd t3, 672(a3)
	sd t4, 680(a3)
	sd t5, 688(a3)
	sd t6, 696(a3)
	sd a1, 704(a3)
	sd a2, 712(a3)
	sd a4, 720(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 672
	addi a5, zero, 1
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 672
	addi a5, a3, 616
	call {vg_x448_mul}
	sd t3, 672(a3)
	sd t4, 680(a3)
	sd t5, 688(a3)
	sd t6, 696(a3)
	sd a1, 704(a3)
	sd a2, 712(a3)
	sd a4, 720(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 672
	call {vg_x448_square}
	sd t3, 728(a3)
	sd t4, 736(a3)
	sd t5, 744(a3)
	sd t6, 752(a3)
	sd a1, 760(a3)
	sd a2, 768(a3)
	sd a4, 776(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 728
	addi a5, zero, 3
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 728
	addi a5, a3, 672
	call {vg_x448_mul}
	sd t3, 728(a3)
	sd t4, 736(a3)
	sd t5, 744(a3)
	sd t6, 752(a3)
	sd a1, 760(a3)
	sd a2, 768(a3)
	sd a4, 776(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 728
	call {vg_x448_square}
	sd t3, 784(a3)
	sd t4, 792(a3)
	sd t5, 800(a3)
	sd t6, 808(a3)
	sd a1, 816(a3)
	sd a2, 824(a3)
	sd a4, 832(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 784
	addi a5, zero, 7
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 784
	addi a5, a3, 728
	call {vg_x448_mul}
	sd t3, 784(a3)
	sd t4, 792(a3)
	sd t5, 800(a3)
	sd t6, 808(a3)
	sd a1, 816(a3)
	sd a2, 824(a3)
	sd a4, 832(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 784
	call {vg_x448_square}
	sd t3, 896(a3)
	sd t4, 904(a3)
	sd t5, 912(a3)
	sd t6, 920(a3)
	sd a1, 928(a3)
	sd a2, 936(a3)
	sd a4, 944(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 896
	addi a5, zero, 15
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 896
	addi a5, a3, 784
	call {vg_x448_mul}
	sd t3, 896(a3)
	sd t4, 904(a3)
	sd t5, 912(a3)
	sd t6, 920(a3)
	sd a1, 928(a3)
	sd a2, 936(a3)
	sd a4, 944(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 896
	call {vg_x448_square}
	sd t3, 280(a3)
	sd t4, 288(a3)
	sd t5, 296(a3)
	sd t6, 304(a3)
	sd a1, 312(a3)
	sd a2, 320(a3)
	sd a4, 328(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 280
	addi a5, zero, 31
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 280
	addi a5, a3, 896
	call {vg_x448_mul}
	sd t3, 280(a3)
	sd t4, 288(a3)
	sd t5, 296(a3)
	sd t6, 304(a3)
	sd a1, 312(a3)
	sd a2, 320(a3)
	sd a4, 328(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 280
	call {vg_x448_square}
	sd t3, 560(a3)
	sd t4, 568(a3)
	sd t5, 576(a3)
	sd t6, 584(a3)
	sd a1, 592(a3)
	sd a2, 600(a3)
	sd a4, 608(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, zero, 63
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, a3, 280
	call {vg_x448_mul}
	sd t3, 560(a3)
	sd t4, 568(a3)
	sd t5, 576(a3)
	sd t6, 584(a3)
	sd a1, 592(a3)
	sd a2, 600(a3)
	sd a4, 608(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, zero, 64
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, a3, 280
	call {vg_x448_mul}
	sd t3, 560(a3)
	sd t4, 568(a3)
	sd t5, 576(a3)
	sd t6, 584(a3)
	sd a1, 592(a3)
	sd a2, 600(a3)
	sd a4, 608(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, zero, 16
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, a3, 784
	call {vg_x448_mul}
	sd t3, 560(a3)
	sd t4, 568(a3)
	sd t5, 576(a3)
	sd t6, 584(a3)
	sd a1, 592(a3)
	sd a2, 600(a3)
	sd a4, 608(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, zero, 8
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, a3, 728
	call {vg_x448_mul}
	sd t3, 560(a3)
	sd t4, 568(a3)
	sd t5, 576(a3)
	sd t6, 584(a3)
	sd a1, 592(a3)
	sd a2, 600(a3)
	sd a4, 608(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, zero, 4
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, a3, 672
	call {vg_x448_mul}
	sd t3, 560(a3)
	sd t4, 568(a3)
	sd t5, 576(a3)
	sd t6, 584(a3)
	sd a1, 592(a3)
	sd a2, 600(a3)
	sd a4, 608(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, zero, 2
	call {vg_x448_square_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, a3, 616
	call {vg_x448_mul}
	sd t3, 560(a3)
	sd t4, 568(a3)
	sd t5, 576(a3)
	sd t6, 584(a3)
	sd a1, 592(a3)
	sd a2, 600(a3)
	sd a4, 608(a3)
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 624(a3)
	sd ra, 632(a3)
	addi a4, a3, 560
	call {vg_x448_square}
	sd t3, 840(a3)
	sd t4, 848(a3)
	sd t5, 856(a3)
	sd t6, 864(a3)
	sd a1, 872(a3)
	sd a2, 880(a3)
	sd a4, 888(a3)
	ld ra, 632(a3)
	ld t2, 624(a3)
	sd t2, 624(a3)
	sd ra, 632(a3)
	addi a4, a3, 840
	addi a5, a3, 112
	call {vg_x448_mul}
	sd t3, 840(a3)
	sd t4, 848(a3)
	sd t5, 856(a3)
	sd t6, 864(a3)
	sd a1, 872(a3)
	sd a2, 880(a3)
	sd a4, 888(a3)
	ld ra, 632(a3)
	ld t2, 624(a3)
	ret
	.p2align 6
	.option pop
