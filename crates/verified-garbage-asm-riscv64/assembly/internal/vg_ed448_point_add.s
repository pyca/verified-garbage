// The functions of `src/internal/vg_ed448_point_add.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_point_add:
	.option push
	.option arch, +m, +c
	sd ra, 936(a3)
	addi a4, a3, 112
	addi a5, a3, 280
	call {vg_x448_mul}
	sd t3, 560(a3)
	sd t4, 568(a3)
	sd t5, 576(a3)
	sd t6, 584(a3)
	sd a1, 592(a3)
	sd a2, 600(a3)
	sd a4, 608(a3)
	addi a4, a3, 560
	call {vg_x448_square}
	sd t3, 448(a3)
	sd t4, 456(a3)
	sd t5, 464(a3)
	sd t6, 472(a3)
	sd a1, 480(a3)
	sd a2, 488(a3)
	sd a4, 496(a3)
	addi a4, a3, 56
	addi a5, a3, 168
	call {vg_x448_mul}
	sd t3, 616(a3)
	sd t4, 624(a3)
	sd t5, 632(a3)
	sd t6, 640(a3)
	sd a1, 648(a3)
	sd a2, 656(a3)
	sd a4, 664(a3)
	addi a4, a3, 0
	addi a5, a3, 224
	call {vg_x448_mul}
	sd t3, 672(a3)
	sd t4, 680(a3)
	sd t5, 688(a3)
	sd t6, 696(a3)
	sd a1, 704(a3)
	sd a2, 712(a3)
	sd a4, 720(a3)
	addi a4, a3, 336
	addi a5, a3, 616
	call {vg_x448_mul}
	sd t3, 504(a3)
	sd t4, 512(a3)
	sd t5, 520(a3)
	sd t6, 528(a3)
	sd a1, 536(a3)
	sd a2, 544(a3)
	sd a4, 552(a3)
	addi a4, a3, 504
	addi a5, a3, 672
	call {vg_x448_mul}
	sd t3, 504(a3)
	sd t4, 512(a3)
	sd t5, 520(a3)
	sd t6, 528(a3)
	sd a1, 536(a3)
	sd a2, 544(a3)
	sd a4, 552(a3)
	ld t3, 448(a3)
	ld a7, 504(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 456(a3)
	ld a7, 512(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 464(a3)
	ld a7, 520(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 472(a3)
	ld a7, 528(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	ld a1, 480(a3)
	ld a7, 536(a3)
	sltu a6, a1, a7
	sub a1, a1, a7
	sltu a7, a1, a5
	sub a1, a1, a5
	add a5, a6, a7
	ld a2, 488(a3)
	ld a7, 544(a3)
	sltu a6, a2, a7
	sub a2, a2, a7
	sltu a7, a2, a5
	sub a2, a2, a5
	add a5, a6, a7
	ld a4, 496(a3)
	ld a7, 552(a3)
	sltu a6, a4, a7
	sub a4, a4, a7
	sltu a7, a4, a5
	sub a4, a4, a5
	add a5, a6, a7
	sltu t0, t3, a5
	sub t3, t3, a5
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a7, t6, t0
	sub t6, t6, t0
	slli t0, a5, 32
	sltu a5, t6, t0
	sub t6, t6, t0
	add a7, a7, a5
	sltu t0, a1, a7
	sub a1, a1, a7
	sltu a7, a2, t0
	sub a2, a2, t0
	sltu a5, a4, a7
	sub a4, a4, a7
	sltu t0, t3, a5
	sub t3, t3, a5
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a7, t6, t0
	sub t6, t6, t0
	slli t0, a5, 32
	sltu a5, t6, t0
	sub t6, t6, t0
	add a7, a7, a5
	sltu t0, a1, a7
	sub a1, a1, a7
	sltu a7, a2, t0
	sub a2, a2, t0
	sltu a5, a4, a7
	sub a4, a4, a7
	sd t3, 728(a3)
	sd t4, 736(a3)
	sd t5, 744(a3)
	sd t6, 752(a3)
	sd a1, 760(a3)
	sd a2, 768(a3)
	sd a4, 776(a3)
	ld t3, 448(a3)
	ld a7, 504(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 456(a3)
	ld a7, 512(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 464(a3)
	ld a7, 520(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 472(a3)
	ld a7, 528(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	ld a1, 480(a3)
	ld a7, 536(a3)
	add a1, a1, a7
	sltu a6, a1, a7
	add a1, a1, a5
	sltu a7, a1, a5
	add a5, a6, a7
	ld a2, 488(a3)
	ld a7, 544(a3)
	add a2, a2, a7
	sltu a6, a2, a7
	add a2, a2, a5
	sltu a7, a2, a5
	add a5, a6, a7
	ld a4, 496(a3)
	ld a7, 552(a3)
	add a4, a4, a7
	sltu a6, a4, a7
	add a4, a4, a5
	sltu a7, a4, a5
	add a5, a6, a7
	add t3, t3, a5
	sltu t0, t3, a5
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu t0, t6, t0
	slli a7, a5, 32
	add t6, t6, a7
	sltu a7, t6, a7
	add t0, t0, a7
	add a1, a1, t0
	sltu t0, a1, t0
	add a2, a2, t0
	sltu t0, a2, t0
	add a4, a4, t0
	sltu a5, a4, t0
	add t3, t3, a5
	sltu t0, t3, a5
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu t0, t6, t0
	slli a7, a5, 32
	add t6, t6, a7
	sltu a7, t6, a7
	add t0, t0, a7
	add a1, a1, t0
	sltu t0, a1, t0
	add a2, a2, t0
	sltu t0, a2, t0
	add a4, a4, t0
	sltu a5, a4, t0
	sd t3, 784(a3)
	sd t4, 792(a3)
	sd t5, 800(a3)
	sd t6, 808(a3)
	sd a1, 816(a3)
	sd a2, 824(a3)
	sd a4, 832(a3)
	ld t3, 56(a3)
	ld a7, 0(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 64(a3)
	ld a7, 8(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 72(a3)
	ld a7, 16(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 80(a3)
	ld a7, 24(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	ld a1, 88(a3)
	ld a7, 32(a3)
	add a1, a1, a7
	sltu a6, a1, a7
	add a1, a1, a5
	sltu a7, a1, a5
	add a5, a6, a7
	ld a2, 96(a3)
	ld a7, 40(a3)
	add a2, a2, a7
	sltu a6, a2, a7
	add a2, a2, a5
	sltu a7, a2, a5
	add a5, a6, a7
	ld a4, 104(a3)
	ld a7, 48(a3)
	add a4, a4, a7
	sltu a6, a4, a7
	add a4, a4, a5
	sltu a7, a4, a5
	add a5, a6, a7
	add t3, t3, a5
	sltu t0, t3, a5
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu t0, t6, t0
	slli a7, a5, 32
	add t6, t6, a7
	sltu a7, t6, a7
	add t0, t0, a7
	add a1, a1, t0
	sltu t0, a1, t0
	add a2, a2, t0
	sltu t0, a2, t0
	add a4, a4, t0
	sltu a5, a4, t0
	add t3, t3, a5
	sltu t0, t3, a5
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu t0, t6, t0
	slli a7, a5, 32
	add t6, t6, a7
	sltu a7, t6, a7
	add t0, t0, a7
	add a1, a1, t0
	sltu t0, a1, t0
	add a2, a2, t0
	sltu t0, a2, t0
	add a4, a4, t0
	sltu a5, a4, t0
	sd t3, 840(a3)
	sd t4, 848(a3)
	sd t5, 856(a3)
	sd t6, 864(a3)
	sd a1, 872(a3)
	sd a2, 880(a3)
	sd a4, 888(a3)
	ld t3, 168(a3)
	ld a7, 224(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 176(a3)
	ld a7, 232(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 184(a3)
	ld a7, 240(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 192(a3)
	ld a7, 248(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	ld a1, 200(a3)
	ld a7, 256(a3)
	add a1, a1, a7
	sltu a6, a1, a7
	add a1, a1, a5
	sltu a7, a1, a5
	add a5, a6, a7
	ld a2, 208(a3)
	ld a7, 264(a3)
	add a2, a2, a7
	sltu a6, a2, a7
	add a2, a2, a5
	sltu a7, a2, a5
	add a5, a6, a7
	ld a4, 216(a3)
	ld a7, 272(a3)
	add a4, a4, a7
	sltu a6, a4, a7
	add a4, a4, a5
	sltu a7, a4, a5
	add a5, a6, a7
	add t3, t3, a5
	sltu t0, t3, a5
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu t0, t6, t0
	slli a7, a5, 32
	add t6, t6, a7
	sltu a7, t6, a7
	add t0, t0, a7
	add a1, a1, t0
	sltu t0, a1, t0
	add a2, a2, t0
	sltu t0, a2, t0
	add a4, a4, t0
	sltu a5, a4, t0
	add t3, t3, a5
	sltu t0, t3, a5
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu t0, t6, t0
	slli a7, a5, 32
	add t6, t6, a7
	sltu a7, t6, a7
	add t0, t0, a7
	add a1, a1, t0
	sltu t0, a1, t0
	add a2, a2, t0
	sltu t0, a2, t0
	add a4, a4, t0
	sltu a5, a4, t0
	sd t3, 392(a3)
	sd t4, 400(a3)
	sd t5, 408(a3)
	sd t6, 416(a3)
	sd a1, 424(a3)
	sd a2, 432(a3)
	sd a4, 440(a3)
	addi a4, a3, 840
	addi a5, a3, 392
	call {vg_x448_mul}
	sd t3, 840(a3)
	sd t4, 848(a3)
	sd t5, 856(a3)
	sd t6, 864(a3)
	sd a1, 872(a3)
	sd a2, 880(a3)
	sd a4, 888(a3)
	addi a4, a3, 560
	addi a5, a3, 728
	call {vg_x448_mul}
	sd t3, 392(a3)
	sd t4, 400(a3)
	sd t5, 408(a3)
	sd t6, 416(a3)
	sd a1, 424(a3)
	sd a2, 432(a3)
	sd a4, 440(a3)
	ld t3, 840(a3)
	ld a7, 616(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 848(a3)
	ld a7, 624(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 856(a3)
	ld a7, 632(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 864(a3)
	ld a7, 640(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	ld a1, 872(a3)
	ld a7, 648(a3)
	sltu a6, a1, a7
	sub a1, a1, a7
	sltu a7, a1, a5
	sub a1, a1, a5
	add a5, a6, a7
	ld a2, 880(a3)
	ld a7, 656(a3)
	sltu a6, a2, a7
	sub a2, a2, a7
	sltu a7, a2, a5
	sub a2, a2, a5
	add a5, a6, a7
	ld a4, 888(a3)
	ld a7, 664(a3)
	sltu a6, a4, a7
	sub a4, a4, a7
	sltu a7, a4, a5
	sub a4, a4, a5
	add a5, a6, a7
	sltu t0, t3, a5
	sub t3, t3, a5
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a7, t6, t0
	sub t6, t6, t0
	slli t0, a5, 32
	sltu a5, t6, t0
	sub t6, t6, t0
	add a7, a7, a5
	sltu t0, a1, a7
	sub a1, a1, a7
	sltu a7, a2, t0
	sub a2, a2, t0
	sltu a5, a4, a7
	sub a4, a4, a7
	sltu t0, t3, a5
	sub t3, t3, a5
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a7, t6, t0
	sub t6, t6, t0
	slli t0, a5, 32
	sltu a5, t6, t0
	sub t6, t6, t0
	add a7, a7, a5
	sltu t0, a1, a7
	sub a1, a1, a7
	sltu a7, a2, t0
	sub a2, a2, t0
	sltu a5, a4, a7
	sub a4, a4, a7
	sd t3, 840(a3)
	sd t4, 848(a3)
	sd t5, 856(a3)
	sd t6, 864(a3)
	sd a1, 872(a3)
	sd a2, 880(a3)
	sd a4, 888(a3)
	ld t3, 840(a3)
	ld a7, 672(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 848(a3)
	ld a7, 680(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 856(a3)
	ld a7, 688(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 864(a3)
	ld a7, 696(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	ld a1, 872(a3)
	ld a7, 704(a3)
	sltu a6, a1, a7
	sub a1, a1, a7
	sltu a7, a1, a5
	sub a1, a1, a5
	add a5, a6, a7
	ld a2, 880(a3)
	ld a7, 712(a3)
	sltu a6, a2, a7
	sub a2, a2, a7
	sltu a7, a2, a5
	sub a2, a2, a5
	add a5, a6, a7
	ld a4, 888(a3)
	ld a7, 720(a3)
	sltu a6, a4, a7
	sub a4, a4, a7
	sltu a7, a4, a5
	sub a4, a4, a5
	add a5, a6, a7
	sltu t0, t3, a5
	sub t3, t3, a5
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a7, t6, t0
	sub t6, t6, t0
	slli t0, a5, 32
	sltu a5, t6, t0
	sub t6, t6, t0
	add a7, a7, a5
	sltu t0, a1, a7
	sub a1, a1, a7
	sltu a7, a2, t0
	sub a2, a2, t0
	sltu a5, a4, a7
	sub a4, a4, a7
	sltu t0, t3, a5
	sub t3, t3, a5
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a7, t6, t0
	sub t6, t6, t0
	slli t0, a5, 32
	sltu a5, t6, t0
	sub t6, t6, t0
	add a7, a7, a5
	sltu t0, a1, a7
	sub a1, a1, a7
	sltu a7, a2, t0
	sub a2, a2, t0
	sltu a5, a4, a7
	sub a4, a4, a7
	sd t3, 840(a3)
	sd t4, 848(a3)
	sd t5, 856(a3)
	sd t6, 864(a3)
	sd a1, 872(a3)
	sd a2, 880(a3)
	sd a4, 888(a3)
	addi a4, a3, 392
	addi a5, a3, 840
	call {vg_x448_mul}
	sd t3, 392(a3)
	sd t4, 400(a3)
	sd t5, 408(a3)
	sd t6, 416(a3)
	sd a1, 424(a3)
	sd a2, 432(a3)
	sd a4, 440(a3)
	addi a4, a3, 560
	addi a5, a3, 784
	call {vg_x448_mul}
	sd t3, 448(a3)
	sd t4, 456(a3)
	sd t5, 464(a3)
	sd t6, 472(a3)
	sd a1, 480(a3)
	sd a2, 488(a3)
	sd a4, 496(a3)
	ld t3, 672(a3)
	ld a7, 616(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 680(a3)
	ld a7, 624(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 688(a3)
	ld a7, 632(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 696(a3)
	ld a7, 640(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	ld a1, 704(a3)
	ld a7, 648(a3)
	sltu a6, a1, a7
	sub a1, a1, a7
	sltu a7, a1, a5
	sub a1, a1, a5
	add a5, a6, a7
	ld a2, 712(a3)
	ld a7, 656(a3)
	sltu a6, a2, a7
	sub a2, a2, a7
	sltu a7, a2, a5
	sub a2, a2, a5
	add a5, a6, a7
	ld a4, 720(a3)
	ld a7, 664(a3)
	sltu a6, a4, a7
	sub a4, a4, a7
	sltu a7, a4, a5
	sub a4, a4, a5
	add a5, a6, a7
	sltu t0, t3, a5
	sub t3, t3, a5
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a7, t6, t0
	sub t6, t6, t0
	slli t0, a5, 32
	sltu a5, t6, t0
	sub t6, t6, t0
	add a7, a7, a5
	sltu t0, a1, a7
	sub a1, a1, a7
	sltu a7, a2, t0
	sub a2, a2, t0
	sltu a5, a4, a7
	sub a4, a4, a7
	sltu t0, t3, a5
	sub t3, t3, a5
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a7, t6, t0
	sub t6, t6, t0
	slli t0, a5, 32
	sltu a5, t6, t0
	sub t6, t6, t0
	add a7, a7, a5
	sltu t0, a1, a7
	sub a1, a1, a7
	sltu a7, a2, t0
	sub a2, a2, t0
	sltu a5, a4, a7
	sub a4, a4, a7
	sd t3, 840(a3)
	sd t4, 848(a3)
	sd t5, 856(a3)
	sd t6, 864(a3)
	sd a1, 872(a3)
	sd a2, 880(a3)
	sd a4, 888(a3)
	addi a4, a3, 448
	addi a5, a3, 840
	call {vg_x448_mul}
	sd t3, 448(a3)
	sd t4, 456(a3)
	sd t5, 464(a3)
	sd t6, 472(a3)
	sd a1, 480(a3)
	sd a2, 488(a3)
	sd a4, 496(a3)
	addi a4, a3, 728
	addi a5, a3, 784
	call {vg_x448_mul}
	sd t3, 504(a3)
	sd t4, 512(a3)
	sd t5, 520(a3)
	sd t6, 528(a3)
	sd a1, 536(a3)
	sd a2, 544(a3)
	sd a4, 552(a3)
	ld ra, 936(a3)
	ret
	.p2align 6
	.option pop
