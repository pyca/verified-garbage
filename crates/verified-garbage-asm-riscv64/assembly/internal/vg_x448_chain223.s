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
	addi a4, a3, 616
	addi a5, a3, 112
	call {vg_x448_square_to}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 616
	addi a5, a3, 112
	call {vg_x448_mul_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 672
	addi a5, a3, 616
	call {vg_x448_square_to}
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
	call {vg_x448_mul_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 728
	addi a5, a3, 672
	call {vg_x448_square_to}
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
	call {vg_x448_mul_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 784
	addi a5, a3, 728
	call {vg_x448_square_to}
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
	call {vg_x448_mul_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 896
	addi a5, a3, 784
	call {vg_x448_square_to}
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
	call {vg_x448_mul_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 280
	addi a5, a3, 896
	call {vg_x448_square_to}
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
	call {vg_x448_mul_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	sd t2, 848(a3)
	sd ra, 856(a3)
	addi a4, a3, 560
	addi a5, a3, 280
	call {vg_x448_square_to}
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
	call {vg_x448_mul_run}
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
	call {vg_x448_mul_run}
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
	call {vg_x448_mul_run}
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
	call {vg_x448_mul_run}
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
	call {vg_x448_mul_run}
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
	call {vg_x448_mul_run}
	ld ra, 856(a3)
	ld t2, 848(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld a1, 568(a3)
	ld a2, 560(a3)
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 576(a3)
	ld a2, 560(a3)
	sd a4, 952(a3)
	addi a4, zero, 0
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 584(a3)
	ld a2, 560(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 960(a3)
	addi a5, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 576(a3)
	ld a2, 568(a3)
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	sd a6, 968(a3)
	addi a6, zero, 0
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 592(a3)
	ld a2, 560(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 584(a3)
	ld a2, 568(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	sd a4, 976(a3)
	addi a4, zero, 0
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 600(a3)
	ld a2, 560(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 592(a3)
	ld a2, 568(a3)
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	sd a5, 984(a3)
	addi a5, zero, 0
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 584(a3)
	ld a2, 576(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 608(a3)
	ld a2, 560(a3)
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 600(a3)
	ld a2, 568(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 992(a3)
	addi a6, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 592(a3)
	ld a2, 576(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 608(a3)
	ld a2, 568(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 600(a3)
	ld a2, 576(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	sd a4, 1000(a3)
	addi a4, zero, 0
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 592(a3)
	ld a2, 584(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 608(a3)
	ld a2, 576(a3)
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 600(a3)
	ld a2, 584(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 1008(a3)
	addi a5, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 608(a3)
	ld a2, 584(a3)
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 600(a3)
	ld a2, 592(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 1016(a3)
	addi a6, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 608(a3)
	ld a2, 592(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 608(a3)
	ld a2, 600(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 1024(a3)
	addi a4, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	sd a5, 1032(a3)
	addi a5, zero, 0
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 1040(a3)
	addi a6, zero, 0
	sd a4, 1048(a3)
	addi a4, zero, 0
	sd a5, 1056(a3)
	addi a5, zero, 0
	addi a5, zero, 0
	addi a4, zero, 0
	srli a7, a5, 63
	ld a5, 952(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 560(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 952(a3)
	srli a7, a5, 63
	ld a5, 960(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 960(a3)
	srli a7, a5, 63
	ld a5, 968(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 568(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 968(a3)
	srli a7, a5, 63
	ld a5, 976(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 976(a3)
	srli a7, a5, 63
	ld a5, 984(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 576(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 984(a3)
	srli a7, a5, 63
	ld a5, 992(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 992(a3)
	srli a7, a5, 63
	ld a5, 1000(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 584(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 1000(a3)
	srli a7, a5, 63
	ld a5, 1008(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 1008(a3)
	srli a7, a5, 63
	ld a5, 1016(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 592(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 1016(a3)
	srli a7, a5, 63
	ld a5, 1024(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 1024(a3)
	srli a7, a5, 63
	ld a5, 1032(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 600(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 1032(a3)
	srli a7, a5, 63
	ld a5, 1040(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 1040(a3)
	srli a7, a5, 63
	ld a5, 1048(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 608(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 1048(a3)
	srli a7, a5, 63
	ld a5, 1056(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 1056(a3)
	ld t3, 952(a3)
	ld a7, 1008(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld a7, 1032(a3)
	srli a7, a7, 32
	ld t0, 1040(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add t3, t3, a7
	sltu a7, t3, a7
	add a5, a5, a7
	ld t4, 960(a3)
	ld a7, 1016(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	ld a7, 1040(a3)
	srli a7, a7, 32
	ld t0, 1048(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add t4, t4, a7
	sltu a7, t4, a7
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 968(a3)
	ld a7, 1024(a3)
	add t5, t5, a7
	sltu a5, t5, a7
	ld a7, 1048(a3)
	srli a7, a7, 32
	ld t0, 1056(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add t5, t5, a7
	sltu a7, t5, a7
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 976(a3)
	ld a7, 1032(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	srli a7, a7, 32
	slli a7, a7, 32
	add t6, t6, a7
	sltu a7, t6, a7
	add a6, a6, a7
	ld a7, 1056(a3)
	srli a7, a7, 32
	ld t0, 1008(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add t6, t6, a7
	sltu a7, t6, a7
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	ld a1, 984(a3)
	ld a7, 1040(a3)
	add a1, a1, a7
	sltu a5, a1, a7
	add a1, a1, a7
	sltu a7, a1, a7
	add a5, a5, a7
	ld a7, 1008(a3)
	srli a7, a7, 32
	ld t0, 1016(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add a1, a1, a7
	sltu a7, a1, a7
	add a5, a5, a7
	add a1, a1, a6
	sltu a7, a1, a6
	add a5, a5, a7
	ld a2, 992(a3)
	ld a7, 1048(a3)
	add a2, a2, a7
	sltu a6, a2, a7
	add a2, a2, a7
	sltu a7, a2, a7
	add a6, a6, a7
	ld a7, 1016(a3)
	srli a7, a7, 32
	ld t0, 1024(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add a2, a2, a7
	sltu a7, a2, a7
	add a6, a6, a7
	add a2, a2, a5
	sltu a7, a2, a5
	add a6, a6, a7
	ld a4, 1000(a3)
	ld a7, 1056(a3)
	add a4, a4, a7
	sltu a5, a4, a7
	add a4, a4, a7
	sltu a7, a4, a7
	add a5, a5, a7
	ld a7, 1024(a3)
	srli a7, a7, 32
	ld t0, 1032(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add a4, a4, a7
	sltu a7, a4, a7
	add a5, a5, a7
	add a4, a4, a6
	sltu a7, a4, a6
	add a5, a5, a7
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
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld a1, 840(a3)
	ld a2, 112(a3)
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 848(a3)
	ld a2, 112(a3)
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 840(a3)
	ld a2, 120(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 952(a3)
	addi a4, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 856(a3)
	ld a2, 112(a3)
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 848(a3)
	ld a2, 120(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 960(a3)
	addi a5, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 840(a3)
	ld a2, 128(a3)
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 864(a3)
	ld a2, 112(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 856(a3)
	ld a2, 120(a3)
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	sd a6, 968(a3)
	addi a6, zero, 0
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 848(a3)
	ld a2, 128(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 840(a3)
	ld a2, 136(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 872(a3)
	ld a2, 112(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 864(a3)
	ld a2, 120(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	sd a4, 976(a3)
	addi a4, zero, 0
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 856(a3)
	ld a2, 128(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 848(a3)
	ld a2, 136(a3)
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 840(a3)
	ld a2, 144(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 880(a3)
	ld a2, 112(a3)
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 872(a3)
	ld a2, 120(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 984(a3)
	addi a5, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 864(a3)
	ld a2, 128(a3)
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 856(a3)
	ld a2, 136(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 848(a3)
	ld a2, 144(a3)
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 840(a3)
	ld a2, 152(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 888(a3)
	ld a2, 112(a3)
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 880(a3)
	ld a2, 120(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 992(a3)
	addi a6, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 872(a3)
	ld a2, 128(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 864(a3)
	ld a2, 136(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 856(a3)
	ld a2, 144(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 848(a3)
	ld a2, 152(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 840(a3)
	ld a2, 160(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 888(a3)
	ld a2, 120(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 880(a3)
	ld a2, 128(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	sd a4, 1000(a3)
	addi a4, zero, 0
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 872(a3)
	ld a2, 136(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 864(a3)
	ld a2, 144(a3)
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 856(a3)
	ld a2, 152(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 848(a3)
	ld a2, 160(a3)
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 888(a3)
	ld a2, 128(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 880(a3)
	ld a2, 136(a3)
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	sd a5, 1008(a3)
	addi a5, zero, 0
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 872(a3)
	ld a2, 144(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 864(a3)
	ld a2, 152(a3)
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 856(a3)
	ld a2, 160(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 888(a3)
	ld a2, 136(a3)
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 880(a3)
	ld a2, 144(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 1016(a3)
	addi a6, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 872(a3)
	ld a2, 152(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 864(a3)
	ld a2, 160(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 888(a3)
	ld a2, 144(a3)
	add a4, a4, t3
	sltu t3, a4, t3
	add t6, t6, t3
	add a5, a5, t6
	sltu t6, a5, t6
	add a6, a6, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 880(a3)
	ld a2, 152(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 1024(a3)
	addi a4, zero, 0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 872(a3)
	ld a2, 160(a3)
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 888(a3)
	ld a2, 152(a3)
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	ld a1, 880(a3)
	ld a2, 160(a3)
	add a5, a5, t3
	sltu t3, a5, t3
	add t6, t6, t3
	add a6, a6, t6
	sltu t6, a6, t6
	add a4, a4, t6
	sd a5, 1032(a3)
	addi a5, zero, 0
	mul t3, a1, a2
	mulhu t6, a1, a2
	ld a1, 888(a3)
	ld a2, 160(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	mul a7, a1, a2
	mulhu t0, a1, a2
	add a6, a6, t3
	sltu t3, a6, t3
	add t6, t6, t3
	add a4, a4, t6
	sltu t6, a4, t6
	add a5, a5, t6
	sd a6, 1040(a3)
	addi a6, zero, 0
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 1048(a3)
	addi a4, zero, 0
	sd a5, 1056(a3)
	addi a5, zero, 0
	ld t3, 952(a3)
	ld a7, 1008(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld a7, 1032(a3)
	srli a7, a7, 32
	ld t0, 1040(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add t3, t3, a7
	sltu a7, t3, a7
	add a5, a5, a7
	ld t4, 960(a3)
	ld a7, 1016(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	ld a7, 1040(a3)
	srli a7, a7, 32
	ld t0, 1048(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add t4, t4, a7
	sltu a7, t4, a7
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 968(a3)
	ld a7, 1024(a3)
	add t5, t5, a7
	sltu a5, t5, a7
	ld a7, 1048(a3)
	srli a7, a7, 32
	ld t0, 1056(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add t5, t5, a7
	sltu a7, t5, a7
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 976(a3)
	ld a7, 1032(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	srli a7, a7, 32
	slli a7, a7, 32
	add t6, t6, a7
	sltu a7, t6, a7
	add a6, a6, a7
	ld a7, 1056(a3)
	srli a7, a7, 32
	ld t0, 1008(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add t6, t6, a7
	sltu a7, t6, a7
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	ld a1, 984(a3)
	ld a7, 1040(a3)
	add a1, a1, a7
	sltu a5, a1, a7
	add a1, a1, a7
	sltu a7, a1, a7
	add a5, a5, a7
	ld a7, 1008(a3)
	srli a7, a7, 32
	ld t0, 1016(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add a1, a1, a7
	sltu a7, a1, a7
	add a5, a5, a7
	add a1, a1, a6
	sltu a7, a1, a6
	add a5, a5, a7
	ld a2, 992(a3)
	ld a7, 1048(a3)
	add a2, a2, a7
	sltu a6, a2, a7
	add a2, a2, a7
	sltu a7, a2, a7
	add a6, a6, a7
	ld a7, 1016(a3)
	srli a7, a7, 32
	ld t0, 1024(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add a2, a2, a7
	sltu a7, a2, a7
	add a6, a6, a7
	add a2, a2, a5
	sltu a7, a2, a5
	add a6, a6, a7
	ld a4, 1000(a3)
	ld a7, 1056(a3)
	add a4, a4, a7
	sltu a5, a4, a7
	add a4, a4, a7
	sltu a7, a4, a7
	add a5, a5, a7
	ld a7, 1024(a3)
	srli a7, a7, 32
	ld t0, 1032(a3)
	slli t0, t0, 32
	or a7, a7, t0
	add a4, a4, a7
	sltu a7, a4, a7
	add a5, a5, a7
	add a4, a4, a6
	sltu a7, a4, a6
	add a5, a5, a7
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
	ret
	.p2align 6
	.option pop
