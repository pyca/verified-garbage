// The functions of `src/internal/vg_sm4_crypt16.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_crypt16:
	.option push
	.option arch, +m, +c
	ld t3, 360(a5)
	ld t4, 368(a5)
	ld t5, 376(a5)
	ld t6, 384(a5)
	ld a6, 392(a5)
	ld s8, 400(a5)
	ld s11, 768(a5)
	ld s4, 896(a5)
	ld s1, 784(a5)
	ld s5, 912(a5)
	ld s2, 800(a5)
	ld s6, 928(a5)
	ld s3, 816(a5)
	ld s7, 944(a5)
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t5
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s5
	and t0, t0, t5
	xor s5, s5, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s6
	and t0, t0, t5
	xor s6, s6, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s7
	and t0, t0, t5
	xor s7, s7, t0
	slli t0, t0, 8
	xor s3, s3, t0
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t4
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	srli t0, s1, 16
	xor t0, t0, s5
	and t0, t0, t4
	xor s5, s5, t0
	slli t0, t0, 16
	xor s1, s1, t0
	srli t0, s2, 16
	xor t0, t0, s6
	and t0, t0, t4
	xor s6, s6, t0
	slli t0, t0, 16
	xor s2, s2, t0
	srli t0, s3, 16
	xor t0, t0, s7
	and t0, t0, t4
	xor s7, s7, t0
	slli t0, t0, 16
	xor s3, s3, t0
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t3
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	srli t0, s1, 32
	xor t0, t0, s5
	and t0, t0, t3
	xor s5, s5, t0
	slli t0, t0, 32
	xor s1, s1, t0
	srli t0, s2, 32
	xor t0, t0, s6
	and t0, t0, t3
	xor s6, s6, t0
	slli t0, t0, 32
	xor s2, s2, t0
	srli t0, s3, 32
	xor t0, t0, s7
	and t0, t0, t3
	xor s7, s7, t0
	slli t0, t0, 32
	xor s3, s3, t0
	sd s11, 768(a5)
	sd s4, 896(a5)
	sd s1, 784(a5)
	sd s5, 912(a5)
	sd s2, 800(a5)
	sd s6, 928(a5)
	sd s3, 816(a5)
	sd s7, 944(a5)
	ld s11, 832(a5)
	ld s4, 960(a5)
	ld s1, 848(a5)
	ld s5, 976(a5)
	ld s2, 864(a5)
	ld s6, 992(a5)
	ld s3, 880(a5)
	ld s7, 1008(a5)
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t5
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s5
	and t0, t0, t5
	xor s5, s5, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s6
	and t0, t0, t5
	xor s6, s6, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s7
	and t0, t0, t5
	xor s7, s7, t0
	slli t0, t0, 8
	xor s3, s3, t0
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t4
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	srli t0, s1, 16
	xor t0, t0, s5
	and t0, t0, t4
	xor s5, s5, t0
	slli t0, t0, 16
	xor s1, s1, t0
	srli t0, s2, 16
	xor t0, t0, s6
	and t0, t0, t4
	xor s6, s6, t0
	slli t0, t0, 16
	xor s2, s2, t0
	srli t0, s3, 16
	xor t0, t0, s7
	and t0, t0, t4
	xor s7, s7, t0
	slli t0, t0, 16
	xor s3, s3, t0
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t3
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	srli t0, s1, 32
	xor t0, t0, s5
	and t0, t0, t3
	xor s5, s5, t0
	slli t0, t0, 32
	xor s1, s1, t0
	srli t0, s2, 32
	xor t0, t0, s6
	and t0, t0, t3
	xor s6, s6, t0
	slli t0, t0, 32
	xor s2, s2, t0
	srli t0, s3, 32
	xor t0, t0, s7
	and t0, t0, t3
	xor s7, s7, t0
	slli t0, t0, 32
	xor s3, s3, t0
	sd s11, 832(a5)
	sd s4, 960(a5)
	sd s1, 848(a5)
	sd s5, 976(a5)
	sd s2, 864(a5)
	sd s6, 992(a5)
	sd s3, 880(a5)
	sd s7, 1008(a5)
	ld s11, 776(a5)
	ld s4, 904(a5)
	ld s1, 792(a5)
	ld s5, 920(a5)
	ld s2, 808(a5)
	ld s6, 936(a5)
	ld s3, 824(a5)
	ld s7, 952(a5)
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t5
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s5
	and t0, t0, t5
	xor s5, s5, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s6
	and t0, t0, t5
	xor s6, s6, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s7
	and t0, t0, t5
	xor s7, s7, t0
	slli t0, t0, 8
	xor s3, s3, t0
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t4
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	srli t0, s1, 16
	xor t0, t0, s5
	and t0, t0, t4
	xor s5, s5, t0
	slli t0, t0, 16
	xor s1, s1, t0
	srli t0, s2, 16
	xor t0, t0, s6
	and t0, t0, t4
	xor s6, s6, t0
	slli t0, t0, 16
	xor s2, s2, t0
	srli t0, s3, 16
	xor t0, t0, s7
	and t0, t0, t4
	xor s7, s7, t0
	slli t0, t0, 16
	xor s3, s3, t0
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t3
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	srli t0, s1, 32
	xor t0, t0, s5
	and t0, t0, t3
	xor s5, s5, t0
	slli t0, t0, 32
	xor s1, s1, t0
	srli t0, s2, 32
	xor t0, t0, s6
	and t0, t0, t3
	xor s6, s6, t0
	slli t0, t0, 32
	xor s2, s2, t0
	srli t0, s3, 32
	xor t0, t0, s7
	and t0, t0, t3
	xor s7, s7, t0
	slli t0, t0, 32
	xor s3, s3, t0
	sd s11, 776(a5)
	sd s4, 904(a5)
	sd s1, 792(a5)
	sd s5, 920(a5)
	sd s2, 808(a5)
	sd s6, 936(a5)
	sd s3, 824(a5)
	sd s7, 952(a5)
	ld s11, 840(a5)
	ld s4, 968(a5)
	ld s1, 856(a5)
	ld s5, 984(a5)
	ld s2, 872(a5)
	ld s6, 1000(a5)
	ld s3, 888(a5)
	ld s7, 1016(a5)
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t5
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s5
	and t0, t0, t5
	xor s5, s5, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s6
	and t0, t0, t5
	xor s6, s6, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s7
	and t0, t0, t5
	xor s7, s7, t0
	slli t0, t0, 8
	xor s3, s3, t0
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t4
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	srli t0, s1, 16
	xor t0, t0, s5
	and t0, t0, t4
	xor s5, s5, t0
	slli t0, t0, 16
	xor s1, s1, t0
	srli t0, s2, 16
	xor t0, t0, s6
	and t0, t0, t4
	xor s6, s6, t0
	slli t0, t0, 16
	xor s2, s2, t0
	srli t0, s3, 16
	xor t0, t0, s7
	and t0, t0, t4
	xor s7, s7, t0
	slli t0, t0, 16
	xor s3, s3, t0
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t3
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	srli t0, s1, 32
	xor t0, t0, s5
	and t0, t0, t3
	xor s5, s5, t0
	slli t0, t0, 32
	xor s1, s1, t0
	srli t0, s2, 32
	xor t0, t0, s6
	and t0, t0, t3
	xor s6, s6, t0
	slli t0, t0, 32
	xor s2, s2, t0
	srli t0, s3, 32
	xor t0, t0, s7
	and t0, t0, t3
	xor s7, s7, t0
	slli t0, t0, 32
	xor s3, s3, t0
	sd s11, 840(a5)
	sd s4, 968(a5)
	sd s1, 856(a5)
	sd s5, 984(a5)
	sd s2, 872(a5)
	sd s6, 1000(a5)
	sd s3, 888(a5)
	sd s7, 1016(a5)
	ld s11, 768(a5)
	ld s1, 784(a5)
	ld s2, 800(a5)
	ld s3, 816(a5)
	ld s4, 832(a5)
	ld s5, 848(a5)
	ld s6, 864(a5)
	ld s7, 880(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, s8
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	srli t0, s1, 4
	xor t0, t0, s5
	and t0, t0, s8
	xor s5, s5, t0
	slli t0, t0, 4
	xor s1, s1, t0
	srli t0, s2, 4
	xor t0, t0, s6
	and t0, t0, s8
	xor s6, s6, t0
	slli t0, t0, 4
	xor s2, s2, t0
	srli t0, s3, 4
	xor t0, t0, s7
	and t0, t0, s8
	xor s7, s7, t0
	slli t0, t0, 4
	xor s3, s3, t0
	srli t0, s11, 2
	xor t0, t0, s2
	and t0, t0, a6
	xor s2, s2, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s1, 2
	xor t0, t0, s3
	and t0, t0, a6
	xor s3, s3, t0
	slli t0, t0, 2
	xor s1, s1, t0
	srli t0, s4, 2
	xor t0, t0, s6
	and t0, t0, a6
	xor s6, s6, t0
	slli t0, t0, 2
	xor s4, s4, t0
	srli t0, s5, 2
	xor t0, t0, s7
	and t0, t0, a6
	xor s7, s7, t0
	slli t0, t0, 2
	xor s5, s5, t0
	srli t0, s11, 1
	xor t0, t0, s1
	and t0, t0, t6
	xor s1, s1, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s3
	and t0, t0, t6
	xor s3, s3, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s5
	and t0, t0, t6
	xor s5, s5, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s7
	and t0, t0, t6
	xor s7, s7, t0
	slli t0, t0, 1
	xor s6, s6, t0
	sd s11, 512(a5)
	sd s1, 520(a5)
	sd s2, 528(a5)
	sd s3, 536(a5)
	sd s4, 544(a5)
	sd s5, 552(a5)
	sd s6, 560(a5)
	sd s7, 568(a5)
	ld s11, 896(a5)
	ld s1, 912(a5)
	ld s2, 928(a5)
	ld s3, 944(a5)
	ld s4, 960(a5)
	ld s5, 976(a5)
	ld s6, 992(a5)
	ld s7, 1008(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, s8
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	srli t0, s1, 4
	xor t0, t0, s5
	and t0, t0, s8
	xor s5, s5, t0
	slli t0, t0, 4
	xor s1, s1, t0
	srli t0, s2, 4
	xor t0, t0, s6
	and t0, t0, s8
	xor s6, s6, t0
	slli t0, t0, 4
	xor s2, s2, t0
	srli t0, s3, 4
	xor t0, t0, s7
	and t0, t0, s8
	xor s7, s7, t0
	slli t0, t0, 4
	xor s3, s3, t0
	srli t0, s11, 2
	xor t0, t0, s2
	and t0, t0, a6
	xor s2, s2, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s1, 2
	xor t0, t0, s3
	and t0, t0, a6
	xor s3, s3, t0
	slli t0, t0, 2
	xor s1, s1, t0
	srli t0, s4, 2
	xor t0, t0, s6
	and t0, t0, a6
	xor s6, s6, t0
	slli t0, t0, 2
	xor s4, s4, t0
	srli t0, s5, 2
	xor t0, t0, s7
	and t0, t0, a6
	xor s7, s7, t0
	slli t0, t0, 2
	xor s5, s5, t0
	srli t0, s11, 1
	xor t0, t0, s1
	and t0, t0, t6
	xor s1, s1, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s3
	and t0, t0, t6
	xor s3, s3, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s5
	and t0, t0, t6
	xor s5, s5, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s7
	and t0, t0, t6
	xor s7, s7, t0
	slli t0, t0, 1
	xor s6, s6, t0
	sd s11, 576(a5)
	sd s1, 584(a5)
	sd s2, 592(a5)
	sd s3, 600(a5)
	sd s4, 608(a5)
	sd s5, 616(a5)
	sd s6, 624(a5)
	sd s7, 632(a5)
	ld s11, 776(a5)
	ld s1, 792(a5)
	ld s2, 808(a5)
	ld s3, 824(a5)
	ld s4, 840(a5)
	ld s5, 856(a5)
	ld s6, 872(a5)
	ld s7, 888(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, s8
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	srli t0, s1, 4
	xor t0, t0, s5
	and t0, t0, s8
	xor s5, s5, t0
	slli t0, t0, 4
	xor s1, s1, t0
	srli t0, s2, 4
	xor t0, t0, s6
	and t0, t0, s8
	xor s6, s6, t0
	slli t0, t0, 4
	xor s2, s2, t0
	srli t0, s3, 4
	xor t0, t0, s7
	and t0, t0, s8
	xor s7, s7, t0
	slli t0, t0, 4
	xor s3, s3, t0
	srli t0, s11, 2
	xor t0, t0, s2
	and t0, t0, a6
	xor s2, s2, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s1, 2
	xor t0, t0, s3
	and t0, t0, a6
	xor s3, s3, t0
	slli t0, t0, 2
	xor s1, s1, t0
	srli t0, s4, 2
	xor t0, t0, s6
	and t0, t0, a6
	xor s6, s6, t0
	slli t0, t0, 2
	xor s4, s4, t0
	srli t0, s5, 2
	xor t0, t0, s7
	and t0, t0, a6
	xor s7, s7, t0
	slli t0, t0, 2
	xor s5, s5, t0
	srli t0, s11, 1
	xor t0, t0, s1
	and t0, t0, t6
	xor s1, s1, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s3
	and t0, t0, t6
	xor s3, s3, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s5
	and t0, t0, t6
	xor s5, s5, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s7
	and t0, t0, t6
	xor s7, s7, t0
	slli t0, t0, 1
	xor s6, s6, t0
	sd s11, 640(a5)
	sd s1, 648(a5)
	sd s2, 656(a5)
	sd s3, 664(a5)
	sd s4, 672(a5)
	sd s5, 680(a5)
	sd s6, 688(a5)
	sd s7, 696(a5)
	ld s11, 904(a5)
	ld s1, 920(a5)
	ld s2, 936(a5)
	ld s3, 952(a5)
	ld s4, 968(a5)
	ld s5, 984(a5)
	ld s6, 1000(a5)
	ld s7, 1016(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, s8
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	srli t0, s1, 4
	xor t0, t0, s5
	and t0, t0, s8
	xor s5, s5, t0
	slli t0, t0, 4
	xor s1, s1, t0
	srli t0, s2, 4
	xor t0, t0, s6
	and t0, t0, s8
	xor s6, s6, t0
	slli t0, t0, 4
	xor s2, s2, t0
	srli t0, s3, 4
	xor t0, t0, s7
	and t0, t0, s8
	xor s7, s7, t0
	slli t0, t0, 4
	xor s3, s3, t0
	srli t0, s11, 2
	xor t0, t0, s2
	and t0, t0, a6
	xor s2, s2, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s1, 2
	xor t0, t0, s3
	and t0, t0, a6
	xor s3, s3, t0
	slli t0, t0, 2
	xor s1, s1, t0
	srli t0, s4, 2
	xor t0, t0, s6
	and t0, t0, a6
	xor s6, s6, t0
	slli t0, t0, 2
	xor s4, s4, t0
	srli t0, s5, 2
	xor t0, t0, s7
	and t0, t0, a6
	xor s7, s7, t0
	slli t0, t0, 2
	xor s5, s5, t0
	srli t0, s11, 1
	xor t0, t0, s1
	and t0, t0, t6
	xor s1, s1, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s3
	and t0, t0, t6
	xor s3, s3, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s5
	and t0, t0, t6
	xor s5, s5, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s7
	and t0, t0, t6
	xor s7, s7, t0
	slli t0, t0, 1
	xor s6, s6, t0
	sd s11, 704(a5)
	sd s1, 712(a5)
	sd s2, 720(a5)
	sd s3, 728(a5)
	sd s4, 736(a5)
	sd s5, 744(a5)
	sd s6, 752(a5)
	sd s7, 760(a5)
	addi a3, a5, 1024
20:
	ld s11, 576(a5)
	ld t0, 640(a5)
	xor s11, s11, t0
	ld t0, 704(a5)
	xor s11, s11, t0
	ld t0, 0(a3)
	xor s11, s11, t0
	ld s1, 584(a5)
	ld t0, 648(a5)
	xor s1, s1, t0
	ld t0, 712(a5)
	xor s1, s1, t0
	ld t0, 8(a3)
	xor s1, s1, t0
	ld s2, 592(a5)
	ld t0, 656(a5)
	xor s2, s2, t0
	ld t0, 720(a5)
	xor s2, s2, t0
	ld t0, 16(a3)
	xor s2, s2, t0
	ld s3, 600(a5)
	ld t0, 664(a5)
	xor s3, s3, t0
	ld t0, 728(a5)
	xor s3, s3, t0
	ld t0, 24(a3)
	xor s3, s3, t0
	ld s4, 608(a5)
	ld t0, 672(a5)
	xor s4, s4, t0
	ld t0, 736(a5)
	xor s4, s4, t0
	ld t0, 32(a3)
	xor s4, s4, t0
	ld s5, 616(a5)
	ld t0, 680(a5)
	xor s5, s5, t0
	ld t0, 744(a5)
	xor s5, s5, t0
	ld t0, 40(a3)
	xor s5, s5, t0
	ld s6, 624(a5)
	ld t0, 688(a5)
	xor s6, s6, t0
	ld t0, 752(a5)
	xor s6, s6, t0
	ld t0, 48(a3)
	xor s6, s6, t0
	ld s7, 632(a5)
	ld t0, 696(a5)
	xor s7, s7, t0
	ld t0, 760(a5)
	xor s7, s7, t0
	ld t0, 56(a3)
	xor s7, s7, t0
	xori s2, s2, -1
	xori s6, s6, -1
	xor a7, s2, s6
	xori s5, s5, -1
	xor s3, s3, s5
	xor s8, s11, s3
	xori s8, s8, -1
	xor s7, s7, a7
	xor t6, s7, s3
	xor t4, s6, s3
	xor s9, s6, t6
	xor s11, s11, s4
	xor s11, s6, s11
	xor s5, s5, s11
	xor t3, s5, s9
	and s10, t3, s9
	xor t1, s1, a7
	xor t5, s1, s8
	and a6, t5, t4
	xor s10, s10, a6
	xor t0, a7, t3
	xor t2, t1, s11
	xor s3, t2, s3
	and s4, t1, t2
	sd s9, 0(a5)
	xor s9, s7, t2
	sd t3, 8(a5)
	and t3, a7, s6
	xor s4, s4, t3
	sd a7, 16(a5)
	xor a7, s10, s4
	xor s10, s6, t2
	sd s6, 24(a5)
	and s6, s1, s10
	xor s6, s6, t3
	xor s5, a7, s5
	xor t3, s8, t0
	and a7, t0, t6
	sd s1, 32(a5)
	and s1, s8, s3
	xor a7, a7, s1
	xor a7, a7, s4
	xor s4, t1, t3
	sd s10, 40(a5)
	xor s10, a7, s11
	and s11, s4, s7
	xor a6, s11, a6
	and s11, t3, s9
	xor s11, s11, s1
	xor s11, s11, s6
	xor s6, a6, s6
	xor s2, s11, s2
	xor s11, t5, t4
	xor s6, s6, s11
	and s11, s2, s6
	xor s1, s2, s10
	xor s2, s10, s11
	xor a6, s6, s5
	and s2, s2, a6
	xor s2, s2, s5
	xor s6, s6, s2
	xor s11, s5, s11
	xor a6, s11, s2
	and t6, s2, t6
	and a6, s5, a6
	xor s6, a6, s6
	xor a6, s11, a6
	and t0, s2, t0
	and s11, s1, s11
	xor s10, s11, s10
	ld s11, 8(a5)
	and s11, s10, s11
	and s5, s10, a6
	xor s5, s1, s5
	xor s1, s10, s5
	xor a6, s5, s6
	and s9, s6, s9
	xor a7, s2, s6
	and s7, s5, s7
	and t1, a6, t1
	and t2, a6, t2
	and t4, s1, t4
	and s8, a7, s8
	and s6, s6, t3
	and s3, a7, s3
	and t5, s1, t5
	ld s1, 0(a5)
	and s1, s10, s1
	xor s2, s10, s2
	xor t5, t5, s11
	ld t3, 24(a5)
	and t3, s2, t3
	xor s3, s3, t6
	xor t3, t3, t2
	and s4, s5, s4
	xor a6, s2, a6
	ld s5, 40(a5)
	and s5, a6, s5
	xor s9, s9, t6
	xor t4, t4, s3
	xori s5, s5, -1
	ld t6, 32(a5)
	and t6, a6, t6
	xor s11, s4, s11
	xor t2, s5, t2
	xor s9, s9, t2
	xor s7, s7, t4
	xor t2, s7, t2
	xor t3, t3, s3
	xor s11, s11, t2
	xor t4, s1, t4
	xor s8, s8, t5
	xor t6, t6, s11
	xor t6, t6, t1
	ld s1, 16(a5)
	and s2, s2, s1
	xor s6, s6, s11
	xor s11, t3, s6
	xor t5, s2, t5
	xor s3, t5, t1
	xor s4, t0, s6
	xor s11, s11, s8
	xor s1, t2, s3
	xor s2, t6, s11
	xor s5, s9, s4
	xor t0, t0, s8
	xori s7, t0, -1
	xor s6, t4, t6
	srli t0, s2, 16
	slli t1, s2, 48
	ld t2, 528(a5)
	xor t0, t0, t1
	srli t1, s11, 16
	slli t3, s11, 48
	srli t4, s1, 16
	slli t5, s1, 48
	xor t0, s2, t0
	xor t1, t1, t3
	xor t4, t4, t5
	srli t3, s3, 16
	srli t5, t0, 16
	slli t6, t0, 48
	xor t1, s11, t1
	slli a6, s3, 48
	xor t4, s1, t4
	xor t3, t3, a6
	xor t5, t5, t6
	xor t3, s3, t3
	xor t5, t5, s11
	ld s11, 536(a5)
	srli t6, t3, 16
	slli a6, t3, 48
	xor t6, t6, a6
	srli a6, t5, 32
	xor t6, t6, s1
	slli t5, t5, 32
	srli s1, s4, 16
	xor a6, a6, t5
	slli t5, s4, 48
	xor a6, a6, t1
	xor s1, s1, t5
	srli t5, t6, 32
	xor s1, s4, s1
	slli t6, t6, 32
	xor t5, t5, t6
	xor a6, a6, t2
	srli t2, s1, 16
	xor t5, t5, t4
	sd a6, 528(a5)
	srli t6, s5, 16
	slli a6, s5, 48
	xor t6, t6, a6
	slli a6, s1, 48
	xor t6, s5, t6
	xor t2, t2, a6
	ld a6, 544(a5)
	xor t2, t2, s2
	xor t5, t5, s11
	srli s11, t6, 16
	srli s2, t2, 32
	sd t5, 536(a5)
	slli t5, t6, 48
	slli t2, t2, 32
	xor s11, s11, t5
	ld t5, 552(a5)
	xor s2, s2, t2
	srli t2, s6, 16
	xor s11, s11, s3
	slli s3, s6, 48
	xor s2, s2, t0
	xor t2, t2, s3
	srli s3, s11, 32
	xor t2, s6, t2
	slli s11, s11, 32
	xor s3, s3, s11
	xor s2, s2, a6
	srli s11, t2, 16
	xor s3, s3, t3
	sd s2, 544(a5)
	srli s2, s7, 16
	slli t0, s7, 48
	ld t3, 560(a5)
	xor s2, s2, t0
	slli t2, t2, 48
	xor s2, s7, s2
	xor s11, s11, t2
	xor s4, s11, s4
	xor s3, s3, t5
	srli t0, s2, 16
	srli t2, s4, 32
	sd s3, 552(a5)
	slli s2, s2, 48
	slli s4, s4, 32
	ld s3, 568(a5)
	xor t0, t0, s2
	xor t1, t1, s6
	xor s5, t0, s5
	xor t2, t2, s4
	srli s2, s5, 32
	slli s5, s5, 32
	srli s4, t1, 48
	xor s2, s2, s5
	xor t2, t2, s1
	xor s2, s2, t6
	slli t1, t1, 16
	xor t2, t2, t3
	xor s4, s4, t1
	xor s2, s2, s3
	sd t2, 560(a5)
	xor t4, t4, s7
	ld s1, 512(a5)
	xor s4, s4, s11
	sd s2, 568(a5)
	srli s11, t4, 48
	slli t4, t4, 16
	ld s2, 520(a5)
	xor s11, s11, t4
	xor s4, s4, s1
	xor s11, s11, t0
	sd s4, 512(a5)
	xor s11, s11, s2
	sd s11, 520(a5)
	ld s11, 640(a5)
	ld t0, 704(a5)
	xor s11, s11, t0
	ld t0, 512(a5)
	xor s11, s11, t0
	ld t0, 64(a3)
	xor s11, s11, t0
	ld s1, 648(a5)
	ld t0, 712(a5)
	xor s1, s1, t0
	ld t0, 520(a5)
	xor s1, s1, t0
	ld t0, 72(a3)
	xor s1, s1, t0
	ld s2, 656(a5)
	ld t0, 720(a5)
	xor s2, s2, t0
	ld t0, 528(a5)
	xor s2, s2, t0
	ld t0, 80(a3)
	xor s2, s2, t0
	ld s3, 664(a5)
	ld t0, 728(a5)
	xor s3, s3, t0
	ld t0, 536(a5)
	xor s3, s3, t0
	ld t0, 88(a3)
	xor s3, s3, t0
	ld s4, 672(a5)
	ld t0, 736(a5)
	xor s4, s4, t0
	ld t0, 544(a5)
	xor s4, s4, t0
	ld t0, 96(a3)
	xor s4, s4, t0
	ld s5, 680(a5)
	ld t0, 744(a5)
	xor s5, s5, t0
	ld t0, 552(a5)
	xor s5, s5, t0
	ld t0, 104(a3)
	xor s5, s5, t0
	ld s6, 688(a5)
	ld t0, 752(a5)
	xor s6, s6, t0
	ld t0, 560(a5)
	xor s6, s6, t0
	ld t0, 112(a3)
	xor s6, s6, t0
	ld s7, 696(a5)
	ld t0, 760(a5)
	xor s7, s7, t0
	ld t0, 568(a5)
	xor s7, s7, t0
	ld t0, 120(a3)
	xor s7, s7, t0
	xori s2, s2, -1
	xori s6, s6, -1
	xor a7, s2, s6
	xori s5, s5, -1
	xor s3, s3, s5
	xor s8, s11, s3
	xori s8, s8, -1
	xor s7, s7, a7
	xor t6, s7, s3
	xor t4, s6, s3
	xor s9, s6, t6
	xor s11, s11, s4
	xor s11, s6, s11
	xor s5, s5, s11
	xor t3, s5, s9
	and s10, t3, s9
	xor t1, s1, a7
	xor t5, s1, s8
	and a6, t5, t4
	xor s10, s10, a6
	xor t0, a7, t3
	xor t2, t1, s11
	xor s3, t2, s3
	and s4, t1, t2
	sd s9, 0(a5)
	xor s9, s7, t2
	sd t3, 8(a5)
	and t3, a7, s6
	xor s4, s4, t3
	sd a7, 16(a5)
	xor a7, s10, s4
	xor s10, s6, t2
	sd s6, 24(a5)
	and s6, s1, s10
	xor s6, s6, t3
	xor s5, a7, s5
	xor t3, s8, t0
	and a7, t0, t6
	sd s1, 32(a5)
	and s1, s8, s3
	xor a7, a7, s1
	xor a7, a7, s4
	xor s4, t1, t3
	sd s10, 40(a5)
	xor s10, a7, s11
	and s11, s4, s7
	xor a6, s11, a6
	and s11, t3, s9
	xor s11, s11, s1
	xor s11, s11, s6
	xor s6, a6, s6
	xor s2, s11, s2
	xor s11, t5, t4
	xor s6, s6, s11
	and s11, s2, s6
	xor s1, s2, s10
	xor s2, s10, s11
	xor a6, s6, s5
	and s2, s2, a6
	xor s2, s2, s5
	xor s6, s6, s2
	xor s11, s5, s11
	xor a6, s11, s2
	and t6, s2, t6
	and a6, s5, a6
	xor s6, a6, s6
	xor a6, s11, a6
	and t0, s2, t0
	and s11, s1, s11
	xor s10, s11, s10
	ld s11, 8(a5)
	and s11, s10, s11
	and s5, s10, a6
	xor s5, s1, s5
	xor s1, s10, s5
	xor a6, s5, s6
	and s9, s6, s9
	xor a7, s2, s6
	and s7, s5, s7
	and t1, a6, t1
	and t2, a6, t2
	and t4, s1, t4
	and s8, a7, s8
	and s6, s6, t3
	and s3, a7, s3
	and t5, s1, t5
	ld s1, 0(a5)
	and s1, s10, s1
	xor s2, s10, s2
	xor t5, t5, s11
	ld t3, 24(a5)
	and t3, s2, t3
	xor s3, s3, t6
	xor t3, t3, t2
	and s4, s5, s4
	xor a6, s2, a6
	ld s5, 40(a5)
	and s5, a6, s5
	xor s9, s9, t6
	xor t4, t4, s3
	xori s5, s5, -1
	ld t6, 32(a5)
	and t6, a6, t6
	xor s11, s4, s11
	xor t2, s5, t2
	xor s9, s9, t2
	xor s7, s7, t4
	xor t2, s7, t2
	xor t3, t3, s3
	xor s11, s11, t2
	xor t4, s1, t4
	xor s8, s8, t5
	xor t6, t6, s11
	xor t6, t6, t1
	ld s1, 16(a5)
	and s2, s2, s1
	xor s6, s6, s11
	xor s11, t3, s6
	xor t5, s2, t5
	xor s3, t5, t1
	xor s4, t0, s6
	xor s11, s11, s8
	xor s1, t2, s3
	xor s2, t6, s11
	xor s5, s9, s4
	xor t0, t0, s8
	xori s7, t0, -1
	xor s6, t4, t6
	srli t0, s2, 16
	slli t1, s2, 48
	ld t2, 592(a5)
	xor t0, t0, t1
	srli t1, s11, 16
	slli t3, s11, 48
	srli t4, s1, 16
	slli t5, s1, 48
	xor t0, s2, t0
	xor t1, t1, t3
	xor t4, t4, t5
	srli t3, s3, 16
	srli t5, t0, 16
	slli t6, t0, 48
	xor t1, s11, t1
	slli a6, s3, 48
	xor t4, s1, t4
	xor t3, t3, a6
	xor t5, t5, t6
	xor t3, s3, t3
	xor t5, t5, s11
	ld s11, 600(a5)
	srli t6, t3, 16
	slli a6, t3, 48
	xor t6, t6, a6
	srli a6, t5, 32
	xor t6, t6, s1
	slli t5, t5, 32
	srli s1, s4, 16
	xor a6, a6, t5
	slli t5, s4, 48
	xor a6, a6, t1
	xor s1, s1, t5
	srli t5, t6, 32
	xor s1, s4, s1
	slli t6, t6, 32
	xor t5, t5, t6
	xor a6, a6, t2
	srli t2, s1, 16
	xor t5, t5, t4
	sd a6, 592(a5)
	srli t6, s5, 16
	slli a6, s5, 48
	xor t6, t6, a6
	slli a6, s1, 48
	xor t6, s5, t6
	xor t2, t2, a6
	ld a6, 608(a5)
	xor t2, t2, s2
	xor t5, t5, s11
	srli s11, t6, 16
	srli s2, t2, 32
	sd t5, 600(a5)
	slli t5, t6, 48
	slli t2, t2, 32
	xor s11, s11, t5
	ld t5, 616(a5)
	xor s2, s2, t2
	srli t2, s6, 16
	xor s11, s11, s3
	slli s3, s6, 48
	xor s2, s2, t0
	xor t2, t2, s3
	srli s3, s11, 32
	xor t2, s6, t2
	slli s11, s11, 32
	xor s3, s3, s11
	xor s2, s2, a6
	srli s11, t2, 16
	xor s3, s3, t3
	sd s2, 608(a5)
	srli s2, s7, 16
	slli t0, s7, 48
	ld t3, 624(a5)
	xor s2, s2, t0
	slli t2, t2, 48
	xor s2, s7, s2
	xor s11, s11, t2
	xor s4, s11, s4
	xor s3, s3, t5
	srli t0, s2, 16
	srli t2, s4, 32
	sd s3, 616(a5)
	slli s2, s2, 48
	slli s4, s4, 32
	ld s3, 632(a5)
	xor t0, t0, s2
	xor t1, t1, s6
	xor s5, t0, s5
	xor t2, t2, s4
	srli s2, s5, 32
	slli s5, s5, 32
	srli s4, t1, 48
	xor s2, s2, s5
	xor t2, t2, s1
	xor s2, s2, t6
	slli t1, t1, 16
	xor t2, t2, t3
	xor s4, s4, t1
	xor s2, s2, s3
	sd t2, 624(a5)
	xor t4, t4, s7
	ld s1, 576(a5)
	xor s4, s4, s11
	sd s2, 632(a5)
	srli s11, t4, 48
	slli t4, t4, 16
	ld s2, 584(a5)
	xor s11, s11, t4
	xor s4, s4, s1
	xor s11, s11, t0
	sd s4, 576(a5)
	xor s11, s11, s2
	sd s11, 584(a5)
	ld s11, 704(a5)
	ld t0, 512(a5)
	xor s11, s11, t0
	ld t0, 576(a5)
	xor s11, s11, t0
	ld t0, 128(a3)
	xor s11, s11, t0
	ld s1, 712(a5)
	ld t0, 520(a5)
	xor s1, s1, t0
	ld t0, 584(a5)
	xor s1, s1, t0
	ld t0, 136(a3)
	xor s1, s1, t0
	ld s2, 720(a5)
	ld t0, 528(a5)
	xor s2, s2, t0
	ld t0, 592(a5)
	xor s2, s2, t0
	ld t0, 144(a3)
	xor s2, s2, t0
	ld s3, 728(a5)
	ld t0, 536(a5)
	xor s3, s3, t0
	ld t0, 600(a5)
	xor s3, s3, t0
	ld t0, 152(a3)
	xor s3, s3, t0
	ld s4, 736(a5)
	ld t0, 544(a5)
	xor s4, s4, t0
	ld t0, 608(a5)
	xor s4, s4, t0
	ld t0, 160(a3)
	xor s4, s4, t0
	ld s5, 744(a5)
	ld t0, 552(a5)
	xor s5, s5, t0
	ld t0, 616(a5)
	xor s5, s5, t0
	ld t0, 168(a3)
	xor s5, s5, t0
	ld s6, 752(a5)
	ld t0, 560(a5)
	xor s6, s6, t0
	ld t0, 624(a5)
	xor s6, s6, t0
	ld t0, 176(a3)
	xor s6, s6, t0
	ld s7, 760(a5)
	ld t0, 568(a5)
	xor s7, s7, t0
	ld t0, 632(a5)
	xor s7, s7, t0
	ld t0, 184(a3)
	xor s7, s7, t0
	xori s2, s2, -1
	xori s6, s6, -1
	xor a7, s2, s6
	xori s5, s5, -1
	xor s3, s3, s5
	xor s8, s11, s3
	xori s8, s8, -1
	xor s7, s7, a7
	xor t6, s7, s3
	xor t4, s6, s3
	xor s9, s6, t6
	xor s11, s11, s4
	xor s11, s6, s11
	xor s5, s5, s11
	xor t3, s5, s9
	and s10, t3, s9
	xor t1, s1, a7
	xor t5, s1, s8
	and a6, t5, t4
	xor s10, s10, a6
	xor t0, a7, t3
	xor t2, t1, s11
	xor s3, t2, s3
	and s4, t1, t2
	sd s9, 0(a5)
	xor s9, s7, t2
	sd t3, 8(a5)
	and t3, a7, s6
	xor s4, s4, t3
	sd a7, 16(a5)
	xor a7, s10, s4
	xor s10, s6, t2
	sd s6, 24(a5)
	and s6, s1, s10
	xor s6, s6, t3
	xor s5, a7, s5
	xor t3, s8, t0
	and a7, t0, t6
	sd s1, 32(a5)
	and s1, s8, s3
	xor a7, a7, s1
	xor a7, a7, s4
	xor s4, t1, t3
	sd s10, 40(a5)
	xor s10, a7, s11
	and s11, s4, s7
	xor a6, s11, a6
	and s11, t3, s9
	xor s11, s11, s1
	xor s11, s11, s6
	xor s6, a6, s6
	xor s2, s11, s2
	xor s11, t5, t4
	xor s6, s6, s11
	and s11, s2, s6
	xor s1, s2, s10
	xor s2, s10, s11
	xor a6, s6, s5
	and s2, s2, a6
	xor s2, s2, s5
	xor s6, s6, s2
	xor s11, s5, s11
	xor a6, s11, s2
	and t6, s2, t6
	and a6, s5, a6
	xor s6, a6, s6
	xor a6, s11, a6
	and t0, s2, t0
	and s11, s1, s11
	xor s10, s11, s10
	ld s11, 8(a5)
	and s11, s10, s11
	and s5, s10, a6
	xor s5, s1, s5
	xor s1, s10, s5
	xor a6, s5, s6
	and s9, s6, s9
	xor a7, s2, s6
	and s7, s5, s7
	and t1, a6, t1
	and t2, a6, t2
	and t4, s1, t4
	and s8, a7, s8
	and s6, s6, t3
	and s3, a7, s3
	and t5, s1, t5
	ld s1, 0(a5)
	and s1, s10, s1
	xor s2, s10, s2
	xor t5, t5, s11
	ld t3, 24(a5)
	and t3, s2, t3
	xor s3, s3, t6
	xor t3, t3, t2
	and s4, s5, s4
	xor a6, s2, a6
	ld s5, 40(a5)
	and s5, a6, s5
	xor s9, s9, t6
	xor t4, t4, s3
	xori s5, s5, -1
	ld t6, 32(a5)
	and t6, a6, t6
	xor s11, s4, s11
	xor t2, s5, t2
	xor s9, s9, t2
	xor s7, s7, t4
	xor t2, s7, t2
	xor t3, t3, s3
	xor s11, s11, t2
	xor t4, s1, t4
	xor s8, s8, t5
	xor t6, t6, s11
	xor t6, t6, t1
	ld s1, 16(a5)
	and s2, s2, s1
	xor s6, s6, s11
	xor s11, t3, s6
	xor t5, s2, t5
	xor s3, t5, t1
	xor s4, t0, s6
	xor s11, s11, s8
	xor s1, t2, s3
	xor s2, t6, s11
	xor s5, s9, s4
	xor t0, t0, s8
	xori s7, t0, -1
	xor s6, t4, t6
	srli t0, s2, 16
	slli t1, s2, 48
	ld t2, 656(a5)
	xor t0, t0, t1
	srli t1, s11, 16
	slli t3, s11, 48
	srli t4, s1, 16
	slli t5, s1, 48
	xor t0, s2, t0
	xor t1, t1, t3
	xor t4, t4, t5
	srli t3, s3, 16
	srli t5, t0, 16
	slli t6, t0, 48
	xor t1, s11, t1
	slli a6, s3, 48
	xor t4, s1, t4
	xor t3, t3, a6
	xor t5, t5, t6
	xor t3, s3, t3
	xor t5, t5, s11
	ld s11, 664(a5)
	srli t6, t3, 16
	slli a6, t3, 48
	xor t6, t6, a6
	srli a6, t5, 32
	xor t6, t6, s1
	slli t5, t5, 32
	srli s1, s4, 16
	xor a6, a6, t5
	slli t5, s4, 48
	xor a6, a6, t1
	xor s1, s1, t5
	srli t5, t6, 32
	xor s1, s4, s1
	slli t6, t6, 32
	xor t5, t5, t6
	xor a6, a6, t2
	srli t2, s1, 16
	xor t5, t5, t4
	sd a6, 656(a5)
	srli t6, s5, 16
	slli a6, s5, 48
	xor t6, t6, a6
	slli a6, s1, 48
	xor t6, s5, t6
	xor t2, t2, a6
	ld a6, 672(a5)
	xor t2, t2, s2
	xor t5, t5, s11
	srli s11, t6, 16
	srli s2, t2, 32
	sd t5, 664(a5)
	slli t5, t6, 48
	slli t2, t2, 32
	xor s11, s11, t5
	ld t5, 680(a5)
	xor s2, s2, t2
	srli t2, s6, 16
	xor s11, s11, s3
	slli s3, s6, 48
	xor s2, s2, t0
	xor t2, t2, s3
	srli s3, s11, 32
	xor t2, s6, t2
	slli s11, s11, 32
	xor s3, s3, s11
	xor s2, s2, a6
	srli s11, t2, 16
	xor s3, s3, t3
	sd s2, 672(a5)
	srli s2, s7, 16
	slli t0, s7, 48
	ld t3, 688(a5)
	xor s2, s2, t0
	slli t2, t2, 48
	xor s2, s7, s2
	xor s11, s11, t2
	xor s4, s11, s4
	xor s3, s3, t5
	srli t0, s2, 16
	srli t2, s4, 32
	sd s3, 680(a5)
	slli s2, s2, 48
	slli s4, s4, 32
	ld s3, 696(a5)
	xor t0, t0, s2
	xor t1, t1, s6
	xor s5, t0, s5
	xor t2, t2, s4
	srli s2, s5, 32
	slli s5, s5, 32
	srli s4, t1, 48
	xor s2, s2, s5
	xor t2, t2, s1
	xor s2, s2, t6
	slli t1, t1, 16
	xor t2, t2, t3
	xor s4, s4, t1
	xor s2, s2, s3
	sd t2, 688(a5)
	xor t4, t4, s7
	ld s1, 640(a5)
	xor s4, s4, s11
	sd s2, 696(a5)
	srli s11, t4, 48
	slli t4, t4, 16
	ld s2, 648(a5)
	xor s11, s11, t4
	xor s4, s4, s1
	xor s11, s11, t0
	sd s4, 640(a5)
	xor s11, s11, s2
	sd s11, 648(a5)
	ld s11, 512(a5)
	ld t0, 576(a5)
	xor s11, s11, t0
	ld t0, 640(a5)
	xor s11, s11, t0
	ld t0, 192(a3)
	xor s11, s11, t0
	ld s1, 520(a5)
	ld t0, 584(a5)
	xor s1, s1, t0
	ld t0, 648(a5)
	xor s1, s1, t0
	ld t0, 200(a3)
	xor s1, s1, t0
	ld s2, 528(a5)
	ld t0, 592(a5)
	xor s2, s2, t0
	ld t0, 656(a5)
	xor s2, s2, t0
	ld t0, 208(a3)
	xor s2, s2, t0
	ld s3, 536(a5)
	ld t0, 600(a5)
	xor s3, s3, t0
	ld t0, 664(a5)
	xor s3, s3, t0
	ld t0, 216(a3)
	xor s3, s3, t0
	ld s4, 544(a5)
	ld t0, 608(a5)
	xor s4, s4, t0
	ld t0, 672(a5)
	xor s4, s4, t0
	ld t0, 224(a3)
	xor s4, s4, t0
	ld s5, 552(a5)
	ld t0, 616(a5)
	xor s5, s5, t0
	ld t0, 680(a5)
	xor s5, s5, t0
	ld t0, 232(a3)
	xor s5, s5, t0
	ld s6, 560(a5)
	ld t0, 624(a5)
	xor s6, s6, t0
	ld t0, 688(a5)
	xor s6, s6, t0
	ld t0, 240(a3)
	xor s6, s6, t0
	ld s7, 568(a5)
	ld t0, 632(a5)
	xor s7, s7, t0
	ld t0, 696(a5)
	xor s7, s7, t0
	ld t0, 248(a3)
	xor s7, s7, t0
	xori s2, s2, -1
	xori s6, s6, -1
	xor a7, s2, s6
	xori s5, s5, -1
	xor s3, s3, s5
	xor s8, s11, s3
	xori s8, s8, -1
	xor s7, s7, a7
	xor t6, s7, s3
	xor t4, s6, s3
	xor s9, s6, t6
	xor s11, s11, s4
	xor s11, s6, s11
	xor s5, s5, s11
	xor t3, s5, s9
	and s10, t3, s9
	xor t1, s1, a7
	xor t5, s1, s8
	and a6, t5, t4
	xor s10, s10, a6
	xor t0, a7, t3
	xor t2, t1, s11
	xor s3, t2, s3
	and s4, t1, t2
	sd s9, 0(a5)
	xor s9, s7, t2
	sd t3, 8(a5)
	and t3, a7, s6
	xor s4, s4, t3
	sd a7, 16(a5)
	xor a7, s10, s4
	xor s10, s6, t2
	sd s6, 24(a5)
	and s6, s1, s10
	xor s6, s6, t3
	xor s5, a7, s5
	xor t3, s8, t0
	and a7, t0, t6
	sd s1, 32(a5)
	and s1, s8, s3
	xor a7, a7, s1
	xor a7, a7, s4
	xor s4, t1, t3
	sd s10, 40(a5)
	xor s10, a7, s11
	and s11, s4, s7
	xor a6, s11, a6
	and s11, t3, s9
	xor s11, s11, s1
	xor s11, s11, s6
	xor s6, a6, s6
	xor s2, s11, s2
	xor s11, t5, t4
	xor s6, s6, s11
	and s11, s2, s6
	xor s1, s2, s10
	xor s2, s10, s11
	xor a6, s6, s5
	and s2, s2, a6
	xor s2, s2, s5
	xor s6, s6, s2
	xor s11, s5, s11
	xor a6, s11, s2
	and t6, s2, t6
	and a6, s5, a6
	xor s6, a6, s6
	xor a6, s11, a6
	and t0, s2, t0
	and s11, s1, s11
	xor s10, s11, s10
	ld s11, 8(a5)
	and s11, s10, s11
	and s5, s10, a6
	xor s5, s1, s5
	xor s1, s10, s5
	xor a6, s5, s6
	and s9, s6, s9
	xor a7, s2, s6
	and s7, s5, s7
	and t1, a6, t1
	and t2, a6, t2
	and t4, s1, t4
	and s8, a7, s8
	and s6, s6, t3
	and s3, a7, s3
	and t5, s1, t5
	ld s1, 0(a5)
	and s1, s10, s1
	xor s2, s10, s2
	xor t5, t5, s11
	ld t3, 24(a5)
	and t3, s2, t3
	xor s3, s3, t6
	xor t3, t3, t2
	and s4, s5, s4
	xor a6, s2, a6
	ld s5, 40(a5)
	and s5, a6, s5
	xor s9, s9, t6
	xor t4, t4, s3
	xori s5, s5, -1
	ld t6, 32(a5)
	and t6, a6, t6
	xor s11, s4, s11
	xor t2, s5, t2
	xor s9, s9, t2
	xor s7, s7, t4
	xor t2, s7, t2
	xor t3, t3, s3
	xor s11, s11, t2
	xor t4, s1, t4
	xor s8, s8, t5
	xor t6, t6, s11
	xor t6, t6, t1
	ld s1, 16(a5)
	and s2, s2, s1
	xor s6, s6, s11
	xor s11, t3, s6
	xor t5, s2, t5
	xor s3, t5, t1
	xor s4, t0, s6
	xor s11, s11, s8
	xor s1, t2, s3
	xor s2, t6, s11
	xor s5, s9, s4
	xor t0, t0, s8
	xori s7, t0, -1
	xor s6, t4, t6
	srli t0, s2, 16
	slli t1, s2, 48
	ld t2, 720(a5)
	xor t0, t0, t1
	srli t1, s11, 16
	slli t3, s11, 48
	srli t4, s1, 16
	slli t5, s1, 48
	xor t0, s2, t0
	xor t1, t1, t3
	xor t4, t4, t5
	srli t3, s3, 16
	srli t5, t0, 16
	slli t6, t0, 48
	xor t1, s11, t1
	slli a6, s3, 48
	xor t4, s1, t4
	xor t3, t3, a6
	xor t5, t5, t6
	xor t3, s3, t3
	xor t5, t5, s11
	ld s11, 728(a5)
	srli t6, t3, 16
	slli a6, t3, 48
	xor t6, t6, a6
	srli a6, t5, 32
	xor t6, t6, s1
	slli t5, t5, 32
	srli s1, s4, 16
	xor a6, a6, t5
	slli t5, s4, 48
	xor a6, a6, t1
	xor s1, s1, t5
	srli t5, t6, 32
	xor s1, s4, s1
	slli t6, t6, 32
	xor t5, t5, t6
	xor a6, a6, t2
	srli t2, s1, 16
	xor t5, t5, t4
	sd a6, 720(a5)
	srli t6, s5, 16
	slli a6, s5, 48
	xor t6, t6, a6
	slli a6, s1, 48
	xor t6, s5, t6
	xor t2, t2, a6
	ld a6, 736(a5)
	xor t2, t2, s2
	xor t5, t5, s11
	srli s11, t6, 16
	srli s2, t2, 32
	sd t5, 728(a5)
	slli t5, t6, 48
	slli t2, t2, 32
	xor s11, s11, t5
	ld t5, 744(a5)
	xor s2, s2, t2
	srli t2, s6, 16
	xor s11, s11, s3
	slli s3, s6, 48
	xor s2, s2, t0
	xor t2, t2, s3
	srli s3, s11, 32
	xor t2, s6, t2
	slli s11, s11, 32
	xor s3, s3, s11
	xor s2, s2, a6
	srli s11, t2, 16
	xor s3, s3, t3
	sd s2, 736(a5)
	srli s2, s7, 16
	slli t0, s7, 48
	ld t3, 752(a5)
	xor s2, s2, t0
	slli t2, t2, 48
	xor s2, s7, s2
	xor s11, s11, t2
	xor s4, s11, s4
	xor s3, s3, t5
	srli t0, s2, 16
	srli t2, s4, 32
	sd s3, 744(a5)
	slli s2, s2, 48
	slli s4, s4, 32
	ld s3, 760(a5)
	xor t0, t0, s2
	xor t1, t1, s6
	xor s5, t0, s5
	xor t2, t2, s4
	srli s2, s5, 32
	slli s5, s5, 32
	srli s4, t1, 48
	xor s2, s2, s5
	xor t2, t2, s1
	xor s2, s2, t6
	slli t1, t1, 16
	xor t2, t2, t3
	xor s4, s4, t1
	xor s2, s2, s3
	sd t2, 752(a5)
	xor t4, t4, s7
	ld s1, 704(a5)
	xor s4, s4, s11
	sd s2, 760(a5)
	srli s11, t4, 48
	slli t4, t4, 16
	ld s2, 712(a5)
	xor s11, s11, t4
	xor s4, s4, s1
	xor s11, s11, t0
	sd s4, 704(a5)
	xor s11, s11, s2
	sd s11, 712(a5)
	addi a3, a3, 256
	sub t0, a3, a0
	bnez t0, 20b
	ld t3, 360(a5)
	ld t4, 368(a5)
	ld t5, 376(a5)
	ld t6, 384(a5)
	ld a6, 392(a5)
	ld s8, 400(a5)
	ld s11, 704(a5)
	ld s1, 712(a5)
	ld s2, 720(a5)
	ld s3, 728(a5)
	ld s4, 736(a5)
	ld s5, 744(a5)
	ld s6, 752(a5)
	ld s7, 760(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, s8
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	srli t0, s1, 4
	xor t0, t0, s5
	and t0, t0, s8
	xor s5, s5, t0
	slli t0, t0, 4
	xor s1, s1, t0
	srli t0, s2, 4
	xor t0, t0, s6
	and t0, t0, s8
	xor s6, s6, t0
	slli t0, t0, 4
	xor s2, s2, t0
	srli t0, s3, 4
	xor t0, t0, s7
	and t0, t0, s8
	xor s7, s7, t0
	slli t0, t0, 4
	xor s3, s3, t0
	srli t0, s11, 2
	xor t0, t0, s2
	and t0, t0, a6
	xor s2, s2, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s1, 2
	xor t0, t0, s3
	and t0, t0, a6
	xor s3, s3, t0
	slli t0, t0, 2
	xor s1, s1, t0
	srli t0, s4, 2
	xor t0, t0, s6
	and t0, t0, a6
	xor s6, s6, t0
	slli t0, t0, 2
	xor s4, s4, t0
	srli t0, s5, 2
	xor t0, t0, s7
	and t0, t0, a6
	xor s7, s7, t0
	slli t0, t0, 2
	xor s5, s5, t0
	srli t0, s11, 1
	xor t0, t0, s1
	and t0, t0, t6
	xor s1, s1, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s3
	and t0, t0, t6
	xor s3, s3, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s5
	and t0, t0, t6
	xor s5, s5, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s7
	and t0, t0, t6
	xor s7, s7, t0
	slli t0, t0, 1
	xor s6, s6, t0
	sd s11, 768(a5)
	sd s1, 784(a5)
	sd s2, 800(a5)
	sd s3, 816(a5)
	sd s4, 832(a5)
	sd s5, 848(a5)
	sd s6, 864(a5)
	sd s7, 880(a5)
	ld s11, 640(a5)
	ld s1, 648(a5)
	ld s2, 656(a5)
	ld s3, 664(a5)
	ld s4, 672(a5)
	ld s5, 680(a5)
	ld s6, 688(a5)
	ld s7, 696(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, s8
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	srli t0, s1, 4
	xor t0, t0, s5
	and t0, t0, s8
	xor s5, s5, t0
	slli t0, t0, 4
	xor s1, s1, t0
	srli t0, s2, 4
	xor t0, t0, s6
	and t0, t0, s8
	xor s6, s6, t0
	slli t0, t0, 4
	xor s2, s2, t0
	srli t0, s3, 4
	xor t0, t0, s7
	and t0, t0, s8
	xor s7, s7, t0
	slli t0, t0, 4
	xor s3, s3, t0
	srli t0, s11, 2
	xor t0, t0, s2
	and t0, t0, a6
	xor s2, s2, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s1, 2
	xor t0, t0, s3
	and t0, t0, a6
	xor s3, s3, t0
	slli t0, t0, 2
	xor s1, s1, t0
	srli t0, s4, 2
	xor t0, t0, s6
	and t0, t0, a6
	xor s6, s6, t0
	slli t0, t0, 2
	xor s4, s4, t0
	srli t0, s5, 2
	xor t0, t0, s7
	and t0, t0, a6
	xor s7, s7, t0
	slli t0, t0, 2
	xor s5, s5, t0
	srli t0, s11, 1
	xor t0, t0, s1
	and t0, t0, t6
	xor s1, s1, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s3
	and t0, t0, t6
	xor s3, s3, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s5
	and t0, t0, t6
	xor s5, s5, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s7
	and t0, t0, t6
	xor s7, s7, t0
	slli t0, t0, 1
	xor s6, s6, t0
	sd s11, 896(a5)
	sd s1, 912(a5)
	sd s2, 928(a5)
	sd s3, 944(a5)
	sd s4, 960(a5)
	sd s5, 976(a5)
	sd s6, 992(a5)
	sd s7, 1008(a5)
	ld s11, 576(a5)
	ld s1, 584(a5)
	ld s2, 592(a5)
	ld s3, 600(a5)
	ld s4, 608(a5)
	ld s5, 616(a5)
	ld s6, 624(a5)
	ld s7, 632(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, s8
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	srli t0, s1, 4
	xor t0, t0, s5
	and t0, t0, s8
	xor s5, s5, t0
	slli t0, t0, 4
	xor s1, s1, t0
	srli t0, s2, 4
	xor t0, t0, s6
	and t0, t0, s8
	xor s6, s6, t0
	slli t0, t0, 4
	xor s2, s2, t0
	srli t0, s3, 4
	xor t0, t0, s7
	and t0, t0, s8
	xor s7, s7, t0
	slli t0, t0, 4
	xor s3, s3, t0
	srli t0, s11, 2
	xor t0, t0, s2
	and t0, t0, a6
	xor s2, s2, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s1, 2
	xor t0, t0, s3
	and t0, t0, a6
	xor s3, s3, t0
	slli t0, t0, 2
	xor s1, s1, t0
	srli t0, s4, 2
	xor t0, t0, s6
	and t0, t0, a6
	xor s6, s6, t0
	slli t0, t0, 2
	xor s4, s4, t0
	srli t0, s5, 2
	xor t0, t0, s7
	and t0, t0, a6
	xor s7, s7, t0
	slli t0, t0, 2
	xor s5, s5, t0
	srli t0, s11, 1
	xor t0, t0, s1
	and t0, t0, t6
	xor s1, s1, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s3
	and t0, t0, t6
	xor s3, s3, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s5
	and t0, t0, t6
	xor s5, s5, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s7
	and t0, t0, t6
	xor s7, s7, t0
	slli t0, t0, 1
	xor s6, s6, t0
	sd s11, 776(a5)
	sd s1, 792(a5)
	sd s2, 808(a5)
	sd s3, 824(a5)
	sd s4, 840(a5)
	sd s5, 856(a5)
	sd s6, 872(a5)
	sd s7, 888(a5)
	ld s11, 512(a5)
	ld s1, 520(a5)
	ld s2, 528(a5)
	ld s3, 536(a5)
	ld s4, 544(a5)
	ld s5, 552(a5)
	ld s6, 560(a5)
	ld s7, 568(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, s8
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	srli t0, s1, 4
	xor t0, t0, s5
	and t0, t0, s8
	xor s5, s5, t0
	slli t0, t0, 4
	xor s1, s1, t0
	srli t0, s2, 4
	xor t0, t0, s6
	and t0, t0, s8
	xor s6, s6, t0
	slli t0, t0, 4
	xor s2, s2, t0
	srli t0, s3, 4
	xor t0, t0, s7
	and t0, t0, s8
	xor s7, s7, t0
	slli t0, t0, 4
	xor s3, s3, t0
	srli t0, s11, 2
	xor t0, t0, s2
	and t0, t0, a6
	xor s2, s2, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s1, 2
	xor t0, t0, s3
	and t0, t0, a6
	xor s3, s3, t0
	slli t0, t0, 2
	xor s1, s1, t0
	srli t0, s4, 2
	xor t0, t0, s6
	and t0, t0, a6
	xor s6, s6, t0
	slli t0, t0, 2
	xor s4, s4, t0
	srli t0, s5, 2
	xor t0, t0, s7
	and t0, t0, a6
	xor s7, s7, t0
	slli t0, t0, 2
	xor s5, s5, t0
	srli t0, s11, 1
	xor t0, t0, s1
	and t0, t0, t6
	xor s1, s1, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s3
	and t0, t0, t6
	xor s3, s3, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s5
	and t0, t0, t6
	xor s5, s5, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s7
	and t0, t0, t6
	xor s7, s7, t0
	slli t0, t0, 1
	xor s6, s6, t0
	sd s11, 904(a5)
	sd s1, 920(a5)
	sd s2, 936(a5)
	sd s3, 952(a5)
	sd s4, 968(a5)
	sd s5, 984(a5)
	sd s6, 1000(a5)
	sd s7, 1016(a5)
	ld s11, 768(a5)
	ld s4, 896(a5)
	ld s1, 784(a5)
	ld s5, 912(a5)
	ld s2, 800(a5)
	ld s6, 928(a5)
	ld s3, 816(a5)
	ld s7, 944(a5)
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t3
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	srli t0, s1, 32
	xor t0, t0, s5
	and t0, t0, t3
	xor s5, s5, t0
	slli t0, t0, 32
	xor s1, s1, t0
	srli t0, s2, 32
	xor t0, t0, s6
	and t0, t0, t3
	xor s6, s6, t0
	slli t0, t0, 32
	xor s2, s2, t0
	srli t0, s3, 32
	xor t0, t0, s7
	and t0, t0, t3
	xor s7, s7, t0
	slli t0, t0, 32
	xor s3, s3, t0
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t4
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	srli t0, s1, 16
	xor t0, t0, s5
	and t0, t0, t4
	xor s5, s5, t0
	slli t0, t0, 16
	xor s1, s1, t0
	srli t0, s2, 16
	xor t0, t0, s6
	and t0, t0, t4
	xor s6, s6, t0
	slli t0, t0, 16
	xor s2, s2, t0
	srli t0, s3, 16
	xor t0, t0, s7
	and t0, t0, t4
	xor s7, s7, t0
	slli t0, t0, 16
	xor s3, s3, t0
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t5
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s5
	and t0, t0, t5
	xor s5, s5, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s6
	and t0, t0, t5
	xor s6, s6, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s7
	and t0, t0, t5
	xor s7, s7, t0
	slli t0, t0, 8
	xor s3, s3, t0
	sd s11, 768(a5)
	sd s4, 896(a5)
	sd s1, 784(a5)
	sd s5, 912(a5)
	sd s2, 800(a5)
	sd s6, 928(a5)
	sd s3, 816(a5)
	sd s7, 944(a5)
	ld s11, 832(a5)
	ld s4, 960(a5)
	ld s1, 848(a5)
	ld s5, 976(a5)
	ld s2, 864(a5)
	ld s6, 992(a5)
	ld s3, 880(a5)
	ld s7, 1008(a5)
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t3
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	srli t0, s1, 32
	xor t0, t0, s5
	and t0, t0, t3
	xor s5, s5, t0
	slli t0, t0, 32
	xor s1, s1, t0
	srli t0, s2, 32
	xor t0, t0, s6
	and t0, t0, t3
	xor s6, s6, t0
	slli t0, t0, 32
	xor s2, s2, t0
	srli t0, s3, 32
	xor t0, t0, s7
	and t0, t0, t3
	xor s7, s7, t0
	slli t0, t0, 32
	xor s3, s3, t0
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t4
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	srli t0, s1, 16
	xor t0, t0, s5
	and t0, t0, t4
	xor s5, s5, t0
	slli t0, t0, 16
	xor s1, s1, t0
	srli t0, s2, 16
	xor t0, t0, s6
	and t0, t0, t4
	xor s6, s6, t0
	slli t0, t0, 16
	xor s2, s2, t0
	srli t0, s3, 16
	xor t0, t0, s7
	and t0, t0, t4
	xor s7, s7, t0
	slli t0, t0, 16
	xor s3, s3, t0
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t5
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s5
	and t0, t0, t5
	xor s5, s5, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s6
	and t0, t0, t5
	xor s6, s6, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s7
	and t0, t0, t5
	xor s7, s7, t0
	slli t0, t0, 8
	xor s3, s3, t0
	sd s11, 832(a5)
	sd s4, 960(a5)
	sd s1, 848(a5)
	sd s5, 976(a5)
	sd s2, 864(a5)
	sd s6, 992(a5)
	sd s3, 880(a5)
	sd s7, 1008(a5)
	ld s11, 776(a5)
	ld s4, 904(a5)
	ld s1, 792(a5)
	ld s5, 920(a5)
	ld s2, 808(a5)
	ld s6, 936(a5)
	ld s3, 824(a5)
	ld s7, 952(a5)
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t3
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	srli t0, s1, 32
	xor t0, t0, s5
	and t0, t0, t3
	xor s5, s5, t0
	slli t0, t0, 32
	xor s1, s1, t0
	srli t0, s2, 32
	xor t0, t0, s6
	and t0, t0, t3
	xor s6, s6, t0
	slli t0, t0, 32
	xor s2, s2, t0
	srli t0, s3, 32
	xor t0, t0, s7
	and t0, t0, t3
	xor s7, s7, t0
	slli t0, t0, 32
	xor s3, s3, t0
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t4
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	srli t0, s1, 16
	xor t0, t0, s5
	and t0, t0, t4
	xor s5, s5, t0
	slli t0, t0, 16
	xor s1, s1, t0
	srli t0, s2, 16
	xor t0, t0, s6
	and t0, t0, t4
	xor s6, s6, t0
	slli t0, t0, 16
	xor s2, s2, t0
	srli t0, s3, 16
	xor t0, t0, s7
	and t0, t0, t4
	xor s7, s7, t0
	slli t0, t0, 16
	xor s3, s3, t0
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t5
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s5
	and t0, t0, t5
	xor s5, s5, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s6
	and t0, t0, t5
	xor s6, s6, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s7
	and t0, t0, t5
	xor s7, s7, t0
	slli t0, t0, 8
	xor s3, s3, t0
	sd s11, 776(a5)
	sd s4, 904(a5)
	sd s1, 792(a5)
	sd s5, 920(a5)
	sd s2, 808(a5)
	sd s6, 936(a5)
	sd s3, 824(a5)
	sd s7, 952(a5)
	ld s11, 840(a5)
	ld s4, 968(a5)
	ld s1, 856(a5)
	ld s5, 984(a5)
	ld s2, 872(a5)
	ld s6, 1000(a5)
	ld s3, 888(a5)
	ld s7, 1016(a5)
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t3
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	srli t0, s1, 32
	xor t0, t0, s5
	and t0, t0, t3
	xor s5, s5, t0
	slli t0, t0, 32
	xor s1, s1, t0
	srli t0, s2, 32
	xor t0, t0, s6
	and t0, t0, t3
	xor s6, s6, t0
	slli t0, t0, 32
	xor s2, s2, t0
	srli t0, s3, 32
	xor t0, t0, s7
	and t0, t0, t3
	xor s7, s7, t0
	slli t0, t0, 32
	xor s3, s3, t0
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t4
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	srli t0, s1, 16
	xor t0, t0, s5
	and t0, t0, t4
	xor s5, s5, t0
	slli t0, t0, 16
	xor s1, s1, t0
	srli t0, s2, 16
	xor t0, t0, s6
	and t0, t0, t4
	xor s6, s6, t0
	slli t0, t0, 16
	xor s2, s2, t0
	srli t0, s3, 16
	xor t0, t0, s7
	and t0, t0, t4
	xor s7, s7, t0
	slli t0, t0, 16
	xor s3, s3, t0
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t5
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s5
	and t0, t0, t5
	xor s5, s5, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s6
	and t0, t0, t5
	xor s6, s6, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s7
	and t0, t0, t5
	xor s7, s7, t0
	slli t0, t0, 8
	xor s3, s3, t0
	sd s11, 840(a5)
	sd s4, 968(a5)
	sd s1, 856(a5)
	sd s5, 984(a5)
	sd s2, 872(a5)
	sd s6, 1000(a5)
	sd s3, 888(a5)
	sd s7, 1016(a5)
	ret
	.p2align 6
	.option pop
