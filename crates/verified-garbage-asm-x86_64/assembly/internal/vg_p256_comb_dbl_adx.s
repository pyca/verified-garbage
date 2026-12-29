// The functions of `src/internal/vg_p256_comb_dbl_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_comb_dbl_adx:
	mov r14d, 544
	mov r15d, 544
	mov r13d, 800
	call {vg_p256_add_at}
	mov r15d, 800
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r14
	mov QWORD PTR [rdi+856], r15
	movabs r15, 3435973837632
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	mov QWORD PTR [rdi+888], r15
	movabs r15, 2199023256384
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r14
	mov QWORD PTR [rdi+920], r15
	mov r15d, 512
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r14
	mov QWORD PTR [rdi+952], r15
	mov r14d, 928
	mov r15d, 928
	mov r13d, 608
	call {vg_p256_add_at}
	mov r14d, 608
	mov r15d, 928
	mov r13d, 928
	call {vg_p256_add_at}
	mov r15d, 576
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+640], r12
	mov QWORD PTR [rdi+648], r13
	mov QWORD PTR [rdi+656], r14
	mov QWORD PTR [rdi+664], r15
	movabs r15, 5772436046464
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+640], r12
	mov QWORD PTR [rdi+648], r13
	mov QWORD PTR [rdi+656], r14
	mov QWORD PTR [rdi+664], r15
	mov r14d, 928
	mov r15d, 640
	mov r13d, 928
	call {vg_p256_add_at}
	movabs r15, 3573412790848
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r14
	mov QWORD PTR [rdi+696], r15
	movabs r15, 3710851744704
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+1024], r12
	mov QWORD PTR [rdi+1032], r13
	mov QWORD PTR [rdi+1040], r14
	mov QWORD PTR [rdi+1048], r15
	mov r15d, 928
	call {vg_p256_square_at_adx}
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	mov QWORD PTR [rdi+632], r15
	mov r14d, 608
	mov r15d, 896
	mov r13d, 608
	call {vg_p256_sub_at_adx}
	mov r14d, 608
	mov r15d, 896
	mov r13d, 608
	call {vg_p256_sub_at_adx}
	mov r14d, 896
	mov r15d, 608
	mov r13d, 896
	call {vg_p256_sub_at_adx}
	movabs r15, 3985729651584
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r14
	mov QWORD PTR [rdi+920], r15
	movabs r15, 3710851744288
	call {vg_p256_mul_at_adx}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r14
	mov QWORD PTR [rdi+888], r15
	mov r14d, 896
	mov r15d, 864
	mov r13d, 640
	call {vg_p256_sub_at_adx}
	ret
	.p2align 6
