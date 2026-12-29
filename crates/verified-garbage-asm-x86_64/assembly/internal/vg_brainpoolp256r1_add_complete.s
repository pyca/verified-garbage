// The functions of `src/internal/vg_brainpoolp256r1_add_complete.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_add_complete:
	mov r14, 512
	mov r15, 704
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r8
	mov QWORD PTR [rdi+824], r9
	mov r14, 544
	mov r15, 736
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	mov r14, 576
	mov r15, 768
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov r14d, 512
	mov r15d, 544
	mov r13d, 896
	call {vg_brainpoolp256r1_add_at}
	mov r14d, 704
	mov r15d, 736
	mov r13d, 928
	call {vg_brainpoolp256r1_add_at}
	mov r14, 896
	mov r15, 928
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	mov r14d, 800
	mov r15d, 832
	mov r13d, 928
	call {vg_brainpoolp256r1_add_at}
	mov r14d, 896
	mov r15d, 928
	mov r13d, 896
	call {vg_brainpoolp256r1_sub_at}
	mov r14d, 512
	mov r15d, 576
	mov r13d, 928
	call {vg_brainpoolp256r1_add_at}
	mov r14d, 704
	mov r15d, 768
	mov r13d, 960
	call {vg_brainpoolp256r1_add_at}
	mov r14, 928
	mov r15, 960
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov r14d, 800
	mov r15d, 864
	mov r13d, 960
	call {vg_brainpoolp256r1_add_at}
	mov r14d, 928
	mov r15d, 960
	mov r13d, 928
	call {vg_brainpoolp256r1_sub_at}
	mov r14d, 544
	mov r15d, 576
	mov r13d, 960
	call {vg_brainpoolp256r1_add_at}
	mov r14d, 736
	mov r15d, 768
	mov r13d, 608
	call {vg_brainpoolp256r1_add_at}
	mov r14, 960
	mov r15, 608
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov QWORD PTR [rdi+976], r8
	mov QWORD PTR [rdi+984], r9
	mov r14d, 832
	mov r15d, 864
	mov r13d, 608
	call {vg_brainpoolp256r1_add_at}
	mov r14d, 960
	mov r15d, 608
	mov r13d, 960
	call {vg_brainpoolp256r1_sub_at}
	mov r14, 256
	mov r15, 928
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r8
	mov QWORD PTR [rdi+696], r9
	mov r14, 1024
	mov r15, 864
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r8
	mov QWORD PTR [rdi+632], r9
	mov r14d, 608
	mov r15d, 672
	mov r13d, 672
	call {vg_brainpoolp256r1_add_at}
	mov r14d, 832
	mov r15d, 672
	mov r13d, 608
	call {vg_brainpoolp256r1_sub_at}
	mov r14d, 832
	mov r15d, 672
	mov r13d, 672
	call {vg_brainpoolp256r1_add_at}
	mov r14, 608
	mov r15, 672
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+640], r12
	mov QWORD PTR [rdi+648], r13
	mov QWORD PTR [rdi+656], r8
	mov QWORD PTR [rdi+664], r9
	mov r14d, 800
	mov r15d, 800
	mov r13d, 832
	call {vg_brainpoolp256r1_add_at}
	mov r14d, 832
	mov r15d, 800
	mov r13d, 832
	call {vg_brainpoolp256r1_add_at}
	mov r14, 256
	mov r15, 864
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov r14, 1024
	mov r15, 928
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov r14d, 832
	mov r15d, 864
	mov r13d, 832
	call {vg_brainpoolp256r1_add_at}
	mov r14d, 800
	mov r15d, 864
	mov r13d, 864
	call {vg_brainpoolp256r1_sub_at}
	mov r14, 256
	mov r15, 864
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov r14d, 928
	mov r15d, 864
	mov r13d, 928
	call {vg_brainpoolp256r1_add_at}
	mov r14, 832
	mov r15, 928
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r8
	mov QWORD PTR [rdi+824], r9
	mov r14d, 640
	mov r15d, 800
	mov r13d, 640
	call {vg_brainpoolp256r1_add_at}
	mov r14, 960
	mov r15, 928
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r8
	mov QWORD PTR [rdi+824], r9
	mov r14, 896
	mov r15, 608
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r8
	mov QWORD PTR [rdi+632], r9
	mov r14d, 608
	mov r15d, 800
	mov r13d, 608
	call {vg_brainpoolp256r1_sub_at}
	mov r14, 896
	mov r15, 832
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r8
	mov QWORD PTR [rdi+824], r9
	mov r14, 960
	mov r15, 672
	call {vg_brainpoolp256r1_mul_p}
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r8
	mov QWORD PTR [rdi+696], r9
	mov r14d, 672
	mov r15d, 800
	mov r13d, 672
	call {vg_brainpoolp256r1_add_at}
	ret
	.p2align 6
