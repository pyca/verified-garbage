// The functions of `src/internal/vg_p256_jac_add_tail.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_jac_add_tail:
	mov rdx, QWORD PTR [rdi+896]
	or rdx, QWORD PTR [rdi+904]
	or rdx, QWORD PTR [rdi+912]
	or rdx, QWORD PTR [rdi+920]
	test rdx, rdx
	je 20f
	mov r14d, 896
	movabs r15, 2306687434143826816
	call {vg_p256_mul_at}
	mov r14d, 800
	movabs r15, 4612530443357520768
	call {vg_p256_mul_at}
	mov r14d, 864
	movabs r15, 6918373452571214624
	call {vg_p256_mul_at}
	mov r14d, 960
	movabs r15, 6918091977594504128
	call {vg_p256_mul_at}
	mov r14d, 608
	mov r15d, 832
	mov r13d, 608
	call {vg_p256_sub_at}
	mov r14d, 608
	mov r15d, 864
	mov r13d, 608
	call {vg_p256_sub_at}
	mov r14d, 608
	mov r15d, 864
	mov r13d, 608
	call {vg_p256_sub_at}
	mov r14d, 864
	mov r15d, 608
	mov r13d, 640
	call {vg_p256_sub_at}
	mov r14d, 960
	movabs r15, -9222809086901353856
	call {vg_p256_mul_at}
	mov r14d, 928
	movabs r15, -6916684602710949056
	call {vg_p256_mul_at}
	mov r14d, 640
	mov r15d, 928
	mov r13d, 640
	call {vg_p256_sub_at}
	mov r14d, 672
	movabs r15, -6916966077687659648
	call {vg_p256_mul_at}
	jmp 21f
20:
	mov rdx, QWORD PTR [rdi+960]
	or rdx, QWORD PTR [rdi+968]
	or rdx, QWORD PTR [rdi+976]
	or rdx, QWORD PTR [rdi+984]
	test rdx, rdx
	je 22f
	xor eax, eax
	mov QWORD PTR [rdi+608], rax
	mov QWORD PTR [rdi+616], rax
	mov QWORD PTR [rdi+624], rax
	mov QWORD PTR [rdi+632], rax
	mov eax, 1
	mov QWORD PTR [rdi+640], rax
	movabs rax, -4294967296
	mov QWORD PTR [rdi+648], rax
	mov rax, -1
	mov QWORD PTR [rdi+656], rax
	mov eax, -2
	mov QWORD PTR [rdi+664], rax
	xor eax, eax
	mov QWORD PTR [rdi+672], rax
	mov QWORD PTR [rdi+680], rax
	mov QWORD PTR [rdi+688], rax
	mov QWORD PTR [rdi+696], rax
	jmp 23f
22:
	mov r14, 576
	mov r15, 576
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r8
	mov QWORD PTR [rdi+824], r9
	mov r14, 544
	mov r15, 544
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	mov r14d, 832
	mov r15d, 832
	mov r13d, 832
	call {vg_p256_add_at}
	mov r14, 512
	mov r15, 832
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov r14d, 512
	mov r15d, 800
	mov r13d, 896
	call {vg_p256_sub_at}
	mov r14d, 512
	mov r15d, 800
	mov r13d, 608
	call {vg_p256_add_at}
	mov r14, 896
	mov r15, 608
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	mov r14d, 896
	mov r15d, 896
	mov r13d, 608
	call {vg_p256_add_at}
	mov r14d, 608
	mov r15d, 896
	mov r13d, 896
	call {vg_p256_add_at}
	mov r14d, 864
	mov r15d, 864
	mov r13d, 864
	call {vg_p256_add_at}
	mov r14, 544
	mov r15, 576
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r8
	mov QWORD PTR [rdi+696], r9
	mov r14d, 672
	mov r15d, 672
	mov r13d, 672
	call {vg_p256_add_at}
	mov r14, 896
	mov r15, 896
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r8
	mov QWORD PTR [rdi+632], r9
	mov r14d, 608
	mov r15d, 864
	mov r13d, 608
	call {vg_p256_sub_at}
	mov r14d, 608
	mov r15d, 864
	mov r13d, 608
	call {vg_p256_sub_at}
	mov r14d, 864
	mov r15d, 608
	mov r13d, 640
	call {vg_p256_sub_at}
	mov r14, 896
	mov r15, 640
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+640], r12
	mov QWORD PTR [rdi+648], r13
	mov QWORD PTR [rdi+656], r8
	mov QWORD PTR [rdi+664], r9
	mov r14, 832
	mov r15, 832
	call {vg_p256_mul_p}
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	mov r14d, 832
	mov r15d, 832
	mov r13d, 832
	call {vg_p256_add_at}
	mov r14d, 640
	mov r15d, 832
	mov r13d, 640
	call {vg_p256_sub_at}
23:
21:
	ret
	.p2align 6
