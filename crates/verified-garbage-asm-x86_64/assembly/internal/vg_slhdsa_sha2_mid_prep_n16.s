// The functions of `src/internal/vg_slhdsa_sha2_mid_prep_n16.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_mid_prep_n16:
	movabs rax, -4942790177982912921
	mov QWORD PTR [rbx+1600], rax
	movabs rax, -6534734903820487822
	mov QWORD PTR [rbx+1608], rax
	movabs rax, -7276294671082564993
	mov QWORD PTR [rbx+1616], rax
	movabs rax, 6620516960021240235
	mov QWORD PTR [rbx+1624], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+30560], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+30568], rax
	mov eax, 0
	mov QWORD PTR [rbx+30576], rax
	mov QWORD PTR [rbx+30584], rax
	mov QWORD PTR [rbx+30592], rax
	mov QWORD PTR [rbx+30600], rax
	mov QWORD PTR [rbx+30608], rax
	mov QWORD PTR [rbx+30616], rax
	mov rdi, rbx
	add rdi, 1600
	mov rsi, rbx
	add rsi, 30560
	mov edx, 1
	mov rcx, rbx
	add rcx, 30624
	ret
	.p2align 6
