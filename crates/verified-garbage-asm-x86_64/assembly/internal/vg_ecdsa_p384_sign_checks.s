// The functions of `src/internal/vg_ecdsa_p384_sign_checks.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_sign_checks:
	mov rdx, QWORD PTR [rdi+1600]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1608]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1616]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1624]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1632]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1640]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	call {vg_p384_check_scalar}
	mov rdx, QWORD PTR [rdi+1792]
	or rdx, QWORD PTR [rdi+1800]
	or rdx, QWORD PTR [rdi+1808]
	or rdx, QWORD PTR [rdi+1816]
	or rdx, QWORD PTR [rdi+1824]
	or rdx, QWORD PTR [rdi+1832]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	ret
	.p2align 6
