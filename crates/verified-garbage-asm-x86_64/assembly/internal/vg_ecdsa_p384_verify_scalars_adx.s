// The functions of `src/internal/vg_ecdsa_p384_verify_scalars_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_verify_scalars_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov rdx, QWORD PTR [rdi+1552]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1560]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1568]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1576]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1584]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1592]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1552]
	or rdx, QWORD PTR [rdi+1560]
	or rdx, QWORD PTR [rdi+1568]
	or rdx, QWORD PTR [rdi+1576]
	or rdx, QWORD PTR [rdi+1584]
	or rdx, QWORD PTR [rdi+1592]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+1504]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1512]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1520]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1528]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1536]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1544]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1504]
	or rdx, QWORD PTR [rdi+1512]
	or rdx, QWORD PTR [rdi+1520]
	or rdx, QWORD PTR [rdi+1528]
	or rdx, QWORD PTR [rdi+1536]
	or rdx, QWORD PTR [rdi+1544]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov r12, rsi
	mov esi, 1840
	mov edx, 1504
	mov ecx, 544
	call {vg_p384_mul_mod_n_adx}
	mov rsi, r12
	ret
	.cfi_endproc
	.p2align 6
