// The functions of `src/internal/vg_mldsa_rej_ntt_poly3_absorb_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_ntt_poly3_absorb_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [rdx+9088], rbx
	mov QWORD PTR [rdx+9096], r12
	mov QWORD PTR [rdx+9104], r13
	mov QWORD PTR [rdx+9112], r14
	mov rbx, rdx
	mov r12, rdi
	mov r13, rsi
	mov r14d, 1
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 0
	mov rdx, rbx
	add rdx, 6720
	call {vg_shake128_34x4_avx512vl}
	mov rdi, rbx
	add rdi, 840
	mov rsi, r13
	add rsi, 1024
	call {vg_mldsa_rej_ntt_parse_avx512}
	cmp eax, 0
	je 20f
	jmp 21f
20:
	mov rdi, r12
	add rdi, 34
	mov rsi, r13
	add rsi, 1024
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
21:
	and r14d, eax
	mov rdi, rbx
	add rdi, 1680
	mov rsi, r13
	add rsi, 2048
	call {vg_mldsa_rej_ntt_parse_avx512}
	cmp eax, 0
	je 22f
	jmp 23f
22:
	mov rdi, r12
	add rdi, 68
	mov rsi, r13
	add rsi, 2048
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
23:
	and r14d, eax
	mov rdi, rbx
	add rdi, 2520
	mov rsi, r13
	add rsi, 3072
	call {vg_mldsa_rej_ntt_parse_avx512}
	cmp eax, 0
	je 24f
	jmp 25f
24:
	mov rdi, r12
	add rdi, 102
	mov rsi, r13
	add rsi, 3072
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
25:
	and r14d, eax
	mov rax, r14
	mov rdx, rbx
	mov rbx, QWORD PTR [rdx+9088]
	mov r12, QWORD PTR [rdx+9096]
	mov r13, QWORD PTR [rdx+9104]
	mov r14, QWORD PTR [rdx+9112]
	ret
	.cfi_endproc
	.p2align 6
