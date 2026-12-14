// The functions of `src/internal/vg_mldsa_rej_ntt_poly8.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_ntt_poly8:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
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
	mov rsi, r13
	add rsi, 0
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
	and r14d, eax
	mov rdi, r12
	add rdi, 34
	mov rsi, r13
	add rsi, 1024
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
	and r14d, eax
	mov rdi, r12
	add rdi, 68
	mov rsi, r13
	add rsi, 2048
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
	and r14d, eax
	mov rdi, r12
	add rdi, 102
	mov rsi, r13
	add rsi, 3072
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
	and r14d, eax
	mov rdi, r12
	add rdi, 136
	mov rsi, r13
	add rsi, 4096
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
	and r14d, eax
	mov rdi, r12
	add rdi, 170
	mov rsi, r13
	add rsi, 5120
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
	and r14d, eax
	mov rdi, r12
	add rdi, 204
	mov rsi, r13
	add rsi, 6144
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
	and r14d, eax
	mov rdi, r12
	add rdi, 238
	mov rsi, r13
	add rsi, 7168
	mov rdx, rbx
	add rdx, 6720
	call {vg_mldsa_rej_ntt_poly}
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
