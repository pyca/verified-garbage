// The functions of `src/internal/vg_mldsa_rej_ntt_poly7_absorb.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_ntt_poly7_absorb:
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
	mov rdi, rcx
	mov rcx, r8
	mov r8d, 5
	sub r8, r9
	shl r8, 3
	mov rax, r8
	shl rax, 4
	add r8, rax
	mov esi, 136
	mov edx, 0
	mov r9, rbx
	add r9, 6720
	call {vg_keccak_absorb_scratch}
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
