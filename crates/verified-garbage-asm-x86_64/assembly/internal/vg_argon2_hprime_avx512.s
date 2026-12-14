// The functions of `src/internal/vg_argon2_hprime_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_argon2_hprime_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov QWORD PTR [r8+840], rbp
	mov QWORD PTR [r8+848], r12
	mov QWORD PTR [r8+856], r13
	mov QWORD PTR [r8+864], r14
	mov QWORD PTR [r8+872], r15
	mov QWORD PTR [r8+880], rbx
	mov rbx, r8
	mov r12, rdi
	mov r13, rsi
	mov r14, rdx
	mov r15, rcx
	mov DWORD PTR [rbx+832], ecx
	mov rsi, r15
	cmp rsi, 65
	jb 20f
	mov esi, 64
20:
	mov rdi, rbx
	mov rdx, rbx
	add rdx, 832
	xor ecx, ecx
	call {vg_blake2b_init_core}
	xor esi, esi
	mov rdx, rbx
	add rdx, 832
	mov ecx, 4
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call {vg_blake2b_update_scratch_avx512}
	mov esi, 4
	mov rdx, r12
	mov rcx, r13
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call {vg_blake2b_update_scratch_avx512}
	mov rsi, r13
	add rsi, 4
	mov rdi, rbx
	mov rdx, rbx
	add rdx, 768
	mov rcx, rbx
	add rcx, 192
	call {vg_blake2b_finalize_scratch_avx512}
	cmp r15, 65
	jb 21f
	mov eax, 32
	mov rdx, rbx
	add rdx, 768
22:
	movzx ecx, BYTE PTR [rdx]
	mov BYTE PTR [r14], cl
	add rdx, 1
	add r14, 1
	sub rax, 1
	jne 22b
	sub r15, 32
	cmp r15, 65
	jb 23f
24:
	mov esi, 64
	mov rdi, rbx
	mov rdx, rbx
	add rdx, 832
	xor ecx, ecx
	call {vg_blake2b_init_core}
	xor esi, esi
	mov rdx, rbx
	add rdx, 768
	mov ecx, 64
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call {vg_blake2b_update_scratch_avx512}
	mov esi, 64
	mov rdi, rbx
	mov rdx, rbx
	add rdx, 768
	mov rcx, rbx
	add rcx, 192
	call {vg_blake2b_finalize_scratch_avx512}
	mov eax, 32
	mov rdx, rbx
	add rdx, 768
25:
	movzx ecx, BYTE PTR [rdx]
	mov BYTE PTR [r14], cl
	add rdx, 1
	add r14, 1
	sub rax, 1
	jne 25b
	sub r15, 32
	cmp r15, 65
	jae 24b
23:
	mov rsi, r15
	mov rdi, rbx
	mov rdx, rbx
	add rdx, 832
	xor ecx, ecx
	call {vg_blake2b_init_core}
	xor esi, esi
	mov rdx, rbx
	add rdx, 768
	mov ecx, 64
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call {vg_blake2b_update_scratch_avx512}
	mov esi, 64
	mov rdi, rbx
	mov rdx, rbx
	add rdx, 768
	mov rcx, rbx
	add rcx, 192
	call {vg_blake2b_finalize_scratch_avx512}
21:
	mov rax, r15
	mov rdx, rbx
	add rdx, 768
26:
	movzx ecx, BYTE PTR [rdx]
	mov BYTE PTR [r14], cl
	add rdx, 1
	add r14, 1
	sub rax, 1
	jne 26b
	mov rbp, QWORD PTR [rbx+840]
	mov r12, QWORD PTR [rbx+848]
	mov r13, QWORD PTR [rbx+856]
	mov r14, QWORD PTR [rbx+864]
	mov r15, QWORD PTR [rbx+872]
	mov rbx, QWORD PTR [rbx+880]
	ret
	.cfi_endproc
	.p2align 6
