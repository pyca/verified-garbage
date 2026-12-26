// The functions of `src/internal/vg_mldsa_masks_ahead7_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_ahead7_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r8+2368], rbx
	mov QWORD PTR [r8+2376], r12
	mov QWORD PTR [r8+2384], r13
	mov QWORD PTR [r8+2392], r14
	mov rbx, r8
	mov r12, rcx
	mov r13, rsi
	mov r14, r9
	mov r9d, 5
	call {vg_mldsa_masks_ahead8_avx512}
	test r14, r14
	jne 20f
	jmp 21f
20:
	mov rdi, r12
	mov esi, 136
	mov edx, 0
	mov rcx, r13
	add rcx, 680
	mov r8d, 544
	mov r9, rbx
	call {vg_keccak_absorb_scratch_avx512}
21:
	mov rdx, rbx
	mov rbx, QWORD PTR [rdx+2368]
	mov r12, QWORD PTR [rdx+2376]
	mov r13, QWORD PTR [rdx+2384]
	mov r14, QWORD PTR [rdx+2392]
	ret
	.cfi_endproc
	.p2align 6
