// The functions of `src/internal/vg_slhdsa_sha2_wots4_n16_avx512_s136.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_wots4_n16_avx512_s136:
	call {vg_slhdsa_sha2_wots4_chains_n16_avx512}
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 608
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call QWORD PTR [rsp+136]
	mov rdx, r12
	shl rdx, 4
	add rdx, rbx
	add rdx, 12640
	mov r10, rbx
	mov r9, r12
20:
	mov rax, QWORD PTR [r10+3856]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [r10+3864]
	mov QWORD PTR [rdx+8], rax
	add rdx, 16
	add r10, 2208
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 20b
	mov r15, QWORD PTR [rbx+2432]
	mov r14, QWORD PTR [rbx+2424]
	mov r13, QWORD PTR [rbx+2416]
	mov r12, QWORD PTR [rbx+2408]
	mov rbx, QWORD PTR [rbx+2400]
	ret
	.p2align 6
