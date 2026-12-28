// The functions of `src/internal/vg_slhdsa_sha2_wots4_n16_avx512_shani.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_wots4_n16_avx512_shani:
	call {vg_slhdsa_sha2_wots4_chains_n16_avx512}
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 608
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call {vg_slhdsa_sha2_thash4_n16_shani}
	mov rdx, r12
	shl rdx, 4
	add rdx, rbx
	add rdx, 12640
	mov rax, QWORD PTR [rbx+3856]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rbx+3864]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rbx+6064]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rbx+6072]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rbx+8272]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rbx+8280]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rbx+10480]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rbx+10488]
	mov QWORD PTR [rdx+56], rax
	mov r15, QWORD PTR [rbx+2432]
	mov r14, QWORD PTR [rbx+2424]
	mov r13, QWORD PTR [rbx+2416]
	mov r12, QWORD PTR [rbx+2408]
	mov rbx, QWORD PTR [rbx+2400]
	ret
	.p2align 6
