// The functions of `src/internal/vg_p384_table_store.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_store:
	mov rax, rbx
	sub rax, 1
	mov ecx, 240
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	mov rax, QWORD PTR [rdi+7936]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+7944]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+7952]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+7960]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+7968]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+7976]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+7984]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+7992]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+8000]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+8008]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+8016]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+8024]
	mov QWORD PTR [rdx+88], rax
	mov rax, QWORD PTR [rdi+8032]
	mov QWORD PTR [rdx+96], rax
	mov rax, QWORD PTR [rdi+8040]
	mov QWORD PTR [rdx+104], rax
	mov rax, QWORD PTR [rdi+8048]
	mov QWORD PTR [rdx+112], rax
	mov rax, QWORD PTR [rdi+8056]
	mov QWORD PTR [rdx+120], rax
	mov rax, QWORD PTR [rdi+8064]
	mov QWORD PTR [rdx+128], rax
	mov rax, QWORD PTR [rdi+8072]
	mov QWORD PTR [rdx+136], rax
	mov rax, QWORD PTR [rdi+8080]
	mov QWORD PTR [rdx+144], rax
	mov rax, QWORD PTR [rdi+8088]
	mov QWORD PTR [rdx+152], rax
	mov rax, QWORD PTR [rdi+8096]
	mov QWORD PTR [rdx+160], rax
	mov rax, QWORD PTR [rdi+8104]
	mov QWORD PTR [rdx+168], rax
	mov rax, QWORD PTR [rdi+8112]
	mov QWORD PTR [rdx+176], rax
	mov rax, QWORD PTR [rdi+8120]
	mov QWORD PTR [rdx+184], rax
	mov rax, QWORD PTR [rdi+8128]
	mov QWORD PTR [rdx+192], rax
	mov rax, QWORD PTR [rdi+8136]
	mov QWORD PTR [rdx+200], rax
	mov rax, QWORD PTR [rdi+8144]
	mov QWORD PTR [rdx+208], rax
	mov rax, QWORD PTR [rdi+8152]
	mov QWORD PTR [rdx+216], rax
	mov rax, QWORD PTR [rdi+8160]
	mov QWORD PTR [rdx+224], rax
	mov rax, QWORD PTR [rdi+8168]
	mov QWORD PTR [rdx+232], rax
	ret
	.p2align 6
