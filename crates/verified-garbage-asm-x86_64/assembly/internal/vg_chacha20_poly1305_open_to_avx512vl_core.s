// The functions of `src/internal/vg_chacha20_poly1305_open_to_avx512vl_core.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_open_to_avx512vl_core:
	mov eax, 0
	mov rax, r9
	mov r10, r9
	sub r10, 961
	cmp r10, 64
	mov r10, 0
	cmovb rax, r10
	cmp rax, 768
	jb 20f
	sub rsp, 1744
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	push rax
	push r10
	call {vg_chacha20_poly1305_open_body_avx512vl_large}
	pop r10
	pop r10
	pop r10
	add rsp, 1744
21:
	ret
20:
	sub rsp, 1744
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	push rax
	push r10
	call {vg_chacha20_poly1305_open_body_avx512vl}
	pop r10
	pop r10
	pop r10
	add rsp, 1744
	jmp 21b
	.p2align 6
