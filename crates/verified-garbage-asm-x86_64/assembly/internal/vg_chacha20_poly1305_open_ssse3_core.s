// The functions of `src/internal/vg_chacha20_poly1305_open_ssse3_core.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_open_ssse3_core:
	sub rsp, 1728
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r11, r8
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	push r11
	push rax
	push r10
	call {vg_chacha20_poly1305_open_body_ssse3}
	pop r10
	pop r10
	pop r10
	add rsp, 1728
	ret
	.p2align 6
