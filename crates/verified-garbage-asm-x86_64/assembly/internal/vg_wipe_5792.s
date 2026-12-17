// The functions of `src/internal/vg_wipe_5792.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_5792:
	sub rsp, 4080
	test byte ptr [rsp], 0
	mov ecx, 4032
20:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	sub rsp, 1712
	test byte ptr [rsp], 0
	mov ecx, 1664
21:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 21b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1712
	add rsp, 4080
	ret
	.p2align 6
