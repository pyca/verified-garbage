// The functions of `src/internal/vg_wipe_3648.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_3648:
	sub rsp, 3648
	test byte ptr [rsp], 0
	mov ecx, 3648
20:
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-64], xmm0
	sub ecx, 64
	jne 20b
	add rsp, 3648
	ret
	.p2align 6
