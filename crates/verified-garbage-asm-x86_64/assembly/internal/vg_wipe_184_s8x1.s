// The functions of `src/internal/vg_wipe_184_s8x1.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_184_s8x1:
	sub rsp, 184
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 184
	ret
	.p2align 6
