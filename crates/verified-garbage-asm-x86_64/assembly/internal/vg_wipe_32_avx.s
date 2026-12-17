// The functions of `src/internal/vg_wipe_32_avx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_32_avx:
	sub rsp, 32
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 32
	ret
	.p2align 6
