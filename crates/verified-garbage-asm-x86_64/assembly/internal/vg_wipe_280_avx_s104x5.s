// The functions of `src/internal/vg_wipe_280_avx_s104x5.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_280_avx_s104x5:
	sub rsp, 280
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+152], ymm0
	vmovdqu YMMWORD PTR [rsp+120], ymm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	add rsp, 280
	ret
	.p2align 6
