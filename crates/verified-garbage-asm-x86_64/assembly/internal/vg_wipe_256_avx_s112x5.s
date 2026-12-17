// The functions of `src/internal/vg_wipe_256_avx_s112x5.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_256_avx_s112x5:
	sub rsp, 256
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+160], ymm0
	vmovdqu YMMWORD PTR [rsp+128], ymm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	add rsp, 256
	ret
	.p2align 6
