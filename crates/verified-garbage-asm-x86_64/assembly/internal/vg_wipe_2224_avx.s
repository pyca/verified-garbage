// The functions of `src/internal/vg_wipe_2224_avx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_2224_avx:
	sub rsp, 2224
	test byte ptr [rsp], 0
	mov ecx, 2176
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-80], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2224
	ret
	.p2align 6
