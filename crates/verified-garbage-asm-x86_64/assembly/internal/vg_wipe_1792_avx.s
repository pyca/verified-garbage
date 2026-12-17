// The functions of `src/internal/vg_wipe_1792_avx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_1792_avx:
	sub rsp, 1792
	test byte ptr [rsp], 0
	mov ecx, 1792
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-128], ymm0
	add ecx, -128
	jne 20b
	add rsp, 1792
	ret
	.p2align 6
