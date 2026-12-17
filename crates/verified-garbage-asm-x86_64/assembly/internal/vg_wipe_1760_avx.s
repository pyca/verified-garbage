// The functions of `src/internal/vg_wipe_1760_avx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_1760_avx:
	sub rsp, 1760
	test byte ptr [rsp], 0
	mov ecx, 1664
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1760
	ret
	.p2align 6
