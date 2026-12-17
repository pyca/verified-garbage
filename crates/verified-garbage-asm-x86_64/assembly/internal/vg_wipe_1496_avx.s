// The functions of `src/internal/vg_wipe_1496_avx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_1496_avx:
	sub rsp, 1496
	test byte ptr [rsp], 0
	mov ecx, 1408
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-8], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-40], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 1496
	ret
	.p2align 6
