// The functions of `src/internal/vg_wipe_1512_avx_l16.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_1512_avx_l16:
	sub rsp, 1512
	test byte ptr [rsp], 0
	mov ecx, 1408
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+72], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+40], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+8], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+72], ymm0
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 1512
	ret
	.p2align 6
