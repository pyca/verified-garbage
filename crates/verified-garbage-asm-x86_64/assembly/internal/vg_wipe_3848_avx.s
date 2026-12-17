// The functions of `src/internal/vg_wipe_3848_avx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_3848_avx:
	sub rsp, 3848
	test byte ptr [rsp], 0
	mov ecx, 3840
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 20b
	mov QWORD PTR [rsp], r11
	add rsp, 3848
	ret
	.p2align 6
