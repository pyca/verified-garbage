// The functions of `src/internal/vg_wipe_5816_avx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_5816_avx:
	sub rsp, 4080
	test byte ptr [rsp], 0
	mov ecx, 3968
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	sub rsp, 1736
	test byte ptr [rsp], 0
	mov ecx, 1664
21:
	vmovdqu YMMWORD PTR [rsp+rcx*1+40], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+8], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	add ecx, -128
	jne 21b
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 1736
	add rsp, 4080
	ret
	.p2align 6
