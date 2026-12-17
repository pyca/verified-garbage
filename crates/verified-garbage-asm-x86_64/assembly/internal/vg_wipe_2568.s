// The functions of `src/internal/vg_wipe_2568.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_2568:
	sub rsp, 2568
	test byte ptr [rsp], 0
	mov ecx, 2560
20:
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-56], xmm0
	sub ecx, 64
	jne 20b
	mov QWORD PTR [rsp], r11
	add rsp, 2568
	ret
	.p2align 6
