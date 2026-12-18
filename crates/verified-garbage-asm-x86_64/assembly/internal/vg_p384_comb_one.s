// The functions of `src/internal/vg_p384_comb_one.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb_one:
	.cfi_startproc
	mov eax, 1
	mov QWORD PTR [rdi+1072], rax
	xor eax, eax
	mov QWORD PTR [rdi+1080], rax
	mov QWORD PTR [rdi+1088], rax
	mov QWORD PTR [rdi+1096], rax
	mov QWORD PTR [rdi+1104], rax
	mov QWORD PTR [rdi+1112], rax
	lea rdx, {VG_P384_HCOMB64}
	xor r8d, r8d
	mov QWORD PTR [rdi+2000], rdx
	mov eax, 1
	movq xmm12, rax
	mov eax, 2
	movq xmm13, rax
	pshufd xmm14, xmm13, 0
	punpckldq xmm12, xmm13
	pshufd xmm12, xmm12, 80
	movdqu XMMWORD PTR [rdi+2008], xmm12
	movq xmm15, r8
	pshufd xmm15, xmm15, 0
	ret
	.cfi_endproc
	.p2align 6
