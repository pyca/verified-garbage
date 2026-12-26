// The functions of `src/internal/vg_p384_lin_dsub_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_lin_dsub_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	mov eax, 8
20:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
