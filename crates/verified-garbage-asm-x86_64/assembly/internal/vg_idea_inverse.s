// The functions of `src/internal/vg_idea_inverse.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_inverse:
	.cfi_startproc
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	mov ecx, 1
20:
	mov r9, rdx
	mov r11, rcx
21:
	imul rdx, rdx
	mov rax, rdx
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	sbb rax, rax
	and rax, 65537
	add rdx, rax
	sub r11, 1
	jne 21b
	imul rdx, r9
	mov rax, rdx
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	sbb rax, rax
	and rax, 65537
	add rdx, rax
	add rcx, rcx
	cmp rcx, 16
	jne 20b
	and rdx, 65535
	ret
	.cfi_endproc
	.p2align 6
