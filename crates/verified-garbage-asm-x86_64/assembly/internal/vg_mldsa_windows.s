// The functions of `src/internal/vg_mldsa_windows.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_windows:
	.cfi_startproc
	mov r8d, -1
	mov ecx, 256
20:
	mov eax, DWORD PTR [rdi]
	add rdi, 4
	mov rdx, rax
	shr rdx, 14
	and rdx, 256
	add rdx, rcx
	mov DWORD PTR [rsi], edx
	add rax, r8
	shr rax, 30
	and rax, 4
	add rsi, rax
	sub rcx, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
