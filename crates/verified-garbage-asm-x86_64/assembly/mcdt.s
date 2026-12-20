// The functions of `src/mcdt.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mcdt_enter:
	.cfi_startproc
	push rax
	.cfi_def_cfa_offset 16
	mov eax, 0
	mov QWORD PTR [rsp], rax
	stmxcsr DWORD PTR [rsp]
	mov eax, DWORD PTR [rsp]
	mov edx, eax
	cmp edx, 8127
	je 20f
	and eax, 65535
	or eax, 63
	mov DWORD PTR [rsp], eax
	ldmxcsr DWORD PTR [rsp]
	lfence
	xor eax, 8127
	mov eax, 1
	mov edx, 0
	cmovne rax, rdx
	jmp 21f
20:
	mov eax, 1
21:
	pop rcx
	.cfi_def_cfa_offset 8
	pxor xmm0, xmm0
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 16
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 16
	mov QWORD PTR [rsp], r11
	add rsp, 8
	.cfi_def_cfa_offset 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	ret
	.cfi_endproc
	.p2align 6
