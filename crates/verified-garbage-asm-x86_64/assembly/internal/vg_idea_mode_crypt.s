// The functions of `src/internal/vg_idea_mode_crypt.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_mode_crypt:
	mov rcx, r9
	mov rdi, r9
	add rdi, 8
	mov rsi, r9
	mov r14d, 8
	movzx r8d, BYTE PTR [rsi]
	shl r8, 8
	movzx eax, BYTE PTR [rsi+1]
	or r8, rax
	movzx r9d, BYTE PTR [rsi+2]
	shl r9, 8
	movzx eax, BYTE PTR [rsi+3]
	or r9, rax
	movzx r10d, BYTE PTR [rsi+4]
	shl r10, 8
	movzx eax, BYTE PTR [rsi+5]
	or r10, rax
	movzx r11d, BYTE PTR [rsi+6]
	shl r11, 8
	movzx eax, BYTE PTR [rsi+7]
	or r11, rax
20:
	mov rax, r8
	mov rdx, QWORD PTR [rdi]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+6]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+2]
	add r9, rdx
	and r9, 65535
	mov rdx, QWORD PTR [rdi+4]
	add r10, rdx
	and r10, 65535
	mov rax, r8
	xor rax, r10
	mov rdx, QWORD PTR [rdi+8]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov rbx, rdx
	mov rax, r9
	xor rax, r11
	add rax, rbx
	mov rdx, QWORD PTR [rdi+10]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	add rbx, rdx
	and rbx, 65535
	xor r8, rdx
	xor r10, rdx
	xor r9, rbx
	xor r11, rbx
	mov rax, r9
	mov r9, r10
	mov r10, rax
	add rdi, 12
	sub r14, 1
	test r14, 7
	jne 20b
	sub rdi, 96
	mov rax, r8
	mov rdx, QWORD PTR [rdi+96]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+96]
	shr rdx, 48
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+96]
	shr rdx, 16
	add r10, rdx
	and r10, 65535
	mov rdx, QWORD PTR [rdi+96]
	shr rdx, 32
	add r9, rdx
	and r9, 65535
	mov BYTE PTR [rsi+1], r8b
	mov rax, r8
	shr rax, 8
	mov BYTE PTR [rsi], al
	mov BYTE PTR [rsi+3], r10b
	mov rax, r10
	shr rax, 8
	mov BYTE PTR [rsi+2], al
	mov BYTE PTR [rsi+5], r9b
	mov rax, r9
	shr rax, 8
	mov BYTE PTR [rsi+4], al
	mov BYTE PTR [rsi+7], r11b
	mov rax, r11
	shr rax, 8
	mov BYTE PTR [rsi+6], al
	mov r9, rcx
	ret
	.p2align 6
