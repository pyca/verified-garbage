// The functions of `src/internal/vg_rc2_expand_key.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_expand_key:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r8], rbx
	mov QWORD PTR [r8+8], r12
	mov QWORD PTR [r8+16], r13
	mov QWORD PTR [r8+24], r14
	mov QWORD PTR [r8+32], r15
	mov r12, rdi
	mov r13, rsi
	mov r14, rcx
	mov r15, rdx
	mov rbx, 0
20:
	movzx eax, BYTE PTR [r12+rbx*1]
	mov BYTE PTR [r14+rbx*1], al
	add rbx, 1
	cmp rbx, r13
	jne 20b
	cmp rbx, 128
	jne 21f
	jmp 22f
21:
23:
	movzx eax, BYTE PTR [r14+rbx*1-1]
	mov r9, rbx
	sub r9, r13
	movzx ecx, BYTE PTR [r14+r9*1]
	add rax, rcx
	call {vg_rc2_pi_lookup}
	mov BYTE PTR [r14+rbx*1], al
	add rbx, 1
	cmp rbx, 128
	jne 23b
22:
	mov rdi, r15
	add rdi, 7
	shr rdi, 3
	mov rbx, 128
	sub rbx, rdi
	mov r9, r15
	and r9, 7
	mov rdx, 255
	cmp r9, 1
	je 24f
	jmp 25f
24:
	mov rdx, 1
25:
	cmp r9, 2
	je 26f
	jmp 27f
26:
	mov rdx, 3
27:
	cmp r9, 3
	je 28f
	jmp 29f
28:
	mov rdx, 7
29:
	cmp r9, 4
	je 210f
	jmp 211f
210:
	mov rdx, 15
211:
	cmp r9, 5
	je 212f
	jmp 213f
212:
	mov rdx, 31
213:
	cmp r9, 6
	je 214f
	jmp 215f
214:
	mov rdx, 63
215:
	cmp r9, 7
	je 216f
	jmp 217f
216:
	mov rdx, 127
217:
	movzx eax, BYTE PTR [r14+rbx*1]
	and rax, rdx
	call {vg_rc2_pi_lookup}
	mov BYTE PTR [r14+rbx*1], al
	cmp rbx, 0
	jne 218f
	jmp 219f
218:
220:
	sub rbx, 1
	movzx eax, BYTE PTR [r14+rbx*1+1]
	mov r9, rbx
	add r9, rdi
	movzx ecx, BYTE PTR [r14+r9*1]
	xor rax, rcx
	call {vg_rc2_pi_lookup}
	mov BYTE PTR [r14+rbx*1], al
	cmp rbx, 0
	jne 220b
219:
	mov rbx, QWORD PTR [r8]
	mov r12, QWORD PTR [r8+8]
	mov r13, QWORD PTR [r8+16]
	mov r14, QWORD PTR [r8+24]
	mov r15, QWORD PTR [r8+32]
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6
