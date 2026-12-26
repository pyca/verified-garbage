// The functions of `src/internal/vg_ffdh_generate_key_search_cached_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_key_search_cached_shared:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rax+32], r12
	mov r12, rax
	mov QWORD PTR [r12+40], rdi
	mov QWORD PTR [r12+48], rdx
	mov QWORD PTR [r12+120], r8
	mov QWORD PTR [r12+56], r9
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+32]
	mov rcx, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+48]
	mov QWORD PTR [r12+64], r10
	mov QWORD PTR [r12+72], r11
	mov QWORD PTR [r12+80], rax
	mov QWORD PTR [r12+96], rcx
	mov QWORD PTR [r12+104], rsi
	xor eax, eax
	mov QWORD PTR [r12+88], rax
20:
	mov rax, QWORD PTR [r12]
	test rax, rax
	je 21f
	mov rax, QWORD PTR [r12+8]
	test rax, rax
	je 23f
	mov rax, QWORD PTR [r12+80]
	cmp rax, QWORD PTR [r12+16]
	jb 25f
	sub rsp, 56
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	mov rdi, QWORD PTR [r12+40]
	mov rsi, QWORD PTR [r12+16]
	mov rdx, QWORD PTR [r12+48]
	mov rcx, QWORD PTR [r12+16]
	mov r8, QWORD PTR [r12+56]
	mov r9, QWORD PTR [r12+64]
	mov rax, QWORD PTR [r12+72]
	mov r10, QWORD PTR [r12+96]
	mov r11, QWORD PTR [r12+104]
	mov QWORD PTR [rsp], rsi
	mov QWORD PTR [rsp+16], rsi
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp+24], r10
	mov QWORD PTR [rsp+32], r11
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+48], rax
	call {vg_ffdh_generate_key_cached_shared}
	add rsp, 56
	.cfi_def_cfa_offset 8
	mov eax, eax
	mov rcx, QWORD PTR [r12+16]
	mov rdx, QWORD PTR [r12+72]
	mov rsi, QWORD PTR [r12+80]
	mov r8, QWORD PTR [r12+88]
	add rdx, rcx
	sub rsi, rcx
	add r8, rcx
	mov QWORD PTR [r12+72], rdx
	mov QWORD PTR [r12+80], rsi
	mov QWORD PTR [r12+88], r8
	cmp rax, 1
	je 27f
	cmp rax, 2
	je 29f
	cmp rax, 3
	je 211f
	xor eax, eax
	mov QWORD PTR [r12], rax
	mov QWORD PTR [r12+8], rax
	mov QWORD PTR [r12+24], rax
	mov eax, 3
	mov QWORD PTR [r12+112], rax
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+40]
	mov rcx, QWORD PTR [rdi+16]
	xor eax, eax
213:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 213b
	mov rsi, QWORD PTR [rdi+48]
	mov rcx, QWORD PTR [rdi+16]
	xor eax, eax
214:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 214b
	jmp 212f
211:
	mov rax, QWORD PTR [r12]
	sub rax, 1
	mov QWORD PTR [r12], rax
	mov eax, 128
	mov QWORD PTR [r12+8], rax
	mov eax, 4
	mov QWORD PTR [r12+112], rax
212:
	jmp 210f
29:
	mov rax, QWORD PTR [r12+8]
	sub rax, 1
	mov QWORD PTR [r12+8], rax
	mov eax, 4
	mov QWORD PTR [r12+112], rax
210:
	jmp 28f
27:
	xor eax, eax
	mov QWORD PTR [r12], rax
	mov QWORD PTR [r12+8], rax
	mov QWORD PTR [r12+24], rax
	mov eax, 1
	mov QWORD PTR [r12+112], rax
28:
	jmp 26f
25:
	mov rax, QWORD PTR [r12+16]
	mov QWORD PTR [r12+24], rax
	xor eax, eax
	mov QWORD PTR [r12+112], rax
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+40]
	mov rcx, QWORD PTR [rdi+16]
	xor eax, eax
215:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 215b
	mov rsi, QWORD PTR [rdi+48]
	mov rcx, QWORD PTR [rdi+16]
	xor eax, eax
216:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 216b
26:
	jmp 24f
23:
	xor eax, eax
	mov QWORD PTR [r12], rax
	mov QWORD PTR [r12+8], rax
	mov QWORD PTR [r12+24], rax
	mov eax, 3
	mov QWORD PTR [r12+112], rax
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+40]
	mov rcx, QWORD PTR [rdi+16]
	xor eax, eax
217:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 217b
	mov rsi, QWORD PTR [rdi+48]
	mov rcx, QWORD PTR [rdi+16]
	xor eax, eax
218:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 218b
24:
	jmp 22f
21:
	xor eax, eax
	mov QWORD PTR [r12], rax
	mov QWORD PTR [r12+8], rax
	mov QWORD PTR [r12+24], rax
	mov eax, 3
	mov QWORD PTR [r12+112], rax
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+40]
	mov rcx, QWORD PTR [rdi+16]
	xor eax, eax
219:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 219b
	mov rsi, QWORD PTR [rdi+48]
	mov rcx, QWORD PTR [rdi+16]
	xor eax, eax
220:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 220b
22:
	mov rax, QWORD PTR [r12+112]
	cmp rax, 4
	je 20b
	mov rdx, QWORD PTR [r12+120]
	mov rcx, QWORD PTR [r12+88]
	mov rax, QWORD PTR [r12+112]
	mov r12, QWORD PTR [r12+32]
	mov QWORD PTR [rdx], rcx
	ret
	.cfi_endproc
	.p2align 6
