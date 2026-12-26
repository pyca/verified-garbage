// The functions of `src/internal/vg_rsa_generate_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_generate_shared:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 160
	.cfi_def_cfa_offset 168
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp+72], r12
	mov r12, rsp
	mov QWORD PTR [r12], rdi
	mov QWORD PTR [r12+16], rdx
	mov QWORD PTR [r12+24], rcx
	mov QWORD PTR [r12+32], r8
	mov QWORD PTR [r12+40], r9
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [r12+48], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [r12+56], rax
	mov rcx, QWORD PTR [rax+8]
	mov r9, QWORD PTR [rax+48]
	mov QWORD PTR [r12+8], rcx
	xor edx, edx
	mov QWORD PTR [r12+64], rdx
	mov rdx, rcx
	shl rdx, 3
	mov r11, rdx
	shl rdx, 2
	add rdx, r11
	mov r11, rcx
	shl r11, 6
	movabs r8, 216172782113783808
	cmp r9, r8
	cmove rdx, r11
	mov QWORD PTR [r12+88], rdx
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r12+96], rax
	mov rcx, QWORD PTR [r12+8]
	shl rcx, 2
	mov QWORD PTR [r12+104], rcx
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+96]
	mov rcx, QWORD PTR [rdi+104]
	xor eax, eax
20:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 20b
	mov rax, QWORD PTR [r12+8]
	mov rcx, rax
	shl rcx, 2
	add rax, rcx
	mov rcx, QWORD PTR [r12]
	add rax, rcx
	mov QWORD PTR [r12+96], rax
	mov rcx, QWORD PTR [r12+8]
	shl rcx, 2
	mov QWORD PTR [r12+104], rcx
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+96]
	mov rcx, QWORD PTR [rdi+104]
	xor eax, eax
21:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 21b
22:
	sub rsp, 48
	.cfi_def_cfa_offset 216
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [r12+56]
	mov r10, QWORD PTR [rax+32]
	mov rsi, QWORD PTR [r12+8]
	mov r9, rsi
	shl r9, 2
	add r9, QWORD PTR [r12]
	mov rdi, r9
	add rdi, rsi
	xor r11d, r11d
	test r10, r10
	cmove rdi, r9
	cmove rsi, r11
	mov QWORD PTR [rsp], rsi
	mov rsi, QWORD PTR [r12+8]
	mov rdx, QWORD PTR [r12+24]
	add rdx, QWORD PTR [r12+64]
	mov QWORD PTR [rsp+8], rdx
	mov rdx, QWORD PTR [r12+32]
	sub rdx, QWORD PTR [r12+64]
	mov QWORD PTR [rsp+16], rdx
	mov rdx, QWORD PTR [r12+40]
	mov QWORD PTR [rsp+24], rdx
	mov rdx, QWORD PTR [r12+48]
	mov QWORD PTR [rsp+32], rdx
	mov QWORD PTR [rsp+40], rax
	mov rdx, QWORD PTR [r12+16]
	mov rcx, rax
	add rcx, 48
	mov r8d, 8
	call {vg_rsa_prime_search_shared}
	add rsp, 48
	.cfi_def_cfa_offset 168
	mov eax, eax
	mov rcx, QWORD PTR [r12+16]
	mov rcx, QWORD PTR [rcx]
	mov rdx, QWORD PTR [r12+64]
	add rdx, rcx
	mov QWORD PTR [r12+64], rdx
	test rax, rax
	je 23f
	cmp rax, 3
	je 25f
	test rcx, rcx
	je 27f
	mov rax, QWORD PTR [r12+56]
	mov rcx, QWORD PTR [rax+32]
	test rcx, rcx
	je 29f
	sub rsp, 96
	.cfi_def_cfa_offset 264
	test byte ptr [rsp], 0
	mov r9, QWORD PTR [r12+8]
	mov rdi, QWORD PTR [r12]
	mov rsi, r9
	shl rsi, 1
	mov rdx, rdi
	add rdx, rsi
	mov rcx, rsi
	mov r8, rdx
	add r8, rsi
	mov rax, r8
	add rax, r9
	mov QWORD PTR [rsp], rax
	mov QWORD PTR [rsp+8], r9
	add rax, r9
	mov QWORD PTR [rsp+16], rax
	mov QWORD PTR [rsp+24], r9
	add rax, r9
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+40], r9
	add rax, r9
	mov QWORD PTR [rsp+48], rax
	mov QWORD PTR [rsp+56], r9
	mov rax, QWORD PTR [r12+56]
	add rax, 48
	mov QWORD PTR [rsp+64], rax
	mov eax, 8
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [r12+40]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [r12+48]
	mov QWORD PTR [rsp+88], rax
	call {vg_rsa_keygen_key}
	add rsp, 96
	.cfi_def_cfa_offset 168
	mov eax, eax
	cmp rax, 1
	je 211f
	cmp rax, 2
	je 213f
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r12+96], rax
	mov rcx, QWORD PTR [r12+8]
	mov rdx, rcx
	shl rcx, 3
	add rcx, rdx
	mov QWORD PTR [r12+104], rcx
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+96]
	mov rcx, QWORD PTR [rdi+104]
	xor eax, eax
215:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 215b
	mov rax, QWORD PTR [r12+56]
	xor ecx, ecx
	mov QWORD PTR [rax+32], rcx
	mov QWORD PTR [rax+40], rcx
	mov ecx, 2
	mov QWORD PTR [r12+80], rcx
	jmp 214f
213:
	mov rax, QWORD PTR [r12+56]
	mov rcx, QWORD PTR [r12+88]
	mov QWORD PTR [rax], rcx
	mov ecx, 0
	mov QWORD PTR [rax+32], rcx
	mov ecx, 4
	mov QWORD PTR [r12+80], rcx
214:
	jmp 212f
211:
	mov rax, QWORD PTR [r12+56]
	xor ecx, ecx
	mov QWORD PTR [rax+32], rcx
	mov QWORD PTR [rax+40], rcx
	mov ecx, 1
	mov QWORD PTR [r12+80], rcx
212:
	jmp 210f
29:
	mov rax, QWORD PTR [r12+56]
	mov rcx, QWORD PTR [r12+88]
	mov QWORD PTR [rax], rcx
	mov ecx, 1
	mov QWORD PTR [rax+32], rcx
	mov ecx, 4
	mov QWORD PTR [r12+80], rcx
210:
	jmp 28f
27:
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r12+96], rax
	mov rcx, QWORD PTR [r12+8]
	mov rdx, rcx
	shl rcx, 3
	add rcx, rdx
	mov QWORD PTR [r12+104], rcx
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+96]
	mov rcx, QWORD PTR [rdi+104]
	xor eax, eax
216:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 216b
	mov rax, QWORD PTR [r12+56]
	xor ecx, ecx
	mov QWORD PTR [rax+32], rcx
	mov QWORD PTR [rax+40], rcx
	mov ecx, 3
	mov QWORD PTR [r12+80], rcx
28:
	jmp 26f
25:
	mov rax, QWORD PTR [r12+56]
	mov rcx, QWORD PTR [rax+40]
	cmp rcx, 2
	jb 217f
	sub rcx, 1
	mov QWORD PTR [rax+40], rcx
	mov rax, QWORD PTR [r12+56]
	mov rcx, QWORD PTR [r12+88]
	mov QWORD PTR [rax], rcx
	mov ecx, 0
	mov QWORD PTR [rax+32], rcx
	mov ecx, 4
	mov QWORD PTR [r12+80], rcx
	jmp 218f
217:
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r12+96], rax
	mov rcx, QWORD PTR [r12+8]
	mov rdx, rcx
	shl rcx, 3
	add rcx, rdx
	mov QWORD PTR [r12+104], rcx
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+96]
	mov rcx, QWORD PTR [rdi+104]
	xor eax, eax
219:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 219b
	mov rax, QWORD PTR [r12+56]
	xor ecx, ecx
	mov QWORD PTR [rax+32], rcx
	mov QWORD PTR [rax+40], rcx
	mov ecx, 3
	mov QWORD PTR [r12+80], rcx
218:
26:
	jmp 24f
23:
	mov QWORD PTR [r12+80], rax
24:
	mov rax, QWORD PTR [r12+80]
	cmp rax, 4
	je 22b
	mov rax, QWORD PTR [r12+16]
	mov rcx, QWORD PTR [r12+64]
	mov QWORD PTR [rax], rcx
	mov rax, QWORD PTR [r12+80]
	mov r12, QWORD PTR [r12+72]
	add rsp, 160
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
