// The functions of `src/internal/vg_dsa_sign_random_prevalidated_body_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_sign_random_prevalidated_body_adx:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 248
	.cfi_def_cfa_offset 256
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp+40], rdi
	mov QWORD PTR [rsp+48], rsi
	mov QWORD PTR [rsp+56], rdx
	mov QWORD PTR [rsp+64], rcx
	mov QWORD PTR [rsp+72], r8
	mov QWORD PTR [rsp+80], r9
	add rcx, r9
	mov QWORD PTR [rsp+168], rcx
	xor eax, eax
	mov QWORD PTR [rsp+144], rax
	mov rax, 8
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+136], rax
	xor eax, eax
	mov QWORD PTR [rsp+200], rax
	mov QWORD PTR [rsp+208], rax
	mov QWORD PTR [rsp+216], rax
	mov QWORD PTR [rsp+224], rax
	mov r10, QWORD PTR [rsp+168]
	mov r11, QWORD PTR [rsp+88]
	mov rsi, r10
	mov rcx, r11
	xor r8d, r8d
	xor r9d, r9d
20:
	movzx eax, BYTE PTR [rsi]
	test r8, r8
	je 21f
	jmp 22f
21:
	test rax, rax
	jne 23f
	jmp 24f
23:
	mov r8, rcx
	mov r9, rax
24:
22:
	add rsi, 1
	sub rcx, 1
	jne 20b
	sub r11, r8
	add r10, r11
	mov r11, r8
	mov rax, r9
	mov QWORD PTR [rsp+168], r10
	mov QWORD PTR [rsp+176], r11
	mov r9, rax
	mov r8, 255
	mov rcx, 127
	cmp rax, 128
	cmovb r8, rcx
	mov rcx, 63
	cmp rax, 64
	cmovb r8, rcx
	mov rcx, 31
	cmp rax, 32
	cmovb r8, rcx
	mov rcx, 15
	cmp rax, 16
	cmovb r8, rcx
	mov rcx, 7
	cmp rax, 8
	cmovb r8, rcx
	mov rcx, 3
	cmp rax, 4
	cmovb r8, rcx
	mov rcx, 1
	cmp rax, 2
	cmovb r8, rcx
	mov QWORD PTR [rsp+184], r8
	xor eax, eax
	mov rcx, 1
	cmp r11, 2
	cmovae rax, rcx
	cmp r9, 2
	cmovae rax, rcx
	cmp rax, 0
	je 25f
27:
	mov rax, 128
	mov QWORD PTR [rsp+160], rax
	mov rax, 4
	mov QWORD PTR [rsp+192], rax
28:
	mov rax, QWORD PTR [rsp+120]
	sub rax, QWORD PTR [rsp+144]
	cmp rax, QWORD PTR [rsp+176]
	jb 29f
	mov r10, QWORD PTR [rsp+112]
	add r10, QWORD PTR [rsp+144]
	mov r11, QWORD PTR [rsp+176]
	mov rdx, rsp
	add rdx, 200
	add rdx, QWORD PTR [rsp+88]
	sub rdx, r11
	movzx eax, BYTE PTR [r10]
	and rax, QWORD PTR [rsp+184]
	mov BYTE PTR [rdx], al
	add r10, 1
	add rdx, 1
	sub r11, 1
	jne 211f
	jmp 212f
211:
213:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [rdx], al
	add r10, 1
	add rdx, 1
	sub r11, 1
	jne 213b
212:
	mov rax, QWORD PTR [rsp+144]
	add rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+144], rax
	mov rdx, rsp
	add rdx, 200
	add rdx, QWORD PTR [rsp+88]
	mov r10, QWORD PTR [rsp+168]
	mov r11, QWORD PTR [rsp+176]
	add r10, r11
	xor r8d, r8d
	xor r9d, r9d
214:
	sub rdx, 1
	sub r10, 1
	movzx eax, BYTE PTR [rdx]
	or r9, rax
	movzx ecx, BYTE PTR [r10]
	add rcx, r8
	sub rax, rcx
	shr rax, 63
	mov r8, rax
	sub r11, 1
	jne 214b
	xor eax, eax
	test r9, r9
	cmove r8, rax
	test r8, r8
	jne 215f
	mov rax, QWORD PTR [rsp+160]
	sub rax, 1
	mov QWORD PTR [rsp+160], rax
	je 217f
	jmp 218f
217:
	mov QWORD PTR [rsp+192], rax
218:
	jmp 216f
215:
	mov rax, 1
	mov QWORD PTR [rsp+192], rax
216:
	jmp 210f
29:
	mov rax, 2
	mov QWORD PTR [rsp+192], rax
210:
	mov rax, QWORD PTR [rsp+192]
	cmp rax, 4
	je 28b
	mov rax, QWORD PTR [rsp+192]
	cmp rax, 1
	je 219f
	jmp 220f
219:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+48]
	mov rdx, QWORD PTR [rsp+64]
	mov rcx, QWORD PTR [rsp+72]
	mov r8, QWORD PTR [rsp+80]
	mov r9, rsp
	add r9, 200
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+32], rax
	call {vg_dsa_sign_prevalidated_adx}
	mov eax, eax
	mov QWORD PTR [rsp+192], rax
	cmp rax, 0
	je 221f
	jmp 222f
221:
	mov rax, QWORD PTR [rsp+152]
	sub rax, 1
	mov QWORD PTR [rsp+152], rax
	jne 223f
	jmp 224f
223:
	mov rax, 4
	mov QWORD PTR [rsp+192], rax
224:
222:
220:
	mov rax, QWORD PTR [rsp+192]
	cmp rax, 4
	je 27b
	jmp 26f
25:
	mov QWORD PTR [rsp+192], rax
26:
	mov rax, QWORD PTR [rsp+192]
	cmp rax, 1
	jne 225f
	jmp 226f
225:
	mov r10, QWORD PTR [rsp+40]
	mov r11, QWORD PTR [rsp+48]
	xor eax, eax
227:
	mov BYTE PTR [r10], al
	add r10, 1
	sub r11, 1
	jne 227b
226:
	xor eax, eax
	mov QWORD PTR [rsp+200], rax
	mov QWORD PTR [rsp+208], rax
	mov QWORD PTR [rsp+216], rax
	mov QWORD PTR [rsp+224], rax
	mov rdx, QWORD PTR [rsp+56]
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rsp+192]
	add rsp, 248
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
