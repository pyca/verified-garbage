// The functions of `src/internal/vg_aes_gcm_stream_encrypt_prepared_body_aesni_pclmul.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_stream_encrypt_prepared_body_aesni_pclmul:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 2584
	.cfi_def_cfa_offset 2592
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+2592]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rax+128], rbx
	mov QWORD PTR [rax+144], r12
	mov QWORD PTR [rax+152], r13
	mov QWORD PTR [rax+160], r14
	mov QWORD PTR [rax+168], r15
	mov r15, rax
	mov r14, rdx
	mov r13, rdi
	mov QWORD PTR [r15+176], rsi
	mov QWORD PTR [r15+184], rcx
	mov QWORD PTR [r15+192], r8
	mov QWORD PTR [r15+200], r9
	mov rbx, QWORD PTR [rsp+8]
	mov QWORD PTR [r15+208], rbx
	mov r12, r9
	and r8, 15
	test rbx, rbx
	je 20f
	mov rax, QWORD PTR [r15+192]
	test rax, rax
	je 21f
	jmp 22f
21:
	mov r8, QWORD PTR [r15+184]
	and r8, 15
	test r8, r8
	je 23f
	xor eax, eax
	mov QWORD PTR [r15+96], rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r15
	add rdi, 96
	mov rsi, r14
	add rsi, 32
	mov rcx, r8
	xor r10d, r10d
24:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 24b
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r15
	add rdx, 96
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
23:
22:
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
	mov ecx, 256
	cmp rbx, rcx
	jb 25f
	mov QWORD PTR [r15+216], rbx
	test r8, r8
	je 26f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 28f
	jmp 29f
28:
	mov rcx, rbx
29:
	jmp 27f
26:
	xor ecx, ecx
27:
	mov QWORD PTR [r15+208], rcx
	mov rbx, rcx
	test r8, r8
	je 210f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 211f
	jmp 212f
211:
	mov rcx, rbx
212:
	mov rdi, r12
	mov rsi, r14
	add rsi, r8
	add rsi, 64
	xor r10d, r10d
213:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 213b
	add r12, rcx
	sub rbx, rcx
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 214f
	jmp 215f
214:
	mov rcx, rbx
215:
	mov rdi, r14
	add rdi, r8
	add rdi, 32
	mov rsi, r12
	xor r10d, r10d
216:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 216b
	add r12, rcx
	sub rbx, rcx
	add r8, rcx
	cmp r8, 16
	je 217f
	jmp 218f
217:
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r14
	add rdx, 32
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
218:
210:
	mov rax, QWORD PTR [r15+208]
	mov rcx, QWORD PTR [r15+200]
	add rcx, rax
	mov QWORD PTR [r15+200], rcx
	mov rcx, QWORD PTR [r15+192]
	add rcx, rax
	mov QWORD PTR [r15+192], rcx
	mov rcx, QWORD PTR [r15+216]
	sub rcx, rax
	mov QWORD PTR [r15+208], rcx
	mov rax, QWORD PTR [r15+208]
	shr rax, 4
	test rax, rax
	je 219f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov rcx, r14
	add rcx, 16
	mov r8, QWORD PTR [r15+200]
	mov r9, rax
	mov rax, r15
	add rax, 448
	push rax
	.cfi_def_cfa_offset 2600
	call {vg_aes_gcm_encrypt_blocks_aesni_pclmul}
	pop rax
	.cfi_def_cfa_offset 2592
	mov rax, QWORD PTR [r15+208]
	mov rcx, rax
	and rcx, 15
	mov QWORD PTR [r15+208], rcx
	sub rax, rcx
	mov rcx, QWORD PTR [r15+200]
	add rcx, rax
	mov QWORD PTR [r15+200], rcx
	mov rcx, QWORD PTR [r15+192]
	add rcx, rax
	mov QWORD PTR [r15+192], rcx
219:
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
25:
	test rbx, rbx
	je 220f
	test r8, r8
	je 221f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 222f
	jmp 223f
222:
	mov rcx, rbx
223:
	mov rdi, r12
	mov rsi, r14
	add rsi, r8
	add rsi, 64
	xor r10d, r10d
224:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 224b
	add r12, rcx
	sub rbx, rcx
221:
	mov rcx, r12
	mov r8, rbx
	shr r8, 4
	mov rax, rbx
	and rbx, 15
	sub rax, rbx
	add r12, rax
	test r8, r8
	je 225f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov r9, r15
	add r9, 512
	call {vg_aes_ctr32_aesni}
225:
	test rbx, rbx
	je 226f
	xor eax, eax
	mov QWORD PTR [r14+64], rax
	mov QWORD PTR [r14+72], rax
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov rcx, r14
	add rcx, 64
	mov r8d, 1
	mov r9, r15
	add r9, 512
	call {vg_aes_ctr32_aesni}
	mov rdi, r12
	mov rsi, r14
	add rsi, 64
	mov rcx, rbx
	xor r10d, r10d
227:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 227b
226:
220:
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
	test rbx, rbx
	je 228f
	test r8, r8
	je 229f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 230f
	jmp 231f
230:
	mov rcx, rbx
231:
	mov rdi, r14
	add rdi, r8
	add rdi, 32
	mov rsi, r12
	xor r10d, r10d
232:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 232b
	add r12, rcx
	sub rbx, rcx
	add r8, rcx
	cmp r8, 16
	je 233f
	jmp 234f
233:
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r14
	add rdx, 32
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
234:
229:
	mov rdx, r12
	mov rcx, rbx
	shr rcx, 4
	mov rax, rbx
	and rbx, 15
	sub rax, rbx
	add r12, rax
	test rcx, rcx
	je 235f
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
235:
	mov rcx, rbx
	test rcx, rcx
	je 236f
	mov rdi, r14
	add rdi, 32
	mov rsi, r12
	xor r10d, r10d
237:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 237b
236:
228:
20:
	mov rbx, QWORD PTR [r15+128]
	mov r12, QWORD PTR [r15+144]
	mov r13, QWORD PTR [r15+152]
	mov r14, QWORD PTR [r15+160]
	mov r15, QWORD PTR [r15+168]
	add rsp, 2584
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
