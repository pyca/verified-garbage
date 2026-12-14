// The functions of `src/internal/vg_chacha20_poly1305_open_body_ssse3.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_open_body_ssse3:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rax], rbx
	mov QWORD PTR [rax+8], rbp
	mov QWORD PTR [rax+16], r13
	mov QWORD PTR [rax+24], r14
	mov QWORD PTR [rax+32], r15
	mov QWORD PTR [rax+40], r12
	mov r15, rax
	mov r12, r11
	mov rbx, rdx
	mov rbp, rcx
	mov r14, r8
	mov r13, r9
	movabs rax, 3684054920433006693
	mov QWORD PTR [r15+64], rax
	movabs rax, 7719281312240119090
	mov QWORD PTR [r15+72], rax
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r15+80], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r15+88], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r15+96], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r15+104], rax
	mov eax, DWORD PTR [rsi]
	shl rax, 32
	mov QWORD PTR [r15+112], rax
	mov rax, QWORD PTR [rsi+4]
	mov QWORD PTR [r15+120], rax
	movabs rax, 3684054920433006693
	mov QWORD PTR [r15+608], rax
	movabs rax, 7719281312240119090
	mov QWORD PTR [r15+616], rax
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r15+624], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r15+632], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r15+640], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r15+648], rax
	mov eax, DWORD PTR [rsi]
	shl rax, 32
	mov QWORD PTR [r15+656], rax
	mov rax, QWORD PTR [rsi+4]
	mov QWORD PTR [r15+664], rax
	mov edx, 0
	cmp r13, 1
	jb 20f
	jmp 21f
20:
	mov rdx, r13
21:
	add rdx, 64
	pxor xmm0, xmm0
	mov ecx, 0
22:
	movdqu XMMWORD PTR [r15+rcx*1+672], xmm0
	add rcx, 16
	cmp rcx, rdx
	jb 22b
	mov rdi, r15
	add rdi, 608
	mov rsi, r15
	add rsi, 672
	mov rcx, r15
	add rcx, 128
	mov r8, rsi
	call {vg_chacha20_xor_ssse3}
	mov r15, rsi
	sub r15, 128
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 672
	call {vg_poly1305_init_core}
	mov r15, rdi
	sub r15, 448
	mov rdi, r15
	add rdi, 448
	mov rsi, rbx
	mov rdx, rbp
	shr rdx, 4
	je 23f
	call {vg_poly1305_blocks}
	mov r15, rdi
	sub r15, 448
23:
	mov rdx, rbp
	and rdx, 15
	je 24f
	mov rsi, rbp
	sub rsi, rdx
	add rsi, rbx
	mov eax, 0
	mov QWORD PTR [r15+576], rax
	mov QWORD PTR [r15+584], rax
	mov ecx, 0
25:
	movzx eax, BYTE PTR [rsi+rcx*1]
	mov BYTE PTR [r15+rcx*1+576], al
	add rcx, 1
	cmp rcx, rdx
	jne 25b
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 576
	mov edx, 1
	call {vg_poly1305_blocks}
	mov r15, rdi
	sub r15, 448
24:
	mov QWORD PTR [r15+592], rbp
	mov QWORD PTR [r15+600], r13
	mov rdi, r15
	add rdi, 448
	mov rsi, r12
	mov rdx, r13
	shr rdx, 4
	je 26f
	call {vg_poly1305_blocks}
	mov r15, rdi
	sub r15, 448
26:
	mov rdx, r13
	and rdx, 15
	jne 27f
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 592
	mov edx, 1
	call {vg_poly1305_blocks}
	mov r15, rdi
	sub r15, 448
28:
	cmp r13, 1
	jb 210f
	mov edx, 0
	cmp r13, 1
	jb 212f
	jmp 213f
212:
	mov rdx, r13
213:
	test rdx, rdx
	je 214f
	mov rsi, r15
	add rsi, 736
	mov r10, r12
	mov ecx, 0
	mov rax, rdx
	shr rax, 4
	je 215f
216:
	movdqu xmm0, XMMWORD PTR [r10+rcx*1]
	movdqu xmm1, XMMWORD PTR [rsi+rcx*1]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [r14+rcx*1], xmm0
	add rcx, 16
	sub rax, 1
	jne 216b
215:
	mov rdi, r14
	add rdi, rcx
	add r10, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 217f
218:
	mov r8, QWORD PTR [r10+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 218b
217:
	cmp rcx, rdx
	je 219f
220:
	movzx eax, BYTE PTR [r10+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 220b
219:
214:
	mov edx, 0
	cmp r13, 1
	jb 221f
	jmp 222f
221:
	mov rdx, r13
222:
	mov rax, rdx
	shr rax, 6
	add rax, 1
	mov DWORD PTR [r15+112], eax
	mov rsi, r12
	add rsi, rdx
	mov rax, r13
	sub rax, rdx
	mov rdx, rax
	mov rdi, r15
	add rdi, 64
	mov rcx, r15
	add rcx, 128
	mov r11, r14
	sub r11, r12
	mov r8, r11
	add r8, rsi
	call {vg_chacha20_xor_ssse3}
	jmp 211f
210:
	mov rsi, r15
	add rsi, 736
	mov rdx, r13
	mov r10, r12
	mov ecx, 0
	mov rax, rdx
	shr rax, 4
	je 223f
224:
	movdqu xmm0, XMMWORD PTR [r10+rcx*1]
	movdqu xmm1, XMMWORD PTR [rsi+rcx*1]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [r14+rcx*1], xmm0
	add rcx, 16
	sub rax, 1
	jne 224b
223:
	mov rdi, r14
	add rdi, rcx
	add r10, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 225f
226:
	mov r8, QWORD PTR [r10+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 226b
225:
	cmp rcx, rdx
	je 227f
228:
	movzx eax, BYTE PTR [r10+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 228b
227:
	mov rsi, r15
	add rsi, 128
211:
	mov r15, rsi
	sub r15, 128
	mov edx, 0
	cmp r13, 1
	jb 229f
	jmp 230f
229:
	mov rdx, r13
230:
	add rdx, 64
	pxor xmm0, xmm0
	mov ecx, 0
231:
	movdqu XMMWORD PTR [r15+rcx*1+672], xmm0
	add rcx, 16
	cmp rcx, rdx
	jb 231b
	mov rdi, r15
	add rdi, 448
	mov esi, 0
	mov rdx, r15
	add rdx, 48
	call {vg_poly1305_finalize_scratch}
	mov r12, QWORD PTR [rsp+8]
	mov rax, QWORD PTR [rcx]
	xor rax, QWORD PTR [r12]
	mov rdx, QWORD PTR [rcx+8]
	xor rdx, QWORD PTR [r12+8]
	or rax, rdx
	cmp rax, 1
	mov eax, 0
	adc eax, 0
	cmp eax, 0
	je 232f
	jmp 233f
232:
	mov rdx, r14
	mov rcx, r13
	cmp rcx, 0
	je 234f
235:
	mov BYTE PTR [rdx], al
	add rdx, 1
	sub rcx, 1
	jne 235b
234:
233:
	mov r15, rdi
	sub r15, 448
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r13, QWORD PTR [r15+16]
	mov r14, QWORD PTR [r15+24]
	mov r12, QWORD PTR [r15+40]
	mov r15, QWORD PTR [r15+32]
	ret
27:
	.cfi_def_cfa_offset 8
	mov rsi, r13
	sub rsi, rdx
	add rsi, r12
	mov eax, 0
	mov QWORD PTR [r15+576], rax
	mov QWORD PTR [r15+584], rax
	mov ecx, 0
29:
	movzx eax, BYTE PTR [rsi+rcx*1]
	mov BYTE PTR [r15+rcx*1+576], al
	add rcx, 1
	cmp rcx, rdx
	jne 29b
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 576
	mov edx, 2
	call {vg_poly1305_blocks}
	mov r15, rdi
	sub r15, 448
	jmp 28b
	.cfi_endproc
	.p2align 6
