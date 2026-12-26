// The functions of `src/internal/vg_chacha20_poly1305_seal_gather_avx512vl_core.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_seal_gather_avx512vl_core:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rsp+16]
	cmp rax, 1025
	jb 20f
	push rdi
	.cfi_def_cfa_offset 16
	push rsi
	.cfi_def_cfa_offset 24
	push rdx
	.cfi_def_cfa_offset 32
	push rcx
	.cfi_def_cfa_offset 40
	push r8
	.cfi_def_cfa_offset 48
	push r9
	.cfi_def_cfa_offset 56
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 22f
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	add rdi, rcx
	sub r9, 1
22:
	cmp r9, 0
	je 23f
24:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 64
	jb 25f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	mov r10d, 0
	sub r10, rdi
	and r10, 31
	mov r8, rcx
	sub r8, 64
	cmp r8, r10
	jb 27f
28:
	vmovdqu ymm0, YMMWORD PTR [rsi+r10*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+r10*1+32]
	vmovdqu YMMWORD PTR [rdi+r10*1], ymm0
	vmovdqu YMMWORD PTR [rdi+r10*1+32], ymm1
	add r10, 64
	cmp r8, r10
	jae 28b
27:
	vmovdqu ymm0, YMMWORD PTR [rsi+rcx*1-64]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 26f
25:
	cmp rcx, 32
	jb 29f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 210f
29:
	cmp rcx, 16
	jb 211f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 212f
211:
	cmp rcx, 8
	jb 213f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 214f
213:
	cmp rcx, 4
	jb 215f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 216f
215:
	mov r10d, 0
	cmp r10, rcx
	je 217f
218:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 218b
217:
216:
214:
212:
210:
26:
	vzeroupper
	add rdi, rcx
	sub r9, 1
	jne 24b
23:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+8]
	mov r9, QWORD PTR [rsp]
	mov rax, QWORD PTR [rsp+72]
	mov r10, QWORD PTR [rsp+64]
	mov r11, QWORD PTR [rsp+56]
	cmp r9, 0
	je 219f
	mov r9, QWORD PTR [r8+8]
	mov r8, QWORD PTR [r8]
219:
	push rax
	.cfi_def_cfa_offset 64
	push r10
	.cfi_def_cfa_offset 72
	push r11
	.cfi_def_cfa_offset 80
	call {vg_chacha20_poly1305_seal_split_avx512vl}
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
	pop rax
	.cfi_def_cfa_offset 48
	pop rax
	.cfi_def_cfa_offset 40
	pop rax
	.cfi_def_cfa_offset 32
	pop rax
	.cfi_def_cfa_offset 24
	pop rax
	.cfi_def_cfa_offset 16
	pop rax
	.cfi_def_cfa_offset 8
	jmp 21f
20:
	push rdi
	.cfi_def_cfa_offset 16
	push rsi
	.cfi_def_cfa_offset 24
	push rdx
	.cfi_def_cfa_offset 32
	push rcx
	.cfi_def_cfa_offset 40
	push r8
	.cfi_def_cfa_offset 48
	push r9
	.cfi_def_cfa_offset 56
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 220f
221:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 64
	jb 222f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	mov r10d, 0
	sub r10, rdi
	and r10, 31
	mov r8, rcx
	sub r8, 64
	cmp r8, r10
	jb 224f
225:
	vmovdqu ymm0, YMMWORD PTR [rsi+r10*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+r10*1+32]
	vmovdqu YMMWORD PTR [rdi+r10*1], ymm0
	vmovdqu YMMWORD PTR [rdi+r10*1+32], ymm1
	add r10, 64
	cmp r8, r10
	jae 225b
224:
	vmovdqu ymm0, YMMWORD PTR [rsi+rcx*1-64]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 223f
222:
	cmp rcx, 32
	jb 226f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 227f
226:
	cmp rcx, 16
	jb 228f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 229f
228:
	cmp rcx, 8
	jb 230f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 231f
230:
	cmp rcx, 4
	jb 232f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 233f
232:
	mov r10d, 0
	cmp r10, rcx
	je 234f
235:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 235b
234:
233:
231:
229:
227:
223:
	vzeroupper
	add rdi, rcx
	sub r9, 1
	jne 221b
220:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+56]
	mov r9, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsp+72]
	push rax
	.cfi_def_cfa_offset 64
	call {vg_chacha20_poly1305_seal_avx512vl_core}
	pop rax
	.cfi_def_cfa_offset 56
	pop rax
	.cfi_def_cfa_offset 48
	pop rax
	.cfi_def_cfa_offset 40
	pop rax
	.cfi_def_cfa_offset 32
	pop rax
	.cfi_def_cfa_offset 24
	pop rax
	.cfi_def_cfa_offset 16
	pop rax
	.cfi_def_cfa_offset 8
21:
	ret
	.cfi_endproc
	.p2align 6
