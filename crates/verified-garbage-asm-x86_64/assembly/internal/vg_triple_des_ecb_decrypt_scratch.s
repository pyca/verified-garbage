// The functions of `src/internal/vg_triple_des_ecb_decrypt_scratch.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_ecb_decrypt_scratch:
	cmp rdx, 128
	jb 20f
	mov QWORD PTR [rcx+1016], rbx
	mov QWORD PTR [rcx+1008], r12
	mov QWORD PTR [rcx+1000], r13
22:
	call {vg_triple_des_transpose_128}
	mov rbx, -1
	movq xmm15, rbx
	punpcklqdq xmm15, xmm15
	mov r11, 3
23:
	cmp r11, 3
	je 24f
	cmp r11, 2
	je 26f
	mov r8, rdi
	add r8, 120
	mov r9, -8
	jmp 27f
26:
	mov r8, rdi
	add r8, 128
	mov r9, 8
27:
	jmp 25f
24:
	mov r8, rdi
	add r8, 376
	mov r9, -8
25:
	mov r10, 16
	mov r12, rsi
	add r12, 16
	mov r13, rsi
	call {vg_triple_des_rounds_128}
	jne 23b
	call {vg_triple_des_transpose_128}
	add rsi, 1024
	sub rdx, 128
	cmp rdx, 128
	jae 22b
	mov rbx, QWORD PTR [rcx+1016]
	mov r12, QWORD PTR [rcx+1008]
	mov r13, QWORD PTR [rcx+1000]
	jmp 21f
20:
21:
	mov QWORD PTR [rcx+576], rbx
	mov QWORD PTR [rcx+584], rbp
	mov QWORD PTR [rcx+592], r12
	mov QWORD PTR [rcx+600], r13
	mov QWORD PTR [rcx+608], r14
	mov QWORD PTR [rcx+616], r15
	mov QWORD PTR [rcx+624], rdi
	mov QWORD PTR [rcx+632], rsi
	mov QWORD PTR [rcx+640], rdx
	cmp rdx, 0
	je 28f
210:
	mov rax, QWORD PTR [rcx+640]
	cmp rax, 64
	jb 211f
	mov rax, 64
	jmp 212f
211:
212:
	mov QWORD PTR [rcx+648], rax
	mov r8, QWORD PTR [rcx+624]
	mov r9, QWORD PTR [rcx+632]
	mov r10, QWORD PTR [rcx+640]
	mov r11, QWORD PTR [rcx+648]
	mov rsi, r9
	mov rdi, rcx
	add rdi, 64
	mov rdx, r11
213:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rsi, 8
	add rdi, 8
	sub rdx, 1
	jne 213b
	mov QWORD PTR [rcx+624], r8
	mov QWORD PTR [rcx+632], r9
	mov QWORD PTR [rcx+640], r10
	mov QWORD PTR [rcx+648], r11
	call {vg_triple_des_transpose_64}
	mov rax, 3
	mov QWORD PTR [rcx+680], rax
214:
	mov rax, QWORD PTR [rcx+680]
	cmp rax, 3
	je 215f
	cmp rax, 2
	je 217f
	mov rdx, QWORD PTR [rcx+624]
	add rdx, 120
	mov QWORD PTR [rcx+656], rdx
	mov rdx, -8
	mov QWORD PTR [rcx+664], rdx
	jmp 218f
217:
	mov rdx, QWORD PTR [rcx+624]
	add rdx, 128
	mov QWORD PTR [rcx+656], rdx
	mov rdx, 8
	mov QWORD PTR [rcx+664], rdx
218:
	jmp 216f
215:
	mov rdx, QWORD PTR [rcx+624]
	add rdx, 376
	mov QWORD PTR [rcx+656], rdx
	mov rdx, -8
	mov QWORD PTR [rcx+664], rdx
216:
	mov rax, 8
	mov QWORD PTR [rcx+672], rax
	call {vg_triple_des_rounds_64}
	jne 214b
	call {vg_triple_des_transpose_64}
	mov r8, QWORD PTR [rcx+624]
	mov r9, QWORD PTR [rcx+632]
	mov r10, QWORD PTR [rcx+640]
	mov r11, QWORD PTR [rcx+648]
	mov rsi, r9
	mov rdi, rcx
	add rdi, 64
	mov rdx, r11
219:
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rsi], rax
	add rsi, 8
	add rdi, 8
	sub rdx, 1
	jne 219b
	mov QWORD PTR [rcx+624], r8
	mov QWORD PTR [rcx+632], rsi
	mov rax, r10
	sub rax, r11
	mov QWORD PTR [rcx+640], rax
	jne 210b
	jmp 29f
28:
29:
	mov rbx, QWORD PTR [rcx+576]
	mov rbp, QWORD PTR [rcx+584]
	mov r12, QWORD PTR [rcx+592]
	mov r13, QWORD PTR [rcx+600]
	mov r14, QWORD PTR [rcx+608]
	mov r15, QWORD PTR [rcx+616]
	ret
	.p2align 6
