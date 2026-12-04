// The functions of `src/internal/vg_mldsa_simple_bit_pack.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_simple_bit_pack:
	mov esi, esi
	mov r8, rdx
	cmp esi, 15
	je 20f
	cmp esi, 43
	je 22f
	mov ecx, 32
24:
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqa xmm1, xmm0
	psrlq xmm1, 22
	por xmm0, xmm1
	movq r10, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov r10d, r10d
	mov r11d, r11d
	shl r11, 20
	add r10, r11
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqa xmm1, xmm0
	psrlq xmm1, 22
	por xmm0, xmm1
	movq rax, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov eax, eax
	mov r11d, r11d
	shl r11, 20
	add rax, r11
	mov r11, rax
	shl r11, 40
	add r10, r11
	mov QWORD PTR [r8], r10
	shr rax, 24
	mov WORD PTR [r8+8], ax
	add rdi, 32
	add r8, 10
	sub rcx, 1
	jne 24b
	jmp 23f
22:
	mov ecx, 32
25:
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqa xmm1, xmm0
	psrlq xmm1, 26
	por xmm0, xmm1
	movq r10, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov r10d, r10d
	mov r11d, r11d
	shl r11, 12
	add r10, r11
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqa xmm1, xmm0
	psrlq xmm1, 26
	por xmm0, xmm1
	movq rax, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov eax, eax
	mov r11d, r11d
	shl r11, 12
	add rax, r11
	shl rax, 24
	add r10, rax
	mov DWORD PTR [r8], r10d
	shr r10, 32
	mov WORD PTR [r8+4], r10w
	add rdi, 32
	add r8, 6
	sub rcx, 1
	jne 25b
23:
	jmp 21f
20:
	mov ecx, 32
26:
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqa xmm1, xmm0
	psrlq xmm1, 28
	por xmm0, xmm1
	movq r10, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov r10d, r10d
	mov r11d, r11d
	shl r11, 8
	add r10, r11
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqa xmm1, xmm0
	psrlq xmm1, 28
	por xmm0, xmm1
	movq rax, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov eax, eax
	mov r11d, r11d
	shl r11, 8
	add rax, r11
	shl rax, 16
	add r10, rax
	mov DWORD PTR [r8], r10d
	add rdi, 32
	add r8, 4
	sub rcx, 1
	jne 26b
21:
	ret
	.p2align 6
