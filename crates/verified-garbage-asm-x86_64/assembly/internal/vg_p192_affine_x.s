// The functions of `src/internal/vg_p192_affine_x.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_affine_x:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r13
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+512]
	xor esi, esi
	mov rax, QWORD PTR [rdi+992]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1000]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1008]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1016]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, -1
	mul r8
	add r9, rax
	adc r10, rdx
	adc r11, 0
	adc r12, 0
	adc r13, 0
	mov rax, -1
	mul r8
	add r10, rax
	adc r11, rdx
	adc r12, 0
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+520]
	xor esi, esi
	mov rax, QWORD PTR [rdi+992]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1000]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1008]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1016]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, -1
	mul r9
	add r10, rax
	adc r11, rdx
	adc r12, 0
	adc r13, 0
	adc r8, 0
	mov rax, -1
	mul r9
	add r11, rax
	adc r12, rdx
	adc r13, 0
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+528]
	xor esi, esi
	mov rax, QWORD PTR [rdi+992]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1000]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1008]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1016]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, -1
	mul r10
	add r11, rax
	adc r12, rdx
	adc r13, 0
	adc r8, 0
	adc r9, 0
	mov rax, -1
	mul r10
	add r12, rax
	adc r13, rdx
	adc r8, 0
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+536]
	xor esi, esi
	mov rax, QWORD PTR [rdi+992]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1000]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1008]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+1016]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, -1
	mul r11
	add r12, rax
	adc r13, rdx
	adc r8, 0
	adc r9, 0
	adc r10, 0
	mov rax, -1
	mul r11
	add r13, rax
	adc r8, rdx
	adc r9, 0
	adc r10, 0
	xor r11d, r11d
	mov rax, r12
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r8
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r9
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r8, rdx
	cmovae r9, rsi
	mov QWORD PTR [rdi+1152], r12
	mov QWORD PTR [rdi+1160], r13
	mov QWORD PTR [rdi+1168], r8
	mov QWORD PTR [rdi+1176], r9
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+1152]
	xor esi, esi
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, -1
	mul r8
	add r9, rax
	adc r10, rdx
	adc r11, 0
	adc r12, 0
	adc r13, 0
	mov rax, -1
	mul r8
	add r10, rax
	adc r11, rdx
	adc r12, 0
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+1160]
	xor esi, esi
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, -1
	mul r9
	add r10, rax
	adc r11, rdx
	adc r12, 0
	adc r13, 0
	adc r8, 0
	mov rax, -1
	mul r9
	add r11, rax
	adc r12, rdx
	adc r13, 0
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+1168]
	xor esi, esi
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, -1
	mul r10
	add r11, rax
	adc r12, rdx
	adc r13, 0
	adc r8, 0
	adc r9, 0
	mov rax, -1
	mul r10
	add r12, rax
	adc r13, rdx
	adc r8, 0
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+1176]
	xor esi, esi
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, -1
	mul r11
	add r12, rax
	adc r13, rdx
	adc r8, 0
	adc r9, 0
	adc r10, 0
	mov rax, -1
	mul r11
	add r13, rax
	adc r8, rdx
	adc r9, 0
	adc r10, 0
	xor r11d, r11d
	mov rax, r12
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r8
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r9
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r8, rdx
	cmovae r9, rsi
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r8
	mov QWORD PTR [rdi+1208], r9
	ret
	.cfi_endproc
	.p2align 6
