// The functions of `src/internal/vg_slhdsa_shake_xmss_256s_s128.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmss_256s_s128:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [rdi+2528], rbx
	mov QWORD PTR [rdi+2536], r12
	mov QWORD PTR [rdi+2544], r13
	mov QWORD PTR [rdi+2552], r14
	mov QWORD PTR [rdi+2560], r15
	mov rbx, rdi
	mov r12, rsi
	mov r13, rdx
	mov r15, rdi
	add r15, 30496
	mov r10d, 0
	mov r11d, 0
20:
	movzx eax, BYTE PTR [r15+r11*1]
	mov rcx, rax
	shr rax, 4
	mov BYTE PTR [rbx+r11*2+30368], al
	and rcx, 15
	mov BYTE PTR [rbx+r11*2+30369], cl
	add r10, rax
	add r10, rcx
	add r11, 1
	cmp r11, 32
	jne 20b
	mov r11d, 960
	sub r11, r10
	mov rax, r11
	shr rax, 8
	and rax, 15
	mov BYTE PTR [rbx+30432], al
	mov rax, r11
	shr rax, 4
	and rax, 15
	mov BYTE PTR [rbx+30433], al
	mov rax, r11
	and rax, 15
	mov BYTE PTR [rbx+30434], al
	mov eax, 0
	mov QWORD PTR [rbx+2576], rax
	mov QWORD PTR [rbx+2584], rax
21:
	mov rdi, rbx
	mov rsi, QWORD PTR [rbx+2576]
	mov rdx, r12
	mov rcx, r13
	call {vg_slhdsa_shake_wots4_n32_s136}
	mov rax, QWORD PTR [rbx+2576]
	add rax, 4
	mov QWORD PTR [rbx+2576], rax
	cmp rax, 256
	jne 21b
	mov r10, r13
	add r10, 2144
	mov eax, 0
	mov QWORD PTR [r10], rax
	mov QWORD PTR [r10+8], rax
	mov QWORD PTR [r10+16], rax
	mov QWORD PTR [r10+24], rax
	mov QWORD PTR [r10+32], rax
	mov QWORD PTR [r10+40], rax
	mov QWORD PTR [r10+48], rax
	mov QWORD PTR [r10+56], rax
	mov QWORD PTR [r10+64], rax
	mov QWORD PTR [r10+72], rax
	mov QWORD PTR [r10+80], rax
	mov QWORD PTR [r10+88], rax
	mov QWORD PTR [r10+96], rax
	mov QWORD PTR [r10+104], rax
	mov QWORD PTR [r10+112], rax
	mov QWORD PTR [r10+120], rax
	mov QWORD PTR [r10+128], rax
	mov QWORD PTR [r10+136], rax
	mov QWORD PTR [r10+144], rax
	mov QWORD PTR [r10+152], rax
	mov QWORD PTR [r10+160], rax
	mov QWORD PTR [r10+168], rax
	mov QWORD PTR [r10+176], rax
	mov QWORD PTR [r10+184], rax
	mov QWORD PTR [r10+192], rax
	mov QWORD PTR [r10+200], rax
	mov QWORD PTR [r10+208], rax
	mov QWORD PTR [r10+216], rax
	mov QWORD PTR [r10+224], rax
	mov QWORD PTR [r10+232], rax
	mov QWORD PTR [r10+240], rax
	mov QWORD PTR [r10+248], rax
	mov rax, 0
	mov QWORD PTR [rbx+3000], rax
	mov rax, 0
	mov QWORD PTR [rbx+3008], rax
	mov rax, 2
	mov QWORD PTR [rbx+3016], rax
	mov rax, 0
	mov QWORD PTR [rbx+3024], rax
	mov rdi, rbx
	mov rsi, rbx
	add rsi, 12640
	mov edx, 256
	mov ecx, 0
	mov r8, r10
	mov r9, r12
	call {vg_slhdsa_shake_levels_n32_s136}
	mov rax, QWORD PTR [rbx+12640]
	mov QWORD PTR [r15], rax
	mov rax, QWORD PTR [rbx+12648]
	mov QWORD PTR [r15+8], rax
	mov rax, QWORD PTR [rbx+12656]
	mov QWORD PTR [r15+16], rax
	mov rax, QWORD PTR [rbx+12664]
	mov QWORD PTR [r15+24], rax
	mov r15, QWORD PTR [rbx+2560]
	mov r14, QWORD PTR [rbx+2552]
	mov r13, QWORD PTR [rbx+2544]
	mov r12, QWORD PTR [rbx+2536]
	mov rbx, QWORD PTR [rbx+2528]
	ret
	.cfi_endproc
	.p2align 6
