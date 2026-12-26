// The functions of `src/internal/vg_slhdsa_shake_thash4_n32_avx512vl.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash4_n32_avx512vl:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [r8], ymm0
	vmovdqu YMMWORD PTR [r8+32], ymm0
	vmovdqu YMMWORD PTR [r8+64], ymm0
	vmovdqu YMMWORD PTR [r8+96], ymm0
	vmovdqu YMMWORD PTR [r8+128], ymm0
	vmovdqu YMMWORD PTR [r8+160], ymm0
	vmovdqu YMMWORD PTR [r8+192], ymm0
	vmovdqu YMMWORD PTR [r8+224], ymm0
	vmovdqu YMMWORD PTR [r8+256], ymm0
	vmovdqu YMMWORD PTR [r8+288], ymm0
	vmovdqu YMMWORD PTR [r8+320], ymm0
	vmovdqu YMMWORD PTR [r8+352], ymm0
	vmovdqu YMMWORD PTR [r8+384], ymm0
	vmovdqu YMMWORD PTR [r8+416], ymm0
	vmovdqu YMMWORD PTR [r8+448], ymm0
	vmovdqu YMMWORD PTR [r8+480], ymm0
	vmovdqu YMMWORD PTR [r8+512], ymm0
	vmovdqu YMMWORD PTR [r8+544], ymm0
	vmovdqu YMMWORD PTR [r8+576], ymm0
	vmovdqu YMMWORD PTR [r8+608], ymm0
	vmovdqu YMMWORD PTR [r8+640], ymm0
	vmovdqu YMMWORD PTR [r8+672], ymm0
	vmovdqu YMMWORD PTR [r8+704], ymm0
	vmovdqu YMMWORD PTR [r8+736], ymm0
	vmovdqu YMMWORD PTR [r8+768], ymm0
	mov r9, rdi
	add r9, rsi
	mov r10, r9
	add r10, rsi
	mov r11, r10
	add r11, rsi
	mov esi, 0
	mov ecx, 0
20:
	test rdx, rdx
	jne 21f
	movabs rsi, -9223372036854775808
	mov rax, QWORD PTR [r8+rcx*1]
	xor rax, 31
	mov QWORD PTR [r8+rcx*1], rax
	mov rax, QWORD PTR [r8+512]
	xor rax, rsi
	mov QWORD PTR [r8+512], rax
	mov rax, QWORD PTR [r8+rcx*1+8]
	xor rax, 31
	mov QWORD PTR [r8+rcx*1+8], rax
	mov rax, QWORD PTR [r8+520]
	xor rax, rsi
	mov QWORD PTR [r8+520], rax
	mov rax, QWORD PTR [r8+rcx*1+16]
	xor rax, 31
	mov QWORD PTR [r8+rcx*1+16], rax
	mov rax, QWORD PTR [r8+528]
	xor rax, rsi
	mov QWORD PTR [r8+528], rax
	mov rax, QWORD PTR [r8+rcx*1+24]
	xor rax, 31
	mov QWORD PTR [r8+rcx*1+24], rax
	mov rax, QWORD PTR [r8+536]
	xor rax, rsi
	mov QWORD PTR [r8+536], rax
	sub rdx, 1
	cmp rcx, rcx
	jmp 22f
21:
	mov rax, QWORD PTR [rdi+rsi*1]
	xor rax, QWORD PTR [r8+rcx*1]
	mov QWORD PTR [r8+rcx*1], rax
	mov rax, QWORD PTR [r9+rsi*1]
	xor rax, QWORD PTR [r8+rcx*1+8]
	mov QWORD PTR [r8+rcx*1+8], rax
	mov rax, QWORD PTR [r10+rsi*1]
	xor rax, QWORD PTR [r8+rcx*1+16]
	mov QWORD PTR [r8+rcx*1+16], rax
	mov rax, QWORD PTR [r11+rsi*1]
	xor rax, QWORD PTR [r8+rcx*1+24]
	mov QWORD PTR [r8+rcx*1+24], rax
	add rsi, 8
	add rcx, 32
	sub rdx, 8
	cmp rcx, 544
22:
	jne 23f
	mov QWORD PTR [r8+2368], rdi
	mov QWORD PTR [r8+2376], rdx
	mov QWORD PTR [r8+2384], rsi
	mov rdi, r8
	mov rsi, r8
	add rsi, 800
	call {vg_keccak_f1600x4_avx512vl}
	mov rdi, QWORD PTR [r8+2368]
	mov rdx, QWORD PTR [r8+2376]
	mov rsi, QWORD PTR [r8+2384]
	mov ecx, 0
23:
	cmp rdx, -1
	jne 20b
	mov rax, QWORD PTR [r8]
	mov QWORD PTR [rdi+64], rax
	mov rax, QWORD PTR [r8+32]
	mov QWORD PTR [rdi+72], rax
	mov rax, QWORD PTR [r8+64]
	mov QWORD PTR [rdi+80], rax
	mov rax, QWORD PTR [r8+96]
	mov QWORD PTR [rdi+88], rax
	mov rax, QWORD PTR [r8+8]
	mov QWORD PTR [r9+64], rax
	mov rax, QWORD PTR [r8+40]
	mov QWORD PTR [r9+72], rax
	mov rax, QWORD PTR [r8+72]
	mov QWORD PTR [r9+80], rax
	mov rax, QWORD PTR [r8+104]
	mov QWORD PTR [r9+88], rax
	mov rax, QWORD PTR [r8+16]
	mov QWORD PTR [r10+64], rax
	mov rax, QWORD PTR [r8+48]
	mov QWORD PTR [r10+72], rax
	mov rax, QWORD PTR [r8+80]
	mov QWORD PTR [r10+80], rax
	mov rax, QWORD PTR [r8+112]
	mov QWORD PTR [r10+88], rax
	mov rax, QWORD PTR [r8+24]
	mov QWORD PTR [r11+64], rax
	mov rax, QWORD PTR [r8+56]
	mov QWORD PTR [r11+72], rax
	mov rax, QWORD PTR [r8+88]
	mov QWORD PTR [r11+80], rax
	mov rax, QWORD PTR [r8+120]
	mov QWORD PTR [r11+88], rax
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
