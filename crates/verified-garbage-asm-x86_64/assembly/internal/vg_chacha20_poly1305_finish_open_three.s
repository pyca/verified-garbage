// The functions of `src/internal/vg_chacha20_poly1305_finish_open_three.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_finish_open_three:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov rax, r11
	add rax, 5
	mov rdx, rbx
	adc rdx, 0
	mov r12, rbp
	adc r12, 0
	mov r13, r12
	shr r13, 2
	mov r14d, 0
	sub r14, r13
	and r12, 3
	xor rax, r11
	and rax, r14
	xor r11, rax
	xor rdx, rbx
	and rdx, r14
	xor rbx, rdx
	xor r12, rbp
	and r12, r14
	xor rbp, r12
	mov QWORD PTR [rcx+320], r11
	mov QWORD PTR [rcx+328], rbx
	mov QWORD PTR [rcx+336], rbp
	mov rbx, rsi
	add rbx, 256
	mov rbp, QWORD PTR [rcx+416]
	sub rbp, 256
	mov r12, QWORD PTR [rcx+392]
	mov r13, QWORD PTR [rcx+400]
	mov r14, QWORD PTR [rcx+408]
	mov r15, rcx
	sub r15, 128
	mov r9, rcx
	mov rsi, r15
	add rsi, 736
	vbroadcasti128 ymm14, XMMWORD PTR [rdi]
	vpaddd ymm0, ymm0, ymm14
	vpaddd ymm4, ymm4, ymm14
	vpaddd ymm8, ymm8, ymm14
	vbroadcasti128 ymm14, XMMWORD PTR [rdi+16]
	vpaddd ymm1, ymm1, ymm14
	vpaddd ymm5, ymm5, ymm14
	vpaddd ymm9, ymm9, ymm14
	vbroadcasti128 ymm14, XMMWORD PTR [rdi+32]
	vpaddd ymm2, ymm2, ymm14
	vpaddd ymm6, ymm6, ymm14
	vpaddd ymm10, ymm10, ymm14
	vmovdqu ymm12, YMMWORD PTR [r9+224]
	vmovdqu ymm13, YMMWORD PTR [r9+256]
	vbroadcasti128 ymm14, XMMWORD PTR [rdi+48]
	vpaddd ymm15, ymm14, ymm12
	vpaddd ymm3, ymm3, ymm15
	vpaddd ymm15, ymm14, ymm13
	vpaddd ymm7, ymm7, ymm15
	vperm2i128 ymm15, ymm13, ymm13, 0
	vpaddd ymm15, ymm15, ymm13
	vpaddd ymm15, ymm15, ymm14
	vpaddd ymm11, ymm11, ymm15
	vperm2i128 ymm12, ymm0, ymm1, 32
	vmovdqu YMMWORD PTR [rsi], ymm12
	vperm2i128 ymm12, ymm2, ymm3, 32
	vmovdqu YMMWORD PTR [rsi+32], ymm12
	vperm2i128 ymm12, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [rsi+64], ymm12
	vperm2i128 ymm12, ymm2, ymm3, 49
	vmovdqu YMMWORD PTR [rsi+96], ymm12
	vperm2i128 ymm12, ymm4, ymm5, 32
	vmovdqu YMMWORD PTR [rsi+128], ymm12
	vperm2i128 ymm12, ymm6, ymm7, 32
	vmovdqu YMMWORD PTR [rsi+160], ymm12
	vperm2i128 ymm12, ymm4, ymm5, 49
	vmovdqu YMMWORD PTR [rsi+192], ymm12
	vperm2i128 ymm12, ymm6, ymm7, 49
	vmovdqu YMMWORD PTR [rsi+224], ymm12
	vperm2i128 ymm12, ymm8, ymm9, 32
	vmovdqu YMMWORD PTR [rsi+256], ymm12
	vperm2i128 ymm12, ymm10, ymm11, 32
	vmovdqu YMMWORD PTR [rsi+288], ymm12
	vperm2i128 ymm12, ymm8, ymm9, 49
	vmovdqu YMMWORD PTR [rsi+320], ymm12
	vperm2i128 ymm12, ymm10, ymm11, 49
	vmovdqu YMMWORD PTR [rsi+352], ymm12
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
