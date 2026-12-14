// The functions of `src/internal/vg_chacha20_poly1305_seal_rest_avx512vl.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_seal_rest_avx512vl:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	jb 20f
21:
	call {vg_chacha20_poly1305_setup}
	vmovdqu ymm14, YMMWORD PTR [rcx+64]
	vmovdqu ymm15, YMMWORD PTR [rcx+96]
	mov edi, 2
	call {vg_chacha20_poly1305_rounds4_avx512vl}
	mov edi, 8
	call {vg_chacha20_poly1305_rounds3_avx512vl}
	sub rsi, 512
	mov rdi, rcx
	sub rdi, 64
	vmovdqu YMMWORD PTR [rcx+64], ymm14
	vmovdqu YMMWORD PTR [rcx+96], ymm15
	vmovdqu ymm15, YMMWORD PTR [rcx+128]
	add rsi, 512
	call {vg_chacha20_poly1305_finish}
	mov eax, DWORD PTR [rdi+48]
	add eax, 8
	mov DWORD PTR [rdi+48], eax
	mov rdx, QWORD PTR [rcx+416]
	sub rdx, 512
	mov QWORD PTR [rcx+416], rdx
	cmp rdx, 512
	jae 21b
20:
	mov rdx, QWORD PTR [rcx+416]
	sub rdx, 1
	cmp rdx, 256
	jb 22f
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov eax, eax
	mov eax, eax
	cmp rdx, 448
	jb 24f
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
	mov rbp, QWORD PTR [rcx+416]
	add rbp, 512
	mov rdx, QWORD PTR [rcx+416]
	add rsi, 512
	mov r12, QWORD PTR [rcx+392]
	mov r13, QWORD PTR [rcx+400]
	mov r14, QWORD PTR [rcx+408]
	mov r15, rcx
	sub r15, 128
	jmp 25f
24:
	call {vg_chacha20_poly1305_setup}
	vmovdqu ymm14, YMMWORD PTR [rcx+64]
	vmovdqu ymm15, YMMWORD PTR [rcx+96]
	mov edi, 2
	call {vg_chacha20_poly1305_rounds4_avx512vl}
	mov edi, 8
	call {vg_chacha20_poly1305_rounds3_avx512vl}
	sub rsi, 512
	mov rdi, rcx
	sub rdi, 64
	vmovdqu YMMWORD PTR [rcx+64], ymm14
	vmovdqu YMMWORD PTR [rcx+96], ymm15
	vmovdqu ymm15, YMMWORD PTR [rcx+128]
	call {vg_chacha20_poly1305_finish_store}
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
	add rbx, 512
	mov rbp, QWORD PTR [rcx+416]
	mov r12, QWORD PTR [rcx+392]
	mov r13, QWORD PTR [rcx+400]
	mov r14, QWORD PTR [rcx+408]
	mov r15, rcx
	sub r15, 128
	mov r9, rcx
	mov rsi, rcx
	add rsi, 608
	mov rdx, rbp
	call {vg_chacha20_poly1305_xor_last}
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov eax, eax
	mov eax, eax
25:
	jmp 23f
22:
	cmp rdx, 128
	jb 26f
	call {vg_chacha20_poly1305_setup_two}
	mov edi, 2
	call {vg_chacha20_poly1305_rounds4_two}
	mov edi, 8
	call {vg_chacha20_poly1305_rounds3_two}
	sub rsi, 512
	mov rdi, rcx
	sub rdi, 64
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
	add rbx, 512
	mov rbp, QWORD PTR [rcx+416]
	mov r12, QWORD PTR [rcx+392]
	mov r13, QWORD PTR [rcx+400]
	mov r14, QWORD PTR [rcx+408]
	mov r15, rcx
	sub r15, 128
	mov r9, rcx
	vmovdqu ymm12, YMMWORD PTR [r9+224]
	vmovdqu ymm13, YMMWORD PTR [r9+256]
	vbroadcasti128 ymm10, XMMWORD PTR [rdi]
	vpaddd ymm0, ymm0, ymm10
	vpaddd ymm4, ymm4, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+16]
	vpaddd ymm1, ymm1, ymm10
	vpaddd ymm5, ymm5, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+32]
	vpaddd ymm2, ymm2, ymm10
	vpaddd ymm6, ymm6, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+48]
	vpaddd ymm11, ymm10, ymm12
	vpaddd ymm3, ymm3, ymm11
	vpaddd ymm11, ymm10, ymm13
	vpaddd ymm7, ymm7, ymm11
	vperm2i128 ymm10, ymm0, ymm1, 32
	vmovdqu YMMWORD PTR [r9], ymm10
	vperm2i128 ymm10, ymm2, ymm3, 32
	vmovdqu YMMWORD PTR [r9+32], ymm10
	vperm2i128 ymm10, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r9+64], ymm10
	vperm2i128 ymm10, ymm2, ymm3, 49
	vmovdqu YMMWORD PTR [r9+96], ymm10
	vperm2i128 ymm10, ymm4, ymm5, 32
	vmovdqu YMMWORD PTR [r9+128], ymm10
	vperm2i128 ymm10, ymm6, ymm7, 32
	vmovdqu YMMWORD PTR [r9+160], ymm10
	vperm2i128 ymm10, ymm4, ymm5, 49
	vmovdqu YMMWORD PTR [r9+192], ymm10
	vperm2i128 ymm10, ymm6, ymm7, 49
	vmovdqu YMMWORD PTR [r9+224], ymm10
	mov rsi, r9
	mov rdx, rbp
	call {vg_chacha20_poly1305_xor_last}
	jmp 27f
26:
	call {vg_chacha20_poly1305_setup_one}
	mov edi, 2
	call {vg_chacha20_poly1305_rounds4_one}
	mov edi, 8
	call {vg_chacha20_poly1305_rounds3_one}
	sub rsi, 512
	mov rdi, rcx
	sub rdi, 64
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
	add rbx, 512
	mov rbp, QWORD PTR [rcx+416]
	mov r12, QWORD PTR [rcx+392]
	mov r13, QWORD PTR [rcx+400]
	mov r14, QWORD PTR [rcx+408]
	mov r15, rcx
	sub r15, 128
	mov r9, rcx
	vmovdqu ymm12, YMMWORD PTR [r9+224]
	vbroadcasti128 ymm10, XMMWORD PTR [rdi]
	vpaddd ymm0, ymm0, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+16]
	vpaddd ymm1, ymm1, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+32]
	vpaddd ymm2, ymm2, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+48]
	vpaddd ymm11, ymm10, ymm12
	vpaddd ymm3, ymm3, ymm11
	vperm2i128 ymm10, ymm0, ymm1, 32
	vmovdqu YMMWORD PTR [r9], ymm10
	vperm2i128 ymm10, ymm2, ymm3, 32
	vmovdqu YMMWORD PTR [r9+32], ymm10
	vperm2i128 ymm10, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r9+64], ymm10
	vperm2i128 ymm10, ymm2, ymm3, 49
	vmovdqu YMMWORD PTR [r9+96], ymm10
	mov rsi, r9
	mov rdx, rbp
	call {vg_chacha20_poly1305_xor_last}
27:
23:
	ret
	.cfi_endproc
	.p2align 6
