// The functions of `src/internal/vg_aes_gcm_open_to_prepared_body_aesni_pclmul.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_open_to_prepared_body_aesni_pclmul:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 2624
	.cfi_def_cfa_offset 2632
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+2632]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+2640]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+2648]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+2656]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+2664]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+2672]
	mov QWORD PTR [rsp+48], rax
	mov rax, rsp
	add rax, 64
	mov QWORD PTR [rsp+56], rax
	push rdi
	.cfi_def_cfa_offset 2640
	push rsi
	.cfi_def_cfa_offset 2648
	push rdx
	.cfi_def_cfa_offset 2656
	push rcx
	.cfi_def_cfa_offset 2664
	push r8
	.cfi_def_cfa_offset 2672
	push r9
	.cfi_def_cfa_offset 2680
	push rax
	.cfi_def_cfa_offset 2688
	push rax
	.cfi_def_cfa_offset 2696
	push rax
	.cfi_def_cfa_offset 2704
	push rax
	.cfi_def_cfa_offset 2712
	push rax
	.cfi_def_cfa_offset 2720
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+48], rax
	call {vg_aes_gcm_open_split_aesni_pclmul}
	test eax, eax
	je 20f
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+112]
	mov rcx, QWORD PTR [rsp+104]
	xor eax, eax
	xor r10d, r10d
	cmp r10, rcx
	je 22f
23:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 23b
22:
21:
	pop r11
	.cfi_def_cfa_offset 2712
	pop r11
	.cfi_def_cfa_offset 2704
	pop r11
	.cfi_def_cfa_offset 2696
	pop r11
	.cfi_def_cfa_offset 2688
	pop r11
	.cfi_def_cfa_offset 2680
	pop r11
	.cfi_def_cfa_offset 2672
	pop r11
	.cfi_def_cfa_offset 2664
	pop r11
	.cfi_def_cfa_offset 2656
	pop r11
	.cfi_def_cfa_offset 2648
	pop r11
	.cfi_def_cfa_offset 2640
	pop r11
	.cfi_def_cfa_offset 2632
	add rsp, 2624
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
