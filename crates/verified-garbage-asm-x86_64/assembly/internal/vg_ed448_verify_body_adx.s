// The functions of `src/internal/vg_ed448_verify_body_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_verify_body_adx:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	cmp rdx, 256
	jb 20f
	xor eax, eax
	jmp 21f
20:
	mov r11, QWORD PTR [rsp+8]
	xor eax, eax
	push r11
	.cfi_def_cfa_offset 16
	push r9
	.cfi_def_cfa_offset 24
	push r8
	.cfi_def_cfa_offset 32
	push rcx
	.cfi_def_cfa_offset 40
	push rdx
	.cfi_def_cfa_offset 48
	push rsi
	.cfi_def_cfa_offset 56
	push rdi
	.cfi_def_cfa_offset 64
	push rax
	.cfi_def_cfa_offset 72
	push rax
	.cfi_def_cfa_offset 80
	push rax
	.cfi_def_cfa_offset 88
	push rax
	.cfi_def_cfa_offset 96
	push rax
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	push rax
	.cfi_def_cfa_offset 120
	push rax
	.cfi_def_cfa_offset 128
	push rax
	.cfi_def_cfa_offset 136
	push rax
	.cfi_def_cfa_offset 144
	push rax
	.cfi_def_cfa_offset 152
	push rax
	.cfi_def_cfa_offset 160
	push rax
	.cfi_def_cfa_offset 168
	push rax
	.cfi_def_cfa_offset 176
	push rax
	.cfi_def_cfa_offset 184
	push rax
	.cfi_def_cfa_offset 192
	push rax
	.cfi_def_cfa_offset 200
	push rax
	.cfi_def_cfa_offset 208
	push rax
	.cfi_def_cfa_offset 216
	push rax
	.cfi_def_cfa_offset 224
	push rax
	.cfi_def_cfa_offset 232
	push rax
	.cfi_def_cfa_offset 240
	push rax
	.cfi_def_cfa_offset 248
	push rax
	.cfi_def_cfa_offset 256
	push rax
	.cfi_def_cfa_offset 264
	movabs rax, 4049919570178697555
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	mov QWORD PTR [rsp+8], rax
	mov rdi, QWORD PTR [rsp+248]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 0
	mov r8d, 10
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+208]
	mov r8, QWORD PTR [rsp+216]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+240]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+200]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+232]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, QWORD PTR [rsp+248]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 16
	mov r8d, 114
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov rdi, rsp
	add rdi, 136
	mov rsi, rsp
	add rsi, 16
	mov rdx, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_reduce}
	mov rdi, QWORD PTR [rsp+200]
	mov rsi, QWORD PTR [rsp+240]
	mov rdx, rsp
	add rdx, 136
	mov rcx, QWORD PTR [rsp+248]
	call {vg_ed448_verify_equation_adx}
	pop r11
	.cfi_def_cfa_offset 256
	pop r11
	.cfi_def_cfa_offset 248
	pop r11
	.cfi_def_cfa_offset 240
	pop r11
	.cfi_def_cfa_offset 232
	pop r11
	.cfi_def_cfa_offset 224
	pop r11
	.cfi_def_cfa_offset 216
	pop r11
	.cfi_def_cfa_offset 208
	pop r11
	.cfi_def_cfa_offset 200
	pop r11
	.cfi_def_cfa_offset 192
	pop r11
	.cfi_def_cfa_offset 184
	pop r11
	.cfi_def_cfa_offset 176
	pop r11
	.cfi_def_cfa_offset 168
	pop r11
	.cfi_def_cfa_offset 160
	pop r11
	.cfi_def_cfa_offset 152
	pop r11
	.cfi_def_cfa_offset 144
	pop r11
	.cfi_def_cfa_offset 136
	pop r11
	.cfi_def_cfa_offset 128
	pop r11
	.cfi_def_cfa_offset 120
	pop r11
	.cfi_def_cfa_offset 112
	pop r11
	.cfi_def_cfa_offset 104
	pop r11
	.cfi_def_cfa_offset 96
	pop r11
	.cfi_def_cfa_offset 88
	pop r11
	.cfi_def_cfa_offset 80
	pop r11
	.cfi_def_cfa_offset 72
	pop r11
	.cfi_def_cfa_offset 64
	pop r11
	.cfi_def_cfa_offset 56
	pop r11
	.cfi_def_cfa_offset 48
	pop r11
	.cfi_def_cfa_offset 40
	pop r11
	.cfi_def_cfa_offset 32
	pop r11
	.cfi_def_cfa_offset 24
	pop r11
	.cfi_def_cfa_offset 16
	pop r11
	.cfi_def_cfa_offset 8
21:
	ret
	.cfi_endproc
	.p2align 6
