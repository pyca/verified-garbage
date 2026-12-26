// The functions of `src/internal/vg_ecdsa_rfc6979_sign_q64.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_rfc6979_sign_q64:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rcx, r8
	mov r10, QWORD PTR [r9+32]
	mov r11, QWORD PTR [r9+40]
	push r9
	.cfi_def_cfa_offset 16
	push rax
	.cfi_def_cfa_offset 24
	push rax
	.cfi_def_cfa_offset 32
	push rax
	.cfi_def_cfa_offset 40
	push rax
	.cfi_def_cfa_offset 48
	push rax
	.cfi_def_cfa_offset 56
	push rax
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
	push rax
	.cfi_def_cfa_offset 272
	push rax
	.cfi_def_cfa_offset 280
	push rax
	.cfi_def_cfa_offset 288
	push rax
	.cfi_def_cfa_offset 296
	push rax
	.cfi_def_cfa_offset 304
	push rax
	.cfi_def_cfa_offset 312
	push rax
	.cfi_def_cfa_offset 320
	push rax
	.cfi_def_cfa_offset 328
	push rax
	.cfi_def_cfa_offset 336
	push rax
	.cfi_def_cfa_offset 344
	push rax
	.cfi_def_cfa_offset 352
	push rax
	.cfi_def_cfa_offset 360
	push rax
	.cfi_def_cfa_offset 368
	push rax
	.cfi_def_cfa_offset 376
	push rax
	.cfi_def_cfa_offset 384
	push r11
	.cfi_def_cfa_offset 392
	push r10
	.cfi_def_cfa_offset 400
	push rdi
	.cfi_def_cfa_offset 408
	push rsi
	.cfi_def_cfa_offset 416
	push rdx
	.cfi_def_cfa_offset 424
	push rcx
	.cfi_def_cfa_offset 432
	push rax
	.cfi_def_cfa_offset 440
	push rax
	.cfi_def_cfa_offset 448
	push rax
	.cfi_def_cfa_offset 456
	push rax
	.cfi_def_cfa_offset 464
	push rax
	.cfi_def_cfa_offset 472
	push rax
	.cfi_def_cfa_offset 480
	push rax
	.cfi_def_cfa_offset 488
	push rax
	.cfi_def_cfa_offset 496
	push rax
	.cfi_def_cfa_offset 504
	push rax
	.cfi_def_cfa_offset 512
	push rax
	.cfi_def_cfa_offset 520
	push rax
	.cfi_def_cfa_offset 528
	push rax
	.cfi_def_cfa_offset 536
	push rax
	.cfi_def_cfa_offset 544
	push rax
	.cfi_def_cfa_offset 552
	push rax
	.cfi_def_cfa_offset 560
	push rax
	.cfi_def_cfa_offset 568
	push rax
	.cfi_def_cfa_offset 576
	push rax
	.cfi_def_cfa_offset 584
	push rax
	.cfi_def_cfa_offset 592
	push rax
	.cfi_def_cfa_offset 600
	push rax
	.cfi_def_cfa_offset 608
	push rax
	.cfi_def_cfa_offset 616
	xor eax, eax
	mov QWORD PTR [rsp+320], rax
	xor eax, eax
	mov QWORD PTR [rsp+328], rax
	xor eax, eax
	mov QWORD PTR [rsp+336], rax
	xor eax, eax
	mov QWORD PTR [rsp+344], rax
	xor eax, eax
	mov QWORD PTR [rsp+352], rax
	xor eax, eax
	mov QWORD PTR [rsp+360], rax
	xor eax, eax
	mov QWORD PTR [rsp+368], rax
	xor eax, eax
	mov QWORD PTR [rsp+376], rax
	xor eax, eax
	mov QWORD PTR [rsp+384], rax
	mov rcx, QWORD PTR [rsp+216]
	mov eax, 64
	cmp rcx, rax
	cmovae rcx, rax
	mov rdi, rsp
	add rdi, 384
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
20:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 20b
	mov rsi, rsp
	add rsi, 320
	mov rax, QWORD PTR [rsi+56]
	bswap rax
	mov QWORD PTR [rsp+64], rax
	mov rdx, QWORD PTR [rsp+632]
	sub rax, rdx
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsi+48]
	bswap rax
	mov QWORD PTR [rsp+72], rax
	mov rdx, QWORD PTR [rsp+640]
	sbb rax, rdx
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsi+40]
	bswap rax
	mov QWORD PTR [rsp+80], rax
	mov rdx, QWORD PTR [rsp+648]
	sbb rax, rdx
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsi+32]
	bswap rax
	mov QWORD PTR [rsp+88], rax
	mov rdx, QWORD PTR [rsp+656]
	sbb rax, rdx
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsi+24]
	bswap rax
	mov QWORD PTR [rsp+96], rax
	mov rdx, QWORD PTR [rsp+664]
	sbb rax, rdx
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsi+16]
	bswap rax
	mov QWORD PTR [rsp+104], rax
	mov rdx, QWORD PTR [rsp+672]
	sbb rax, rdx
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsi+8]
	bswap rax
	mov QWORD PTR [rsp+112], rax
	mov rdx, QWORD PTR [rsp+680]
	sbb rax, rdx
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov QWORD PTR [rsp+120], rax
	mov rdx, QWORD PTR [rsp+688]
	sbb rax, rdx
	mov QWORD PTR [rsp+56], rax
	sbb rdx, rdx
	mov rax, QWORD PTR [rsp+64]
	mov rcx, QWORD PTR [rsp]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+304], rax
	mov rax, QWORD PTR [rsp+72]
	mov rcx, QWORD PTR [rsp+8]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+296], rax
	mov rax, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+16]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+288], rax
	mov rax, QWORD PTR [rsp+88]
	mov rcx, QWORD PTR [rsp+24]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+96]
	mov rcx, QWORD PTR [rsp+32]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+272], rax
	mov rax, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+40]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+264], rax
	mov rax, QWORD PTR [rsp+112]
	mov rcx, QWORD PTR [rsp+48]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+256], rax
	mov rax, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+56]
	xor rax, rcx
	and rax, rdx
	xor rax, rcx
	bswap rax
	mov QWORD PTR [rsp+248], rax
	movabs rax, 72340172838076673
	xor ecx, ecx
	mov QWORD PTR [rsp+64], rax
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+72], rax
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+80], rax
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+88], rax
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+96], rax
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+104], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+112], rax
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+120], rax
	mov QWORD PTR [rsp+56], rcx
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rdi+3553], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rdi+3561], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rdi+3569], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rdi+3577], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rdi+3585], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rdi+3593], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rdi+3601], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rdi+3609], rax
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 129
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 129
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 1
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rdi+3553], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rdi+3561], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rdi+3569], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rdi+3577], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rdi+3585], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rdi+3593], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rdi+3601], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rdi+3609], rax
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 129
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 129
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rax, QWORD PTR [rsp+624]
	mov QWORD PTR [rsp+176], rax
21:
	xor eax, eax
	mov QWORD PTR [rsp+128], rax
22:
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, rsp
	add rsi, 64
	mov rdi, rsp
	add rdi, 464
	add rdi, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+216]
	xor r8d, r8d
23:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 23b
	mov rax, QWORD PTR [rsp+128]
	add rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+128], rax
	cmp rax, 64
	jb 22b
	mov rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+200]
	mov rdx, rsp
	add rdx, 320
	mov rcx, rsp
	add rcx, 464
	mov r8, QWORD PTR [rsp+184]
	call QWORD PTR [rsp+616]
	mov rcx, QWORD PTR [rsp+176]
	sub rcx, 1
	mov QWORD PTR [rsp+176], rcx
	cmp eax, 1
	sbb rdx, rdx
	and rdx, rcx
	test rdx, rdx
	jne 24f
	xor edx, edx
	jmp 25f
24:
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 1
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 1
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov edx, 1
	test rdx, rdx
25:
	jne 21b
	xor ecx, ecx
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+56], rcx
	mov QWORD PTR [rsp+64], rcx
	mov QWORD PTR [rsp+72], rcx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], rcx
	mov QWORD PTR [rsp+96], rcx
	mov QWORD PTR [rsp+104], rcx
	mov QWORD PTR [rsp+112], rcx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+232], rcx
	mov QWORD PTR [rsp+240], rcx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rcx
	mov QWORD PTR [rsp+264], rcx
	mov QWORD PTR [rsp+272], rcx
	mov QWORD PTR [rsp+280], rcx
	mov QWORD PTR [rsp+288], rcx
	mov QWORD PTR [rsp+296], rcx
	mov QWORD PTR [rsp+304], rcx
	mov QWORD PTR [rsp+312], rcx
	mov QWORD PTR [rsp+320], rcx
	mov QWORD PTR [rsp+328], rcx
	mov QWORD PTR [rsp+336], rcx
	mov QWORD PTR [rsp+344], rcx
	mov QWORD PTR [rsp+352], rcx
	mov QWORD PTR [rsp+360], rcx
	mov QWORD PTR [rsp+368], rcx
	mov QWORD PTR [rsp+376], rcx
	mov QWORD PTR [rsp+384], rcx
	mov QWORD PTR [rsp+392], rcx
	mov QWORD PTR [rsp+400], rcx
	mov QWORD PTR [rsp+408], rcx
	mov QWORD PTR [rsp+416], rcx
	mov QWORD PTR [rsp+424], rcx
	mov QWORD PTR [rsp+432], rcx
	mov QWORD PTR [rsp+440], rcx
	mov QWORD PTR [rsp+448], rcx
	mov QWORD PTR [rsp+456], rcx
	mov QWORD PTR [rsp+464], rcx
	mov QWORD PTR [rsp+472], rcx
	mov QWORD PTR [rsp+480], rcx
	mov QWORD PTR [rsp+488], rcx
	mov QWORD PTR [rsp+496], rcx
	mov QWORD PTR [rsp+504], rcx
	mov QWORD PTR [rsp+512], rcx
	mov QWORD PTR [rsp+520], rcx
	mov QWORD PTR [rsp+528], rcx
	mov QWORD PTR [rsp+536], rcx
	mov QWORD PTR [rsp+544], rcx
	mov QWORD PTR [rsp+552], rcx
	mov QWORD PTR [rsp+560], rcx
	mov QWORD PTR [rsp+568], rcx
	mov QWORD PTR [rsp+576], rcx
	mov QWORD PTR [rsp+584], rcx
	mov QWORD PTR [rsp+592], rcx
	pop rcx
	.cfi_def_cfa_offset 608
	pop rcx
	.cfi_def_cfa_offset 600
	pop rcx
	.cfi_def_cfa_offset 592
	pop rcx
	.cfi_def_cfa_offset 584
	pop rcx
	.cfi_def_cfa_offset 576
	pop rcx
	.cfi_def_cfa_offset 568
	pop rcx
	.cfi_def_cfa_offset 560
	pop rcx
	.cfi_def_cfa_offset 552
	pop rcx
	.cfi_def_cfa_offset 544
	pop rcx
	.cfi_def_cfa_offset 536
	pop rcx
	.cfi_def_cfa_offset 528
	pop rcx
	.cfi_def_cfa_offset 520
	pop rcx
	.cfi_def_cfa_offset 512
	pop rcx
	.cfi_def_cfa_offset 504
	pop rcx
	.cfi_def_cfa_offset 496
	pop rcx
	.cfi_def_cfa_offset 488
	pop rcx
	.cfi_def_cfa_offset 480
	pop rcx
	.cfi_def_cfa_offset 472
	pop rcx
	.cfi_def_cfa_offset 464
	pop rcx
	.cfi_def_cfa_offset 456
	pop rcx
	.cfi_def_cfa_offset 448
	pop rcx
	.cfi_def_cfa_offset 440
	pop rcx
	.cfi_def_cfa_offset 432
	pop rcx
	.cfi_def_cfa_offset 424
	pop rcx
	.cfi_def_cfa_offset 416
	pop rcx
	.cfi_def_cfa_offset 408
	pop rcx
	.cfi_def_cfa_offset 400
	pop rcx
	.cfi_def_cfa_offset 392
	pop rcx
	.cfi_def_cfa_offset 384
	pop rcx
	.cfi_def_cfa_offset 376
	pop rcx
	.cfi_def_cfa_offset 368
	pop rcx
	.cfi_def_cfa_offset 360
	pop rcx
	.cfi_def_cfa_offset 352
	pop rcx
	.cfi_def_cfa_offset 344
	pop rcx
	.cfi_def_cfa_offset 336
	pop rcx
	.cfi_def_cfa_offset 328
	pop rcx
	.cfi_def_cfa_offset 320
	pop rcx
	.cfi_def_cfa_offset 312
	pop rcx
	.cfi_def_cfa_offset 304
	pop rcx
	.cfi_def_cfa_offset 296
	pop rcx
	.cfi_def_cfa_offset 288
	pop rcx
	.cfi_def_cfa_offset 280
	pop rcx
	.cfi_def_cfa_offset 272
	pop rcx
	.cfi_def_cfa_offset 264
	pop rcx
	.cfi_def_cfa_offset 256
	pop rcx
	.cfi_def_cfa_offset 248
	pop rcx
	.cfi_def_cfa_offset 240
	pop rcx
	.cfi_def_cfa_offset 232
	pop rcx
	.cfi_def_cfa_offset 224
	pop rcx
	.cfi_def_cfa_offset 216
	pop rcx
	.cfi_def_cfa_offset 208
	pop rcx
	.cfi_def_cfa_offset 200
	pop rcx
	.cfi_def_cfa_offset 192
	pop rcx
	.cfi_def_cfa_offset 184
	pop rcx
	.cfi_def_cfa_offset 176
	pop rcx
	.cfi_def_cfa_offset 168
	pop rcx
	.cfi_def_cfa_offset 160
	pop rcx
	.cfi_def_cfa_offset 152
	pop rcx
	.cfi_def_cfa_offset 144
	pop rcx
	.cfi_def_cfa_offset 136
	pop rcx
	.cfi_def_cfa_offset 128
	pop rcx
	.cfi_def_cfa_offset 120
	pop rcx
	.cfi_def_cfa_offset 112
	pop rcx
	.cfi_def_cfa_offset 104
	pop rcx
	.cfi_def_cfa_offset 96
	pop rcx
	.cfi_def_cfa_offset 88
	pop rcx
	.cfi_def_cfa_offset 80
	pop rcx
	.cfi_def_cfa_offset 72
	pop rcx
	.cfi_def_cfa_offset 64
	pop rcx
	.cfi_def_cfa_offset 56
	pop rcx
	.cfi_def_cfa_offset 48
	pop rcx
	.cfi_def_cfa_offset 40
	pop rcx
	.cfi_def_cfa_offset 32
	pop rcx
	.cfi_def_cfa_offset 24
	pop rcx
	.cfi_def_cfa_offset 16
	pop rcx
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
