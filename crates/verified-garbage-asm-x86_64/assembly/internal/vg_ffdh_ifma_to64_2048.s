// The functions of `src/internal/vg_ffdh_ifma_to64_2048.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_ifma_to64_2048:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	mov r11, QWORD PTR [rdi+232]
	add r11, 352
	mov r8, QWORD PTR [rdi+80]
	xor eax, eax
	mov rcx, QWORD PTR [r11]
	or rax, rcx
	mov rcx, QWORD PTR [r11+32]
	shl rcx, 52
	or rax, rcx
	mov QWORD PTR [r8], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+32]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+64]
	shl rcx, 40
	or rax, rcx
	mov QWORD PTR [r8+8], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+64]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+96]
	shl rcx, 28
	or rax, rcx
	mov QWORD PTR [r8+16], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+96]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+128]
	shl rcx, 16
	or rax, rcx
	mov QWORD PTR [r8+24], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+128]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+160]
	shl rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+192]
	shl rcx, 56
	or rax, rcx
	mov QWORD PTR [r8+32], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+192]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+224]
	shl rcx, 44
	or rax, rcx
	mov QWORD PTR [r8+40], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+224]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+256]
	shl rcx, 32
	or rax, rcx
	mov QWORD PTR [r8+48], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+256]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+288]
	shl rcx, 20
	or rax, rcx
	mov QWORD PTR [r8+56], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+288]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+8]
	shl rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+40]
	shl rcx, 60
	or rax, rcx
	mov QWORD PTR [r8+64], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+40]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+72]
	shl rcx, 48
	or rax, rcx
	mov QWORD PTR [r8+72], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+72]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+104]
	shl rcx, 36
	or rax, rcx
	mov QWORD PTR [r8+80], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+104]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+136]
	shl rcx, 24
	or rax, rcx
	mov QWORD PTR [r8+88], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+136]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+168]
	shl rcx, 12
	or rax, rcx
	mov QWORD PTR [r8+96], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+200]
	or rax, rcx
	mov rcx, QWORD PTR [r11+232]
	shl rcx, 52
	or rax, rcx
	mov QWORD PTR [r8+104], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+232]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+264]
	shl rcx, 40
	or rax, rcx
	mov QWORD PTR [r8+112], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+264]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+296]
	shl rcx, 28
	or rax, rcx
	mov QWORD PTR [r8+120], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+296]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+16]
	shl rcx, 16
	or rax, rcx
	mov QWORD PTR [r8+128], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+16]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+48]
	shl rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+80]
	shl rcx, 56
	or rax, rcx
	mov QWORD PTR [r8+136], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+80]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+112]
	shl rcx, 44
	or rax, rcx
	mov QWORD PTR [r8+144], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+112]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+144]
	shl rcx, 32
	or rax, rcx
	mov QWORD PTR [r8+152], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+144]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+176]
	shl rcx, 20
	or rax, rcx
	mov QWORD PTR [r8+160], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+176]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+208]
	shl rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+240]
	shl rcx, 60
	or rax, rcx
	mov QWORD PTR [r8+168], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+240]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+272]
	shl rcx, 48
	or rax, rcx
	mov QWORD PTR [r8+176], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+272]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+304]
	shl rcx, 36
	or rax, rcx
	mov QWORD PTR [r8+184], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+304]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+24]
	shl rcx, 24
	or rax, rcx
	mov QWORD PTR [r8+192], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+24]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+56]
	shl rcx, 12
	or rax, rcx
	mov QWORD PTR [r8+200], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+88]
	or rax, rcx
	mov rcx, QWORD PTR [r11+120]
	shl rcx, 52
	or rax, rcx
	mov QWORD PTR [r8+208], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+120]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+152]
	shl rcx, 40
	or rax, rcx
	mov QWORD PTR [r8+216], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+152]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+184]
	shl rcx, 28
	or rax, rcx
	mov QWORD PTR [r8+224], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+184]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+216]
	shl rcx, 16
	or rax, rcx
	mov QWORD PTR [r8+232], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+216]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+248]
	shl rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+280]
	shl rcx, 56
	or rax, rcx
	mov QWORD PTR [r8+240], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+280]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+312]
	shl rcx, 44
	or rax, rcx
	mov QWORD PTR [r8+248], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+312]
	shr rcx, 20
	or rax, rcx
	mov QWORD PTR [r8+256], rax
	mov rbx, QWORD PTR [rdi+112]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	ret
	.cfi_endproc
	.p2align 6
