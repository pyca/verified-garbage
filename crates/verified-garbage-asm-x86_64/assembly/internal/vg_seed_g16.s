// The functions of `src/internal/vg_seed_g16.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_g16:
	mov rax, QWORD PTR [r9+488]
	mov r8, QWORD PTR [r9+496]
	mov r10, QWORD PTR [r9+504]
	mov r12, QWORD PTR [r9+512]
	mov r11, QWORD PTR [r9+520]
	mov r13, QWORD PTR [r9+528]
	mov rbx, QWORD PTR [r9+536]
	mov rcx, QWORD PTR [r9+544]
	mov r14, rax
	shr r14, 4
	xor r14, r11
	and r14, QWORD PTR [r9+400]
	xor r11, r14
	ror r14, 60
	xor rax, r14
	mov r14, r8
	shr r14, 4
	xor r14, r13
	and r14, QWORD PTR [r9+400]
	xor r13, r14
	ror r14, 60
	xor r8, r14
	mov r14, r10
	shr r14, 4
	xor r14, rbx
	and r14, QWORD PTR [r9+400]
	xor rbx, r14
	ror r14, 60
	xor r10, r14
	mov r14, r12
	shr r14, 4
	xor r14, rcx
	and r14, QWORD PTR [r9+400]
	xor rcx, r14
	ror r14, 60
	xor r12, r14
	mov r14, rax
	shr r14, 2
	xor r14, r10
	and r14, QWORD PTR [r9+392]
	xor r10, r14
	ror r14, 62
	xor rax, r14
	mov r14, r8
	shr r14, 2
	xor r14, r12
	and r14, QWORD PTR [r9+392]
	xor r12, r14
	ror r14, 62
	xor r8, r14
	mov r14, r11
	shr r14, 2
	xor r14, rbx
	and r14, QWORD PTR [r9+392]
	xor rbx, r14
	ror r14, 62
	xor r11, r14
	mov r14, r13
	shr r14, 2
	xor r14, rcx
	and r14, QWORD PTR [r9+392]
	xor rcx, r14
	ror r14, 62
	xor r13, r14
	mov r14, rax
	shr r14, 1
	xor r14, r8
	and r14, QWORD PTR [r9+384]
	xor r8, r14
	ror r14, 63
	xor rax, r14
	mov r14, r10
	shr r14, 1
	xor r14, r12
	and r14, QWORD PTR [r9+384]
	xor r12, r14
	ror r14, 63
	xor r10, r14
	mov r14, r11
	shr r14, 1
	xor r14, r13
	and r14, QWORD PTR [r9+384]
	xor r13, r14
	ror r14, 63
	xor r11, r14
	mov r14, rbx
	shr r14, 1
	xor r14, rcx
	and r14, QWORD PTR [r9+384]
	xor rcx, r14
	ror r14, 63
	xor rbx, r14
	xor r13, r11
	xor rcx, r13
	xor rax, r12
	xor rax, r8
	xor r8, r11
	xor r11, r12
	xor r12, r13
	xor r13, rbx
	xor rbx, rcx
	xor r12, r10
	xor rbx, r12
	xor r10, r8
	xor r8, r12
	mov r14, -1
	mov QWORD PTR [r9], r14
	xor rcx, r11
	mov r14, rcx
	xor r14, rbx
	mov r15, r14
	xor r15, r12
	xor rax, r14
	xor r8, r15
	xor r8, r13
	mov QWORD PTR [r9+8], r12
	mov r12, r8
	xor r12, rcx
	mov QWORD PTR [r9+16], rcx
	mov rcx, r12
	xor rcx, rax
	xor r11, rcx
	mov QWORD PTR [r9+24], r14
	mov r14, rax
	xor r14, r13
	mov QWORD PTR [r9+32], rax
	mov rax, rcx
	xor rax, r10
	mov QWORD PTR [r9+40], r14
	mov r14, rcx
	xor r14, r15
	mov QWORD PTR [r9+48], r14
	mov r14, r11
	xor r14, r13
	mov QWORD PTR [r9+56], r13
	mov r13, rax
	xor r13, r14
	mov QWORD PTR [r9+64], r11
	mov r11, rax
	and r11, rcx
	mov QWORD PTR [r9+72], rcx
	mov rcx, r12
	xor rcx, r10
	xor r10, r8
	xor r8, rax
	mov QWORD PTR [r9+80], rax
	mov rax, r14
	and rax, r15
	mov QWORD PTR [r9+88], r15
	mov r15, rcx
	and r15, r8
	xor rbx, rcx
	xor rax, r15
	mov QWORD PTR [r9+96], r8
	mov r8, r13
	and r8, QWORD PTR [r9+48]
	xor r15, r8
	mov r8, QWORD PTR [r9+48]
	xor r8, rbx
	mov QWORD PTR [r9+104], r13
	mov r13, rcx
	xor r13, QWORD PTR [r9+64]
	mov QWORD PTR [r9+112], rcx
	mov rcx, QWORD PTR [r9+40]
	and rcx, rbx
	mov QWORD PTR [r9+120], rbx
	mov rbx, r13
	and rbx, r8
	xor rcx, r15
	xor r15, rbx
	mov rbx, QWORD PTR [r9+32]
	and rbx, r10
	mov QWORD PTR [r9+128], r8
	mov r8, QWORD PTR [r9+56]
	and r8, QWORD PTR [r9+24]
	xor rcx, r11
	xor r15, rbx
	xor r11, r8
	xor rbx, rax
	mov r8, r14
	xor r8, QWORD PTR [r9+8]
	xor rcx, QWORD PTR [r9+16]
	xor r11, rax
	mov rax, QWORD PTR [r9+64]
	and rax, QWORD PTR [r9+8]
	xor r11, r8
	xor rbx, rax
	mov rax, QWORD PTR [r9+64]
	xor rax, QWORD PTR [r9+24]
	xor rbx, rax
	xor r15, r12
	mov r12, rcx
	xor r12, r15
	mov rax, r11
	and rax, rcx
	mov r8, r15
	xor r8, rax
	xor rax, rbx
	and rax, r12
	xor r11, rbx
	xor rax, r15
	xor rcx, rax
	mov r12, rax
	and r12, QWORD PTR [r9+56]
	mov QWORD PTR [r9+56], r12
	mov r12, r8
	xor r12, rax
	and r15, r12
	xor rcx, r15
	and r14, rcx
	xor r15, r8
	and r8, r11
	xor rbx, r8
	mov r8, rcx
	and r8, QWORD PTR [r9+88]
	and r15, rbx
	xor r15, r11
	mov r11, rbx
	xor r11, r15
	and r13, r11
	mov r12, rbx
	xor r12, rax
	and r10, r12
	and r11, QWORD PTR [r9+128]
	mov QWORD PTR [r9+128], r14
	mov r14, r15
	and r14, QWORD PTR [r9+104]
	mov QWORD PTR [r9+104], r14
	mov r14, r12
	and r14, QWORD PTR [r9+32]
	xor r14, r13
	mov QWORD PTR [r9+32], r14
	mov r14, r15
	and r14, QWORD PTR [r9+48]
	xor r15, rcx
	xor r12, r15
	xor r13, QWORD PTR [r9+56]
	xor rcx, rax
	and rax, QWORD PTR [r9+24]
	xor r11, r14
	xor r10, r11
	mov QWORD PTR [r9+24], r10
	mov r10, r12
	and r10, QWORD PTR [r9+96]
	xor r11, r10
	xor r11, rax
	xor r8, rax
	mov rax, rcx
	and rax, QWORD PTR [r9+8]
	and rcx, QWORD PTR [r9+64]
	xor r11, rax
	and r12, QWORD PTR [r9+112]
	mov rax, rbx
	and rax, QWORD PTR [r9+120]
	xor r12, QWORD PTR [r9+104]
	xor r14, rax
	mov rax, r15
	and rax, QWORD PTR [r9+80]
	and rbx, QWORD PTR [r9+40]
	xor rax, r12
	xor r14, r8
	xor r13, rax
	xor rax, rbx
	xor rax, QWORD PTR [r9]
	and r15, QWORD PTR [r9+72]
	xor r13, rcx
	xor r11, r15
	xor r12, QWORD PTR [r9+32]
	xor r12, r14
	xor r12, QWORD PTR [r9]
	xor r14, rax
	xor r10, rax
	xor r10, QWORD PTR [r9]
	xor r8, r10
	xor r10, r13
	xor rbx, r12
	xor rbx, QWORD PTR [r9]
	xor rbx, QWORD PTR [r9+128]
	xor r10, QWORD PTR [r9+24]
	xor r10, QWORD PTR [r9]
	xor r8, r15
	xor rbx, QWORD PTR [r9+104]
	xor rbx, QWORD PTR [r9+56]
	mov QWORD PTR [r9+56], rax
	mov rax, r12
	mov QWORD PTR [r9+104], rbx
	mov rbx, QWORD PTR [r9+56]
	mov rcx, r13
	mov QWORD PTR [r9+24], r8
	mov r8, r11
	mov QWORD PTR [r9+128], r10
	mov r10, QWORD PTR [r9+104]
	mov r11, r14
	mov r12, QWORD PTR [r9+128]
	mov r13, QWORD PTR [r9+24]
	mov QWORD PTR [r9+64], rax
	mov QWORD PTR [r9+72], rbx
	mov QWORD PTR [r9+80], rcx
	mov QWORD PTR [r9+88], r8
	mov QWORD PTR [r9+96], r10
	mov QWORD PTR [r9+104], r11
	mov QWORD PTR [r9+112], r12
	mov QWORD PTR [r9+120], r13
	xor rcx, rbx
	xor r8, rcx
	xor r10, rax
	xor rax, r12
	xor r12, r13
	xor r12, rbx
	xor rbx, r10
	xor r10, r11
	xor r11, rcx
	xor rcx, r13
	xor r13, r8
	xor r10, r8
	xor rax, r10
	xor rcx, rbx
	and rax, QWORD PTR [r9+408]
	mov QWORD PTR [r9+128], rax
	and r11, QWORD PTR [r9+408]
	mov QWORD PTR [r9+136], r11
	and r8, QWORD PTR [r9+408]
	mov QWORD PTR [r9+144], r8
	and r13, QWORD PTR [r9+408]
	mov QWORD PTR [r9+152], r13
	and rcx, QWORD PTR [r9+408]
	mov QWORD PTR [r9+160], rcx
	and rbx, QWORD PTR [r9+408]
	mov QWORD PTR [r9+168], rbx
	and r10, QWORD PTR [r9+408]
	mov QWORD PTR [r9+176], r10
	and r12, QWORD PTR [r9+408]
	mov QWORD PTR [r9+184], r12
	mov rax, QWORD PTR [r9+64]
	mov rbx, QWORD PTR [r9+72]
	mov rcx, QWORD PTR [r9+80]
	mov r8, QWORD PTR [r9+88]
	mov r10, QWORD PTR [r9+96]
	mov r11, QWORD PTR [r9+104]
	mov r12, QWORD PTR [r9+112]
	mov r13, QWORD PTR [r9+120]
	xor r10, r12
	xor rcx, r10
	xor r12, r8
	xor r10, rax
	xor r12, rbx
	xor r8, rcx
	xor r8, rax
	xor rbx, r10
	xor r10, r11
	xor rax, r11
	xor r11, rcx
	xor rcx, r13
	xor r13, r12
	xor r12, rax
	xor rax, rcx
	xor r11, QWORD PTR [r9+128]
	mov r14, r11
	shr r14, 16
	xor r14, r11
	mov r15, r14
	shr r15, 8
	xor r14, r15
	and r14, QWORD PTR [r9+416]
	mov r15, r14
	ror r15, 56
	xor r14, r15
	mov r15, r14
	ror r15, 48
	xor r14, r15
	mov r15, r11
	shr r15, 16
	xor r15, r11
	and r15, QWORD PTR [r9+424]
	xor r11, r15
	ror r15, 48
	xor r11, r15
	xor r11, r14
	xor rcx, QWORD PTR [r9+136]
	mov r14, rcx
	shr r14, 16
	xor r14, rcx
	mov r15, r14
	shr r15, 8
	xor r14, r15
	and r14, QWORD PTR [r9+416]
	mov r15, r14
	ror r15, 56
	xor r14, r15
	mov r15, r14
	ror r15, 48
	xor r14, r15
	mov r15, rcx
	shr r15, 16
	xor r15, rcx
	and r15, QWORD PTR [r9+424]
	xor rcx, r15
	ror r15, 48
	xor rcx, r15
	xor rcx, r14
	xor rbx, QWORD PTR [r9+144]
	mov r14, rbx
	shr r14, 16
	xor r14, rbx
	mov r15, r14
	shr r15, 8
	xor r14, r15
	and r14, QWORD PTR [r9+416]
	mov r15, r14
	ror r15, 56
	xor r14, r15
	mov r15, r14
	ror r15, 48
	xor r14, r15
	mov r15, rbx
	shr r15, 8
	xor r15, rbx
	and r15, QWORD PTR [r9+432]
	xor rbx, r15
	ror r15, 56
	xor rbx, r15
	xor rbx, r14
	xor rax, QWORD PTR [r9+152]
	mov r14, rax
	shr r14, 16
	xor r14, rax
	mov r15, r14
	shr r15, 8
	xor r14, r15
	and r14, QWORD PTR [r9+416]
	mov r15, r14
	ror r15, 56
	xor r14, r15
	mov r15, r14
	ror r15, 48
	xor r14, r15
	mov r15, rax
	shr r15, 8
	xor r15, rax
	and r15, QWORD PTR [r9+432]
	xor rax, r15
	ror r15, 56
	xor rax, r15
	xor rax, r14
	xor r8, QWORD PTR [r9+160]
	mov r14, r8
	shr r14, 16
	xor r14, r8
	mov r15, r14
	shr r15, 8
	xor r14, r15
	and r14, QWORD PTR [r9+416]
	mov r15, r14
	ror r15, 56
	xor r14, r15
	mov r15, r14
	ror r15, 48
	xor r14, r15
	mov r15, r8
	shr r15, 16
	xor r15, r8
	and r15, QWORD PTR [r9+416]
	xor r8, r15
	ror r15, 48
	xor r8, r15
	xor r8, r14
	xor r12, QWORD PTR [r9+168]
	mov r14, r12
	shr r14, 16
	xor r14, r12
	mov r15, r14
	shr r15, 8
	xor r14, r15
	and r14, QWORD PTR [r9+416]
	mov r15, r14
	ror r15, 56
	xor r14, r15
	mov r15, r14
	ror r15, 48
	xor r14, r15
	mov r15, r12
	shr r15, 16
	xor r15, r12
	and r15, QWORD PTR [r9+416]
	xor r12, r15
	ror r15, 48
	xor r12, r15
	xor r12, r14
	xor r10, QWORD PTR [r9+176]
	mov r14, r10
	shr r14, 16
	xor r14, r10
	mov r15, r14
	shr r15, 8
	xor r14, r15
	and r14, QWORD PTR [r9+416]
	mov r15, r14
	ror r15, 56
	xor r14, r15
	mov r15, r14
	ror r15, 48
	xor r14, r15
	mov r15, r10
	shr r15, 8
	xor r15, r10
	and r15, QWORD PTR [r9+432]
	xor r10, r15
	ror r15, 56
	xor r10, r15
	mov r15, r10
	shr r15, 16
	xor r15, r10
	and r15, QWORD PTR [r9+440]
	xor r10, r15
	ror r15, 48
	xor r10, r15
	xor r10, r14
	xor r13, QWORD PTR [r9+184]
	mov r14, r13
	shr r14, 16
	xor r14, r13
	mov r15, r14
	shr r15, 8
	xor r14, r15
	and r14, QWORD PTR [r9+416]
	mov r15, r14
	ror r15, 56
	xor r14, r15
	mov r15, r14
	ror r15, 48
	xor r14, r15
	mov r15, r13
	shr r15, 8
	xor r15, r13
	and r15, QWORD PTR [r9+432]
	xor r13, r15
	ror r15, 56
	xor r13, r15
	mov r15, r13
	shr r15, 16
	xor r15, r13
	and r15, QWORD PTR [r9+440]
	xor r13, r15
	ror r15, 48
	xor r13, r15
	xor r13, r14
	mov r14, r11
	shr r14, 4
	xor r14, r8
	and r14, QWORD PTR [r9+400]
	xor r8, r14
	ror r14, 60
	xor r11, r14
	mov r14, rcx
	shr r14, 4
	xor r14, r12
	and r14, QWORD PTR [r9+400]
	xor r12, r14
	ror r14, 60
	xor rcx, r14
	mov r14, rbx
	shr r14, 4
	xor r14, r10
	and r14, QWORD PTR [r9+400]
	xor r10, r14
	ror r14, 60
	xor rbx, r14
	mov r14, rax
	shr r14, 4
	xor r14, r13
	and r14, QWORD PTR [r9+400]
	xor r13, r14
	ror r14, 60
	xor rax, r14
	mov r14, r11
	shr r14, 2
	xor r14, rbx
	and r14, QWORD PTR [r9+392]
	xor rbx, r14
	ror r14, 62
	xor r11, r14
	mov r14, rcx
	shr r14, 2
	xor r14, rax
	and r14, QWORD PTR [r9+392]
	xor rax, r14
	ror r14, 62
	xor rcx, r14
	mov r14, r8
	shr r14, 2
	xor r14, r10
	and r14, QWORD PTR [r9+392]
	xor r10, r14
	ror r14, 62
	xor r8, r14
	mov r14, r12
	shr r14, 2
	xor r14, r13
	and r14, QWORD PTR [r9+392]
	xor r13, r14
	ror r14, 62
	xor r12, r14
	mov r14, r11
	shr r14, 1
	xor r14, rcx
	and r14, QWORD PTR [r9+384]
	xor rcx, r14
	ror r14, 63
	xor r11, r14
	mov r14, rbx
	shr r14, 1
	xor r14, rax
	and r14, QWORD PTR [r9+384]
	xor rax, r14
	ror r14, 63
	xor rbx, r14
	mov r14, r8
	shr r14, 1
	xor r14, r12
	and r14, QWORD PTR [r9+384]
	xor r12, r14
	ror r14, 63
	xor r8, r14
	mov r14, r10
	shr r14, 1
	xor r14, r13
	and r14, QWORD PTR [r9+384]
	xor r13, r14
	ror r14, 63
	xor r10, r14
	xor r11, QWORD PTR [r9+448]
	mov QWORD PTR [r9+488], r11
	xor rcx, QWORD PTR [r9+448]
	mov QWORD PTR [r9+496], rcx
	xor rbx, QWORD PTR [r9+448]
	mov QWORD PTR [r9+504], rbx
	xor rax, QWORD PTR [r9+448]
	mov QWORD PTR [r9+512], rax
	xor r8, QWORD PTR [r9+448]
	mov QWORD PTR [r9+520], r8
	xor r12, QWORD PTR [r9+448]
	mov QWORD PTR [r9+528], r12
	xor r10, QWORD PTR [r9+448]
	mov QWORD PTR [r9+536], r10
	xor r13, QWORD PTR [r9+448]
	mov QWORD PTR [r9+544], r13
	ret
	.p2align 6
