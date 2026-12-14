// The functions of `src/internal/vg_sm4_sbox.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_sbox:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov r14, -1
	mov QWORD PTR [r9], r14
	mov r14, r10
	xor r14, rcx
	mov r15, rbp
	xor r15, rax
	mov QWORD PTR [r9+8], rax
	mov rax, rbx
	xor rax, r15
	mov QWORD PTR [r9+16], r15
	mov r15, r13
	xor r15, r14
	mov QWORD PTR [r9+24], rbx
	mov rbx, r11
	xor rbx, rax
	mov QWORD PTR [r9+32], rax
	mov rax, r12
	xor rax, rcx
	xor r10, r13
	mov QWORD PTR [r9+40], rcx
	mov rcx, r11
	xor rcx, r15
	mov QWORD PTR [r9+48], rax
	mov rax, r12
	xor rax, rcx
	mov QWORD PTR [r9+56], rax
	mov rax, r13
	xor rax, rbp
	mov QWORD PTR [r9+64], r13
	mov r13, r12
	xor r13, r10
	mov QWORD PTR [r9+72], r10
	mov r10, r11
	xor r10, r14
	xor rcx, QWORD PTR [r9+24]
	xor rcx, QWORD PTR [r9]
	mov QWORD PTR [r9+80], rcx
	mov rcx, QWORD PTR [r9+16]
	xor rcx, r15
	mov QWORD PTR [r9+88], r11
	mov r11, QWORD PTR [r9+8]
	xor r11, r13
	xor r13, rbx
	mov QWORD PTR [r9+96], r13
	mov r13, QWORD PTR [r9+24]
	xor r13, QWORD PTR [r9+48]
	xor r12, rcx
	mov rcx, QWORD PTR [r9+8]
	xor rcx, r15
	xor rcx, QWORD PTR [r9]
	mov QWORD PTR [r9+8], r15
	mov r15, QWORD PTR [r9+24]
	xor r15, rax
	xor rbp, r10
	xor rbp, QWORD PTR [r9]
	mov QWORD PTR [r9+104], rcx
	mov rcx, QWORD PTR [r9+32]
	xor rcx, QWORD PTR [r9+72]
	mov QWORD PTR [r9+72], rcx
	mov rcx, r14
	xor rcx, rbx
	mov QWORD PTR [r9+112], rcx
	mov rcx, rbx
	xor rcx, QWORD PTR [r9+48]
	mov QWORD PTR [r9+120], rcx
	mov rcx, QWORD PTR [r9+64]
	xor rcx, QWORD PTR [r9+40]
	xor rcx, QWORD PTR [r9]
	xor r11, QWORD PTR [r9+24]
	xor r11, QWORD PTR [r9]
	xor r10, QWORD PTR [r9+16]
	xor rax, QWORD PTR [r9+88]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r9+88], r11
	mov r11, QWORD PTR [r9+24]
	xor r11, QWORD PTR [r9+56]
	xor r14, QWORD PTR [r9+32]
	xor r14, QWORD PTR [r9]
	mov QWORD PTR [r9+16], rcx
	mov rcx, QWORD PTR [r9+64]
	xor rcx, QWORD PTR [r9+32]
	xor rcx, QWORD PTR [r9]
	mov QWORD PTR [r9+32], rcx
	mov rcx, r11
	and rcx, QWORD PTR [r9+80]
	mov QWORD PTR [r9+64], r11
	mov r11, rbx
	and r11, rbp
	xor r11, rcx
	mov QWORD PTR [r9+40], rbx
	mov rbx, r12
	and rbx, r15
	xor rbx, rcx
	mov rcx, QWORD PTR [r9+24]
	and rcx, r10
	mov QWORD PTR [r9+128], r12
	mov r12, QWORD PTR [r9+48]
	and r12, rax
	xor r12, rcx
	mov QWORD PTR [r9+136], rax
	mov rax, r13
	and rax, QWORD PTR [r9+104]
	xor rax, rcx
	mov rcx, QWORD PTR [r9+72]
	and rcx, r14
	mov QWORD PTR [r9+144], r13
	mov r13, QWORD PTR [r9+56]
	and r13, QWORD PTR [r9+32]
	xor r13, rcx
	mov QWORD PTR [r9+152], r14
	mov r14, QWORD PTR [r9+120]
	and r14, QWORD PTR [r9+8]
	xor r14, rcx
	xor r11, r13
	xor rbx, r14
	xor r12, r13
	xor rax, r14
	xor r11, QWORD PTR [r9+16]
	xor rbx, QWORD PTR [r9+96]
	xor r12, QWORD PTR [r9+112]
	xor rax, QWORD PTR [r9+88]
	mov r14, r11
	xor r14, rbx
	and r11, r12
	mov r13, rax
	xor r13, r11
	mov rcx, r14
	and rcx, r13
	xor rcx, rbx
	mov QWORD PTR [r9+88], r10
	mov r10, r12
	xor r10, rax
	xor rbx, r11
	and rbx, r10
	xor rbx, rax
	xor r12, rbx
	mov r10, r13
	xor r10, rbx
	and rax, r10
	xor r12, rax
	xor r13, rax
	and r13, rcx
	xor r14, r13
	mov r13, r14
	xor r13, r12
	mov rax, rcx
	xor rax, rbx
	mov r10, rcx
	xor r10, r14
	mov r11, rbx
	xor r11, r12
	mov QWORD PTR [r9+112], rcx
	mov rcx, rax
	xor rcx, r13
	mov QWORD PTR [r9+96], r13
	mov r13, r11
	and r13, QWORD PTR [r9+80]
	and rbp, r12
	and r15, rbx
	mov QWORD PTR [r9+80], r15
	mov r15, r10
	and r15, QWORD PTR [r9+88]
	mov QWORD PTR [r9+88], r15
	mov r15, r14
	and r15, QWORD PTR [r9+136]
	mov QWORD PTR [r9+136], r15
	mov r15, QWORD PTR [r9+112]
	and r15, QWORD PTR [r9+104]
	mov QWORD PTR [r9+104], rbp
	mov rbp, rax
	and rbp, QWORD PTR [r9+152]
	mov QWORD PTR [r9+152], r15
	mov r15, rcx
	and r15, QWORD PTR [r9+32]
	mov QWORD PTR [r9+32], r15
	mov r15, QWORD PTR [r9+96]
	and r15, QWORD PTR [r9+8]
	and r11, QWORD PTR [r9+64]
	and r12, QWORD PTR [r9+40]
	and rbx, QWORD PTR [r9+128]
	and r10, QWORD PTR [r9+24]
	and r14, QWORD PTR [r9+48]
	mov QWORD PTR [r9+48], r10
	mov r10, QWORD PTR [r9+112]
	and r10, QWORD PTR [r9+144]
	and rax, QWORD PTR [r9+72]
	and rcx, QWORD PTR [r9+56]
	mov QWORD PTR [r9+56], rcx
	mov rcx, QWORD PTR [r9+96]
	and rcx, QWORD PTR [r9+120]
	xor r11, rax
	xor rbp, r12
	mov QWORD PTR [r9+120], r12
	mov r12, r13
	xor r12, QWORD PTR [r9+152]
	mov QWORD PTR [r9+152], r13
	mov r13, r14
	xor r13, rbp
	xor r10, r13
	xor r15, QWORD PTR [r9+104]
	mov r13, QWORD PTR [r9+32]
	xor r13, r10
	xor rcx, r11
	mov QWORD PTR [r9+96], r10
	mov r10, QWORD PTR [r9+136]
	xor r10, r12
	mov QWORD PTR [r9+72], rbp
	mov rbp, r13
	xor rbp, rcx
	mov QWORD PTR [r9+144], rbp
	mov rbp, rbx
	xor rbp, r10
	mov QWORD PTR [r9+112], r13
	mov r13, QWORD PTR [r9+56]
	xor r13, r15
	xor r11, r13
	xor r12, QWORD PTR [r9+88]
	xor r12, r11
	xor rbx, rcx
	xor r14, QWORD PTR [r9+56]
	xor rax, QWORD PTR [r9+48]
	xor r10, QWORD PTR [r9+72]
	xor r15, rbp
	xor r15, QWORD PTR [r9+96]
	xor r15, QWORD PTR [r9]
	xor r12, QWORD PTR [r9+120]
	mov rcx, QWORD PTR [r9+80]
	xor rcx, QWORD PTR [r9+112]
	xor r12, QWORD PTR [r9+32]
	xor r12, QWORD PTR [r9]
	xor r14, rax
	xor r14, QWORD PTR [r9]
	mov rax, QWORD PTR [r9+152]
	xor rax, QWORD PTR [r9+104]
	mov r13, QWORD PTR [r9+88]
	xor r13, QWORD PTR [r9+144]
	xor rax, QWORD PTR [r9+144]
	xor rbp, rcx
	xor rbp, QWORD PTR [r9]
	xor r13, QWORD PTR [r9+136]
	xor r11, r10
	xor r11, QWORD PTR [r9]
	mov QWORD PTR [r9+136], r13
	mov r13, r14
	mov QWORD PTR [r9+144], r12
	mov r12, rbp
	mov QWORD PTR [r9+88], r11
	mov r11, rax
	mov r10, QWORD PTR [r9+88]
	mov rbp, rbx
	mov rcx, QWORD PTR [r9+136]
	mov rbx, r15
	mov rax, QWORD PTR [r9+144]
	ret
	.cfi_endproc
	.p2align 6
