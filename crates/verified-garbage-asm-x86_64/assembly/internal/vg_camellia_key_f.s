// The functions of `src/internal/vg_camellia_key_f.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_key_f:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r15, r13
	mov r14, r13
	xor r14, r12
	and r14, QWORD PTR [r9+400]
	xor r13, r14
	mov r14, r12
	xor r14, r11
	and r14, QWORD PTR [r9+400]
	xor r12, r14
	mov r14, r11
	xor r14, r10
	and r14, QWORD PTR [r9+400]
	xor r11, r14
	mov r14, r10
	xor r14, r8
	and r14, QWORD PTR [r9+400]
	xor r10, r14
	mov r14, r8
	xor r14, rcx
	and r14, QWORD PTR [r9+400]
	xor r8, r14
	mov r14, rcx
	xor r14, rbx
	and r14, QWORD PTR [r9+400]
	xor rcx, r14
	mov r14, rbx
	xor r14, rax
	and r14, QWORD PTR [r9+400]
	xor rbx, r14
	mov r14, rax
	xor r14, r15
	and r14, QWORD PTR [r9+400]
	xor rax, r14
	mov r14, -1
	mov QWORD PTR [r9], r14
	mov r14, r13
	xor r14, rbx
	mov r15, r11
	xor r15, r8
	mov QWORD PTR [r9+8], r11
	mov r11, rcx
	xor r11, r14
	mov QWORD PTR [r9+16], r14
	mov r14, r12
	xor r14, rax
	mov QWORD PTR [r9+24], r8
	mov r8, rax
	xor r8, r15
	mov QWORD PTR [r9+32], r8
	mov r8, r10
	xor r8, rbx
	mov QWORD PTR [r9+40], r8
	mov r8, r10
	xor r8, r11
	mov QWORD PTR [r9+48], r8
	mov r8, r12
	xor r8, r15
	mov QWORD PTR [r9+56], r15
	mov r15, rcx
	xor r15, r14
	mov QWORD PTR [r9+64], r15
	mov r15, r11
	xor r15, r14
	mov QWORD PTR [r9+72], r15
	mov r15, r13
	xor r15, r12
	mov QWORD PTR [r9+80], r8
	mov r8, r13
	xor r8, r14
	xor r8, QWORD PTR [r9]
	mov QWORD PTR [r9+88], r8
	mov r8, r12
	xor r8, QWORD PTR [r9+24]
	mov QWORD PTR [r9+96], r13
	mov r13, QWORD PTR [r9+8]
	xor r13, rbx
	mov QWORD PTR [r9+104], r12
	mov r12, QWORD PTR [r9+8]
	xor r12, rax
	mov QWORD PTR [r9+112], r13
	mov r13, QWORD PTR [r9+8]
	xor r13, r11
	xor r14, r10
	xor r10, r15
	xor rax, QWORD PTR [r9+24]
	xor rax, QWORD PTR [r9]
	mov r15, rcx
	xor r15, QWORD PTR [r9+32]
	xor rcx, QWORD PTR [r9+40]
	xor rcx, QWORD PTR [r9]
	mov QWORD PTR [r9+24], r14
	mov r14, rbx
	xor r14, QWORD PTR [r9+80]
	xor r14, QWORD PTR [r9]
	mov QWORD PTR [r9+8], r14
	mov r14, QWORD PTR [r9+16]
	xor r14, QWORD PTR [r9+32]
	mov QWORD PTR [r9+120], r14
	mov r14, QWORD PTR [r9+16]
	xor r14, QWORD PTR [r9+80]
	mov QWORD PTR [r9+80], rax
	mov rax, QWORD PTR [r9+56]
	xor rax, QWORD PTR [r9+40]
	mov QWORD PTR [r9+16], r14
	mov r14, QWORD PTR [r9+56]
	xor r14, QWORD PTR [r9+48]
	mov QWORD PTR [r9+128], r14
	mov r14, QWORD PTR [r9+56]
	xor r14, QWORD PTR [r9+72]
	mov QWORD PTR [r9+56], r14
	mov r14, r11
	xor r14, QWORD PTR [r9+32]
	xor r14, QWORD PTR [r9]
	xor r11, r8
	xor r11, QWORD PTR [r9]
	mov r8, QWORD PTR [r9+32]
	xor r8, QWORD PTR [r9+40]
	xor r8, QWORD PTR [r9]
	xor r12, QWORD PTR [r9+48]
	xor r12, QWORD PTR [r9]
	mov QWORD PTR [r9+40], r11
	mov r11, QWORD PTR [r9+64]
	xor r11, QWORD PTR [r9+112]
	xor r11, QWORD PTR [r9]
	xor rax, QWORD PTR [r9+64]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r9+64], rax
	mov rax, QWORD PTR [r9+96]
	xor rax, QWORD PTR [r9+104]
	xor rax, QWORD PTR [r9]
	xor rax, QWORD PTR [r9+104]
	xor rbx, QWORD PTR [r9+96]
	xor rbx, QWORD PTR [r9]
	mov QWORD PTR [r9+96], rbx
	mov rbx, rcx
	and rbx, r10
	mov QWORD PTR [r9+104], rcx
	mov rcx, rax
	and rcx, r11
	xor rcx, rbx
	mov QWORD PTR [r9+112], rax
	mov rax, QWORD PTR [r9+48]
	and rax, r12
	xor rax, rbx
	mov rbx, r15
	and rbx, r14
	mov QWORD PTR [r9+32], r15
	mov r15, QWORD PTR [r9+16]
	and r15, r13
	xor r15, rbx
	mov QWORD PTR [r9+136], r13
	mov r13, QWORD PTR [r9+72]
	and r13, QWORD PTR [r9+80]
	xor r13, rbx
	mov rbx, QWORD PTR [r9+24]
	and rbx, QWORD PTR [r9+128]
	mov QWORD PTR [r9+144], r14
	mov r14, r8
	and r14, QWORD PTR [r9+64]
	xor r14, rbx
	mov QWORD PTR [r9+152], r8
	mov r8, QWORD PTR [r9+8]
	and r8, QWORD PTR [r9+88]
	xor r8, rbx
	xor rcx, r14
	xor rax, r8
	xor r15, r14
	xor r13, r8
	xor rcx, QWORD PTR [r9+56]
	xor rax, QWORD PTR [r9+120]
	xor r15, QWORD PTR [r9+96]
	xor r13, QWORD PTR [r9+40]
	mov r8, rcx
	xor r8, rax
	and rcx, r15
	mov r14, r13
	xor r14, rcx
	mov rbx, r8
	and rbx, r14
	xor rbx, rax
	mov QWORD PTR [r9+40], r12
	mov r12, r15
	xor r12, r13
	xor rax, rcx
	and rax, r12
	xor rax, r13
	xor r15, rax
	mov r12, r14
	xor r12, rax
	and r13, r12
	xor r15, r13
	xor r14, r13
	and r14, rbx
	xor r8, r14
	mov r14, r8
	xor r14, r15
	mov r13, rbx
	xor r13, rax
	mov r12, rbx
	xor r12, r8
	mov rcx, rax
	xor rcx, r15
	mov QWORD PTR [r9+96], rbx
	mov rbx, r13
	xor rbx, r14
	and r10, rcx
	and r11, r15
	mov QWORD PTR [r9+120], r10
	mov r10, rax
	and r10, QWORD PTR [r9+40]
	mov QWORD PTR [r9+40], r10
	mov r10, r12
	and r10, QWORD PTR [r9+144]
	mov QWORD PTR [r9+144], r10
	mov r10, r8
	and r10, QWORD PTR [r9+136]
	mov QWORD PTR [r9+136], r10
	mov r10, QWORD PTR [r9+96]
	and r10, QWORD PTR [r9+80]
	mov QWORD PTR [r9+80], r10
	mov r10, r13
	and r10, QWORD PTR [r9+128]
	mov QWORD PTR [r9+128], r10
	mov r10, rbx
	and r10, QWORD PTR [r9+64]
	mov QWORD PTR [r9+64], r10
	mov r10, r14
	and r10, QWORD PTR [r9+88]
	and rcx, QWORD PTR [r9+104]
	and r15, QWORD PTR [r9+112]
	and rax, QWORD PTR [r9+48]
	and r12, QWORD PTR [r9+32]
	and r8, QWORD PTR [r9+16]
	mov QWORD PTR [r9+16], r8
	mov r8, QWORD PTR [r9+96]
	and r8, QWORD PTR [r9+72]
	and r13, QWORD PTR [r9+24]
	and rbx, QWORD PTR [r9+152]
	and r14, QWORD PTR [r9+8]
	mov QWORD PTR [r9+8], r15
	mov r15, r11
	xor r15, QWORD PTR [r9+64]
	mov QWORD PTR [r9+64], r11
	mov r11, QWORD PTR [r9+144]
	xor r11, QWORD PTR [r9+80]
	mov QWORD PTR [r9+144], rcx
	mov rcx, QWORD PTR [r9+128]
	xor rcx, r10
	mov QWORD PTR [r9+152], r10
	mov r10, QWORD PTR [r9+120]
	xor r10, rbx
	xor rax, r15
	mov QWORD PTR [r9+24], r15
	mov r15, r12
	xor r15, r11
	mov QWORD PTR [r9+72], r11
	mov r11, r13
	xor r11, rcx
	xor r8, QWORD PTR [r9+40]
	mov QWORD PTR [r9+96], r8
	mov r8, QWORD PTR [r9+128]
	xor r8, r14
	mov QWORD PTR [r9+128], rcx
	mov rcx, QWORD PTR [r9+152]
	xor rcx, QWORD PTR [r9+144]
	mov QWORD PTR [r9+152], rcx
	mov rcx, QWORD PTR [r9+144]
	xor rcx, QWORD PTR [r9+8]
	mov QWORD PTR [r9+144], rcx
	mov rcx, QWORD PTR [r9+16]
	xor rcx, r15
	xor rbx, r11
	mov QWORD PTR [r9+16], rbx
	mov rbx, r10
	xor rbx, rax
	mov QWORD PTR [r9+32], rbx
	mov rbx, QWORD PTR [r9+120]
	xor rbx, QWORD PTR [r9+40]
	mov QWORD PTR [r9+40], rcx
	mov rcx, QWORD PTR [r9+64]
	xor rcx, QWORD PTR [r9+136]
	xor r10, QWORD PTR [r9+80]
	mov QWORD PTR [r9+80], r10
	mov r10, QWORD PTR [r9+8]
	xor r10, r8
	xor r12, rax
	xor r13, QWORD PTR [r9+24]
	xor r14, QWORD PTR [r9+152]
	mov rax, QWORD PTR [r9+72]
	xor rax, QWORD PTR [r9+144]
	xor rbx, QWORD PTR [r9+128]
	xor r15, QWORD PTR [r9+96]
	xor r11, QWORD PTR [r9+144]
	mov QWORD PTR [r9+144], rbx
	mov rbx, QWORD PTR [r9+96]
	xor rbx, QWORD PTR [r9+152]
	xor r8, r13
	mov r13, QWORD PTR [r9+40]
	xor r13, QWORD PTR [r9+16]
	mov QWORD PTR [r9+152], r13
	mov r13, QWORD PTR [r9+40]
	xor r13, QWORD PTR [r9+32]
	xor rax, QWORD PTR [r9+16]
	xor rax, QWORD PTR [r9]
	xor r10, QWORD PTR [r9+32]
	xor r10, QWORD PTR [r9]
	xor rcx, QWORD PTR [r9+80]
	xor r12, rbx
	xor r12, QWORD PTR [r9]
	xor r14, r13
	xor r14, QWORD PTR [r9]
	xor r15, r8
	xor r11, rcx
	xor r11, QWORD PTR [r9]
	mov r13, r15
	mov QWORD PTR [r9+80], r12
	mov r12, r11
	mov r11, rax
	mov QWORD PTR [r9+32], r10
	mov r10, QWORD PTR [r9+144]
	mov r8, QWORD PTR [r9+80]
	mov rcx, QWORD PTR [r9+32]
	mov rbx, r14
	mov rax, QWORD PTR [r9+152]
	mov r15, r13
	mov r14, r13
	xor r14, r12
	and r14, QWORD PTR [r9+408]
	xor r13, r14
	mov r14, r12
	xor r14, r11
	and r14, QWORD PTR [r9+408]
	xor r12, r14
	mov r14, r11
	xor r14, r10
	and r14, QWORD PTR [r9+408]
	xor r11, r14
	mov r14, r10
	xor r14, r8
	and r14, QWORD PTR [r9+408]
	xor r10, r14
	mov r14, r8
	xor r14, rcx
	and r14, QWORD PTR [r9+408]
	xor r8, r14
	mov r14, rcx
	xor r14, rbx
	and r14, QWORD PTR [r9+408]
	xor rcx, r14
	mov r14, rbx
	xor r14, rax
	and r14, QWORD PTR [r9+408]
	xor rbx, r14
	mov r14, rax
	xor r14, r15
	and r14, QWORD PTR [r9+408]
	xor rax, r14
	mov r15, rax
	mov r14, rax
	xor r14, rbx
	and r14, QWORD PTR [r9+416]
	xor rax, r14
	mov r14, rbx
	xor r14, rcx
	and r14, QWORD PTR [r9+416]
	xor rbx, r14
	mov r14, rcx
	xor r14, r8
	and r14, QWORD PTR [r9+416]
	xor rcx, r14
	mov r14, r8
	xor r14, r10
	and r14, QWORD PTR [r9+416]
	xor r8, r14
	mov r14, r10
	xor r14, r11
	and r14, QWORD PTR [r9+416]
	xor r10, r14
	mov r14, r11
	xor r14, r12
	and r14, QWORD PTR [r9+416]
	xor r11, r14
	mov r14, r12
	xor r14, r13
	and r14, QWORD PTR [r9+416]
	xor r12, r14
	mov r14, r13
	xor r14, r15
	and r14, QWORD PTR [r9+416]
	xor r13, r14
	mov r14, rax
	ror r14, 8
	and r14, QWORD PTR [r9+384]
	xor rax, r14
	mov r14, rax
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor rax, r14
	mov r14, rax
	ror r14, 56
	and r14, QWORD PTR [r9+392]
	xor rax, r14
	mov r14, rax
	ror r14, 8
	and r14, QWORD PTR [r9+392]
	xor rax, r14
	mov r14, rax
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor rax, r14
	mov r14, rbx
	ror r14, 8
	and r14, QWORD PTR [r9+384]
	xor rbx, r14
	mov r14, rbx
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor rbx, r14
	mov r14, rbx
	ror r14, 56
	and r14, QWORD PTR [r9+392]
	xor rbx, r14
	mov r14, rbx
	ror r14, 8
	and r14, QWORD PTR [r9+392]
	xor rbx, r14
	mov r14, rbx
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor rbx, r14
	mov r14, rcx
	ror r14, 8
	and r14, QWORD PTR [r9+384]
	xor rcx, r14
	mov r14, rcx
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor rcx, r14
	mov r14, rcx
	ror r14, 56
	and r14, QWORD PTR [r9+392]
	xor rcx, r14
	mov r14, rcx
	ror r14, 8
	and r14, QWORD PTR [r9+392]
	xor rcx, r14
	mov r14, rcx
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor rcx, r14
	mov r14, r8
	ror r14, 8
	and r14, QWORD PTR [r9+384]
	xor r8, r14
	mov r14, r8
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor r8, r14
	mov r14, r8
	ror r14, 56
	and r14, QWORD PTR [r9+392]
	xor r8, r14
	mov r14, r8
	ror r14, 8
	and r14, QWORD PTR [r9+392]
	xor r8, r14
	mov r14, r8
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor r8, r14
	mov r14, r10
	ror r14, 8
	and r14, QWORD PTR [r9+384]
	xor r10, r14
	mov r14, r10
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor r10, r14
	mov r14, r10
	ror r14, 56
	and r14, QWORD PTR [r9+392]
	xor r10, r14
	mov r14, r10
	ror r14, 8
	and r14, QWORD PTR [r9+392]
	xor r10, r14
	mov r14, r10
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor r10, r14
	mov r14, r11
	ror r14, 8
	and r14, QWORD PTR [r9+384]
	xor r11, r14
	mov r14, r11
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor r11, r14
	mov r14, r11
	ror r14, 56
	and r14, QWORD PTR [r9+392]
	xor r11, r14
	mov r14, r11
	ror r14, 8
	and r14, QWORD PTR [r9+392]
	xor r11, r14
	mov r14, r11
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor r11, r14
	mov r14, r12
	ror r14, 8
	and r14, QWORD PTR [r9+384]
	xor r12, r14
	mov r14, r12
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor r12, r14
	mov r14, r12
	ror r14, 56
	and r14, QWORD PTR [r9+392]
	xor r12, r14
	mov r14, r12
	ror r14, 8
	and r14, QWORD PTR [r9+392]
	xor r12, r14
	mov r14, r12
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor r12, r14
	mov r14, r13
	ror r14, 8
	and r14, QWORD PTR [r9+384]
	xor r13, r14
	mov r14, r13
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor r13, r14
	mov r14, r13
	ror r14, 56
	and r14, QWORD PTR [r9+392]
	xor r13, r14
	mov r14, r13
	ror r14, 8
	and r14, QWORD PTR [r9+392]
	xor r13, r14
	mov r14, r13
	ror r14, 40
	and r14, QWORD PTR [r9+384]
	xor r13, r14
	ret
	.cfi_endproc
	.p2align 6
