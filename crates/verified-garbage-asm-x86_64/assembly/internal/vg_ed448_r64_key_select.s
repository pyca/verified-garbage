// The functions of `src/internal/vg_ed448_r64_key_select.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_r64_key_select:
	mov eax, 256
	sub rax, r15
	cmp r15, 128
	cmovae r15, rax
	mov rax, r15
	mov edx, 192
	mul rdx
	mov r15, rax
	mov r8, QWORD PTR [rdi+r15*1+4096]
	mov r9, QWORD PTR [rdi+r15*1+4104]
	mov r10, QWORD PTR [rdi+r15*1+4112]
	mov r11, QWORD PTR [rdi+r15*1+4120]
	mov r12, QWORD PTR [rdi+r15*1+4128]
	mov r13, QWORD PTR [rdi+r15*1+4136]
	mov r14, QWORD PTR [rdi+r15*1+4144]
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	mov r8, QWORD PTR [rdi+r15*1+4160]
	mov r9, QWORD PTR [rdi+r15*1+4168]
	mov r10, QWORD PTR [rdi+r15*1+4176]
	mov r11, QWORD PTR [rdi+r15*1+4184]
	mov r12, QWORD PTR [rdi+r15*1+4192]
	mov r13, QWORD PTR [rdi+r15*1+4200]
	mov r14, QWORD PTR [rdi+r15*1+4208]
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r14
	mov r8, QWORD PTR [rdi+r15*1+4224]
	mov r9, QWORD PTR [rdi+r15*1+4232]
	mov r10, QWORD PTR [rdi+r15*1+4240]
	mov r11, QWORD PTR [rdi+r15*1+4248]
	mov r12, QWORD PTR [rdi+r15*1+4256]
	mov r13, QWORD PTR [rdi+r15*1+4264]
	mov r14, QWORD PTR [rdi+r15*1+4272]
	mov QWORD PTR [rdi+704], r8
	mov QWORD PTR [rdi+712], r9
	mov QWORD PTR [rdi+720], r10
	mov QWORD PTR [rdi+728], r11
	mov QWORD PTR [rdi+736], r12
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	ret
	.p2align 6
