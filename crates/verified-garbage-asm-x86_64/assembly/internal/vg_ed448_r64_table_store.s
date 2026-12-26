// The functions of `src/internal/vg_ed448_r64_table_store.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_r64_table_store:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	mov r8, QWORD PTR [rdi+64]
	mov r9, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+80]
	mov r11, QWORD PTR [rdi+88]
	mov r12, QWORD PTR [rdi+96]
	mov r13, QWORD PTR [rdi+104]
	mov r14, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+rdx*1+4096], r8
	mov QWORD PTR [rdi+rdx*1+4104], r9
	mov QWORD PTR [rdi+rdx*1+4112], r10
	mov QWORD PTR [rdi+rdx*1+4120], r11
	mov QWORD PTR [rdi+rdx*1+4128], r12
	mov QWORD PTR [rdi+rdx*1+4136], r13
	mov QWORD PTR [rdi+rdx*1+4144], r14
	mov r8, QWORD PTR [rdi+128]
	mov r9, QWORD PTR [rdi+136]
	mov r10, QWORD PTR [rdi+144]
	mov r11, QWORD PTR [rdi+152]
	mov r12, QWORD PTR [rdi+160]
	mov r13, QWORD PTR [rdi+168]
	mov r14, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+rdx*1+4160], r8
	mov QWORD PTR [rdi+rdx*1+4168], r9
	mov QWORD PTR [rdi+rdx*1+4176], r10
	mov QWORD PTR [rdi+rdx*1+4184], r11
	mov QWORD PTR [rdi+rdx*1+4192], r12
	mov QWORD PTR [rdi+rdx*1+4200], r13
	mov QWORD PTR [rdi+rdx*1+4208], r14
	mov r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+216]
	mov r12, QWORD PTR [rdi+224]
	mov r13, QWORD PTR [rdi+232]
	mov r14, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+rdx*1+4224], r8
	mov QWORD PTR [rdi+rdx*1+4232], r9
	mov QWORD PTR [rdi+rdx*1+4240], r10
	mov QWORD PTR [rdi+rdx*1+4248], r11
	mov QWORD PTR [rdi+rdx*1+4256], r12
	mov QWORD PTR [rdi+rdx*1+4264], r13
	mov QWORD PTR [rdi+rdx*1+4272], r14
	ret
	.cfi_endproc
	.p2align 6
