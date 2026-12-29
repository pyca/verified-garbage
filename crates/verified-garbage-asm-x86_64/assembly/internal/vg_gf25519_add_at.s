// The functions of `src/internal/vg_gf25519_add_at.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf25519_add_at:
	mov r8d, edx
	mov r8, QWORD PTR [rdi+r8*1]
	add r8, QWORD PTR [rdi+rcx*1]
	mov r9d, edx
	mov r9, QWORD PTR [rdi+r9*1+8]
	adc r9, QWORD PTR [rdi+rcx*1+8]
	mov r10d, edx
	mov r10, QWORD PTR [rdi+r10*1+16]
	adc r10, QWORD PTR [rdi+rcx*1+16]
	mov r11d, edx
	mov r11, QWORD PTR [rdi+r11*1+24]
	adc r11, QWORD PTR [rdi+rcx*1+24]
	sbb rax, rax
	and rax, 38
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	sbb rax, rax
	and rax, 38
	add r8, rax
	bswap rdx
	mov edx, edx
	mov QWORD PTR [rdi+rdx*1], r8
	mov QWORD PTR [rdi+rdx*1+8], r9
	mov QWORD PTR [rdi+rdx*1+16], r10
	mov QWORD PTR [rdi+rdx*1+24], r11
	ret
	.p2align 6
