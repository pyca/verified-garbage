// The functions of `src/internal/vg_brainpoolp512r1_sub_at.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_sub_at:
	mov r8d, esi
	mov r8, QWORD PTR [rdi+r8*1]
	mov r9d, esi
	mov r9, QWORD PTR [rdi+r9*1+8]
	mov r10d, esi
	mov r10, QWORD PTR [rdi+r10*1+16]
	mov r11d, esi
	mov r11, QWORD PTR [rdi+r11*1+24]
	mov r12d, esi
	mov r12, QWORD PTR [rdi+r12*1+32]
	mov r13d, esi
	mov r13, QWORD PTR [rdi+r13*1+40]
	mov r14d, esi
	mov r14, QWORD PTR [rdi+r14*1+48]
	mov r15d, esi
	mov r15, QWORD PTR [rdi+r15*1+56]
	sub r8, QWORD PTR [rdi+rdx*1]
	sbb r9, QWORD PTR [rdi+rdx*1+8]
	sbb r10, QWORD PTR [rdi+rdx*1+16]
	sbb r11, QWORD PTR [rdi+rdx*1+24]
	sbb r12, QWORD PTR [rdi+rdx*1+32]
	sbb r13, QWORD PTR [rdi+rdx*1+40]
	sbb r14, QWORD PTR [rdi+rdx*1+48]
	sbb r15, QWORD PTR [rdi+rdx*1+56]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+192], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+200], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+208], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+216], rdx
	mov rdx, QWORD PTR [rdi+96]
	and rdx, rax
	mov QWORD PTR [rdi+224], rdx
	mov rdx, QWORD PTR [rdi+104]
	and rdx, rax
	mov QWORD PTR [rdi+232], rdx
	mov rdx, QWORD PTR [rdi+112]
	and rdx, rax
	mov QWORD PTR [rdi+240], rdx
	mov rdx, QWORD PTR [rdi+120]
	and rdx, rax
	mov QWORD PTR [rdi+248], rdx
	add r8, QWORD PTR [rdi+192]
	adc r9, QWORD PTR [rdi+200]
	adc r10, QWORD PTR [rdi+208]
	adc r11, QWORD PTR [rdi+216]
	adc r12, QWORD PTR [rdi+224]
	adc r13, QWORD PTR [rdi+232]
	adc r14, QWORD PTR [rdi+240]
	adc r15, QWORD PTR [rdi+248]
	bswap rsi
	mov esi, esi
	mov QWORD PTR [rdi+rsi*1], r8
	mov QWORD PTR [rdi+rsi*1+8], r9
	mov QWORD PTR [rdi+rsi*1+16], r10
	mov QWORD PTR [rdi+rsi*1+24], r11
	mov QWORD PTR [rdi+rsi*1+32], r12
	mov QWORD PTR [rdi+rsi*1+40], r13
	mov QWORD PTR [rdi+rsi*1+48], r14
	mov QWORD PTR [rdi+rsi*1+56], r15
	ret
	.p2align 6
