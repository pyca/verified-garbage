// The functions of `src/internal/vg_seed_decrypt_blocks.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_decrypt_blocks:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov r9, rcx
	mov QWORD PTR [r9+1000], rbx
	mov QWORD PTR [r9+1008], rbp
	mov QWORD PTR [r9+1016], r12
	mov QWORD PTR [r9+1024], r13
	mov QWORD PTR [r9+1032], r14
	mov QWORD PTR [r9+1040], r15
	movabs r14, 6148914691236517205
	mov QWORD PTR [r9+384], r14
	movabs r14, 3689348814741910323
	mov QWORD PTR [r9+392], r14
	movabs r14, 1085102592571150095
	mov QWORD PTR [r9+400], r14
	movabs r14, -71777214294589696
	mov QWORD PTR [r9+408], r14
	movabs r14, 1095216660735
	mov QWORD PTR [r9+416], r14
	movabs r14, 280375465148160
	mov QWORD PTR [r9+424], r14
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+432], r14
	movabs r14, 281470681808895
	mov QWORD PTR [r9+440], r14
	movabs r14, -1789082251201616085
	mov QWORD PTR [r9+448], r14
	add rdi, 120
	cmp rdx, 0
	je 20f
21:
	mov rcx, rdx
	cmp rcx, 16
	jb 22f
	mov rcx, 16
22:
	mov r10, rsi
	mov rbx, r9
23:
	mov eax, DWORD PTR [r10]
	bswap eax
	mov DWORD PTR [rbx+744], eax
	mov eax, DWORD PTR [r10+4]
	bswap eax
	mov DWORD PTR [rbx+808], eax
	mov eax, DWORD PTR [r10+8]
	bswap eax
	mov DWORD PTR [rbx+872], eax
	mov eax, DWORD PTR [r10+12]
	bswap eax
	mov DWORD PTR [rbx+936], eax
	add r10, 16
	add rbx, 4
	sub rcx, 1
	jne 23b
	mov r8, 16
24:
	mov r11d, DWORD PTR [rdi]
	mov r12d, DWORD PTR [rdi+4]
	call {vg_seed_round}
	add rdi, -8
	sub r8, 1
	jne 24b
	sub rdi, -128
	mov rcx, rdx
	cmp rcx, 16
	jb 25f
	mov rcx, 16
25:
	mov r10, rsi
	mov rbx, r9
26:
	mov eax, DWORD PTR [rbx+872]
	bswap eax
	mov DWORD PTR [r10], eax
	mov eax, DWORD PTR [rbx+936]
	bswap eax
	mov DWORD PTR [r10+4], eax
	mov eax, DWORD PTR [rbx+744]
	bswap eax
	mov DWORD PTR [r10+8], eax
	mov eax, DWORD PTR [rbx+808]
	bswap eax
	mov DWORD PTR [r10+12], eax
	add r10, 16
	add rbx, 4
	sub rcx, 1
	jne 26b
	mov rcx, rdx
	cmp rcx, 16
	jb 27f
	mov rcx, 16
27:
	mov rsi, r10
	sub rdx, rcx
	jne 21b
20:
	mov rbx, QWORD PTR [r9+1000]
	mov rbp, QWORD PTR [r9+1008]
	mov r12, QWORD PTR [r9+1016]
	mov r13, QWORD PTR [r9+1024]
	mov r14, QWORD PTR [r9+1032]
	mov r15, QWORD PTR [r9+1040]
	ret
	.cfi_endproc
	.p2align 6
