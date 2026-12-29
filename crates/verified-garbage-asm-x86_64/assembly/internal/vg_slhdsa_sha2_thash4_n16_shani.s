// The functions of `src/internal/vg_slhdsa_sha2_thash4_n16_shani.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_thash4_n16_shani:
	mov QWORD PTR [r8+1344], rbx
	mov QWORD PTR [r8+1352], r12
	mov QWORD PTR [r8+1360], r13
	mov QWORD PTR [r8+1368], r14
	mov QWORD PTR [r8+1376], r15
	mov ebx, 0
	mov r12, rdi
	mov r13, rsi
	mov r14, rdx
	mov r15, rdx
	add r15, 46
	shr r15, 6
20:
	mov rax, QWORD PTR [r8+1600]
	mov QWORD PTR [r8+1280], rax
	mov rax, QWORD PTR [r8+1608]
	mov QWORD PTR [r8+1288], rax
	mov rax, QWORD PTR [r8+1616]
	mov QWORD PTR [r8+1296], rax
	mov rax, QWORD PTR [r8+1624]
	mov QWORD PTR [r8+1304], rax
	movzx eax, BYTE PTR [r12+19]
	mov BYTE PTR [r8], al
	mov rax, QWORD PTR [r12+24]
	mov QWORD PTR [r8+1], rax
	movzx eax, BYTE PTR [r12+35]
	mov BYTE PTR [r8+9], al
	mov rax, QWORD PTR [r12+36]
	mov QWORD PTR [r8+10], rax
	mov eax, DWORD PTR [r12+44]
	mov DWORD PTR [r8+18], eax
	mov rdx, r14
	sub rdx, 48
	mov ecx, 0
21:
	mov rax, QWORD PTR [r12+rcx*1+48]
	mov QWORD PTR [r8+rcx*1+22], rax
	add rcx, 8
	cmp rcx, rdx
	jne 21b
	mov eax, 128
	mov QWORD PTR [r8+rcx*1+22], rax
	add rcx, 8
	mov rdx, r15
	shl rdx, 6
	sub rdx, 30
	mov eax, 0
	cmp rcx, rdx
	jb 22f
	jmp 23f
22:
24:
	mov QWORD PTR [r8+rcx*1+22], rax
	add rcx, 8
	cmp rcx, rdx
	jb 24b
23:
	mov rax, r14
	add rax, 38
	shl rax, 3
	bswap rax
	mov rdx, r15
	shl rdx, 6
	mov QWORD PTR [r8+rdx*1-8], rax
	mov rdi, r8
	add rdi, 1280
	mov rsi, r8
	add rsi, 0
	mov rdx, r15
	mov rcx, r8
	add rcx, 1392
	call {vg_sha256_compress_shani}
	mov r8, rcx
	sub r8, 1392
	mov eax, DWORD PTR [r8+1280]
	bswap eax
	mov DWORD PTR [r12+48], eax
	mov eax, DWORD PTR [r8+1284]
	bswap eax
	mov DWORD PTR [r12+52], eax
	mov eax, DWORD PTR [r8+1288]
	bswap eax
	mov DWORD PTR [r12+56], eax
	mov eax, DWORD PTR [r8+1292]
	bswap eax
	mov DWORD PTR [r12+60], eax
	add r12, r13
	add rbx, 1
	cmp rbx, 4
	jne 20b
	mov rbx, QWORD PTR [r8+1344]
	mov r12, QWORD PTR [r8+1352]
	mov r13, QWORD PTR [r8+1360]
	mov r14, QWORD PTR [r8+1368]
	mov r15, QWORD PTR [r8+1376]
	ret
	.p2align 6
