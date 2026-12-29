// The functions of `src/internal/vg_slhdsa_xmsspk_256s_s104.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_xmsspk_256s_s104:
	mov QWORD PTR [rdi+2528], rbx
	mov QWORD PTR [rdi+2536], r12
	mov QWORD PTR [rdi+2544], r13
	mov QWORD PTR [rdi+2552], r14
	mov QWORD PTR [rdi+2560], r15
	mov rbx, rdi
	mov r12, rsi
	mov r13, rdx
	mov r15, rdi
	add r15, 30496
	mov r14, r15
	mov r10d, 0
	mov r11d, 0
20:
	movzx eax, BYTE PTR [r15+r11*1]
	mov rcx, rax
	shr rax, 4
	mov BYTE PTR [rbx+r11*2+30368], al
	and rcx, 15
	mov BYTE PTR [rbx+r11*2+30369], cl
	add r10, rax
	add r10, rcx
	add r11, 1
	cmp r11, 32
	jne 20b
	mov r11d, 960
	sub r11, r10
	mov rax, r11
	shr rax, 8
	and rax, 15
	mov BYTE PTR [rbx+30432], al
	mov rax, r11
	shr rax, 4
	and rax, 15
	mov BYTE PTR [rbx+30433], al
	mov rax, r11
	and rax, 15
	mov BYTE PTR [rbx+30434], al
	mov eax, 0
	mov QWORD PTR [rbx+2576], rax
	mov QWORD PTR [rbx+2584], rax
	mov eax, 0
	mov QWORD PTR [rbx+2576], rax
	call {vg_slhdsa_chains_n32_s112}
	mov eax, 16777216
	mov DWORD PTR [rbx+3856], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3860], eax
	mov eax, 0
	mov DWORD PTR [rbx+3864], eax
	mov eax, 0
	mov DWORD PTR [rbx+3868], eax
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 2208
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+104]
	mov rax, QWORD PTR [rbx+3872]
	mov QWORD PTR [rbx+3360], rax
	mov rax, QWORD PTR [rbx+3880]
	mov QWORD PTR [rbx+3368], rax
	mov rax, QWORD PTR [rbx+3888]
	mov QWORD PTR [rbx+3376], rax
	mov rax, QWORD PTR [rbx+3896]
	mov QWORD PTR [rbx+3384], rax
	mov eax, 0
	mov QWORD PTR [rbx+2600], rax
21:
	mov rcx, QWORD PTR [rbx+2600]
	mov rax, r12
	shr rax, cl
	mov rsi, rcx
	shl rsi, 5
	add rsi, r13
	add rsi, 2144
	and rax, 1
	je 22f
	mov rax, QWORD PTR [rbx+3360]
	mov QWORD PTR [rbx+3392], rax
	mov rax, QWORD PTR [rbx+3368]
	mov QWORD PTR [rbx+3400], rax
	mov rax, QWORD PTR [rbx+3376]
	mov QWORD PTR [rbx+3408], rax
	mov rax, QWORD PTR [rbx+3384]
	mov QWORD PTR [rbx+3416], rax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3360], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3368], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rbx+3376], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rbx+3384], rax
	jmp 23f
22:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3392], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3400], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rbx+3408], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rbx+3416], rax
23:
	mov eax, 33554432
	mov DWORD PTR [rbx+3344], eax
	mov eax, 0
	mov DWORD PTR [rbx+3348], eax
	mov r10, QWORD PTR [rbx+2600]
	add r10, 1
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3352], eax
	mov rcx, r10
	mov r11, r12
	shr r11, cl
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 128
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+104]
	mov rax, QWORD PTR [rbx+2600]
	add rax, 1
	mov QWORD PTR [rbx+2600], rax
	cmp rax, 8
	jne 21b
	mov rax, QWORD PTR [rbx+3360]
	mov QWORD PTR [r14], rax
	mov rax, QWORD PTR [rbx+3368]
	mov QWORD PTR [r14+8], rax
	mov rax, QWORD PTR [rbx+3376]
	mov QWORD PTR [r14+16], rax
	mov rax, QWORD PTR [rbx+3384]
	mov QWORD PTR [r14+24], rax
	mov r15, QWORD PTR [rbx+2560]
	mov r14, QWORD PTR [rbx+2552]
	mov r13, QWORD PTR [rbx+2544]
	mov r12, QWORD PTR [rbx+2536]
	mov rbx, QWORD PTR [rbx+2528]
	ret
	.p2align 6
