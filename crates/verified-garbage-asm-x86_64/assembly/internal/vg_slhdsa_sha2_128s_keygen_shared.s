// The functions of `src/internal/vg_slhdsa_sha2_128s_keygen_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen_shared:
	mov QWORD PTR [rcx+34080], rbx
	mov QWORD PTR [rcx+34088], rbp
	mov QWORD PTR [rcx+34096], r12
	mov QWORD PTR [rcx+34104], r13
	mov QWORD PTR [rcx+34112], r14
	mov QWORD PTR [rcx+34120], r15
	mov rbx, rcx
	mov r12, rsi
	mov r13, rdx
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbx+3168], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbx+3176], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbx+3200], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rbx+3208], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rbx+3232], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rbx+3240], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3296], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3304], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3808], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3816], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3424], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3432], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+6016], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+6024], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3552], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3560], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+8224], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+8232], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3680], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3688], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+10432], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+10440], rax
	movabs rax, -4942790177982912921
	mov QWORD PTR [rbx+1600], rax
	movabs rax, -6534734903820487822
	mov QWORD PTR [rbx+1608], rax
	movabs rax, -7276294671082564993
	mov QWORD PTR [rbx+1616], rax
	movabs rax, 6620516960021240235
	mov QWORD PTR [rbx+1624], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+30560], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+30568], rax
	mov eax, 0
	mov QWORD PTR [rbx+30576], rax
	mov QWORD PTR [rbx+30584], rax
	mov QWORD PTR [rbx+30592], rax
	mov QWORD PTR [rbx+30600], rax
	mov QWORD PTR [rbx+30608], rax
	mov QWORD PTR [rbx+30616], rax
	mov rdi, rbx
	add rdi, 1600
	mov rsi, rbx
	add rsi, 30560
	mov edx, 1
	mov rcx, rbx
	add rcx, 30624
	call QWORD PTR [rsp+128]
	mov r10d, 6
	mov r9d, 0
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov esi, -1
	mov rdx, rbx
	add rdx, 31648
	call {vg_slhdsa_sha2_xmss_128s_s128}
	mov rax, QWORD PTR [rbx+30496]
	mov QWORD PTR [rbx+3264], rax
	mov rax, QWORD PTR [rbx+30504]
	mov QWORD PTR [rbx+3272], rax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [r12+8], rax
	mov rax, QWORD PTR [rbx+3200]
	mov QWORD PTR [r12+16], rax
	mov rax, QWORD PTR [rbx+3208]
	mov QWORD PTR [r12+24], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [r12+32], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [r12+40], rax
	mov rax, QWORD PTR [rbx+3264]
	mov QWORD PTR [r12+48], rax
	mov rax, QWORD PTR [rbx+3272]
	mov QWORD PTR [r12+56], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [r13], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [r13+8], rax
	mov rax, QWORD PTR [rbx+3264]
	mov QWORD PTR [r13+16], rax
	mov rax, QWORD PTR [rbx+3272]
	mov QWORD PTR [r13+24], rax
	mov r15, QWORD PTR [rbx+34120]
	mov r14, QWORD PTR [rbx+34112]
	mov r13, QWORD PTR [rbx+34104]
	mov r12, QWORD PTR [rbx+34096]
	mov rbp, QWORD PTR [rbx+34088]
	mov rbx, QWORD PTR [rbx+34080]
	ret
	.p2align 6
