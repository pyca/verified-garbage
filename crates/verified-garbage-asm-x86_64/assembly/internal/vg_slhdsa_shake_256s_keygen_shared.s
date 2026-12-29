// The functions of `src/internal/vg_slhdsa_shake_256s_keygen_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_keygen_shared:
	mov QWORD PTR [rcx+34080], rbx
	mov QWORD PTR [rcx+34088], r12
	mov QWORD PTR [rcx+34096], r13
	mov QWORD PTR [rcx+34104], r14
	mov QWORD PTR [rcx+34112], r15
	mov rbx, rcx
	mov r12, rsi
	mov r13, rdx
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbx+3168], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbx+3176], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbx+3184], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rbx+3192], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rbx+3200], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rbx+3208], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [rbx+3216], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [rbx+3224], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rbx+3232], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rbx+3240], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rbx+3248], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rbx+3256], rax
	call {vg_slhdsa_seed_lanes_n32}
	mov r10d, 7
	mov r9d, 0
	call {vg_slhdsa_tree_lanes_n32}
	mov rdi, rbx
	mov esi, -1
	mov rdx, rbx
	add rdx, 31648
	call {vg_slhdsa_xmss_256s_s128}
	mov rax, QWORD PTR [rbx+30496]
	mov QWORD PTR [rbx+3264], rax
	mov rax, QWORD PTR [rbx+30504]
	mov QWORD PTR [rbx+3272], rax
	mov rax, QWORD PTR [rbx+30512]
	mov QWORD PTR [rbx+3280], rax
	mov rax, QWORD PTR [rbx+30520]
	mov QWORD PTR [rbx+3288], rax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [r12+8], rax
	mov rax, QWORD PTR [rbx+3184]
	mov QWORD PTR [r12+16], rax
	mov rax, QWORD PTR [rbx+3192]
	mov QWORD PTR [r12+24], rax
	mov rax, QWORD PTR [rbx+3200]
	mov QWORD PTR [r12+32], rax
	mov rax, QWORD PTR [rbx+3208]
	mov QWORD PTR [r12+40], rax
	mov rax, QWORD PTR [rbx+3216]
	mov QWORD PTR [r12+48], rax
	mov rax, QWORD PTR [rbx+3224]
	mov QWORD PTR [r12+56], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [r12+64], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [r12+72], rax
	mov rax, QWORD PTR [rbx+3248]
	mov QWORD PTR [r12+80], rax
	mov rax, QWORD PTR [rbx+3256]
	mov QWORD PTR [r12+88], rax
	mov rax, QWORD PTR [rbx+3264]
	mov QWORD PTR [r12+96], rax
	mov rax, QWORD PTR [rbx+3272]
	mov QWORD PTR [r12+104], rax
	mov rax, QWORD PTR [rbx+3280]
	mov QWORD PTR [r12+112], rax
	mov rax, QWORD PTR [rbx+3288]
	mov QWORD PTR [r12+120], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [r13], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [r13+8], rax
	mov rax, QWORD PTR [rbx+3248]
	mov QWORD PTR [r13+16], rax
	mov rax, QWORD PTR [rbx+3256]
	mov QWORD PTR [r13+24], rax
	mov rax, QWORD PTR [rbx+3264]
	mov QWORD PTR [r13+32], rax
	mov rax, QWORD PTR [rbx+3272]
	mov QWORD PTR [r13+40], rax
	mov rax, QWORD PTR [rbx+3280]
	mov QWORD PTR [r13+48], rax
	mov rax, QWORD PTR [rbx+3288]
	mov QWORD PTR [r13+56], rax
	mov r15, QWORD PTR [rbx+34112]
	mov r14, QWORD PTR [rbx+34104]
	mov r13, QWORD PTR [rbx+34096]
	mov r12, QWORD PTR [rbx+34088]
	mov rbx, QWORD PTR [rbx+34080]
	ret
	.p2align 6
