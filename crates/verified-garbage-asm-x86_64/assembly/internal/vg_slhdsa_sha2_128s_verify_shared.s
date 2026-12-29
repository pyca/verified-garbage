// The functions of `src/internal/vg_slhdsa_sha2_128s_verify_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_verify_shared:
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov eax, 0
	cmp r8, 256
	jb 20f
	jmp 21f
20:
	cmp r10, 7856
	je 22f
	jmp 23f
22:
	push rdi
	push rsi
	push rdx
	push rcx
	push r8
	push r10
	push r9
	push r11
	push rax
	mov BYTE PTR [rsp+1], r8b
	mov rdi, QWORD PTR [rsp+8]
	mov rsi, QWORD PTR [rsp+64]
	mov QWORD PTR [rdi+34080], rbx
	mov QWORD PTR [rdi+34088], r12
	mov QWORD PTR [rdi+34096], r13
	mov QWORD PTR [rdi+34104], r14
	mov QWORD PTR [rdi+34112], r15
	mov rbx, rdi
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3232], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3240], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rbx+3264], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rbx+3272], rax
	call {vg_slhdsa_seed_lanes_n16}
	call {vg_slhdsa_sha2_mid_prep_n16}
	call QWORD PTR [rsp+120]
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, QWORD PTR [rsp+16]
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call QWORD PTR [rsp+128]
	mov rdi, rbx
	add rdi, 36864
	mov esi, 16
	mov rdx, rbx
	add rdx, 3232
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call QWORD PTR [rsp+128]
	mov rdi, rbx
	add rdi, 36864
	mov esi, 32
	mov rdx, rbx
	add rdx, 3264
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call QWORD PTR [rsp+128]
	mov rdi, rbx
	add rdi, 36864
	mov esi, 48
	mov rdx, rsp
	mov ecx, 2
	mov r8, rbx
	add r8, 36992
	call QWORD PTR [rsp+128]
	mov rdi, rbx
	add rdi, 36864
	mov esi, 50
	mov rdx, QWORD PTR [rsp+40]
	mov rcx, QWORD PTR [rsp+32]
	mov r8, rbx
	add r8, 36992
	call QWORD PTR [rsp+128]
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, 50
	mov rdx, QWORD PTR [rsp+56]
	mov rcx, QWORD PTR [rsp+48]
	mov r8, rbx
	add r8, 36992
	call QWORD PTR [rsp+128]
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, QWORD PTR [rsp+48]
	add rsi, 50
	mov rdx, rbx
	add rdx, 38144
	mov rcx, rbx
	add rcx, 36992
	call QWORD PTR [rsp+136]
	mov rsi, QWORD PTR [rsp+16]
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+38112], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+38120], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+38128], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+38136], rax
	mov eax, 0
	mov DWORD PTR [rbx+38176], eax
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, rbx
	add rdx, 38112
	mov ecx, 68
	mov r8, rbx
	add r8, 36992
	call QWORD PTR [rsp+128]
	mov rdi, rbx
	add rdi, 36864
	mov esi, 68
	mov rdx, rbx
	add rdx, 30304
	mov rcx, rbx
	add rcx, 36992
	call QWORD PTR [rsp+136]
	mov rax, QWORD PTR [rbx+30325]
	bswap rax
	shr rax, 8
	shl rax, 10
	shr rax, 10
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+30332]
	bswap rax
	shr rax, 48
	and rax, 511
	mov QWORD PTR [rbx+34136], rax
	mov r10d, 0
	mov r9, QWORD PTR [rbx+34128]
	call {vg_slhdsa_tree_lanes_n16}
	mov rdi, rbx
	mov rsi, QWORD PTR [rsp+16]
	add rsi, 16
	mov rdx, QWORD PTR [rbx+34136]
	call {vg_slhdsa_forspk_128s_s104}
	mov eax, 0
	mov QWORD PTR [rbx+34144], rax
	mov rax, QWORD PTR [rsp+16]
	add rax, 2928
	mov QWORD PTR [rbx+34152], rax
24:
	mov r10, QWORD PTR [rbx+34144]
	mov r9, QWORD PTR [rbx+34128]
	call {vg_slhdsa_tree_lanes_n16}
	mov rdi, rbx
	mov rsi, QWORD PTR [rbx+34136]
	mov rdx, QWORD PTR [rbx+34152]
	call {vg_slhdsa_sha2_xmsspk_128s_s104}
	mov rax, QWORD PTR [rbx+34152]
	add rax, 704
	mov QWORD PTR [rbx+34152], rax
	mov rax, QWORD PTR [rbx+34128]
	mov rcx, rax
	and rcx, 511
	mov QWORD PTR [rbx+34136], rcx
	shr rax, 9
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+34144]
	add rax, 1
	mov QWORD PTR [rbx+34144], rax
	cmp rax, 7
	jne 24b
	mov eax, 0
	mov rcx, QWORD PTR [rbx+30496]
	xor rcx, QWORD PTR [rbx+3264]
	or rax, rcx
	mov rcx, QWORD PTR [rbx+30504]
	xor rcx, QWORD PTR [rbx+3272]
	or rax, rcx
	test rax, rax
	je 25f
	mov eax, 0
	jmp 26f
25:
	mov eax, 1
26:
	mov r10, rax
	mov r15, QWORD PTR [rbx+34112]
	mov r14, QWORD PTR [rbx+34104]
	mov r13, QWORD PTR [rbx+34096]
	mov r12, QWORD PTR [rbx+34088]
	mov rbx, QWORD PTR [rbx+34080]
	mov rax, r10
	pop r11
	pop r11
	pop r11
	pop r11
	pop r11
	pop r11
	pop r11
	pop r11
	pop r11
23:
21:
	ret
	.p2align 6
