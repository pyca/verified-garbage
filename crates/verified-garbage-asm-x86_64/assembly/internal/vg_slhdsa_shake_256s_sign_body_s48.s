// The functions of `src/internal/vg_slhdsa_shake_256s_sign_body_s48.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_sign_body_s48:
	cmp r8, 256
	jb 20f
	mov eax, 2
	jmp 21f
20:
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov eax, 0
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
	mov QWORD PTR [rdi+34080], rbx
	mov QWORD PTR [rdi+34088], r12
	mov QWORD PTR [rdi+34096], r13
	mov QWORD PTR [rdi+34104], r14
	mov QWORD PTR [rdi+34112], r15
	mov rbx, rdi
	mov rsi, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3168], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3176], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rbx+3184], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rbx+3192], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rbx+3200], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rbx+3208], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rbx+3216], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rbx+3224], rax
	mov rax, QWORD PTR [rsi+64]
	mov QWORD PTR [rbx+3232], rax
	mov rax, QWORD PTR [rsi+72]
	mov QWORD PTR [rbx+3240], rax
	mov rax, QWORD PTR [rsi+80]
	mov QWORD PTR [rbx+3248], rax
	mov rax, QWORD PTR [rsi+88]
	mov QWORD PTR [rbx+3256], rax
	mov rax, QWORD PTR [rsi+96]
	mov QWORD PTR [rbx+3264], rax
	mov rax, QWORD PTR [rsi+104]
	mov QWORD PTR [rbx+3272], rax
	mov rax, QWORD PTR [rsi+112]
	mov QWORD PTR [rbx+3280], rax
	mov rax, QWORD PTR [rsi+120]
	mov QWORD PTR [rbx+3288], rax
	call {vg_slhdsa_seed_lanes_n32}
	call {vg_slhdsa_zero_sponge}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov edx, 0
	mov rcx, rbx
	add rcx, 3200
	mov r8d, 32
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov edx, 32
	mov rcx, QWORD PTR [rsp+16]
	mov r8d, 32
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov edx, 64
	mov rcx, rsp
	mov r8d, 2
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+40]
	mov r8, QWORD PTR [rsp+32]
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+56]
	mov r8, QWORD PTR [rsp+48]
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, rbx
	add r8, 30760
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov edx, 0
	mov rcx, QWORD PTR [rsp+24]
	mov r8d, 32
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_squeeze_scratch}
	call {vg_slhdsa_zero_sponge}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov edx, 0
	mov rcx, QWORD PTR [rsp+24]
	mov r8d, 32
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov edx, 32
	mov rcx, rbx
	add rcx, 3232
	mov r8d, 32
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov edx, 64
	mov rcx, rbx
	add rcx, 3264
	mov r8d, 32
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov edx, 96
	mov rcx, rsp
	mov r8d, 2
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+40]
	mov r8, QWORD PTR [rsp+32]
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+56]
	mov r8, QWORD PTR [rsp+48]
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, rbx
	add r8, 30760
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 30560
	mov esi, 136
	mov edx, 0
	mov rcx, rbx
	add rcx, 30304
	mov r8d, 47
	mov r9, rbx
	add r9, 30760
	call {vg_keccak_squeeze_scratch}
	mov rax, QWORD PTR [rbx+30343]
	bswap rax
	shr rax, 8
	shl rax, 8
	shr rax, 8
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+30350]
	bswap rax
	shr rax, 56
	and rax, 255
	mov QWORD PTR [rbx+34136], rax
	mov r10d, 0
	mov r9, QWORD PTR [rbx+34128]
	call {vg_slhdsa_tree_lanes_n32}
	mov rdi, rbx
	mov rsi, QWORD PTR [rsp+24]
	add rsi, 32
	mov rdx, QWORD PTR [rbx+34136]
	call {vg_slhdsa_fors_256s_s128}
	mov eax, 0
	mov QWORD PTR [rbx+34144], rax
	mov rax, QWORD PTR [rsp+24]
	add rax, 10592
	mov QWORD PTR [rbx+34152], rax
22:
	mov r10, QWORD PTR [rbx+34144]
	mov r9, QWORD PTR [rbx+34128]
	call {vg_slhdsa_tree_lanes_n32}
	mov rdi, rbx
	mov rsi, QWORD PTR [rbx+34136]
	mov rdx, QWORD PTR [rbx+34152]
	call {vg_slhdsa_xmss_256s_s128}
	mov rax, QWORD PTR [rbx+34152]
	add rax, 2400
	mov QWORD PTR [rbx+34152], rax
	mov rax, QWORD PTR [rbx+34128]
	mov rcx, rax
	and rcx, 255
	mov QWORD PTR [rbx+34136], rcx
	shr rax, 8
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+34144]
	add rax, 1
	mov QWORD PTR [rbx+34144], rax
	cmp rax, 8
	jne 22b
	mov r15, QWORD PTR [rbx+34112]
	mov r14, QWORD PTR [rbx+34104]
	mov r13, QWORD PTR [rbx+34096]
	mov r12, QWORD PTR [rbx+34088]
	mov rbx, QWORD PTR [rbx+34080]
	mov eax, 1
	pop r11
	pop r11
	pop r11
	pop r11
	pop r11
	pop r11
	pop r11
	pop r11
	pop r11
21:
	ret
	.p2align 6
