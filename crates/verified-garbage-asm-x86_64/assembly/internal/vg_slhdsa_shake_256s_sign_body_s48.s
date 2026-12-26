// The functions of `src/internal/vg_slhdsa_shake_256s_sign_body_s48.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_sign_body_s48:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	cmp r8, 256
	jb 20f
	mov eax, 2
	jmp 21f
20:
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov eax, 0
	push rdi
	.cfi_def_cfa_offset 16
	push rsi
	.cfi_def_cfa_offset 24
	push rdx
	.cfi_def_cfa_offset 32
	push rcx
	.cfi_def_cfa_offset 40
	push r8
	.cfi_def_cfa_offset 48
	push r10
	.cfi_def_cfa_offset 56
	push r9
	.cfi_def_cfa_offset 64
	push r11
	.cfi_def_cfa_offset 72
	push rax
	.cfi_def_cfa_offset 80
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
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3296], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3304], rax
	mov rax, QWORD PTR [rbx+3248]
	mov QWORD PTR [rbx+3312], rax
	mov rax, QWORD PTR [rbx+3256]
	mov QWORD PTR [rbx+3320], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3808], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3816], rax
	mov rax, QWORD PTR [rbx+3248]
	mov QWORD PTR [rbx+3824], rax
	mov rax, QWORD PTR [rbx+3256]
	mov QWORD PTR [rbx+3832], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3424], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3432], rax
	mov rax, QWORD PTR [rbx+3248]
	mov QWORD PTR [rbx+3440], rax
	mov rax, QWORD PTR [rbx+3256]
	mov QWORD PTR [rbx+3448], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+6016], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+6024], rax
	mov rax, QWORD PTR [rbx+3248]
	mov QWORD PTR [rbx+6032], rax
	mov rax, QWORD PTR [rbx+3256]
	mov QWORD PTR [rbx+6040], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3552], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3560], rax
	mov rax, QWORD PTR [rbx+3248]
	mov QWORD PTR [rbx+3568], rax
	mov rax, QWORD PTR [rbx+3256]
	mov QWORD PTR [rbx+3576], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+8224], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+8232], rax
	mov rax, QWORD PTR [rbx+3248]
	mov QWORD PTR [rbx+8240], rax
	mov rax, QWORD PTR [rbx+3256]
	mov QWORD PTR [rbx+8248], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3680], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3688], rax
	mov rax, QWORD PTR [rbx+3248]
	mov QWORD PTR [rbx+3696], rax
	mov rax, QWORD PTR [rbx+3256]
	mov QWORD PTR [rbx+3704], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+10432], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+10440], rax
	mov rax, QWORD PTR [rbx+3248]
	mov QWORD PTR [rbx+10448], rax
	mov rax, QWORD PTR [rbx+3256]
	mov QWORD PTR [rbx+10456], rax
	mov eax, 0
	mov QWORD PTR [rbx+30560], rax
	mov QWORD PTR [rbx+30568], rax
	mov QWORD PTR [rbx+30576], rax
	mov QWORD PTR [rbx+30584], rax
	mov QWORD PTR [rbx+30592], rax
	mov QWORD PTR [rbx+30600], rax
	mov QWORD PTR [rbx+30608], rax
	mov QWORD PTR [rbx+30616], rax
	mov QWORD PTR [rbx+30624], rax
	mov QWORD PTR [rbx+30632], rax
	mov QWORD PTR [rbx+30640], rax
	mov QWORD PTR [rbx+30648], rax
	mov QWORD PTR [rbx+30656], rax
	mov QWORD PTR [rbx+30664], rax
	mov QWORD PTR [rbx+30672], rax
	mov QWORD PTR [rbx+30680], rax
	mov QWORD PTR [rbx+30688], rax
	mov QWORD PTR [rbx+30696], rax
	mov QWORD PTR [rbx+30704], rax
	mov QWORD PTR [rbx+30712], rax
	mov QWORD PTR [rbx+30720], rax
	mov QWORD PTR [rbx+30728], rax
	mov QWORD PTR [rbx+30736], rax
	mov QWORD PTR [rbx+30744], rax
	mov QWORD PTR [rbx+30752], rax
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
	mov eax, 0
	mov QWORD PTR [rbx+30560], rax
	mov QWORD PTR [rbx+30568], rax
	mov QWORD PTR [rbx+30576], rax
	mov QWORD PTR [rbx+30584], rax
	mov QWORD PTR [rbx+30592], rax
	mov QWORD PTR [rbx+30600], rax
	mov QWORD PTR [rbx+30608], rax
	mov QWORD PTR [rbx+30616], rax
	mov QWORD PTR [rbx+30624], rax
	mov QWORD PTR [rbx+30632], rax
	mov QWORD PTR [rbx+30640], rax
	mov QWORD PTR [rbx+30648], rax
	mov QWORD PTR [rbx+30656], rax
	mov QWORD PTR [rbx+30664], rax
	mov QWORD PTR [rbx+30672], rax
	mov QWORD PTR [rbx+30680], rax
	mov QWORD PTR [rbx+30688], rax
	mov QWORD PTR [rbx+30696], rax
	mov QWORD PTR [rbx+30704], rax
	mov QWORD PTR [rbx+30712], rax
	mov QWORD PTR [rbx+30720], rax
	mov QWORD PTR [rbx+30728], rax
	mov QWORD PTR [rbx+30736], rax
	mov QWORD PTR [rbx+30744], rax
	mov QWORD PTR [rbx+30752], rax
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
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3328], eax
	mov eax, 0
	mov DWORD PTR [rbx+3332], eax
	mov QWORD PTR [rbx+3336], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3840], eax
	mov eax, 0
	mov DWORD PTR [rbx+3844], eax
	mov QWORD PTR [rbx+3848], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3456], eax
	mov eax, 0
	mov DWORD PTR [rbx+3460], eax
	mov QWORD PTR [rbx+3464], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6048], eax
	mov eax, 0
	mov DWORD PTR [rbx+6052], eax
	mov QWORD PTR [rbx+6056], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3584], eax
	mov eax, 0
	mov DWORD PTR [rbx+3588], eax
	mov QWORD PTR [rbx+3592], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8256], eax
	mov eax, 0
	mov DWORD PTR [rbx+8260], eax
	mov QWORD PTR [rbx+8264], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3712], eax
	mov eax, 0
	mov DWORD PTR [rbx+3716], eax
	mov QWORD PTR [rbx+3720], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10464], eax
	mov eax, 0
	mov DWORD PTR [rbx+10468], eax
	mov QWORD PTR [rbx+10472], r11
	mov rdi, rbx
	mov rsi, QWORD PTR [rsp+24]
	add rsi, 32
	mov rdx, QWORD PTR [rbx+34136]
	call {vg_slhdsa_shake_fors_256s_s128}
	mov eax, 0
	mov QWORD PTR [rbx+34144], rax
	mov rax, QWORD PTR [rsp+24]
	add rax, 10592
	mov QWORD PTR [rbx+34152], rax
22:
	mov r10, QWORD PTR [rbx+34144]
	mov r9, QWORD PTR [rbx+34128]
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3328], eax
	mov eax, 0
	mov DWORD PTR [rbx+3332], eax
	mov QWORD PTR [rbx+3336], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3840], eax
	mov eax, 0
	mov DWORD PTR [rbx+3844], eax
	mov QWORD PTR [rbx+3848], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3456], eax
	mov eax, 0
	mov DWORD PTR [rbx+3460], eax
	mov QWORD PTR [rbx+3464], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6048], eax
	mov eax, 0
	mov DWORD PTR [rbx+6052], eax
	mov QWORD PTR [rbx+6056], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3584], eax
	mov eax, 0
	mov DWORD PTR [rbx+3588], eax
	mov QWORD PTR [rbx+3592], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8256], eax
	mov eax, 0
	mov DWORD PTR [rbx+8260], eax
	mov QWORD PTR [rbx+8264], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3712], eax
	mov eax, 0
	mov DWORD PTR [rbx+3716], eax
	mov QWORD PTR [rbx+3720], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10464], eax
	mov eax, 0
	mov DWORD PTR [rbx+10468], eax
	mov QWORD PTR [rbx+10472], r11
	mov rdi, rbx
	mov rsi, QWORD PTR [rbx+34136]
	mov rdx, QWORD PTR [rbx+34152]
	call {vg_slhdsa_shake_xmss_256s_s128}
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
	.cfi_def_cfa_offset 72
	pop r11
	.cfi_def_cfa_offset 64
	pop r11
	.cfi_def_cfa_offset 56
	pop r11
	.cfi_def_cfa_offset 48
	pop r11
	.cfi_def_cfa_offset 40
	pop r11
	.cfi_def_cfa_offset 32
	pop r11
	.cfi_def_cfa_offset 24
	pop r11
	.cfi_def_cfa_offset 16
	pop r11
	.cfi_def_cfa_offset 8
21:
	ret
	.cfi_endproc
	.p2align 6
