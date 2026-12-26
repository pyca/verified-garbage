// The functions of `src/internal/vg_slhdsa_shake_256s_keygen_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_keygen_shared:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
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
	mov r10d, 7
	mov r9d, 0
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
	mov esi, -1
	mov rdx, rbx
	add rdx, 31648
	call {vg_slhdsa_shake_xmss_256s_s128}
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
	.cfi_endproc
	.p2align 6
