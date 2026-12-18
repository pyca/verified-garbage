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
	mov QWORD PTR [rdi+34088], rbp
	mov QWORD PTR [rdi+34096], r12
	mov QWORD PTR [rdi+34104], r13
	mov QWORD PTR [rdi+34112], r14
	mov QWORD PTR [rdi+34120], r15
	mov rbx, rdi
	mov rsi, QWORD PTR [rsp+64]
	mov rax, 1
	mov QWORD PTR [rbx+1600], rax
	mov QWORD PTR [rbx+1608], rax
	mov QWORD PTR [rbx+1616], rax
	mov QWORD PTR [rbx+1624], rax
	mov rax, 32898
	mov QWORD PTR [rbx+1632], rax
	mov QWORD PTR [rbx+1640], rax
	mov QWORD PTR [rbx+1648], rax
	mov QWORD PTR [rbx+1656], rax
	movabs rax, -9223372036854742902
	mov QWORD PTR [rbx+1664], rax
	mov QWORD PTR [rbx+1672], rax
	mov QWORD PTR [rbx+1680], rax
	mov QWORD PTR [rbx+1688], rax
	movabs rax, -9223372034707259392
	mov QWORD PTR [rbx+1696], rax
	mov QWORD PTR [rbx+1704], rax
	mov QWORD PTR [rbx+1712], rax
	mov QWORD PTR [rbx+1720], rax
	mov rax, 32907
	mov QWORD PTR [rbx+1728], rax
	mov QWORD PTR [rbx+1736], rax
	mov QWORD PTR [rbx+1744], rax
	mov QWORD PTR [rbx+1752], rax
	movabs rax, 2147483649
	mov QWORD PTR [rbx+1760], rax
	mov QWORD PTR [rbx+1768], rax
	mov QWORD PTR [rbx+1776], rax
	mov QWORD PTR [rbx+1784], rax
	movabs rax, -9223372034707259263
	mov QWORD PTR [rbx+1792], rax
	mov QWORD PTR [rbx+1800], rax
	mov QWORD PTR [rbx+1808], rax
	mov QWORD PTR [rbx+1816], rax
	movabs rax, -9223372036854743031
	mov QWORD PTR [rbx+1824], rax
	mov QWORD PTR [rbx+1832], rax
	mov QWORD PTR [rbx+1840], rax
	mov QWORD PTR [rbx+1848], rax
	mov rax, 138
	mov QWORD PTR [rbx+1856], rax
	mov QWORD PTR [rbx+1864], rax
	mov QWORD PTR [rbx+1872], rax
	mov QWORD PTR [rbx+1880], rax
	mov rax, 136
	mov QWORD PTR [rbx+1888], rax
	mov QWORD PTR [rbx+1896], rax
	mov QWORD PTR [rbx+1904], rax
	mov QWORD PTR [rbx+1912], rax
	movabs rax, 2147516425
	mov QWORD PTR [rbx+1920], rax
	mov QWORD PTR [rbx+1928], rax
	mov QWORD PTR [rbx+1936], rax
	mov QWORD PTR [rbx+1944], rax
	movabs rax, 2147483658
	mov QWORD PTR [rbx+1952], rax
	mov QWORD PTR [rbx+1960], rax
	mov QWORD PTR [rbx+1968], rax
	mov QWORD PTR [rbx+1976], rax
	movabs rax, 2147516555
	mov QWORD PTR [rbx+1984], rax
	mov QWORD PTR [rbx+1992], rax
	mov QWORD PTR [rbx+2000], rax
	mov QWORD PTR [rbx+2008], rax
	movabs rax, -9223372036854775669
	mov QWORD PTR [rbx+2016], rax
	mov QWORD PTR [rbx+2024], rax
	mov QWORD PTR [rbx+2032], rax
	mov QWORD PTR [rbx+2040], rax
	movabs rax, -9223372036854742903
	mov QWORD PTR [rbx+2048], rax
	mov QWORD PTR [rbx+2056], rax
	mov QWORD PTR [rbx+2064], rax
	mov QWORD PTR [rbx+2072], rax
	movabs rax, -9223372036854743037
	mov QWORD PTR [rbx+2080], rax
	mov QWORD PTR [rbx+2088], rax
	mov QWORD PTR [rbx+2096], rax
	mov QWORD PTR [rbx+2104], rax
	movabs rax, -9223372036854743038
	mov QWORD PTR [rbx+2112], rax
	mov QWORD PTR [rbx+2120], rax
	mov QWORD PTR [rbx+2128], rax
	mov QWORD PTR [rbx+2136], rax
	movabs rax, -9223372036854775680
	mov QWORD PTR [rbx+2144], rax
	mov QWORD PTR [rbx+2152], rax
	mov QWORD PTR [rbx+2160], rax
	mov QWORD PTR [rbx+2168], rax
	mov rax, 32778
	mov QWORD PTR [rbx+2176], rax
	mov QWORD PTR [rbx+2184], rax
	mov QWORD PTR [rbx+2192], rax
	mov QWORD PTR [rbx+2200], rax
	movabs rax, -9223372034707292150
	mov QWORD PTR [rbx+2208], rax
	mov QWORD PTR [rbx+2216], rax
	mov QWORD PTR [rbx+2224], rax
	mov QWORD PTR [rbx+2232], rax
	movabs rax, -9223372034707259263
	mov QWORD PTR [rbx+2240], rax
	mov QWORD PTR [rbx+2248], rax
	mov QWORD PTR [rbx+2256], rax
	mov QWORD PTR [rbx+2264], rax
	movabs rax, -9223372036854742912
	mov QWORD PTR [rbx+2272], rax
	mov QWORD PTR [rbx+2280], rax
	mov QWORD PTR [rbx+2288], rax
	mov QWORD PTR [rbx+2296], rax
	movabs rax, 2147483649
	mov QWORD PTR [rbx+2304], rax
	mov QWORD PTR [rbx+2312], rax
	mov QWORD PTR [rbx+2320], rax
	mov QWORD PTR [rbx+2328], rax
	movabs rax, -9223372034707259384
	mov QWORD PTR [rbx+2336], rax
	mov QWORD PTR [rbx+2344], rax
	mov QWORD PTR [rbx+2352], rax
	mov QWORD PTR [rbx+2360], rax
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
	bswap eax
	mov DWORD PTR [rbx+3332], eax
	mov QWORD PTR [rbx+3336], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3840], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3844], eax
	mov QWORD PTR [rbx+3848], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3456], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3460], eax
	mov QWORD PTR [rbx+3464], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6048], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6052], eax
	mov QWORD PTR [rbx+6056], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3584], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3588], eax
	mov QWORD PTR [rbx+3592], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8256], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8260], eax
	mov QWORD PTR [rbx+8264], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3712], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3716], eax
	mov QWORD PTR [rbx+3720], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10464], eax
	mov eax, 0
	bswap eax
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
	bswap eax
	mov DWORD PTR [rbx+3332], eax
	mov QWORD PTR [rbx+3336], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3840], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3844], eax
	mov QWORD PTR [rbx+3848], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3456], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3460], eax
	mov QWORD PTR [rbx+3464], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6048], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6052], eax
	mov QWORD PTR [rbx+6056], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3584], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3588], eax
	mov QWORD PTR [rbx+3592], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8256], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8260], eax
	mov QWORD PTR [rbx+8264], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3712], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3716], eax
	mov QWORD PTR [rbx+3720], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10464], eax
	mov eax, 0
	bswap eax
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
	mov r15, QWORD PTR [rbx+34120]
	mov r14, QWORD PTR [rbx+34112]
	mov r13, QWORD PTR [rbx+34104]
	mov r12, QWORD PTR [rbx+34096]
	mov rbp, QWORD PTR [rbx+34088]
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
