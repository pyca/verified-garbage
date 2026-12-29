// The functions of `src/slhdsa_shake_128s.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_128s_keygen:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	push ebx
	push esi
	push edi
	push edi
	mov ebx, DWORD PTR [esp+32]
	mov esi, DWORD PTR [esp+20]
	movdqu xmm1, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [ebx+3168], xmm1
	movdqu xmm1, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [ebx+3200], xmm1
	movdqu xmm1, XMMWORD PTR [esi+32]
	movdqu XMMWORD PTR [ebx+3232], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3296], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3808], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3424], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+6016], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3552], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+8224], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3680], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+10432], xmm1
	mov eax, 0
	mov DWORD PTR [ebx+2784], eax
	mov DWORD PTR [ebx+2792], eax
	mov esi, 6
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3312], eax
	mov eax, 0
	mov DWORD PTR [ebx+3316], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3320], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3324], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3824], eax
	mov eax, 0
	mov DWORD PTR [ebx+3828], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3832], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3836], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3440], eax
	mov eax, 0
	mov DWORD PTR [ebx+3444], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3448], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3452], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+6032], eax
	mov eax, 0
	mov DWORD PTR [ebx+6036], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+6040], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+6044], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3568], eax
	mov eax, 0
	mov DWORD PTR [ebx+3572], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3576], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3580], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+8240], eax
	mov eax, 0
	mov DWORD PTR [ebx+8244], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+8248], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+8252], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3696], eax
	mov eax, 0
	mov DWORD PTR [ebx+3700], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3704], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3708], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+10448], eax
	mov eax, 0
	mov DWORD PTR [ebx+10452], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+10456], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+10460], eax
	mov eax, ebx
	add eax, 32160
	mov ecx, 1073741824
	push ecx
	push eax
	call {vg_slhdsa_shake_xmss_128s}
	pop eax
	pop eax
	movdqu xmm1, XMMWORD PTR [ebx+30496]
	movdqu XMMWORD PTR [ebx+3264], xmm1
	mov esi, DWORD PTR [esp+24]
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [esi], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3200]
	movdqu XMMWORD PTR [esi+16], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [esi+32], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3264]
	movdqu XMMWORD PTR [esi+48], xmm1
	mov esi, DWORD PTR [esp+28]
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [esi], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3264]
	movdqu XMMWORD PTR [esi+16], xmm1
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	lea esp, [esp-128]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	lea esp, [esp+128]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_slhdsa_shake_128s_sign:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	push ebx
	push esi
	push edi
	push edi
	mov eax, DWORD PTR [esp+36]
	cmp eax, 256
	jb 20f
	mov eax, 2
	jmp 21f
20:
	mov ebx, DWORD PTR [esp+48]
	mov esi, DWORD PTR [esp+20]
	movdqu xmm1, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [ebx+3168], xmm1
	movdqu xmm1, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [ebx+3200], xmm1
	movdqu xmm1, XMMWORD PTR [esi+32]
	movdqu XMMWORD PTR [ebx+3232], xmm1
	movdqu xmm1, XMMWORD PTR [esi+48]
	movdqu XMMWORD PTR [ebx+3264], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3296], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3808], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3424], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+6016], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3552], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+8224], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3680], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+10432], xmm1
	mov eax, DWORD PTR [esp+36]
	imul eax, eax, 256
	mov DWORD PTR [ebx+2808], eax
	mov eax, 0
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [ebx+30560], xmm0
	movdqu XMMWORD PTR [ebx+30576], xmm0
	movdqu XMMWORD PTR [ebx+30592], xmm0
	movdqu XMMWORD PTR [ebx+30608], xmm0
	movdqu XMMWORD PTR [ebx+30624], xmm0
	movdqu XMMWORD PTR [ebx+30640], xmm0
	movdqu XMMWORD PTR [ebx+30656], xmm0
	movdqu XMMWORD PTR [ebx+30672], xmm0
	movdqu XMMWORD PTR [ebx+30688], xmm0
	movdqu XMMWORD PTR [ebx+30704], xmm0
	movdqu XMMWORD PTR [ebx+30720], xmm0
	movdqu XMMWORD PTR [ebx+30736], xmm0
	mov DWORD PTR [ebx+30752], eax
	mov DWORD PTR [ebx+30756], eax
	mov edx, 0
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 3200
	mov edi, 16
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, 16
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+40]
	mov edi, 16
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, 32
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 2808
	mov edi, 2
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+32]
	mov edi, DWORD PTR [esp+36]
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+24]
	mov edi, DWORD PTR [esp+28]
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, 31
	mov edi, ebx
	add edi, 32160
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_pad_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov edx, 0
	mov esi, DWORD PTR [esp+44]
	mov edi, 16
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_squeeze_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 32160
	mov eax, 0
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [ebx+30560], xmm0
	movdqu XMMWORD PTR [ebx+30576], xmm0
	movdqu XMMWORD PTR [ebx+30592], xmm0
	movdqu XMMWORD PTR [ebx+30608], xmm0
	movdqu XMMWORD PTR [ebx+30624], xmm0
	movdqu XMMWORD PTR [ebx+30640], xmm0
	movdqu XMMWORD PTR [ebx+30656], xmm0
	movdqu XMMWORD PTR [ebx+30672], xmm0
	movdqu XMMWORD PTR [ebx+30688], xmm0
	movdqu XMMWORD PTR [ebx+30704], xmm0
	movdqu XMMWORD PTR [ebx+30720], xmm0
	movdqu XMMWORD PTR [ebx+30736], xmm0
	mov DWORD PTR [ebx+30752], eax
	mov DWORD PTR [ebx+30756], eax
	mov edx, 0
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+44]
	mov edi, 16
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, 16
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 3232
	mov edi, 16
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, 32
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 3264
	mov edi, 16
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, 48
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 2808
	mov edi, 2
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+32]
	mov edi, DWORD PTR [esp+36]
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+24]
	mov edi, DWORD PTR [esp+28]
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, 31
	mov edi, ebx
	add edi, 32160
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_pad_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov edx, 0
	mov esi, ebx
	add esi, 30304
	mov edi, 30
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_squeeze_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 32160
	mov eax, DWORD PTR [ebx+30325]
	bswap eax
	mov ecx, DWORD PTR [ebx+30329]
	bswap ecx
	shr ecx, 8
	mov edx, eax
	imul edx, edx, 16777216
	or ecx, edx
	shr eax, 8
	and eax, 4194303
	mov DWORD PTR [ebx+2792], eax
	mov DWORD PTR [ebx+2784], ecx
	mov eax, DWORD PTR [ebx+30332]
	bswap eax
	shr eax, 16
	and eax, 511
	mov DWORD PTR [ebx+2800], eax
	mov esi, 0
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3312], eax
	mov eax, 0
	mov DWORD PTR [ebx+3316], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3320], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3324], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3824], eax
	mov eax, 0
	mov DWORD PTR [ebx+3828], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3832], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3836], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3440], eax
	mov eax, 0
	mov DWORD PTR [ebx+3444], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3448], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3452], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+6032], eax
	mov eax, 0
	mov DWORD PTR [ebx+6036], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+6040], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+6044], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3568], eax
	mov eax, 0
	mov DWORD PTR [ebx+3572], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3576], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3580], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+8240], eax
	mov eax, 0
	mov DWORD PTR [ebx+8244], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+8248], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+8252], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3696], eax
	mov eax, 0
	mov DWORD PTR [ebx+3700], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3704], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3708], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+10448], eax
	mov eax, 0
	mov DWORD PTR [ebx+10452], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+10456], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+10460], eax
	mov eax, DWORD PTR [esp+44]
	add eax, 16
	mov ecx, DWORD PTR [ebx+2800]
	push ecx
	push eax
	call {vg_slhdsa_shake_fors_128s}
	pop eax
	pop eax
	mov esi, 0
	mov edi, DWORD PTR [esp+44]
	add edi, 2928
22:
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3312], eax
	mov eax, 0
	mov DWORD PTR [ebx+3316], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3320], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3324], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3824], eax
	mov eax, 0
	mov DWORD PTR [ebx+3828], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3832], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3836], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3440], eax
	mov eax, 0
	mov DWORD PTR [ebx+3444], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3448], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3452], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+6032], eax
	mov eax, 0
	mov DWORD PTR [ebx+6036], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+6040], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+6044], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3568], eax
	mov eax, 0
	mov DWORD PTR [ebx+3572], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3576], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3580], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+8240], eax
	mov eax, 0
	mov DWORD PTR [ebx+8244], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+8248], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+8252], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3696], eax
	mov eax, 0
	mov DWORD PTR [ebx+3700], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3704], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3708], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+10448], eax
	mov eax, 0
	mov DWORD PTR [ebx+10452], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+10456], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+10460], eax
	mov eax, edi
	mov ecx, DWORD PTR [ebx+2800]
	push ecx
	push eax
	call {vg_slhdsa_shake_xmss_128s}
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+2784]
	mov ecx, eax
	and ecx, 511
	mov DWORD PTR [ebx+2800], ecx
	shr eax, 9
	mov ecx, DWORD PTR [ebx+2792]
	mov edx, ecx
	imul edx, edx, 8388608
	or eax, edx
	mov DWORD PTR [ebx+2784], eax
	shr ecx, 9
	mov DWORD PTR [ebx+2792], ecx
	add edi, 704
	add esi, 1
	cmp esi, 7
	jne 22b
	mov eax, 1
21:
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	lea esp, [esp-128]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	lea esp, [esp+128]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_slhdsa_shake_128s_sign_deterministic:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	lea esp, [esp-32]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+36]
	add eax, 32
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+28], eax
	call {vg_slhdsa_shake_128s_sign}
	lea esp, [esp+32]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-212]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	movdqu XMMWORD PTR [esp+128], xmm0
	movdqu XMMWORD PTR [esp+144], xmm0
	movdqu XMMWORD PTR [esp+160], xmm0
	movdqu XMMWORD PTR [esp+176], xmm0
	movdqu XMMWORD PTR [esp+192], xmm0
	mov DWORD PTR [esp+208], ecx
	lea esp, [esp+212]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_slhdsa_shake_128s_verify:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	push ebx
	push esi
	push edi
	push edi
	mov eax, DWORD PTR [esp+36]
	cmp eax, 256
	jb 20f
	mov eax, 0
	jmp 21f
20:
	mov eax, DWORD PTR [esp+44]
	cmp eax, 7856
	je 22f
	mov eax, 0
	jmp 23f
22:
	mov ebx, DWORD PTR [esp+48]
	mov esi, DWORD PTR [esp+20]
	movdqu xmm1, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [ebx+3232], xmm1
	movdqu xmm1, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [ebx+3264], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3296], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3808], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3424], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+6016], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3552], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+8224], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+3680], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+10432], xmm1
	mov eax, DWORD PTR [esp+36]
	imul eax, eax, 256
	mov DWORD PTR [ebx+2808], eax
	mov eax, 0
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [ebx+30560], xmm0
	movdqu XMMWORD PTR [ebx+30576], xmm0
	movdqu XMMWORD PTR [ebx+30592], xmm0
	movdqu XMMWORD PTR [ebx+30608], xmm0
	movdqu XMMWORD PTR [ebx+30624], xmm0
	movdqu XMMWORD PTR [ebx+30640], xmm0
	movdqu XMMWORD PTR [ebx+30656], xmm0
	movdqu XMMWORD PTR [ebx+30672], xmm0
	movdqu XMMWORD PTR [ebx+30688], xmm0
	movdqu XMMWORD PTR [ebx+30704], xmm0
	movdqu XMMWORD PTR [ebx+30720], xmm0
	movdqu XMMWORD PTR [ebx+30736], xmm0
	mov DWORD PTR [ebx+30752], eax
	mov DWORD PTR [ebx+30756], eax
	mov edx, 0
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+40]
	mov edi, 16
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, 16
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 3232
	mov edi, 16
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, 32
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 3264
	mov edi, 16
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, 48
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 2808
	mov edi, 2
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+32]
	mov edi, DWORD PTR [esp+36]
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+24]
	mov edi, DWORD PTR [esp+28]
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	sub ebx, 32160
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, 31
	mov edi, ebx
	add edi, 32160
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_pad_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov edx, 0
	mov esi, ebx
	add esi, 30304
	mov edi, 30
	add ebx, 32160
	push ebx
	push edi
	push esi
	push edx
	push ecx
	push eax
	call {vg_keccak_squeeze_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 32160
	mov eax, DWORD PTR [ebx+30325]
	bswap eax
	mov ecx, DWORD PTR [ebx+30329]
	bswap ecx
	shr ecx, 8
	mov edx, eax
	imul edx, edx, 16777216
	or ecx, edx
	shr eax, 8
	and eax, 4194303
	mov DWORD PTR [ebx+2792], eax
	mov DWORD PTR [ebx+2784], ecx
	mov eax, DWORD PTR [ebx+30332]
	bswap eax
	shr eax, 16
	and eax, 511
	mov DWORD PTR [ebx+2800], eax
	mov esi, 0
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3312], eax
	mov eax, 0
	mov DWORD PTR [ebx+3316], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3320], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3324], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3824], eax
	mov eax, 0
	mov DWORD PTR [ebx+3828], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3832], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3836], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3440], eax
	mov eax, 0
	mov DWORD PTR [ebx+3444], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3448], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3452], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+6032], eax
	mov eax, 0
	mov DWORD PTR [ebx+6036], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+6040], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+6044], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3568], eax
	mov eax, 0
	mov DWORD PTR [ebx+3572], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3576], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3580], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+8240], eax
	mov eax, 0
	mov DWORD PTR [ebx+8244], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+8248], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+8252], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3696], eax
	mov eax, 0
	mov DWORD PTR [ebx+3700], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3704], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3708], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+10448], eax
	mov eax, 0
	mov DWORD PTR [ebx+10452], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+10456], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+10460], eax
	mov eax, DWORD PTR [esp+40]
	add eax, 16
	mov ecx, DWORD PTR [ebx+2800]
	push ecx
	push eax
	call {vg_slhdsa_shake_forspk_128s}
	pop eax
	pop eax
	mov esi, 0
	mov edi, DWORD PTR [esp+40]
	add edi, 2928
24:
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3312], eax
	mov eax, 0
	mov DWORD PTR [ebx+3316], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3320], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3324], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3824], eax
	mov eax, 0
	mov DWORD PTR [ebx+3828], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3832], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3836], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3440], eax
	mov eax, 0
	mov DWORD PTR [ebx+3444], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3448], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3452], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+6032], eax
	mov eax, 0
	mov DWORD PTR [ebx+6036], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+6040], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+6044], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3568], eax
	mov eax, 0
	mov DWORD PTR [ebx+3572], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3576], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3580], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+8240], eax
	mov eax, 0
	mov DWORD PTR [ebx+8244], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+8248], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+8252], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3696], eax
	mov eax, 0
	mov DWORD PTR [ebx+3700], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3704], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3708], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+10448], eax
	mov eax, 0
	mov DWORD PTR [ebx+10452], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+10456], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+10460], eax
	mov eax, edi
	mov ecx, DWORD PTR [ebx+2800]
	push ecx
	push eax
	call {vg_slhdsa_shake_xmsspk_128s}
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+2784]
	mov ecx, eax
	and ecx, 511
	mov DWORD PTR [ebx+2800], ecx
	shr eax, 9
	mov ecx, DWORD PTR [ebx+2792]
	mov edx, ecx
	imul edx, edx, 8388608
	or eax, edx
	mov DWORD PTR [ebx+2784], eax
	shr ecx, 9
	mov DWORD PTR [ebx+2792], ecx
	add edi, 704
	add esi, 1
	cmp esi, 7
	jne 24b
	mov eax, 0
	mov ecx, DWORD PTR [ebx+30496]
	xor ecx, DWORD PTR [ebx+3264]
	or eax, ecx
	mov ecx, DWORD PTR [ebx+30500]
	xor ecx, DWORD PTR [ebx+3268]
	or eax, ecx
	mov ecx, DWORD PTR [ebx+30504]
	xor ecx, DWORD PTR [ebx+3272]
	or eax, ecx
	mov ecx, DWORD PTR [ebx+30508]
	xor ecx, DWORD PTR [ebx+3276]
	or eax, ecx
	test eax, eax
	je 25f
	mov eax, 0
	jmp 26f
25:
	mov eax, 1
26:
23:
21:
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-92]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	mov DWORD PTR [esp+80], ecx
	mov DWORD PTR [esp+84], ecx
	mov DWORD PTR [esp+88], ecx
	lea esp, [esp+92]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_slhdsa_shake_128s_public_key:
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	movdqu xmm1, XMMWORD PTR [ecx+32]
	movdqu XMMWORD PTR [edx], xmm1
	movdqu xmm1, XMMWORD PTR [ecx+48]
	movdqu XMMWORD PTR [edx+16], xmm1
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6
