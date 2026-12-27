// The functions of `src/internal/vg_slhdsa_sha2_128s_sign_shared.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_sign_shared:
	push ebx
	push esi
	push edi
	push ebp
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
	mov eax, 1779033703
	mov DWORD PTR [ebx+1600], eax
	mov eax, -1150833019
	mov DWORD PTR [ebx+1604], eax
	mov eax, 1013904242
	mov DWORD PTR [ebx+1608], eax
	mov eax, -1521486534
	mov DWORD PTR [ebx+1612], eax
	mov eax, 1359893119
	mov DWORD PTR [ebx+1616], eax
	mov eax, -1694144372
	mov DWORD PTR [ebx+1620], eax
	mov eax, 528734635
	mov DWORD PTR [ebx+1624], eax
	mov eax, 1541459225
	mov DWORD PTR [ebx+1628], eax
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+30560], xmm1
	mov eax, 0
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [ebx+30576], xmm0
	movdqu XMMWORD PTR [ebx+30592], xmm0
	movdqu XMMWORD PTR [ebx+30608], xmm0
	mov eax, ebx
	add eax, 1600
	mov ecx, ebx
	add ecx, 30560
	mov edx, 1
	mov edi, ebx
	add edi, 30624
	push edi
	push edx
	push ecx
	push eax
	mov eax, DWORD PTR [esp+68]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, 909522486
	mov eax, DWORD PTR [ebx+3200]
	xor eax, ecx
	mov DWORD PTR [ebx+37120], eax
	mov eax, DWORD PTR [ebx+3204]
	xor eax, ecx
	mov DWORD PTR [ebx+37124], eax
	mov eax, DWORD PTR [ebx+3208]
	xor eax, ecx
	mov DWORD PTR [ebx+37128], eax
	mov eax, DWORD PTR [ebx+3212]
	xor eax, ecx
	mov DWORD PTR [ebx+37132], eax
	mov DWORD PTR [ebx+37136], ecx
	mov DWORD PTR [ebx+37140], ecx
	mov DWORD PTR [ebx+37144], ecx
	mov DWORD PTR [ebx+37148], ecx
	mov DWORD PTR [ebx+37152], ecx
	mov DWORD PTR [ebx+37156], ecx
	mov DWORD PTR [ebx+37160], ecx
	mov DWORD PTR [ebx+37164], ecx
	mov DWORD PTR [ebx+37168], ecx
	mov DWORD PTR [ebx+37172], ecx
	mov DWORD PTR [ebx+37176], ecx
	mov DWORD PTR [ebx+37180], ecx
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 37120
	mov ecx, 64
	mov edi, 0
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, DWORD PTR [esp+40]
	mov ecx, 16
	mov edi, 64
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 2808
	mov ecx, 2
	mov edi, 80
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+36]
	mov edi, 82
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, DWORD PTR [esp+24]
	mov ecx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+36]
	add edi, 82
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 37184
	mov eax, DWORD PTR [esp+36]
	add eax, DWORD PTR [esp+28]
	add eax, 82
	mov ecx, 0
	add ebx, 36960
	push ebx
	push edx
	push ecx
	push eax
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov ecx, 1549556828
	mov eax, DWORD PTR [ebx+3200]
	xor eax, ecx
	mov DWORD PTR [ebx+37120], eax
	mov eax, DWORD PTR [ebx+3204]
	xor eax, ecx
	mov DWORD PTR [ebx+37124], eax
	mov eax, DWORD PTR [ebx+3208]
	xor eax, ecx
	mov DWORD PTR [ebx+37128], eax
	mov eax, DWORD PTR [ebx+3212]
	xor eax, ecx
	mov DWORD PTR [ebx+37132], eax
	mov DWORD PTR [ebx+37136], ecx
	mov DWORD PTR [ebx+37140], ecx
	mov DWORD PTR [ebx+37144], ecx
	mov DWORD PTR [ebx+37148], ecx
	mov DWORD PTR [ebx+37152], ecx
	mov DWORD PTR [ebx+37156], ecx
	mov DWORD PTR [ebx+37160], ecx
	mov DWORD PTR [ebx+37164], ecx
	mov DWORD PTR [ebx+37168], ecx
	mov DWORD PTR [ebx+37172], ecx
	mov DWORD PTR [ebx+37176], ecx
	mov DWORD PTR [ebx+37180], ecx
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 37120
	mov ecx, 64
	mov edi, 0
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 37184
	mov ecx, 32
	mov edi, 64
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, DWORD PTR [esp+44]
	mov eax, 96
	mov ecx, 0
	add ebx, 36960
	push ebx
	push edx
	push ecx
	push eax
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov edx, DWORD PTR [esp+44]
	mov ecx, 16
	mov edi, 0
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 3232
	mov ecx, 16
	mov edi, 16
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 3264
	mov ecx, 16
	mov edi, 32
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 2808
	mov ecx, 2
	mov edi, 48
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+36]
	mov edi, 50
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, DWORD PTR [esp+24]
	mov ecx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+36]
	add edi, 50
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 37248
	mov eax, DWORD PTR [esp+36]
	add eax, DWORD PTR [esp+28]
	add eax, 50
	mov ecx, 0
	add ebx, 36960
	push ebx
	push edx
	push ecx
	push eax
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, DWORD PTR [esp+44]
	movdqu xmm1, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [ebx+37216], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3232]
	movdqu XMMWORD PTR [ebx+37232], xmm1
	mov eax, 0
	mov DWORD PTR [ebx+37280], eax
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 37216
	mov ecx, 68
	mov edi, 0
	mov eax, 0
	add ebx, 36960
	push ebx
	push ecx
	push edx
	push eax
	push edi
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
	mov esi, ebx
	add esi, 36864
	mov edx, ebx
	add edx, 30304
	mov eax, 68
	mov ecx, 0
	add ebx, 36960
	push ebx
	push edx
	push ecx
	push eax
	push esi
	mov eax, DWORD PTR [esp+80]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebx, 36960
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
	call {vg_slhdsa_sha2_fors_128s_s64}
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
	call {vg_slhdsa_sha2_xmss_128s_s64}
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
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
