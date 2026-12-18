// The functions of `src/slhdsa_sha2_128s.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen_shani:
	push ebx
	push esi
	push edi
	push ebp
	mov ebx, DWORD PTR [esp+32]
	mov esi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3168], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3172], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3176], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3180], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3200], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3204], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3208], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3212], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [ebx+3232], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [ebx+3236], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [ebx+3240], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [ebx+3244], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3296], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3300], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3304], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3308], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3808], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3812], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3816], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3820], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3424], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3428], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3432], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3436], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+6016], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+6020], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+6024], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+6028], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3552], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3556], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3560], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3564], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+8224], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+8228], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+8232], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+8236], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3680], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3684], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3688], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3692], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+10432], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+10436], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+10440], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+10444], eax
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
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+30560], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+30564], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+30568], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+30572], eax
	mov eax, 0
	mov DWORD PTR [ebx+30576], eax
	mov DWORD PTR [ebx+30580], eax
	mov DWORD PTR [ebx+30584], eax
	mov DWORD PTR [ebx+30588], eax
	mov DWORD PTR [ebx+30592], eax
	mov DWORD PTR [ebx+30596], eax
	mov DWORD PTR [ebx+30600], eax
	mov DWORD PTR [ebx+30604], eax
	mov DWORD PTR [ebx+30608], eax
	mov DWORD PTR [ebx+30612], eax
	mov DWORD PTR [ebx+30616], eax
	mov DWORD PTR [ebx+30620], eax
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
	call {vg_sha256_compress_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebx+2784], eax
	mov DWORD PTR [ebx+2792], eax
	mov esi, 6
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3312], eax
	mov eax, 0
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	call {vg_slhdsa_sha2_xmss_128s_shani}
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+30496]
	mov DWORD PTR [ebx+3264], eax
	mov eax, DWORD PTR [ebx+30500]
	mov DWORD PTR [ebx+3268], eax
	mov eax, DWORD PTR [ebx+30504]
	mov DWORD PTR [ebx+3272], eax
	mov eax, DWORD PTR [ebx+30508]
	mov DWORD PTR [ebx+3276], eax
	mov esi, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [ebx+3200]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [ebx+3204]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [ebx+3208]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [ebx+3212]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [ebx+3264]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [ebx+3268]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [ebx+3272]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [ebx+3276]
	mov DWORD PTR [esi+60], eax
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [ebx+3264]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [ebx+3268]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [ebx+3272]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [ebx+3276]
	mov DWORD PTR [esi+28], eax
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-136]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	mov DWORD PTR [esp+128], ecx
	mov DWORD PTR [esp+132], ecx
	lea esp, [esp+136]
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

vg_slhdsa_sha2_128s_sign_shani:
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
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3168], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3172], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3176], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3180], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3200], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3204], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3208], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3212], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [ebx+3232], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [ebx+3236], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [ebx+3240], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [ebx+3244], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [ebx+3264], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [ebx+3268], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [ebx+3272], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [ebx+3276], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3296], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3300], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3304], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3308], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3808], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3812], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3816], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3820], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3424], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3428], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3432], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3436], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+6016], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+6020], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+6024], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+6028], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3552], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3556], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3560], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3564], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+8224], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+8228], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+8232], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+8236], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3680], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3684], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3688], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3692], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+10432], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+10436], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+10440], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+10444], eax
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
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+30560], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+30564], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+30568], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+30572], eax
	mov eax, 0
	mov DWORD PTR [ebx+30576], eax
	mov DWORD PTR [ebx+30580], eax
	mov DWORD PTR [ebx+30584], eax
	mov DWORD PTR [ebx+30588], eax
	mov DWORD PTR [ebx+30592], eax
	mov DWORD PTR [ebx+30596], eax
	mov DWORD PTR [ebx+30600], eax
	mov DWORD PTR [ebx+30604], eax
	mov DWORD PTR [ebx+30608], eax
	mov DWORD PTR [ebx+30612], eax
	mov DWORD PTR [ebx+30616], eax
	mov DWORD PTR [ebx+30620], eax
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
	call {vg_sha256_compress_shani}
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
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37120
	mov ecx, 64
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+40]
	mov ecx, 16
	mov edi, 64
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 2808
	mov ecx, 2
	mov edi, 80
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+36]
	mov edi, 82
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+24]
	mov ecx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+36]
	add edi, 82
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37184
	mov eax, DWORD PTR [esp+36]
	add eax, DWORD PTR [esp+28]
	add eax, 82
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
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
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37120
	mov ecx, 64
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37184
	mov ecx, 32
	mov edi, 64
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+44]
	mov eax, 96
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+44]
	mov ecx, 16
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 3232
	mov ecx, 16
	mov edi, 16
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 3264
	mov ecx, 16
	mov edi, 32
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 2808
	mov ecx, 2
	mov edi, 48
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+36]
	mov edi, 50
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+24]
	mov ecx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+36]
	add edi, 50
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37248
	mov eax, DWORD PTR [esp+36]
	add eax, DWORD PTR [esp+28]
	add eax, 50
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+37216], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+37220], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+37224], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+37228], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+37232], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+37236], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+37240], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+37244], eax
	mov eax, 0
	mov DWORD PTR [ebx+37280], eax
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37216
	mov ecx, 68
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 30304
	mov eax, 68
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	call {vg_slhdsa_sha2_fors_128s_shani}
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	call {vg_slhdsa_sha2_xmss_128s_shani}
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
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-136]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	mov DWORD PTR [esp+128], ecx
	mov DWORD PTR [esp+132], ecx
	lea esp, [esp+136]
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

vg_slhdsa_sha2_128s_sign_deterministic_shani:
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
	call {vg_slhdsa_sha2_128s_sign_shani}
	lea esp, [esp+32]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-172]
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
	mov DWORD PTR [esp+160], ecx
	mov DWORD PTR [esp+164], ecx
	mov DWORD PTR [esp+168], ecx
	lea esp, [esp+172]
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

vg_slhdsa_sha2_128s_verify_shani:
	push ebx
	push esi
	push edi
	push ebp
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
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3232], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3236], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3240], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3244], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3264], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3268], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3272], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3276], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3296], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3300], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3304], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3308], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3808], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3812], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3816], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3820], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3424], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3428], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3432], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3436], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+6016], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+6020], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+6024], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+6028], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3552], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3556], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3560], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3564], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+8224], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+8228], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+8232], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+8236], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3680], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3684], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3688], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3692], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+10432], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+10436], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+10440], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+10444], eax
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
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+30560], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+30564], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+30568], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+30572], eax
	mov eax, 0
	mov DWORD PTR [ebx+30576], eax
	mov DWORD PTR [ebx+30580], eax
	mov DWORD PTR [ebx+30584], eax
	mov DWORD PTR [ebx+30588], eax
	mov DWORD PTR [ebx+30592], eax
	mov DWORD PTR [ebx+30596], eax
	mov DWORD PTR [ebx+30600], eax
	mov DWORD PTR [ebx+30604], eax
	mov DWORD PTR [ebx+30608], eax
	mov DWORD PTR [ebx+30612], eax
	mov DWORD PTR [ebx+30616], eax
	mov DWORD PTR [ebx+30620], eax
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
	call {vg_sha256_compress_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+40]
	mov ecx, 16
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 3232
	mov ecx, 16
	mov edi, 16
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 3264
	mov ecx, 16
	mov edi, 32
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 2808
	mov ecx, 2
	mov edi, 48
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+36]
	mov edi, 50
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+24]
	mov ecx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+36]
	add edi, 50
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37248
	mov eax, DWORD PTR [esp+36]
	add eax, DWORD PTR [esp+28]
	add eax, 50
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+40]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+37216], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+37220], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+37224], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+37228], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+37232], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+37236], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+37240], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+37244], eax
	mov eax, 0
	mov DWORD PTR [ebx+37280], eax
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37216
	mov ecx, 68
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 30304
	mov eax, 68
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	call {vg_slhdsa_sha2_forspk_128s_shani}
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	call {vg_slhdsa_sha2_xmsspk_128s_shani}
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
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-100]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	mov DWORD PTR [esp+96], ecx
	lea esp, [esp+100]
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

vg_slhdsa_sha2_128s_keygen:
	push ebx
	push esi
	push edi
	push ebp
	mov ebx, DWORD PTR [esp+32]
	mov esi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3168], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3172], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3176], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3180], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3200], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3204], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3208], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3212], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [ebx+3232], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [ebx+3236], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [ebx+3240], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [ebx+3244], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3296], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3300], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3304], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3308], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3808], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3812], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3816], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3820], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3424], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3428], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3432], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3436], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+6016], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+6020], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+6024], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+6028], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3552], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3556], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3560], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3564], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+8224], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+8228], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+8232], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+8236], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3680], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3684], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3688], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3692], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+10432], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+10436], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+10440], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+10444], eax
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
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+30560], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+30564], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+30568], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+30572], eax
	mov eax, 0
	mov DWORD PTR [ebx+30576], eax
	mov DWORD PTR [ebx+30580], eax
	mov DWORD PTR [ebx+30584], eax
	mov DWORD PTR [ebx+30588], eax
	mov DWORD PTR [ebx+30592], eax
	mov DWORD PTR [ebx+30596], eax
	mov DWORD PTR [ebx+30600], eax
	mov DWORD PTR [ebx+30604], eax
	mov DWORD PTR [ebx+30608], eax
	mov DWORD PTR [ebx+30612], eax
	mov DWORD PTR [ebx+30616], eax
	mov DWORD PTR [ebx+30620], eax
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
	call {vg_sha256_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebx+2784], eax
	mov DWORD PTR [ebx+2792], eax
	mov esi, 6
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3312], eax
	mov eax, 0
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	call {vg_slhdsa_sha2_xmss_128s}
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+30496]
	mov DWORD PTR [ebx+3264], eax
	mov eax, DWORD PTR [ebx+30500]
	mov DWORD PTR [ebx+3268], eax
	mov eax, DWORD PTR [ebx+30504]
	mov DWORD PTR [ebx+3272], eax
	mov eax, DWORD PTR [ebx+30508]
	mov DWORD PTR [ebx+3276], eax
	mov esi, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [ebx+3200]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [ebx+3204]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [ebx+3208]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [ebx+3212]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [ebx+3264]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [ebx+3268]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [ebx+3272]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [ebx+3276]
	mov DWORD PTR [esi+60], eax
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [ebx+3264]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [ebx+3268]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [ebx+3272]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [ebx+3276]
	mov DWORD PTR [esi+28], eax
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-136]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	mov DWORD PTR [esp+128], ecx
	mov DWORD PTR [esp+132], ecx
	lea esp, [esp+136]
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

vg_slhdsa_sha2_128s_sign:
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
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3168], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3172], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3176], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3180], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3200], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3204], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3208], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3212], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [ebx+3232], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [ebx+3236], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [ebx+3240], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [ebx+3244], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [ebx+3264], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [ebx+3268], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [ebx+3272], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [ebx+3276], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3296], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3300], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3304], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3308], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3808], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3812], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3816], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3820], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3424], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3428], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3432], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3436], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+6016], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+6020], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+6024], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+6028], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3552], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3556], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3560], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3564], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+8224], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+8228], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+8232], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+8236], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3680], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3684], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3688], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3692], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+10432], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+10436], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+10440], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+10444], eax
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
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+30560], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+30564], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+30568], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+30572], eax
	mov eax, 0
	mov DWORD PTR [ebx+30576], eax
	mov DWORD PTR [ebx+30580], eax
	mov DWORD PTR [ebx+30584], eax
	mov DWORD PTR [ebx+30588], eax
	mov DWORD PTR [ebx+30592], eax
	mov DWORD PTR [ebx+30596], eax
	mov DWORD PTR [ebx+30600], eax
	mov DWORD PTR [ebx+30604], eax
	mov DWORD PTR [ebx+30608], eax
	mov DWORD PTR [ebx+30612], eax
	mov DWORD PTR [ebx+30616], eax
	mov DWORD PTR [ebx+30620], eax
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
	call {vg_sha256_compress}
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
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37120
	mov ecx, 64
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+40]
	mov ecx, 16
	mov edi, 64
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 2808
	mov ecx, 2
	mov edi, 80
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+36]
	mov edi, 82
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+24]
	mov ecx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+36]
	add edi, 82
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37184
	mov eax, DWORD PTR [esp+36]
	add eax, DWORD PTR [esp+28]
	add eax, 82
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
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
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37120
	mov ecx, 64
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37184
	mov ecx, 32
	mov edi, 64
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+44]
	mov eax, 96
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+44]
	mov ecx, 16
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 3232
	mov ecx, 16
	mov edi, 16
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 3264
	mov ecx, 16
	mov edi, 32
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 2808
	mov ecx, 2
	mov edi, 48
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+36]
	mov edi, 50
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+24]
	mov ecx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+36]
	add edi, 50
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37248
	mov eax, DWORD PTR [esp+36]
	add eax, DWORD PTR [esp+28]
	add eax, 50
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+44]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+37216], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+37220], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+37224], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+37228], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+37232], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+37236], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+37240], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+37244], eax
	mov eax, 0
	mov DWORD PTR [ebx+37280], eax
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37216
	mov ecx, 68
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 30304
	mov eax, 68
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	call {vg_slhdsa_sha2_fors_128s}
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	call {vg_slhdsa_sha2_xmss_128s}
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
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-136]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	mov DWORD PTR [esp+128], ecx
	mov DWORD PTR [esp+132], ecx
	lea esp, [esp+136]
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

vg_slhdsa_sha2_128s_sign_deterministic:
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
	call {vg_slhdsa_sha2_128s_sign}
	lea esp, [esp+32]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-172]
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
	mov DWORD PTR [esp+160], ecx
	mov DWORD PTR [esp+164], ecx
	mov DWORD PTR [esp+168], ecx
	lea esp, [esp+172]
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

vg_slhdsa_sha2_128s_verify:
	push ebx
	push esi
	push edi
	push ebp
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
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3232], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3236], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3240], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3244], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3264], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3268], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3272], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3276], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3296], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3300], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3304], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3308], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3808], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3812], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3816], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3820], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3424], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3428], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3432], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3436], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+6016], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+6020], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+6024], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+6028], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3552], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3556], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3560], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3564], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+8224], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+8228], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+8232], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+8236], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3680], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3684], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3688], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3692], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+10432], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+10436], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+10440], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+10444], eax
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
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+30560], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+30564], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+30568], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+30572], eax
	mov eax, 0
	mov DWORD PTR [ebx+30576], eax
	mov DWORD PTR [ebx+30580], eax
	mov DWORD PTR [ebx+30584], eax
	mov DWORD PTR [ebx+30588], eax
	mov DWORD PTR [ebx+30592], eax
	mov DWORD PTR [ebx+30596], eax
	mov DWORD PTR [ebx+30600], eax
	mov DWORD PTR [ebx+30604], eax
	mov DWORD PTR [ebx+30608], eax
	mov DWORD PTR [ebx+30612], eax
	mov DWORD PTR [ebx+30616], eax
	mov DWORD PTR [ebx+30620], eax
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
	call {vg_sha256_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+40]
	mov ecx, 16
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 3232
	mov ecx, 16
	mov edi, 16
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 3264
	mov ecx, 16
	mov edi, 32
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 2808
	mov ecx, 2
	mov edi, 48
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+36]
	mov edi, 50
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, DWORD PTR [esp+24]
	mov ecx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+36]
	add edi, 50
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37248
	mov eax, DWORD PTR [esp+36]
	add eax, DWORD PTR [esp+28]
	add eax, 50
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+40]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+37216], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+37220], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+37224], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+37228], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+37232], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+37236], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+37240], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+37244], eax
	mov eax, 0
	mov DWORD PTR [ebx+37280], eax
	mov esi, ebx
	add esi, 36864
	push esi
	call {vg_sha256_init_core}
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 37216
	mov ecx, 68
	mov edi, 0
	mov eax, 0
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push esi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebx
	add esi, 36864
	mov ebp, ebx
	add ebp, 36960
	mov edx, ebx
	add edx, 30304
	mov eax, 68
	mov ecx, 0
	push ebp
	push edx
	push ecx
	push eax
	push esi
	call {vg_sha256_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	call {vg_slhdsa_sha2_forspk_128s}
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	bswap eax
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
	call {vg_slhdsa_sha2_xmsspk_128s}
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
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-100]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	mov DWORD PTR [esp+96], ecx
	lea esp, [esp+100]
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

vg_slhdsa_sha2_128s_public_key:
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ecx+32]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ecx+36]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ecx+40]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ecx+44]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ecx+48]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ecx+52]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ecx+56]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ecx+60]
	mov DWORD PTR [edx+28], eax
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
