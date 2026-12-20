// The functions of `src/internal/vg_slhdsa_sha2_128s_keygen_shared.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen_shared:
	push ebx
	push esi
	push edi
	push ebp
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
	call {vg_slhdsa_sha2_xmss_128s_s64}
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
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
