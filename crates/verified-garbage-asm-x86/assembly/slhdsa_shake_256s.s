// The functions of `src/slhdsa_shake_256s.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_keygen:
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
	mov DWORD PTR [ebx+3184], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3188], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3192], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3196], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [ebx+3200], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [ebx+3204], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [ebx+3208], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [ebx+3212], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [ebx+3216], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [ebx+3220], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [ebx+3224], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [ebx+3228], eax
	mov eax, DWORD PTR [esi+64]
	mov DWORD PTR [ebx+3232], eax
	mov eax, DWORD PTR [esi+68]
	mov DWORD PTR [ebx+3236], eax
	mov eax, DWORD PTR [esi+72]
	mov DWORD PTR [ebx+3240], eax
	mov eax, DWORD PTR [esi+76]
	mov DWORD PTR [ebx+3244], eax
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [ebx+3248], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [ebx+3252], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [ebx+3256], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [ebx+3260], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3296], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3300], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3304], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3308], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3312], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3316], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3320], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3324], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3808], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3812], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3816], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3820], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3824], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3828], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3832], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3836], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3424], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3428], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3432], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3436], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3440], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3444], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3448], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3452], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+6016], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+6020], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+6024], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+6028], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+6032], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+6036], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+6040], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+6044], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3552], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3556], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3560], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3564], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3568], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3572], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3576], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3580], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+8224], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+8228], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+8232], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+8236], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+8240], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+8244], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+8248], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+8252], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3680], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3684], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3688], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3692], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3696], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3700], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3704], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3708], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+10432], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+10436], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+10440], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+10444], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+10448], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+10452], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+10456], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+10460], eax
	mov eax, 0
	mov DWORD PTR [ebx+2784], eax
	mov DWORD PTR [ebx+2792], eax
	mov esi, 7
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3840], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3844], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3848], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3852], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+6048], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+6052], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+6056], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+6060], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+8256], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+8260], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+8264], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+8268], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3724], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+10464], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+10468], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+10472], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+10476], eax
	mov eax, ebx
	add eax, 32160
	mov ecx, 1073741824
	push ecx
	push eax
	call {vg_slhdsa_shake_xmss_256s}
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
	mov eax, DWORD PTR [ebx+30512]
	mov DWORD PTR [ebx+3280], eax
	mov eax, DWORD PTR [ebx+30516]
	mov DWORD PTR [ebx+3284], eax
	mov eax, DWORD PTR [ebx+30520]
	mov DWORD PTR [ebx+3288], eax
	mov eax, DWORD PTR [ebx+30524]
	mov DWORD PTR [ebx+3292], eax
	mov esi, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [ebx+3184]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [ebx+3188]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [ebx+3192]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [ebx+3196]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebx+3200]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [ebx+3204]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [ebx+3208]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [ebx+3212]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [ebx+3216]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [ebx+3220]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [ebx+3224]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [ebx+3228]
	mov DWORD PTR [esi+60], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [esi+80], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [esi+84], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [esi+88], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [ebx+3264]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [ebx+3268]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [ebx+3272]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [ebx+3276]
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [ebx+3280]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [ebx+3284]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [ebx+3288]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [ebx+3292]
	mov DWORD PTR [esi+124], eax
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebx+3264]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [ebx+3268]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [ebx+3272]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [ebx+3276]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [ebx+3280]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [ebx+3284]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [ebx+3288]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [ebx+3292]
	mov DWORD PTR [esi+60], eax
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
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
	ret
	.p2align 6

vg_slhdsa_shake_256s_sign:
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
	mov DWORD PTR [ebx+3184], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3188], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3192], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3196], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [ebx+3200], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [ebx+3204], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [ebx+3208], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [ebx+3212], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [ebx+3216], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [ebx+3220], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [ebx+3224], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [ebx+3228], eax
	mov eax, DWORD PTR [esi+64]
	mov DWORD PTR [ebx+3232], eax
	mov eax, DWORD PTR [esi+68]
	mov DWORD PTR [ebx+3236], eax
	mov eax, DWORD PTR [esi+72]
	mov DWORD PTR [ebx+3240], eax
	mov eax, DWORD PTR [esi+76]
	mov DWORD PTR [ebx+3244], eax
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [ebx+3248], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [ebx+3252], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [ebx+3256], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [ebx+3260], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [ebx+3264], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [ebx+3268], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [ebx+3272], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [ebx+3276], eax
	mov eax, DWORD PTR [esi+112]
	mov DWORD PTR [ebx+3280], eax
	mov eax, DWORD PTR [esi+116]
	mov DWORD PTR [ebx+3284], eax
	mov eax, DWORD PTR [esi+120]
	mov DWORD PTR [ebx+3288], eax
	mov eax, DWORD PTR [esi+124]
	mov DWORD PTR [ebx+3292], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3296], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3300], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3304], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3308], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3312], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3316], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3320], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3324], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3808], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3812], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3816], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3820], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3824], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3828], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3832], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3836], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3424], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3428], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3432], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3436], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3440], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3444], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3448], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3452], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+6016], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+6020], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+6024], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+6028], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+6032], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+6036], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+6040], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+6044], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3552], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3556], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3560], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3564], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3568], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3572], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3576], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3580], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+8224], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+8228], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+8232], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+8236], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+8240], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+8244], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+8248], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+8252], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3680], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3684], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3688], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3692], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3696], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3700], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3704], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3708], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+10432], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+10436], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+10440], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+10444], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+10448], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+10452], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+10456], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+10460], eax
	mov eax, DWORD PTR [esp+36]
	imul eax, eax, 256
	mov DWORD PTR [ebx+2808], eax
	mov eax, 0
	mov DWORD PTR [ebx+30560], eax
	mov DWORD PTR [ebx+30564], eax
	mov DWORD PTR [ebx+30568], eax
	mov DWORD PTR [ebx+30572], eax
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
	mov DWORD PTR [ebx+30624], eax
	mov DWORD PTR [ebx+30628], eax
	mov DWORD PTR [ebx+30632], eax
	mov DWORD PTR [ebx+30636], eax
	mov DWORD PTR [ebx+30640], eax
	mov DWORD PTR [ebx+30644], eax
	mov DWORD PTR [ebx+30648], eax
	mov DWORD PTR [ebx+30652], eax
	mov DWORD PTR [ebx+30656], eax
	mov DWORD PTR [ebx+30660], eax
	mov DWORD PTR [ebx+30664], eax
	mov DWORD PTR [ebx+30668], eax
	mov DWORD PTR [ebx+30672], eax
	mov DWORD PTR [ebx+30676], eax
	mov DWORD PTR [ebx+30680], eax
	mov DWORD PTR [ebx+30684], eax
	mov DWORD PTR [ebx+30688], eax
	mov DWORD PTR [ebx+30692], eax
	mov DWORD PTR [ebx+30696], eax
	mov DWORD PTR [ebx+30700], eax
	mov DWORD PTR [ebx+30704], eax
	mov DWORD PTR [ebx+30708], eax
	mov DWORD PTR [ebx+30712], eax
	mov DWORD PTR [ebx+30716], eax
	mov DWORD PTR [ebx+30720], eax
	mov DWORD PTR [ebx+30724], eax
	mov DWORD PTR [ebx+30728], eax
	mov DWORD PTR [ebx+30732], eax
	mov DWORD PTR [ebx+30736], eax
	mov DWORD PTR [ebx+30740], eax
	mov DWORD PTR [ebx+30744], eax
	mov DWORD PTR [ebx+30748], eax
	mov DWORD PTR [ebx+30752], eax
	mov DWORD PTR [ebx+30756], eax
	mov edx, 0
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 3200
	mov edi, 32
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, 32
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+40]
	mov edi, 32
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, 64
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 2808
	mov edi, 2
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+32]
	mov edi, DWORD PTR [esp+36]
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+24]
	mov edi, DWORD PTR [esp+28]
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edi, 32
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov eax, 0
	mov DWORD PTR [ebx+30560], eax
	mov DWORD PTR [ebx+30564], eax
	mov DWORD PTR [ebx+30568], eax
	mov DWORD PTR [ebx+30572], eax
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
	mov DWORD PTR [ebx+30624], eax
	mov DWORD PTR [ebx+30628], eax
	mov DWORD PTR [ebx+30632], eax
	mov DWORD PTR [ebx+30636], eax
	mov DWORD PTR [ebx+30640], eax
	mov DWORD PTR [ebx+30644], eax
	mov DWORD PTR [ebx+30648], eax
	mov DWORD PTR [ebx+30652], eax
	mov DWORD PTR [ebx+30656], eax
	mov DWORD PTR [ebx+30660], eax
	mov DWORD PTR [ebx+30664], eax
	mov DWORD PTR [ebx+30668], eax
	mov DWORD PTR [ebx+30672], eax
	mov DWORD PTR [ebx+30676], eax
	mov DWORD PTR [ebx+30680], eax
	mov DWORD PTR [ebx+30684], eax
	mov DWORD PTR [ebx+30688], eax
	mov DWORD PTR [ebx+30692], eax
	mov DWORD PTR [ebx+30696], eax
	mov DWORD PTR [ebx+30700], eax
	mov DWORD PTR [ebx+30704], eax
	mov DWORD PTR [ebx+30708], eax
	mov DWORD PTR [ebx+30712], eax
	mov DWORD PTR [ebx+30716], eax
	mov DWORD PTR [ebx+30720], eax
	mov DWORD PTR [ebx+30724], eax
	mov DWORD PTR [ebx+30728], eax
	mov DWORD PTR [ebx+30732], eax
	mov DWORD PTR [ebx+30736], eax
	mov DWORD PTR [ebx+30740], eax
	mov DWORD PTR [ebx+30744], eax
	mov DWORD PTR [ebx+30748], eax
	mov DWORD PTR [ebx+30752], eax
	mov DWORD PTR [ebx+30756], eax
	mov edx, 0
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+44]
	mov edi, 32
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, 32
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 3232
	mov edi, 32
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, 64
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 3264
	mov edi, 32
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, 96
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 2808
	mov edi, 2
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+32]
	mov edi, DWORD PTR [esp+36]
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+24]
	mov edi, DWORD PTR [esp+28]
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edi, 47
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov eax, DWORD PTR [ebx+30343]
	bswap eax
	mov ecx, DWORD PTR [ebx+30347]
	bswap ecx
	shr ecx, 8
	mov edx, eax
	imul edx, edx, 16777216
	or ecx, edx
	shr eax, 8
	and eax, 16777215
	mov DWORD PTR [ebx+2792], eax
	mov DWORD PTR [ebx+2784], ecx
	mov eax, DWORD PTR [ebx+30350]
	bswap eax
	shr eax, 24
	and eax, 255
	mov DWORD PTR [ebx+2800], eax
	mov esi, 0
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3840], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3844], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3848], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3852], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+6048], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+6052], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+6056], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+6060], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+8256], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+8260], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+8264], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+8268], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3724], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+10464], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+10468], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+10472], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+10476], eax
	mov eax, DWORD PTR [esp+44]
	add eax, 32
	mov ecx, DWORD PTR [ebx+2800]
	push ecx
	push eax
	call {vg_slhdsa_shake_fors_256s}
	pop eax
	pop eax
	mov esi, 0
	mov edi, DWORD PTR [esp+44]
	add edi, 10592
22:
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3840], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3844], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3848], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3852], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+6048], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+6052], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+6056], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+6060], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+8256], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+8260], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+8264], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+8268], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3724], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+10464], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+10468], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+10472], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+10476], eax
	mov eax, edi
	mov ecx, DWORD PTR [ebx+2800]
	push ecx
	push eax
	call {vg_slhdsa_shake_xmss_256s}
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+2784]
	mov ecx, eax
	and ecx, 255
	mov DWORD PTR [ebx+2800], ecx
	shr eax, 8
	mov ecx, DWORD PTR [ebx+2792]
	mov edx, ecx
	imul edx, edx, 16777216
	or eax, edx
	mov DWORD PTR [ebx+2784], eax
	shr ecx, 8
	mov DWORD PTR [ebx+2792], ecx
	add edi, 2400
	add esi, 1
	cmp esi, 8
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
	ret
	.p2align 6

vg_slhdsa_shake_256s_sign_deterministic:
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
	add eax, 64
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+28], eax
	call {vg_slhdsa_shake_256s_sign}
	lea esp, [esp+32]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-164]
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
	lea esp, [esp+164]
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

vg_slhdsa_shake_256s_verify:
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
	cmp eax, 29792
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
	mov DWORD PTR [ebx+3248], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3252], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3256], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3260], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [ebx+3264], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [ebx+3268], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [ebx+3272], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [ebx+3276], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [ebx+3280], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [ebx+3284], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [ebx+3288], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [ebx+3292], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3296], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3300], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3304], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3308], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3312], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3316], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3320], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3324], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3808], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3812], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3816], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3820], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3824], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3828], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3832], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3836], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3424], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3428], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3432], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3436], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3440], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3444], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3448], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3452], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+6016], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+6020], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+6024], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+6028], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+6032], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+6036], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+6040], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+6044], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3552], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3556], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3560], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3564], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3568], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3572], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3576], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3580], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+8224], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+8228], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+8232], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+8236], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+8240], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+8244], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+8248], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+8252], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+3680], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+3684], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+3688], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+3692], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+3696], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+3700], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+3704], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+3708], eax
	mov eax, DWORD PTR [ebx+3232]
	mov DWORD PTR [ebx+10432], eax
	mov eax, DWORD PTR [ebx+3236]
	mov DWORD PTR [ebx+10436], eax
	mov eax, DWORD PTR [ebx+3240]
	mov DWORD PTR [ebx+10440], eax
	mov eax, DWORD PTR [ebx+3244]
	mov DWORD PTR [ebx+10444], eax
	mov eax, DWORD PTR [ebx+3248]
	mov DWORD PTR [ebx+10448], eax
	mov eax, DWORD PTR [ebx+3252]
	mov DWORD PTR [ebx+10452], eax
	mov eax, DWORD PTR [ebx+3256]
	mov DWORD PTR [ebx+10456], eax
	mov eax, DWORD PTR [ebx+3260]
	mov DWORD PTR [ebx+10460], eax
	mov eax, DWORD PTR [esp+36]
	imul eax, eax, 256
	mov DWORD PTR [ebx+2808], eax
	mov eax, 0
	mov DWORD PTR [ebx+30560], eax
	mov DWORD PTR [ebx+30564], eax
	mov DWORD PTR [ebx+30568], eax
	mov DWORD PTR [ebx+30572], eax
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
	mov DWORD PTR [ebx+30624], eax
	mov DWORD PTR [ebx+30628], eax
	mov DWORD PTR [ebx+30632], eax
	mov DWORD PTR [ebx+30636], eax
	mov DWORD PTR [ebx+30640], eax
	mov DWORD PTR [ebx+30644], eax
	mov DWORD PTR [ebx+30648], eax
	mov DWORD PTR [ebx+30652], eax
	mov DWORD PTR [ebx+30656], eax
	mov DWORD PTR [ebx+30660], eax
	mov DWORD PTR [ebx+30664], eax
	mov DWORD PTR [ebx+30668], eax
	mov DWORD PTR [ebx+30672], eax
	mov DWORD PTR [ebx+30676], eax
	mov DWORD PTR [ebx+30680], eax
	mov DWORD PTR [ebx+30684], eax
	mov DWORD PTR [ebx+30688], eax
	mov DWORD PTR [ebx+30692], eax
	mov DWORD PTR [ebx+30696], eax
	mov DWORD PTR [ebx+30700], eax
	mov DWORD PTR [ebx+30704], eax
	mov DWORD PTR [ebx+30708], eax
	mov DWORD PTR [ebx+30712], eax
	mov DWORD PTR [ebx+30716], eax
	mov DWORD PTR [ebx+30720], eax
	mov DWORD PTR [ebx+30724], eax
	mov DWORD PTR [ebx+30728], eax
	mov DWORD PTR [ebx+30732], eax
	mov DWORD PTR [ebx+30736], eax
	mov DWORD PTR [ebx+30740], eax
	mov DWORD PTR [ebx+30744], eax
	mov DWORD PTR [ebx+30748], eax
	mov DWORD PTR [ebx+30752], eax
	mov DWORD PTR [ebx+30756], eax
	mov edx, 0
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+40]
	mov edi, 32
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, 32
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 3232
	mov edi, 32
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, 64
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 3264
	mov edi, 32
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, 96
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, ebx
	add esi, 2808
	mov edi, 2
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+32]
	mov edi, DWORD PTR [esp+36]
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edx, eax
	mov eax, ebx
	add eax, 30560
	mov ecx, 136
	mov esi, DWORD PTR [esp+24]
	mov edi, DWORD PTR [esp+28]
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov edi, 47
	mov ebp, ebx
	add ebp, 32160
	push ebp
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
	mov eax, DWORD PTR [ebx+30343]
	bswap eax
	mov ecx, DWORD PTR [ebx+30347]
	bswap ecx
	shr ecx, 8
	mov edx, eax
	imul edx, edx, 16777216
	or ecx, edx
	shr eax, 8
	and eax, 16777215
	mov DWORD PTR [ebx+2792], eax
	mov DWORD PTR [ebx+2784], ecx
	mov eax, DWORD PTR [ebx+30350]
	bswap eax
	shr eax, 24
	and eax, 255
	mov DWORD PTR [ebx+2800], eax
	mov esi, 0
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3840], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3844], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3848], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3852], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+6048], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+6052], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+6056], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+6060], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+8256], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+8260], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+8264], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+8268], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3724], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+10464], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+10468], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+10472], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+10476], eax
	mov eax, DWORD PTR [esp+40]
	add eax, 32
	mov ecx, DWORD PTR [ebx+2800]
	push ecx
	push eax
	call {vg_slhdsa_shake_forspk_256s}
	pop eax
	pop eax
	mov esi, 0
	mov edi, DWORD PTR [esp+40]
	add edi, 10592
24:
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3840], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3844], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3848], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3852], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+6048], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+6052], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+6056], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+6060], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+8256], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+8260], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+8264], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+8268], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+3724], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+10464], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+10468], eax
	mov eax, DWORD PTR [ebx+2792]
	bswap eax
	mov DWORD PTR [ebx+10472], eax
	mov eax, DWORD PTR [ebx+2784]
	bswap eax
	mov DWORD PTR [ebx+10476], eax
	mov eax, edi
	mov ecx, DWORD PTR [ebx+2800]
	push ecx
	push eax
	call {vg_slhdsa_shake_xmsspk_256s}
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+2784]
	mov ecx, eax
	and ecx, 255
	mov DWORD PTR [ebx+2800], ecx
	shr eax, 8
	mov ecx, DWORD PTR [ebx+2792]
	mov edx, ecx
	imul edx, edx, 16777216
	or eax, edx
	mov DWORD PTR [ebx+2784], eax
	shr ecx, 8
	mov DWORD PTR [ebx+2792], ecx
	add edi, 2400
	add esi, 1
	cmp esi, 8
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
	mov ecx, DWORD PTR [ebx+30512]
	xor ecx, DWORD PTR [ebx+3280]
	or eax, ecx
	mov ecx, DWORD PTR [ebx+30516]
	xor ecx, DWORD PTR [ebx+3284]
	or eax, ecx
	mov ecx, DWORD PTR [ebx+30520]
	xor ecx, DWORD PTR [ebx+3288]
	or eax, ecx
	mov ecx, DWORD PTR [ebx+30524]
	xor ecx, DWORD PTR [ebx+3292]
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
	ret
	.p2align 6

vg_slhdsa_shake_256s_public_key:
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ecx+64]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ecx+68]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ecx+72]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ecx+76]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ecx+80]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ecx+84]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ecx+88]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ecx+92]
	mov DWORD PTR [edx+28], eax
	mov eax, DWORD PTR [ecx+96]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [ecx+100]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [ecx+104]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [ecx+108]
	mov DWORD PTR [edx+44], eax
	mov eax, DWORD PTR [ecx+112]
	mov DWORD PTR [edx+48], eax
	mov eax, DWORD PTR [ecx+116]
	mov DWORD PTR [edx+52], eax
	mov eax, DWORD PTR [ecx+120]
	mov DWORD PTR [edx+56], eax
	mov eax, DWORD PTR [ecx+124]
	mov DWORD PTR [edx+60], eax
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
