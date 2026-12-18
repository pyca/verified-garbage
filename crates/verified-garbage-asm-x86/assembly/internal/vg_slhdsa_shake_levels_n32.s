// The functions of `src/internal/vg_slhdsa_shake_levels_n32.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_levels_n32:
	push ebx
	push esi
	push edi
	push ebp
	mov esi, DWORD PTR [esp+24]
	mov ebp, DWORD PTR [esp+28]
20:
	mov eax, DWORD PTR [ebx+2912]
	xor eax, 1
	mov DWORD PTR [ebx+2936], eax
	mov eax, 0
	mov DWORD PTR [ebx+2992], eax
	mov DWORD PTR [ebx+2996], eax
	mov DWORD PTR [ebx+3000], eax
	mov DWORD PTR [ebx+3004], eax
	mov DWORD PTR [ebx+3008], eax
	mov DWORD PTR [ebx+3012], eax
	mov DWORD PTR [ebx+3016], eax
	mov DWORD PTR [ebx+3020], eax
	mov edi, 0
21:
	mov eax, DWORD PTR [ebx+2952]
	add eax, edi
	xor eax, DWORD PTR [ebx+2936]
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, edi
	imul edx, edx, 32
	add edx, DWORD PTR [esp+20]
	mov eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [ebx+2992]
	mov DWORD PTR [ebx+2992], eax
	mov eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [ebx+2996]
	mov DWORD PTR [ebx+2996], eax
	mov eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [ebx+3000]
	mov DWORD PTR [ebx+3000], eax
	mov eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [ebx+3004]
	mov DWORD PTR [ebx+3004], eax
	mov eax, DWORD PTR [edx+16]
	and eax, ecx
	xor eax, DWORD PTR [ebx+3008]
	mov DWORD PTR [ebx+3008], eax
	mov eax, DWORD PTR [edx+20]
	and eax, ecx
	xor eax, DWORD PTR [ebx+3012]
	mov DWORD PTR [ebx+3012], eax
	mov eax, DWORD PTR [edx+24]
	and eax, ecx
	xor eax, DWORD PTR [ebx+3016]
	mov DWORD PTR [ebx+3016], eax
	mov eax, DWORD PTR [edx+28]
	and eax, ecx
	xor eax, DWORD PTR [ebx+3020]
	mov DWORD PTR [ebx+3020], eax
	add edi, 1
	cmp edi, esi
	jne 21b
	mov edx, ebp
	sub edx, DWORD PTR [esp+28]
	imul edx, edx, 32
	add edx, DWORD PTR [esp+32]
	mov eax, DWORD PTR [ebx+2992]
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+2996]
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3000]
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3004]
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3008]
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3012]
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3016]
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3020]
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	shr esi, 1
	mov edi, 0
22:
	mov edx, edi
	imul edx, edx, 64
	add edx, DWORD PTR [esp+20]
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3344], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3348], eax
	mov ecx, ebp
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3352], eax
	mov ecx, DWORD PTR [ebx+2960]
	add ecx, edi
	add ecx, 0
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3356], eax
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [ebx+3360], eax
	mov eax, DWORD PTR [edx+4]
	mov DWORD PTR [ebx+3364], eax
	mov eax, DWORD PTR [edx+8]
	mov DWORD PTR [ebx+3368], eax
	mov eax, DWORD PTR [edx+12]
	mov DWORD PTR [ebx+3372], eax
	mov eax, DWORD PTR [edx+16]
	mov DWORD PTR [ebx+3376], eax
	mov eax, DWORD PTR [edx+20]
	mov DWORD PTR [ebx+3380], eax
	mov eax, DWORD PTR [edx+24]
	mov DWORD PTR [ebx+3384], eax
	mov eax, DWORD PTR [edx+28]
	mov DWORD PTR [ebx+3388], eax
	mov eax, DWORD PTR [edx+32]
	mov DWORD PTR [ebx+3392], eax
	mov eax, DWORD PTR [edx+36]
	mov DWORD PTR [ebx+3396], eax
	mov eax, DWORD PTR [edx+40]
	mov DWORD PTR [ebx+3400], eax
	mov eax, DWORD PTR [edx+44]
	mov DWORD PTR [ebx+3404], eax
	mov eax, DWORD PTR [edx+48]
	mov DWORD PTR [ebx+3408], eax
	mov eax, DWORD PTR [edx+52]
	mov DWORD PTR [ebx+3412], eax
	mov eax, DWORD PTR [edx+56]
	mov DWORD PTR [ebx+3416], eax
	mov eax, DWORD PTR [edx+60]
	mov DWORD PTR [ebx+3420], eax
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3472], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3476], eax
	mov ecx, ebp
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3480], eax
	mov ecx, DWORD PTR [ebx+2960]
	add ecx, edi
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3484], eax
	mov eax, DWORD PTR [edx+64]
	mov DWORD PTR [ebx+3488], eax
	mov eax, DWORD PTR [edx+68]
	mov DWORD PTR [ebx+3492], eax
	mov eax, DWORD PTR [edx+72]
	mov DWORD PTR [ebx+3496], eax
	mov eax, DWORD PTR [edx+76]
	mov DWORD PTR [ebx+3500], eax
	mov eax, DWORD PTR [edx+80]
	mov DWORD PTR [ebx+3504], eax
	mov eax, DWORD PTR [edx+84]
	mov DWORD PTR [ebx+3508], eax
	mov eax, DWORD PTR [edx+88]
	mov DWORD PTR [ebx+3512], eax
	mov eax, DWORD PTR [edx+92]
	mov DWORD PTR [ebx+3516], eax
	mov eax, DWORD PTR [edx+96]
	mov DWORD PTR [ebx+3520], eax
	mov eax, DWORD PTR [edx+100]
	mov DWORD PTR [ebx+3524], eax
	mov eax, DWORD PTR [edx+104]
	mov DWORD PTR [ebx+3528], eax
	mov eax, DWORD PTR [edx+108]
	mov DWORD PTR [ebx+3532], eax
	mov eax, DWORD PTR [edx+112]
	mov DWORD PTR [ebx+3536], eax
	mov eax, DWORD PTR [edx+116]
	mov DWORD PTR [ebx+3540], eax
	mov eax, DWORD PTR [edx+120]
	mov DWORD PTR [ebx+3544], eax
	mov eax, DWORD PTR [edx+124]
	mov DWORD PTR [ebx+3548], eax
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3600], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3604], eax
	mov ecx, ebp
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3608], eax
	mov ecx, DWORD PTR [ebx+2960]
	add ecx, edi
	add ecx, 2
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3612], eax
	mov eax, DWORD PTR [edx+128]
	mov DWORD PTR [ebx+3616], eax
	mov eax, DWORD PTR [edx+132]
	mov DWORD PTR [ebx+3620], eax
	mov eax, DWORD PTR [edx+136]
	mov DWORD PTR [ebx+3624], eax
	mov eax, DWORD PTR [edx+140]
	mov DWORD PTR [ebx+3628], eax
	mov eax, DWORD PTR [edx+144]
	mov DWORD PTR [ebx+3632], eax
	mov eax, DWORD PTR [edx+148]
	mov DWORD PTR [ebx+3636], eax
	mov eax, DWORD PTR [edx+152]
	mov DWORD PTR [ebx+3640], eax
	mov eax, DWORD PTR [edx+156]
	mov DWORD PTR [ebx+3644], eax
	mov eax, DWORD PTR [edx+160]
	mov DWORD PTR [ebx+3648], eax
	mov eax, DWORD PTR [edx+164]
	mov DWORD PTR [ebx+3652], eax
	mov eax, DWORD PTR [edx+168]
	mov DWORD PTR [ebx+3656], eax
	mov eax, DWORD PTR [edx+172]
	mov DWORD PTR [ebx+3660], eax
	mov eax, DWORD PTR [edx+176]
	mov DWORD PTR [ebx+3664], eax
	mov eax, DWORD PTR [edx+180]
	mov DWORD PTR [ebx+3668], eax
	mov eax, DWORD PTR [edx+184]
	mov DWORD PTR [ebx+3672], eax
	mov eax, DWORD PTR [edx+188]
	mov DWORD PTR [ebx+3676], eax
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3728], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3732], eax
	mov ecx, ebp
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3736], eax
	mov ecx, DWORD PTR [ebx+2960]
	add ecx, edi
	add ecx, 3
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3740], eax
	mov eax, DWORD PTR [edx+192]
	mov DWORD PTR [ebx+3744], eax
	mov eax, DWORD PTR [edx+196]
	mov DWORD PTR [ebx+3748], eax
	mov eax, DWORD PTR [edx+200]
	mov DWORD PTR [ebx+3752], eax
	mov eax, DWORD PTR [edx+204]
	mov DWORD PTR [ebx+3756], eax
	mov eax, DWORD PTR [edx+208]
	mov DWORD PTR [ebx+3760], eax
	mov eax, DWORD PTR [edx+212]
	mov DWORD PTR [ebx+3764], eax
	mov eax, DWORD PTR [edx+216]
	mov DWORD PTR [ebx+3768], eax
	mov eax, DWORD PTR [edx+220]
	mov DWORD PTR [ebx+3772], eax
	mov eax, DWORD PTR [edx+224]
	mov DWORD PTR [ebx+3776], eax
	mov eax, DWORD PTR [edx+228]
	mov DWORD PTR [ebx+3780], eax
	mov eax, DWORD PTR [edx+232]
	mov DWORD PTR [ebx+3784], eax
	mov eax, DWORD PTR [edx+236]
	mov DWORD PTR [ebx+3788], eax
	mov eax, DWORD PTR [edx+240]
	mov DWORD PTR [ebx+3792], eax
	mov eax, DWORD PTR [edx+244]
	mov DWORD PTR [ebx+3796], eax
	mov eax, DWORD PTR [edx+248]
	mov DWORD PTR [ebx+3800], eax
	mov eax, DWORD PTR [edx+252]
	mov DWORD PTR [ebx+3804], eax
	mov eax, ebx
	add eax, 31648
	push eax
	mov eax, ebx
	add eax, 3296
	mov ecx, 128
	mov edx, 128
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_thash4_n32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, edi
	imul edx, edx, 32
	add edx, DWORD PTR [esp+20]
	mov eax, DWORD PTR [ebx+3360]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3364]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3368]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3372]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3376]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3380]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3384]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3388]
	mov DWORD PTR [edx+28], eax
	mov eax, DWORD PTR [ebx+3488]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [ebx+3492]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [ebx+3496]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [ebx+3500]
	mov DWORD PTR [edx+44], eax
	mov eax, DWORD PTR [ebx+3504]
	mov DWORD PTR [edx+48], eax
	mov eax, DWORD PTR [ebx+3508]
	mov DWORD PTR [edx+52], eax
	mov eax, DWORD PTR [ebx+3512]
	mov DWORD PTR [edx+56], eax
	mov eax, DWORD PTR [ebx+3516]
	mov DWORD PTR [edx+60], eax
	mov eax, DWORD PTR [ebx+3616]
	mov DWORD PTR [edx+64], eax
	mov eax, DWORD PTR [ebx+3620]
	mov DWORD PTR [edx+68], eax
	mov eax, DWORD PTR [ebx+3624]
	mov DWORD PTR [edx+72], eax
	mov eax, DWORD PTR [ebx+3628]
	mov DWORD PTR [edx+76], eax
	mov eax, DWORD PTR [ebx+3632]
	mov DWORD PTR [edx+80], eax
	mov eax, DWORD PTR [ebx+3636]
	mov DWORD PTR [edx+84], eax
	mov eax, DWORD PTR [ebx+3640]
	mov DWORD PTR [edx+88], eax
	mov eax, DWORD PTR [ebx+3644]
	mov DWORD PTR [edx+92], eax
	mov eax, DWORD PTR [ebx+3744]
	mov DWORD PTR [edx+96], eax
	mov eax, DWORD PTR [ebx+3748]
	mov DWORD PTR [edx+100], eax
	mov eax, DWORD PTR [ebx+3752]
	mov DWORD PTR [edx+104], eax
	mov eax, DWORD PTR [ebx+3756]
	mov DWORD PTR [edx+108], eax
	mov eax, DWORD PTR [ebx+3760]
	mov DWORD PTR [edx+112], eax
	mov eax, DWORD PTR [ebx+3764]
	mov DWORD PTR [edx+116], eax
	mov eax, DWORD PTR [ebx+3768]
	mov DWORD PTR [edx+120], eax
	mov eax, DWORD PTR [ebx+3772]
	mov DWORD PTR [edx+124], eax
	add edi, 4
	cmp edi, esi
	jb 22b
	mov eax, DWORD PTR [ebx+2912]
	shr eax, 1
	mov DWORD PTR [ebx+2912], eax
	mov eax, DWORD PTR [ebx+2952]
	shr eax, 1
	mov DWORD PTR [ebx+2952], eax
	mov eax, DWORD PTR [ebx+2960]
	shr eax, 1
	mov DWORD PTR [ebx+2960], eax
	add ebp, 1
	cmp esi, 1
	jne 20b
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
