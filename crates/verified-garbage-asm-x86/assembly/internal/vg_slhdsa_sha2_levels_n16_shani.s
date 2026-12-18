// The functions of `src/internal/vg_slhdsa_sha2_levels_n16_shani.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_levels_n16_shani:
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
	imul edx, edx, 16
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
	add edi, 1
	cmp edi, esi
	jne 21b
	mov edx, ebp
	sub edx, DWORD PTR [esp+28]
	imul edx, edx, 16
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
	shr esi, 1
	mov edi, 0
22:
	mov edx, edi
	imul edx, edx, 32
	add edx, DWORD PTR [esp+20]
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov ecx, ebp
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov ecx, DWORD PTR [ebx+2960]
	add ecx, edi
	add ecx, 0
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [ebx+3344], eax
	mov eax, DWORD PTR [edx+4]
	mov DWORD PTR [ebx+3348], eax
	mov eax, DWORD PTR [edx+8]
	mov DWORD PTR [ebx+3352], eax
	mov eax, DWORD PTR [edx+12]
	mov DWORD PTR [ebx+3356], eax
	mov eax, DWORD PTR [edx+16]
	mov DWORD PTR [ebx+3360], eax
	mov eax, DWORD PTR [edx+20]
	mov DWORD PTR [ebx+3364], eax
	mov eax, DWORD PTR [edx+24]
	mov DWORD PTR [ebx+3368], eax
	mov eax, DWORD PTR [edx+28]
	mov DWORD PTR [ebx+3372], eax
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov ecx, ebp
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov ecx, DWORD PTR [ebx+2960]
	add ecx, edi
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov eax, DWORD PTR [edx+32]
	mov DWORD PTR [ebx+3472], eax
	mov eax, DWORD PTR [edx+36]
	mov DWORD PTR [ebx+3476], eax
	mov eax, DWORD PTR [edx+40]
	mov DWORD PTR [ebx+3480], eax
	mov eax, DWORD PTR [edx+44]
	mov DWORD PTR [ebx+3484], eax
	mov eax, DWORD PTR [edx+48]
	mov DWORD PTR [ebx+3488], eax
	mov eax, DWORD PTR [edx+52]
	mov DWORD PTR [ebx+3492], eax
	mov eax, DWORD PTR [edx+56]
	mov DWORD PTR [ebx+3496], eax
	mov eax, DWORD PTR [edx+60]
	mov DWORD PTR [ebx+3500], eax
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov ecx, ebp
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov ecx, DWORD PTR [ebx+2960]
	add ecx, edi
	add ecx, 2
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov eax, DWORD PTR [edx+64]
	mov DWORD PTR [ebx+3600], eax
	mov eax, DWORD PTR [edx+68]
	mov DWORD PTR [ebx+3604], eax
	mov eax, DWORD PTR [edx+72]
	mov DWORD PTR [ebx+3608], eax
	mov eax, DWORD PTR [edx+76]
	mov DWORD PTR [ebx+3612], eax
	mov eax, DWORD PTR [edx+80]
	mov DWORD PTR [ebx+3616], eax
	mov eax, DWORD PTR [edx+84]
	mov DWORD PTR [ebx+3620], eax
	mov eax, DWORD PTR [edx+88]
	mov DWORD PTR [ebx+3624], eax
	mov eax, DWORD PTR [edx+92]
	mov DWORD PTR [ebx+3628], eax
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov ecx, ebp
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov ecx, DWORD PTR [ebx+2960]
	add ecx, edi
	add ecx, 3
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3724], eax
	mov eax, DWORD PTR [edx+96]
	mov DWORD PTR [ebx+3728], eax
	mov eax, DWORD PTR [edx+100]
	mov DWORD PTR [ebx+3732], eax
	mov eax, DWORD PTR [edx+104]
	mov DWORD PTR [ebx+3736], eax
	mov eax, DWORD PTR [edx+108]
	mov DWORD PTR [ebx+3740], eax
	mov eax, DWORD PTR [edx+112]
	mov DWORD PTR [ebx+3744], eax
	mov eax, DWORD PTR [edx+116]
	mov DWORD PTR [ebx+3748], eax
	mov eax, DWORD PTR [edx+120]
	mov DWORD PTR [ebx+3752], eax
	mov eax, DWORD PTR [edx+124]
	mov DWORD PTR [ebx+3756], eax
	mov eax, ebx
	add eax, 31648
	push eax
	mov eax, ebx
	add eax, 3296
	mov ecx, 128
	mov edx, 80
	push edx
	push ecx
	push eax
	call {vg_slhdsa_sha2_thash4_n16_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, edi
	imul edx, edx, 16
	add edx, DWORD PTR [esp+20]
	mov eax, DWORD PTR [ebx+3344]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3348]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3352]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3356]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3472]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3476]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3480]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3484]
	mov DWORD PTR [edx+28], eax
	mov eax, DWORD PTR [ebx+3600]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [ebx+3604]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [ebx+3608]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [ebx+3612]
	mov DWORD PTR [edx+44], eax
	mov eax, DWORD PTR [ebx+3728]
	mov DWORD PTR [edx+48], eax
	mov eax, DWORD PTR [ebx+3732]
	mov DWORD PTR [edx+52], eax
	mov eax, DWORD PTR [ebx+3736]
	mov DWORD PTR [edx+56], eax
	mov eax, DWORD PTR [ebx+3740]
	mov DWORD PTR [edx+60], eax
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
