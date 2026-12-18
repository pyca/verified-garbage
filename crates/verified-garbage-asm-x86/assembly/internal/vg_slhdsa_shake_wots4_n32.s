// The functions of `src/internal/vg_slhdsa_shake_wots4_n32.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_wots4_n32:
	push ebx
	push esi
	push edi
	push ebp
	mov ecx, DWORD PTR [esp+20]
	add ecx, 0
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3348], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3860], eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+3856], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3864], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3868], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3476], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+6068], eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+6064], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+6072], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+6076], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 2
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3604], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+8276], eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+8272], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+8280], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+8284], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 3
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3732], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+10484], eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+10480], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+10488], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+10492], eax
	mov esi, 0
20:
	mov eax, 5
	bswap eax
	mov DWORD PTR [ebx+3344], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3352], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3356], eax
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [ebx+3360], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [ebx+3364], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [ebx+3368], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [ebx+3372], eax
	mov eax, DWORD PTR [ebx+3184]
	mov DWORD PTR [ebx+3376], eax
	mov eax, DWORD PTR [ebx+3188]
	mov DWORD PTR [ebx+3380], eax
	mov eax, DWORD PTR [ebx+3192]
	mov DWORD PTR [ebx+3384], eax
	mov eax, DWORD PTR [ebx+3196]
	mov DWORD PTR [ebx+3388], eax
	mov eax, 5
	bswap eax
	mov DWORD PTR [ebx+3472], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3480], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3484], eax
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [ebx+3488], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [ebx+3492], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [ebx+3496], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [ebx+3500], eax
	mov eax, DWORD PTR [ebx+3184]
	mov DWORD PTR [ebx+3504], eax
	mov eax, DWORD PTR [ebx+3188]
	mov DWORD PTR [ebx+3508], eax
	mov eax, DWORD PTR [ebx+3192]
	mov DWORD PTR [ebx+3512], eax
	mov eax, DWORD PTR [ebx+3196]
	mov DWORD PTR [ebx+3516], eax
	mov eax, 5
	bswap eax
	mov DWORD PTR [ebx+3600], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3608], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3612], eax
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [ebx+3616], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [ebx+3620], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [ebx+3624], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [ebx+3628], eax
	mov eax, DWORD PTR [ebx+3184]
	mov DWORD PTR [ebx+3632], eax
	mov eax, DWORD PTR [ebx+3188]
	mov DWORD PTR [ebx+3636], eax
	mov eax, DWORD PTR [ebx+3192]
	mov DWORD PTR [ebx+3640], eax
	mov eax, DWORD PTR [ebx+3196]
	mov DWORD PTR [ebx+3644], eax
	mov eax, 5
	bswap eax
	mov DWORD PTR [ebx+3728], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3736], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3740], eax
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [ebx+3744], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [ebx+3748], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [ebx+3752], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [ebx+3756], eax
	mov eax, DWORD PTR [ebx+3184]
	mov DWORD PTR [ebx+3760], eax
	mov eax, DWORD PTR [ebx+3188]
	mov DWORD PTR [ebx+3764], eax
	mov eax, DWORD PTR [ebx+3192]
	mov DWORD PTR [ebx+3768], eax
	mov eax, DWORD PTR [ebx+3196]
	mov DWORD PTR [ebx+3772], eax
	mov eax, ebx
	add eax, 31648
	push eax
	mov eax, ebx
	add eax, 3296
	mov ecx, 128
	mov edx, 96
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_thash4_n32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3344], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3472], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3600], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3728], eax
	mov edi, 0
21:
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov ebp, esi
	imul ebp, ebp, 32
	add ebp, DWORD PTR [esp+24]
	mov eax, DWORD PTR [esp+20]
	add eax, 0
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3360]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3364]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3368]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3372]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [ebx+3376]
	xor eax, DWORD PTR [ebp+16]
	and eax, ecx
	xor eax, DWORD PTR [ebp+16]
	mov DWORD PTR [ebp+16], eax
	mov eax, DWORD PTR [ebx+3380]
	xor eax, DWORD PTR [ebp+20]
	and eax, ecx
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+20], eax
	mov eax, DWORD PTR [ebx+3384]
	xor eax, DWORD PTR [ebp+24]
	and eax, ecx
	xor eax, DWORD PTR [ebp+24]
	mov DWORD PTR [ebp+24], eax
	mov eax, DWORD PTR [ebx+3388]
	xor eax, DWORD PTR [ebp+28]
	and eax, ecx
	xor eax, DWORD PTR [ebp+28]
	mov DWORD PTR [ebp+28], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 1
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3488]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3492]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3496]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3500]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [ebx+3504]
	xor eax, DWORD PTR [ebp+16]
	and eax, ecx
	xor eax, DWORD PTR [ebp+16]
	mov DWORD PTR [ebp+16], eax
	mov eax, DWORD PTR [ebx+3508]
	xor eax, DWORD PTR [ebp+20]
	and eax, ecx
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+20], eax
	mov eax, DWORD PTR [ebx+3512]
	xor eax, DWORD PTR [ebp+24]
	and eax, ecx
	xor eax, DWORD PTR [ebp+24]
	mov DWORD PTR [ebp+24], eax
	mov eax, DWORD PTR [ebx+3516]
	xor eax, DWORD PTR [ebp+28]
	and eax, ecx
	xor eax, DWORD PTR [ebp+28]
	mov DWORD PTR [ebp+28], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 2
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3616]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3620]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3624]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3628]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [ebx+3632]
	xor eax, DWORD PTR [ebp+16]
	and eax, ecx
	xor eax, DWORD PTR [ebp+16]
	mov DWORD PTR [ebp+16], eax
	mov eax, DWORD PTR [ebx+3636]
	xor eax, DWORD PTR [ebp+20]
	and eax, ecx
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+20], eax
	mov eax, DWORD PTR [ebx+3640]
	xor eax, DWORD PTR [ebp+24]
	and eax, ecx
	xor eax, DWORD PTR [ebp+24]
	mov DWORD PTR [ebp+24], eax
	mov eax, DWORD PTR [ebx+3644]
	xor eax, DWORD PTR [ebp+28]
	and eax, ecx
	xor eax, DWORD PTR [ebp+28]
	mov DWORD PTR [ebp+28], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 3
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3744]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3748]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3752]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3756]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [ebx+3760]
	xor eax, DWORD PTR [ebp+16]
	and eax, ecx
	xor eax, DWORD PTR [ebp+16]
	mov DWORD PTR [ebp+16], eax
	mov eax, DWORD PTR [ebx+3764]
	xor eax, DWORD PTR [ebp+20]
	and eax, ecx
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+20], eax
	mov eax, DWORD PTR [ebx+3768]
	xor eax, DWORD PTR [ebp+24]
	and eax, ecx
	xor eax, DWORD PTR [ebp+24]
	mov DWORD PTR [ebp+24], eax
	mov eax, DWORD PTR [ebx+3772]
	xor eax, DWORD PTR [ebp+28]
	and eax, ecx
	xor eax, DWORD PTR [ebp+28]
	mov DWORD PTR [ebp+28], eax
	mov eax, edi
	bswap eax
	mov DWORD PTR [ebx+3356], eax
	mov eax, edi
	bswap eax
	mov DWORD PTR [ebx+3484], eax
	mov eax, edi
	bswap eax
	mov DWORD PTR [ebx+3612], eax
	mov eax, edi
	bswap eax
	mov DWORD PTR [ebx+3740], eax
	mov eax, ebx
	add eax, 31648
	push eax
	mov eax, ebx
	add eax, 3296
	mov ecx, 128
	mov edx, 96
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_thash4_n32}
	pop eax
	pop eax
	pop eax
	pop eax
	add edi, 1
	cmp edi, 15
	jne 21b
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov ebp, esi
	imul ebp, ebp, 32
	add ebp, DWORD PTR [esp+24]
	mov eax, DWORD PTR [esp+20]
	add eax, 0
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3360]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3364]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3368]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3372]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [ebx+3376]
	xor eax, DWORD PTR [ebp+16]
	and eax, ecx
	xor eax, DWORD PTR [ebp+16]
	mov DWORD PTR [ebp+16], eax
	mov eax, DWORD PTR [ebx+3380]
	xor eax, DWORD PTR [ebp+20]
	and eax, ecx
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+20], eax
	mov eax, DWORD PTR [ebx+3384]
	xor eax, DWORD PTR [ebp+24]
	and eax, ecx
	xor eax, DWORD PTR [ebp+24]
	mov DWORD PTR [ebp+24], eax
	mov eax, DWORD PTR [ebx+3388]
	xor eax, DWORD PTR [ebp+28]
	and eax, ecx
	xor eax, DWORD PTR [ebp+28]
	mov DWORD PTR [ebp+28], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 1
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3488]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3492]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3496]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3500]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [ebx+3504]
	xor eax, DWORD PTR [ebp+16]
	and eax, ecx
	xor eax, DWORD PTR [ebp+16]
	mov DWORD PTR [ebp+16], eax
	mov eax, DWORD PTR [ebx+3508]
	xor eax, DWORD PTR [ebp+20]
	and eax, ecx
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+20], eax
	mov eax, DWORD PTR [ebx+3512]
	xor eax, DWORD PTR [ebp+24]
	and eax, ecx
	xor eax, DWORD PTR [ebp+24]
	mov DWORD PTR [ebp+24], eax
	mov eax, DWORD PTR [ebx+3516]
	xor eax, DWORD PTR [ebp+28]
	and eax, ecx
	xor eax, DWORD PTR [ebp+28]
	mov DWORD PTR [ebp+28], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 2
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3616]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3620]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3624]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3628]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [ebx+3632]
	xor eax, DWORD PTR [ebp+16]
	and eax, ecx
	xor eax, DWORD PTR [ebp+16]
	mov DWORD PTR [ebp+16], eax
	mov eax, DWORD PTR [ebx+3636]
	xor eax, DWORD PTR [ebp+20]
	and eax, ecx
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+20], eax
	mov eax, DWORD PTR [ebx+3640]
	xor eax, DWORD PTR [ebp+24]
	and eax, ecx
	xor eax, DWORD PTR [ebp+24]
	mov DWORD PTR [ebp+24], eax
	mov eax, DWORD PTR [ebx+3644]
	xor eax, DWORD PTR [ebp+28]
	and eax, ecx
	xor eax, DWORD PTR [ebp+28]
	mov DWORD PTR [ebp+28], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 3
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3744]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3748]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3752]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3756]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [ebx+3760]
	xor eax, DWORD PTR [ebp+16]
	and eax, ecx
	xor eax, DWORD PTR [ebp+16]
	mov DWORD PTR [ebp+16], eax
	mov eax, DWORD PTR [ebx+3764]
	xor eax, DWORD PTR [ebp+20]
	and eax, ecx
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+20], eax
	mov eax, DWORD PTR [ebx+3768]
	xor eax, DWORD PTR [ebp+24]
	and eax, ecx
	xor eax, DWORD PTR [ebp+24]
	mov DWORD PTR [ebp+24], eax
	mov eax, DWORD PTR [ebx+3772]
	xor eax, DWORD PTR [ebp+28]
	and eax, ecx
	xor eax, DWORD PTR [ebp+28]
	mov DWORD PTR [ebp+28], eax
	mov edx, esi
	imul edx, edx, 32
	add edx, ebx
	mov eax, DWORD PTR [ebx+3360]
	mov DWORD PTR [edx+3872], eax
	mov eax, DWORD PTR [ebx+3364]
	mov DWORD PTR [edx+3876], eax
	mov eax, DWORD PTR [ebx+3368]
	mov DWORD PTR [edx+3880], eax
	mov eax, DWORD PTR [ebx+3372]
	mov DWORD PTR [edx+3884], eax
	mov eax, DWORD PTR [ebx+3376]
	mov DWORD PTR [edx+3888], eax
	mov eax, DWORD PTR [ebx+3380]
	mov DWORD PTR [edx+3892], eax
	mov eax, DWORD PTR [ebx+3384]
	mov DWORD PTR [edx+3896], eax
	mov eax, DWORD PTR [ebx+3388]
	mov DWORD PTR [edx+3900], eax
	mov eax, DWORD PTR [ebx+3488]
	mov DWORD PTR [edx+6080], eax
	mov eax, DWORD PTR [ebx+3492]
	mov DWORD PTR [edx+6084], eax
	mov eax, DWORD PTR [ebx+3496]
	mov DWORD PTR [edx+6088], eax
	mov eax, DWORD PTR [ebx+3500]
	mov DWORD PTR [edx+6092], eax
	mov eax, DWORD PTR [ebx+3504]
	mov DWORD PTR [edx+6096], eax
	mov eax, DWORD PTR [ebx+3508]
	mov DWORD PTR [edx+6100], eax
	mov eax, DWORD PTR [ebx+3512]
	mov DWORD PTR [edx+6104], eax
	mov eax, DWORD PTR [ebx+3516]
	mov DWORD PTR [edx+6108], eax
	mov eax, DWORD PTR [ebx+3616]
	mov DWORD PTR [edx+8288], eax
	mov eax, DWORD PTR [ebx+3620]
	mov DWORD PTR [edx+8292], eax
	mov eax, DWORD PTR [ebx+3624]
	mov DWORD PTR [edx+8296], eax
	mov eax, DWORD PTR [ebx+3628]
	mov DWORD PTR [edx+8300], eax
	mov eax, DWORD PTR [ebx+3632]
	mov DWORD PTR [edx+8304], eax
	mov eax, DWORD PTR [ebx+3636]
	mov DWORD PTR [edx+8308], eax
	mov eax, DWORD PTR [ebx+3640]
	mov DWORD PTR [edx+8312], eax
	mov eax, DWORD PTR [ebx+3644]
	mov DWORD PTR [edx+8316], eax
	mov eax, DWORD PTR [ebx+3744]
	mov DWORD PTR [edx+10496], eax
	mov eax, DWORD PTR [ebx+3748]
	mov DWORD PTR [edx+10500], eax
	mov eax, DWORD PTR [ebx+3752]
	mov DWORD PTR [edx+10504], eax
	mov eax, DWORD PTR [ebx+3756]
	mov DWORD PTR [edx+10508], eax
	mov eax, DWORD PTR [ebx+3760]
	mov DWORD PTR [edx+10512], eax
	mov eax, DWORD PTR [ebx+3764]
	mov DWORD PTR [edx+10516], eax
	mov eax, DWORD PTR [ebx+3768]
	mov DWORD PTR [edx+10520], eax
	mov eax, DWORD PTR [ebx+3772]
	mov DWORD PTR [edx+10524], eax
	add esi, 1
	cmp esi, 67
	jne 20b
	mov eax, ebx
	add eax, 31648
	push eax
	mov eax, ebx
	add eax, 3808
	mov ecx, 2208
	mov edx, 2208
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_thash4_n32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+20]
	imul edx, edx, 32
	add edx, ebx
	add edx, 12640
	mov eax, DWORD PTR [ebx+3872]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3876]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3880]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3884]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3888]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3892]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3896]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3900]
	mov DWORD PTR [edx+28], eax
	mov eax, DWORD PTR [ebx+6080]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [ebx+6084]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [ebx+6088]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [ebx+6092]
	mov DWORD PTR [edx+44], eax
	mov eax, DWORD PTR [ebx+6096]
	mov DWORD PTR [edx+48], eax
	mov eax, DWORD PTR [ebx+6100]
	mov DWORD PTR [edx+52], eax
	mov eax, DWORD PTR [ebx+6104]
	mov DWORD PTR [edx+56], eax
	mov eax, DWORD PTR [ebx+6108]
	mov DWORD PTR [edx+60], eax
	mov eax, DWORD PTR [ebx+8288]
	mov DWORD PTR [edx+64], eax
	mov eax, DWORD PTR [ebx+8292]
	mov DWORD PTR [edx+68], eax
	mov eax, DWORD PTR [ebx+8296]
	mov DWORD PTR [edx+72], eax
	mov eax, DWORD PTR [ebx+8300]
	mov DWORD PTR [edx+76], eax
	mov eax, DWORD PTR [ebx+8304]
	mov DWORD PTR [edx+80], eax
	mov eax, DWORD PTR [ebx+8308]
	mov DWORD PTR [edx+84], eax
	mov eax, DWORD PTR [ebx+8312]
	mov DWORD PTR [edx+88], eax
	mov eax, DWORD PTR [ebx+8316]
	mov DWORD PTR [edx+92], eax
	mov eax, DWORD PTR [ebx+10496]
	mov DWORD PTR [edx+96], eax
	mov eax, DWORD PTR [ebx+10500]
	mov DWORD PTR [edx+100], eax
	mov eax, DWORD PTR [ebx+10504]
	mov DWORD PTR [edx+104], eax
	mov eax, DWORD PTR [ebx+10508]
	mov DWORD PTR [edx+108], eax
	mov eax, DWORD PTR [ebx+10512]
	mov DWORD PTR [edx+112], eax
	mov eax, DWORD PTR [ebx+10516]
	mov DWORD PTR [edx+116], eax
	mov eax, DWORD PTR [ebx+10520]
	mov DWORD PTR [edx+120], eax
	mov eax, DWORD PTR [ebx+10524]
	mov DWORD PTR [edx+124], eax
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
