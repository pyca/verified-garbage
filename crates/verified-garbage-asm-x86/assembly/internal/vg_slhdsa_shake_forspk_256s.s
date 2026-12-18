// The functions of `src/internal/vg_slhdsa_shake_forspk_256s.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_forspk_256s:
	push ebx
	push esi
	push edi
	push ebp
	mov eax, DWORD PTR [ebx+30304]
	bswap eax
	shr eax, 18
	and eax, 16383
	mov DWORD PTR [ebx+31328], eax
	mov eax, DWORD PTR [ebx+30305]
	bswap eax
	shr eax, 12
	and eax, 16383
	mov DWORD PTR [ebx+31336], eax
	mov eax, DWORD PTR [ebx+30307]
	bswap eax
	shr eax, 14
	and eax, 16383
	mov DWORD PTR [ebx+31344], eax
	mov eax, DWORD PTR [ebx+30309]
	bswap eax
	shr eax, 16
	and eax, 16383
	mov DWORD PTR [ebx+31352], eax
	mov eax, DWORD PTR [ebx+30311]
	bswap eax
	shr eax, 18
	and eax, 16383
	mov DWORD PTR [ebx+31360], eax
	mov eax, DWORD PTR [ebx+30312]
	bswap eax
	shr eax, 12
	and eax, 16383
	mov DWORD PTR [ebx+31368], eax
	mov eax, DWORD PTR [ebx+30314]
	bswap eax
	shr eax, 14
	and eax, 16383
	mov DWORD PTR [ebx+31376], eax
	mov eax, DWORD PTR [ebx+30316]
	bswap eax
	shr eax, 16
	and eax, 16383
	mov DWORD PTR [ebx+31384], eax
	mov eax, DWORD PTR [ebx+30318]
	bswap eax
	shr eax, 18
	and eax, 16383
	mov DWORD PTR [ebx+31392], eax
	mov eax, DWORD PTR [ebx+30319]
	bswap eax
	shr eax, 12
	and eax, 16383
	mov DWORD PTR [ebx+31400], eax
	mov eax, DWORD PTR [ebx+30321]
	bswap eax
	shr eax, 14
	and eax, 16383
	mov DWORD PTR [ebx+31408], eax
	mov eax, DWORD PTR [ebx+30323]
	bswap eax
	shr eax, 16
	and eax, 16383
	mov DWORD PTR [ebx+31416], eax
	mov eax, DWORD PTR [ebx+30325]
	bswap eax
	shr eax, 18
	and eax, 16383
	mov DWORD PTR [ebx+31424], eax
	mov eax, DWORD PTR [ebx+30326]
	bswap eax
	shr eax, 12
	and eax, 16383
	mov DWORD PTR [ebx+31432], eax
	mov eax, DWORD PTR [ebx+30328]
	bswap eax
	shr eax, 14
	and eax, 16383
	mov DWORD PTR [ebx+31440], eax
	mov eax, DWORD PTR [ebx+30330]
	bswap eax
	shr eax, 16
	and eax, 16383
	mov DWORD PTR [ebx+31448], eax
	mov eax, DWORD PTR [ebx+30332]
	bswap eax
	shr eax, 18
	and eax, 16383
	mov DWORD PTR [ebx+31456], eax
	mov eax, DWORD PTR [ebx+30333]
	bswap eax
	shr eax, 12
	and eax, 16383
	mov DWORD PTR [ebx+31464], eax
	mov eax, DWORD PTR [ebx+30335]
	bswap eax
	shr eax, 14
	and eax, 16383
	mov DWORD PTR [ebx+31472], eax
	mov eax, DWORD PTR [ebx+30337]
	bswap eax
	shr eax, 16
	and eax, 16383
	mov DWORD PTR [ebx+31480], eax
	mov eax, DWORD PTR [ebx+30339]
	bswap eax
	shr eax, 18
	and eax, 16383
	mov DWORD PTR [ebx+31488], eax
	mov eax, DWORD PTR [ebx+30340]
	bswap eax
	shr eax, 12
	and eax, 16383
	mov DWORD PTR [ebx+31496], eax
	mov esi, 0
	mov eax, 0
	mov DWORD PTR [ebx+2656], eax
20:
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 0
	cmp ecx, 22
	jae 21f
	jmp 22f
21:
	mov ecx, 21
22:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov eax, ecx
	imul eax, eax, 8
	add eax, ebx
	mov edx, DWORD PTR [eax+31328]
	mov eax, ecx
	imul eax, eax, 16384
	add edx, eax
	mov DWORD PTR [ebx+2672], edx
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3344], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3348], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3352], eax
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3356], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3360], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3364], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3368], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3372], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3376], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3380], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3384], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3388], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 1
	cmp ecx, 22
	jae 23f
	jmp 24f
23:
	mov ecx, 21
24:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov eax, ecx
	imul eax, eax, 8
	add eax, ebx
	mov edx, DWORD PTR [eax+31328]
	mov eax, ecx
	imul eax, eax, 16384
	add edx, eax
	mov DWORD PTR [ebx+2680], edx
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3472], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3476], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3480], eax
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3484], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3488], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3492], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3496], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3500], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3504], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3508], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3512], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3516], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 2
	cmp ecx, 22
	jae 25f
	jmp 26f
25:
	mov ecx, 21
26:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov eax, ecx
	imul eax, eax, 8
	add eax, ebx
	mov edx, DWORD PTR [eax+31328]
	mov eax, ecx
	imul eax, eax, 16384
	add edx, eax
	mov DWORD PTR [ebx+2688], edx
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3600], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3604], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3608], eax
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3612], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3616], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3620], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3624], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3628], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3632], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3636], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3640], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3644], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 3
	cmp ecx, 22
	jae 27f
	jmp 28f
27:
	mov ecx, 21
28:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov eax, ecx
	imul eax, eax, 8
	add eax, ebx
	mov edx, DWORD PTR [eax+31328]
	mov eax, ecx
	imul eax, eax, 16384
	add edx, eax
	mov DWORD PTR [ebx+2696], edx
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3728], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3732], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3736], eax
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3740], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3744], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3748], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3752], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3756], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3760], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3764], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3768], eax
	mov eax, DWORD PTR [esi+28]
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
	mov DWORD PTR [ebx+2664], eax
29:
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 0
	cmp ecx, 22
	jae 210f
	jmp 211f
210:
	mov ecx, 21
211:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [ebx+2664]
	add edx, 1
	imul edx, edx, 32
	add esi, edx
	mov eax, DWORD PTR [ebx+2672]
	and eax, 1
	je 212f
	mov eax, DWORD PTR [ebx+3360]
	mov DWORD PTR [ebx+3392], eax
	mov eax, DWORD PTR [ebx+3364]
	mov DWORD PTR [ebx+3396], eax
	mov eax, DWORD PTR [ebx+3368]
	mov DWORD PTR [ebx+3400], eax
	mov eax, DWORD PTR [ebx+3372]
	mov DWORD PTR [ebx+3404], eax
	mov eax, DWORD PTR [ebx+3376]
	mov DWORD PTR [ebx+3408], eax
	mov eax, DWORD PTR [ebx+3380]
	mov DWORD PTR [ebx+3412], eax
	mov eax, DWORD PTR [ebx+3384]
	mov DWORD PTR [ebx+3416], eax
	mov eax, DWORD PTR [ebx+3388]
	mov DWORD PTR [ebx+3420], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3360], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3364], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3368], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3372], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3376], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3380], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3384], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3388], eax
	jmp 213f
212:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3392], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3396], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3400], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3404], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3408], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3412], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3416], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3420], eax
213:
	mov ecx, DWORD PTR [ebx+2664]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3352], eax
	mov edx, DWORD PTR [ebx+2672]
	shr edx, 1
	mov DWORD PTR [ebx+2672], edx
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3356], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 1
	cmp ecx, 22
	jae 214f
	jmp 215f
214:
	mov ecx, 21
215:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [ebx+2664]
	add edx, 1
	imul edx, edx, 32
	add esi, edx
	mov eax, DWORD PTR [ebx+2680]
	and eax, 1
	je 216f
	mov eax, DWORD PTR [ebx+3488]
	mov DWORD PTR [ebx+3520], eax
	mov eax, DWORD PTR [ebx+3492]
	mov DWORD PTR [ebx+3524], eax
	mov eax, DWORD PTR [ebx+3496]
	mov DWORD PTR [ebx+3528], eax
	mov eax, DWORD PTR [ebx+3500]
	mov DWORD PTR [ebx+3532], eax
	mov eax, DWORD PTR [ebx+3504]
	mov DWORD PTR [ebx+3536], eax
	mov eax, DWORD PTR [ebx+3508]
	mov DWORD PTR [ebx+3540], eax
	mov eax, DWORD PTR [ebx+3512]
	mov DWORD PTR [ebx+3544], eax
	mov eax, DWORD PTR [ebx+3516]
	mov DWORD PTR [ebx+3548], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3488], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3492], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3496], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3500], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3504], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3508], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3512], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3516], eax
	jmp 217f
216:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3520], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3524], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3528], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3532], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3536], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3540], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3544], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3548], eax
217:
	mov ecx, DWORD PTR [ebx+2664]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3480], eax
	mov edx, DWORD PTR [ebx+2680]
	shr edx, 1
	mov DWORD PTR [ebx+2680], edx
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3484], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 2
	cmp ecx, 22
	jae 218f
	jmp 219f
218:
	mov ecx, 21
219:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [ebx+2664]
	add edx, 1
	imul edx, edx, 32
	add esi, edx
	mov eax, DWORD PTR [ebx+2688]
	and eax, 1
	je 220f
	mov eax, DWORD PTR [ebx+3616]
	mov DWORD PTR [ebx+3648], eax
	mov eax, DWORD PTR [ebx+3620]
	mov DWORD PTR [ebx+3652], eax
	mov eax, DWORD PTR [ebx+3624]
	mov DWORD PTR [ebx+3656], eax
	mov eax, DWORD PTR [ebx+3628]
	mov DWORD PTR [ebx+3660], eax
	mov eax, DWORD PTR [ebx+3632]
	mov DWORD PTR [ebx+3664], eax
	mov eax, DWORD PTR [ebx+3636]
	mov DWORD PTR [ebx+3668], eax
	mov eax, DWORD PTR [ebx+3640]
	mov DWORD PTR [ebx+3672], eax
	mov eax, DWORD PTR [ebx+3644]
	mov DWORD PTR [ebx+3676], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3616], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3620], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3624], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3628], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3632], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3636], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3640], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3644], eax
	jmp 221f
220:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3648], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3652], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3656], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3660], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3664], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3668], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3672], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3676], eax
221:
	mov ecx, DWORD PTR [ebx+2664]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3608], eax
	mov edx, DWORD PTR [ebx+2688]
	shr edx, 1
	mov DWORD PTR [ebx+2688], edx
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3612], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 3
	cmp ecx, 22
	jae 222f
	jmp 223f
222:
	mov ecx, 21
223:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [ebx+2664]
	add edx, 1
	imul edx, edx, 32
	add esi, edx
	mov eax, DWORD PTR [ebx+2696]
	and eax, 1
	je 224f
	mov eax, DWORD PTR [ebx+3744]
	mov DWORD PTR [ebx+3776], eax
	mov eax, DWORD PTR [ebx+3748]
	mov DWORD PTR [ebx+3780], eax
	mov eax, DWORD PTR [ebx+3752]
	mov DWORD PTR [ebx+3784], eax
	mov eax, DWORD PTR [ebx+3756]
	mov DWORD PTR [ebx+3788], eax
	mov eax, DWORD PTR [ebx+3760]
	mov DWORD PTR [ebx+3792], eax
	mov eax, DWORD PTR [ebx+3764]
	mov DWORD PTR [ebx+3796], eax
	mov eax, DWORD PTR [ebx+3768]
	mov DWORD PTR [ebx+3800], eax
	mov eax, DWORD PTR [ebx+3772]
	mov DWORD PTR [ebx+3804], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3744], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3748], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3752], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3756], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3760], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3764], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3768], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3772], eax
	jmp 225f
224:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3776], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3780], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3784], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3788], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3792], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3796], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+3800], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+3804], eax
225:
	mov ecx, DWORD PTR [ebx+2664]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3736], eax
	mov edx, DWORD PTR [ebx+2696]
	shr edx, 1
	mov DWORD PTR [ebx+2696], edx
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3740], eax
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
	mov eax, DWORD PTR [ebx+2664]
	add eax, 1
	mov DWORD PTR [ebx+2664], eax
	cmp eax, 14
	jne 29b
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 0
	cmp ecx, 22
	jae 226f
	jmp 227f
226:
	mov ecx, 21
227:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov edx, ecx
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
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 1
	cmp ecx, 22
	jae 228f
	jmp 229f
228:
	mov ecx, 21
229:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov edx, ecx
	imul edx, edx, 32
	add edx, ebx
	mov eax, DWORD PTR [ebx+3488]
	mov DWORD PTR [edx+3872], eax
	mov eax, DWORD PTR [ebx+3492]
	mov DWORD PTR [edx+3876], eax
	mov eax, DWORD PTR [ebx+3496]
	mov DWORD PTR [edx+3880], eax
	mov eax, DWORD PTR [ebx+3500]
	mov DWORD PTR [edx+3884], eax
	mov eax, DWORD PTR [ebx+3504]
	mov DWORD PTR [edx+3888], eax
	mov eax, DWORD PTR [ebx+3508]
	mov DWORD PTR [edx+3892], eax
	mov eax, DWORD PTR [ebx+3512]
	mov DWORD PTR [edx+3896], eax
	mov eax, DWORD PTR [ebx+3516]
	mov DWORD PTR [edx+3900], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 2
	cmp ecx, 22
	jae 230f
	jmp 231f
230:
	mov ecx, 21
231:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov edx, ecx
	imul edx, edx, 32
	add edx, ebx
	mov eax, DWORD PTR [ebx+3616]
	mov DWORD PTR [edx+3872], eax
	mov eax, DWORD PTR [ebx+3620]
	mov DWORD PTR [edx+3876], eax
	mov eax, DWORD PTR [ebx+3624]
	mov DWORD PTR [edx+3880], eax
	mov eax, DWORD PTR [ebx+3628]
	mov DWORD PTR [edx+3884], eax
	mov eax, DWORD PTR [ebx+3632]
	mov DWORD PTR [edx+3888], eax
	mov eax, DWORD PTR [ebx+3636]
	mov DWORD PTR [edx+3892], eax
	mov eax, DWORD PTR [ebx+3640]
	mov DWORD PTR [edx+3896], eax
	mov eax, DWORD PTR [ebx+3644]
	mov DWORD PTR [edx+3900], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 3
	cmp ecx, 22
	jae 232f
	jmp 233f
232:
	mov ecx, 21
233:
	mov esi, ecx
	imul esi, esi, 480
	add esi, DWORD PTR [esp+20]
	mov edx, ecx
	imul edx, edx, 32
	add edx, ebx
	mov eax, DWORD PTR [ebx+3744]
	mov DWORD PTR [edx+3872], eax
	mov eax, DWORD PTR [ebx+3748]
	mov DWORD PTR [edx+3876], eax
	mov eax, DWORD PTR [ebx+3752]
	mov DWORD PTR [edx+3880], eax
	mov eax, DWORD PTR [ebx+3756]
	mov DWORD PTR [edx+3884], eax
	mov eax, DWORD PTR [ebx+3760]
	mov DWORD PTR [edx+3888], eax
	mov eax, DWORD PTR [ebx+3764]
	mov DWORD PTR [edx+3892], eax
	mov eax, DWORD PTR [ebx+3768]
	mov DWORD PTR [edx+3896], eax
	mov eax, DWORD PTR [ebx+3772]
	mov DWORD PTR [edx+3900], eax
	mov eax, DWORD PTR [ebx+2656]
	add eax, 4
	mov DWORD PTR [ebx+2656], eax
	cmp eax, 22
	jb 20b
	mov eax, 4
	bswap eax
	mov DWORD PTR [ebx+3856], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3860], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3864], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3868], eax
	mov eax, ebx
	add eax, 31648
	push eax
	mov eax, ebx
	add eax, 3808
	mov ecx, 2208
	mov edx, 768
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_thash4_n32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+3872]
	mov DWORD PTR [ebx+30496], eax
	mov eax, DWORD PTR [ebx+3876]
	mov DWORD PTR [ebx+30500], eax
	mov eax, DWORD PTR [ebx+3880]
	mov DWORD PTR [ebx+30504], eax
	mov eax, DWORD PTR [ebx+3884]
	mov DWORD PTR [ebx+30508], eax
	mov eax, DWORD PTR [ebx+3888]
	mov DWORD PTR [ebx+30512], eax
	mov eax, DWORD PTR [ebx+3892]
	mov DWORD PTR [ebx+30516], eax
	mov eax, DWORD PTR [ebx+3896]
	mov DWORD PTR [ebx+30520], eax
	mov eax, DWORD PTR [ebx+3900]
	mov DWORD PTR [ebx+30524], eax
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
