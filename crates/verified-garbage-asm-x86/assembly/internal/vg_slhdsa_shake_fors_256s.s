// The functions of `src/internal/vg_slhdsa_shake_fors_256s.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_fors_256s:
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
20:
	mov eax, esi
	imul eax, eax, 8
	add eax, ebx
	mov eax, DWORD PTR [eax+31328]
	mov DWORD PTR [ebx+2656], eax
	mov edx, esi
	imul edx, edx, 480
	add edx, DWORD PTR [esp+20]
	mov eax, 0
	mov DWORD PTR [edx], eax
	mov DWORD PTR [edx+4], eax
	mov DWORD PTR [edx+8], eax
	mov DWORD PTR [edx+12], eax
	mov DWORD PTR [edx+16], eax
	mov DWORD PTR [edx+20], eax
	mov DWORD PTR [edx+24], eax
	mov DWORD PTR [edx+28], eax
	mov DWORD PTR [edx+32], eax
	mov DWORD PTR [edx+36], eax
	mov DWORD PTR [edx+40], eax
	mov DWORD PTR [edx+44], eax
	mov DWORD PTR [edx+48], eax
	mov DWORD PTR [edx+52], eax
	mov DWORD PTR [edx+56], eax
	mov DWORD PTR [edx+60], eax
	mov DWORD PTR [edx+64], eax
	mov DWORD PTR [edx+68], eax
	mov DWORD PTR [edx+72], eax
	mov DWORD PTR [edx+76], eax
	mov DWORD PTR [edx+80], eax
	mov DWORD PTR [edx+84], eax
	mov DWORD PTR [edx+88], eax
	mov DWORD PTR [edx+92], eax
	mov DWORD PTR [edx+96], eax
	mov DWORD PTR [edx+100], eax
	mov DWORD PTR [edx+104], eax
	mov DWORD PTR [edx+108], eax
	mov DWORD PTR [edx+112], eax
	mov DWORD PTR [edx+116], eax
	mov DWORD PTR [edx+120], eax
	mov DWORD PTR [edx+124], eax
	mov DWORD PTR [edx+128], eax
	mov DWORD PTR [edx+132], eax
	mov DWORD PTR [edx+136], eax
	mov DWORD PTR [edx+140], eax
	mov DWORD PTR [edx+144], eax
	mov DWORD PTR [edx+148], eax
	mov DWORD PTR [edx+152], eax
	mov DWORD PTR [edx+156], eax
	mov DWORD PTR [edx+160], eax
	mov DWORD PTR [edx+164], eax
	mov DWORD PTR [edx+168], eax
	mov DWORD PTR [edx+172], eax
	mov DWORD PTR [edx+176], eax
	mov DWORD PTR [edx+180], eax
	mov DWORD PTR [edx+184], eax
	mov DWORD PTR [edx+188], eax
	mov DWORD PTR [edx+192], eax
	mov DWORD PTR [edx+196], eax
	mov DWORD PTR [edx+200], eax
	mov DWORD PTR [edx+204], eax
	mov DWORD PTR [edx+208], eax
	mov DWORD PTR [edx+212], eax
	mov DWORD PTR [edx+216], eax
	mov DWORD PTR [edx+220], eax
	mov DWORD PTR [edx+224], eax
	mov DWORD PTR [edx+228], eax
	mov DWORD PTR [edx+232], eax
	mov DWORD PTR [edx+236], eax
	mov DWORD PTR [edx+240], eax
	mov DWORD PTR [edx+244], eax
	mov DWORD PTR [edx+248], eax
	mov DWORD PTR [edx+252], eax
	mov DWORD PTR [edx+256], eax
	mov DWORD PTR [edx+260], eax
	mov DWORD PTR [edx+264], eax
	mov DWORD PTR [edx+268], eax
	mov DWORD PTR [edx+272], eax
	mov DWORD PTR [edx+276], eax
	mov DWORD PTR [edx+280], eax
	mov DWORD PTR [edx+284], eax
	mov DWORD PTR [edx+288], eax
	mov DWORD PTR [edx+292], eax
	mov DWORD PTR [edx+296], eax
	mov DWORD PTR [edx+300], eax
	mov DWORD PTR [edx+304], eax
	mov DWORD PTR [edx+308], eax
	mov DWORD PTR [edx+312], eax
	mov DWORD PTR [edx+316], eax
	mov DWORD PTR [edx+320], eax
	mov DWORD PTR [edx+324], eax
	mov DWORD PTR [edx+328], eax
	mov DWORD PTR [edx+332], eax
	mov DWORD PTR [edx+336], eax
	mov DWORD PTR [edx+340], eax
	mov DWORD PTR [edx+344], eax
	mov DWORD PTR [edx+348], eax
	mov DWORD PTR [edx+352], eax
	mov DWORD PTR [edx+356], eax
	mov DWORD PTR [edx+360], eax
	mov DWORD PTR [edx+364], eax
	mov DWORD PTR [edx+368], eax
	mov DWORD PTR [edx+372], eax
	mov DWORD PTR [edx+376], eax
	mov DWORD PTR [edx+380], eax
	mov DWORD PTR [edx+384], eax
	mov DWORD PTR [edx+388], eax
	mov DWORD PTR [edx+392], eax
	mov DWORD PTR [edx+396], eax
	mov DWORD PTR [edx+400], eax
	mov DWORD PTR [edx+404], eax
	mov DWORD PTR [edx+408], eax
	mov DWORD PTR [edx+412], eax
	mov DWORD PTR [edx+416], eax
	mov DWORD PTR [edx+420], eax
	mov DWORD PTR [edx+424], eax
	mov DWORD PTR [edx+428], eax
	mov DWORD PTR [edx+432], eax
	mov DWORD PTR [edx+436], eax
	mov DWORD PTR [edx+440], eax
	mov DWORD PTR [edx+444], eax
	mov DWORD PTR [edx+448], eax
	mov DWORD PTR [edx+452], eax
	mov DWORD PTR [edx+456], eax
	mov DWORD PTR [edx+460], eax
	mov DWORD PTR [edx+464], eax
	mov DWORD PTR [edx+468], eax
	mov DWORD PTR [edx+472], eax
	mov DWORD PTR [edx+476], eax
	mov edi, 0
21:
	mov ebp, 0
22:
	mov ecx, esi
	imul ecx, ecx, 16384
	add ecx, edi
	add ecx, ebp
	mov eax, 6
	bswap eax
	mov DWORD PTR [ebx+3344], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3348], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3352], eax
	mov edx, ecx
	add edx, 0
	mov eax, edx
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
	mov eax, 6
	bswap eax
	mov DWORD PTR [ebx+3472], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3476], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3480], eax
	mov edx, ecx
	add edx, 1
	mov eax, edx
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
	mov eax, 6
	bswap eax
	mov DWORD PTR [ebx+3600], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3604], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3608], eax
	mov edx, ecx
	add edx, 2
	mov eax, edx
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
	mov eax, 6
	bswap eax
	mov DWORD PTR [ebx+3728], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3732], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3736], eax
	mov edx, ecx
	add edx, 3
	mov eax, edx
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
	mov edx, esi
	imul edx, edx, 480
	add edx, DWORD PTR [esp+20]
	mov eax, edi
	add eax, ebp
	add eax, 0
	xor eax, DWORD PTR [ebx+2656]
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3360]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3364]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3368]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3372]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3376]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3380]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3384]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3388]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov eax, edi
	add eax, ebp
	add eax, 1
	xor eax, DWORD PTR [ebx+2656]
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3488]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3492]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3496]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3500]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3504]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3508]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3512]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3516]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov eax, edi
	add eax, ebp
	add eax, 2
	xor eax, DWORD PTR [ebx+2656]
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3616]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3620]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3624]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3628]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3632]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3636]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3640]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3644]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov eax, edi
	add eax, ebp
	add eax, 3
	xor eax, DWORD PTR [ebx+2656]
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3744]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3748]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3752]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3756]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3760]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3764]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3768]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3772]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3344], eax
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3472], eax
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3600], eax
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3728], eax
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
	mov edx, ebp
	imul edx, edx, 32
	add edx, ebx
	mov eax, DWORD PTR [ebx+3360]
	mov DWORD PTR [edx+12640], eax
	mov eax, DWORD PTR [ebx+3364]
	mov DWORD PTR [edx+12644], eax
	mov eax, DWORD PTR [ebx+3368]
	mov DWORD PTR [edx+12648], eax
	mov eax, DWORD PTR [ebx+3372]
	mov DWORD PTR [edx+12652], eax
	mov eax, DWORD PTR [ebx+3376]
	mov DWORD PTR [edx+12656], eax
	mov eax, DWORD PTR [ebx+3380]
	mov DWORD PTR [edx+12660], eax
	mov eax, DWORD PTR [ebx+3384]
	mov DWORD PTR [edx+12664], eax
	mov eax, DWORD PTR [ebx+3388]
	mov DWORD PTR [edx+12668], eax
	mov eax, DWORD PTR [ebx+3488]
	mov DWORD PTR [edx+12672], eax
	mov eax, DWORD PTR [ebx+3492]
	mov DWORD PTR [edx+12676], eax
	mov eax, DWORD PTR [ebx+3496]
	mov DWORD PTR [edx+12680], eax
	mov eax, DWORD PTR [ebx+3500]
	mov DWORD PTR [edx+12684], eax
	mov eax, DWORD PTR [ebx+3504]
	mov DWORD PTR [edx+12688], eax
	mov eax, DWORD PTR [ebx+3508]
	mov DWORD PTR [edx+12692], eax
	mov eax, DWORD PTR [ebx+3512]
	mov DWORD PTR [edx+12696], eax
	mov eax, DWORD PTR [ebx+3516]
	mov DWORD PTR [edx+12700], eax
	mov eax, DWORD PTR [ebx+3616]
	mov DWORD PTR [edx+12704], eax
	mov eax, DWORD PTR [ebx+3620]
	mov DWORD PTR [edx+12708], eax
	mov eax, DWORD PTR [ebx+3624]
	mov DWORD PTR [edx+12712], eax
	mov eax, DWORD PTR [ebx+3628]
	mov DWORD PTR [edx+12716], eax
	mov eax, DWORD PTR [ebx+3632]
	mov DWORD PTR [edx+12720], eax
	mov eax, DWORD PTR [ebx+3636]
	mov DWORD PTR [edx+12724], eax
	mov eax, DWORD PTR [ebx+3640]
	mov DWORD PTR [edx+12728], eax
	mov eax, DWORD PTR [ebx+3644]
	mov DWORD PTR [edx+12732], eax
	mov eax, DWORD PTR [ebx+3744]
	mov DWORD PTR [edx+12736], eax
	mov eax, DWORD PTR [ebx+3748]
	mov DWORD PTR [edx+12740], eax
	mov eax, DWORD PTR [ebx+3752]
	mov DWORD PTR [edx+12744], eax
	mov eax, DWORD PTR [ebx+3756]
	mov DWORD PTR [edx+12748], eax
	mov eax, DWORD PTR [ebx+3760]
	mov DWORD PTR [edx+12752], eax
	mov eax, DWORD PTR [ebx+3764]
	mov DWORD PTR [edx+12756], eax
	mov eax, DWORD PTR [ebx+3768]
	mov DWORD PTR [edx+12760], eax
	mov eax, DWORD PTR [ebx+3772]
	mov DWORD PTR [edx+12764], eax
	add ebp, 4
	cmp ebp, 512
	jb 22b
	mov ecx, esi
	imul ecx, ecx, 16384
	add ecx, edi
	shr ecx, 1
	mov eax, DWORD PTR [ebx+2656]
	mov DWORD PTR [ebx+2912], eax
	mov eax, edi
	mov DWORD PTR [ebx+2952], eax
	mov eax, ecx
	mov DWORD PTR [ebx+2960], eax
	mov eax, 3
	mov DWORD PTR [ebx+2968], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebx+2976], eax
	mov edx, esi
	imul edx, edx, 480
	add edx, DWORD PTR [esp+20]
	mov ebp, edx
	add ebp, 32
	mov eax, ebx
	add eax, 12640
	mov ecx, 512
	mov edx, 0
	push ebp
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_levels_n32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, edi
	shr edx, 9
	imul edx, edx, 32
	add edx, ebx
	mov eax, DWORD PTR [ebx+12640]
	mov DWORD PTR [edx+29280], eax
	mov eax, DWORD PTR [ebx+12644]
	mov DWORD PTR [edx+29284], eax
	mov eax, DWORD PTR [ebx+12648]
	mov DWORD PTR [edx+29288], eax
	mov eax, DWORD PTR [ebx+12652]
	mov DWORD PTR [edx+29292], eax
	mov eax, DWORD PTR [ebx+12656]
	mov DWORD PTR [edx+29296], eax
	mov eax, DWORD PTR [ebx+12660]
	mov DWORD PTR [edx+29300], eax
	mov eax, DWORD PTR [ebx+12664]
	mov DWORD PTR [edx+29304], eax
	mov eax, DWORD PTR [ebx+12668]
	mov DWORD PTR [edx+29308], eax
	add edi, 512
	cmp edi, 16384
	jne 21b
	mov eax, DWORD PTR [ebx+29280]
	mov DWORD PTR [ebx+12640], eax
	mov eax, DWORD PTR [ebx+29284]
	mov DWORD PTR [ebx+12644], eax
	mov eax, DWORD PTR [ebx+29288]
	mov DWORD PTR [ebx+12648], eax
	mov eax, DWORD PTR [ebx+29292]
	mov DWORD PTR [ebx+12652], eax
	mov eax, DWORD PTR [ebx+29296]
	mov DWORD PTR [ebx+12656], eax
	mov eax, DWORD PTR [ebx+29300]
	mov DWORD PTR [ebx+12660], eax
	mov eax, DWORD PTR [ebx+29304]
	mov DWORD PTR [ebx+12664], eax
	mov eax, DWORD PTR [ebx+29308]
	mov DWORD PTR [ebx+12668], eax
	mov eax, DWORD PTR [ebx+29312]
	mov DWORD PTR [ebx+12672], eax
	mov eax, DWORD PTR [ebx+29316]
	mov DWORD PTR [ebx+12676], eax
	mov eax, DWORD PTR [ebx+29320]
	mov DWORD PTR [ebx+12680], eax
	mov eax, DWORD PTR [ebx+29324]
	mov DWORD PTR [ebx+12684], eax
	mov eax, DWORD PTR [ebx+29328]
	mov DWORD PTR [ebx+12688], eax
	mov eax, DWORD PTR [ebx+29332]
	mov DWORD PTR [ebx+12692], eax
	mov eax, DWORD PTR [ebx+29336]
	mov DWORD PTR [ebx+12696], eax
	mov eax, DWORD PTR [ebx+29340]
	mov DWORD PTR [ebx+12700], eax
	mov eax, DWORD PTR [ebx+29344]
	mov DWORD PTR [ebx+12704], eax
	mov eax, DWORD PTR [ebx+29348]
	mov DWORD PTR [ebx+12708], eax
	mov eax, DWORD PTR [ebx+29352]
	mov DWORD PTR [ebx+12712], eax
	mov eax, DWORD PTR [ebx+29356]
	mov DWORD PTR [ebx+12716], eax
	mov eax, DWORD PTR [ebx+29360]
	mov DWORD PTR [ebx+12720], eax
	mov eax, DWORD PTR [ebx+29364]
	mov DWORD PTR [ebx+12724], eax
	mov eax, DWORD PTR [ebx+29368]
	mov DWORD PTR [ebx+12728], eax
	mov eax, DWORD PTR [ebx+29372]
	mov DWORD PTR [ebx+12732], eax
	mov eax, DWORD PTR [ebx+29376]
	mov DWORD PTR [ebx+12736], eax
	mov eax, DWORD PTR [ebx+29380]
	mov DWORD PTR [ebx+12740], eax
	mov eax, DWORD PTR [ebx+29384]
	mov DWORD PTR [ebx+12744], eax
	mov eax, DWORD PTR [ebx+29388]
	mov DWORD PTR [ebx+12748], eax
	mov eax, DWORD PTR [ebx+29392]
	mov DWORD PTR [ebx+12752], eax
	mov eax, DWORD PTR [ebx+29396]
	mov DWORD PTR [ebx+12756], eax
	mov eax, DWORD PTR [ebx+29400]
	mov DWORD PTR [ebx+12760], eax
	mov eax, DWORD PTR [ebx+29404]
	mov DWORD PTR [ebx+12764], eax
	mov eax, DWORD PTR [ebx+29408]
	mov DWORD PTR [ebx+12768], eax
	mov eax, DWORD PTR [ebx+29412]
	mov DWORD PTR [ebx+12772], eax
	mov eax, DWORD PTR [ebx+29416]
	mov DWORD PTR [ebx+12776], eax
	mov eax, DWORD PTR [ebx+29420]
	mov DWORD PTR [ebx+12780], eax
	mov eax, DWORD PTR [ebx+29424]
	mov DWORD PTR [ebx+12784], eax
	mov eax, DWORD PTR [ebx+29428]
	mov DWORD PTR [ebx+12788], eax
	mov eax, DWORD PTR [ebx+29432]
	mov DWORD PTR [ebx+12792], eax
	mov eax, DWORD PTR [ebx+29436]
	mov DWORD PTR [ebx+12796], eax
	mov eax, DWORD PTR [ebx+29440]
	mov DWORD PTR [ebx+12800], eax
	mov eax, DWORD PTR [ebx+29444]
	mov DWORD PTR [ebx+12804], eax
	mov eax, DWORD PTR [ebx+29448]
	mov DWORD PTR [ebx+12808], eax
	mov eax, DWORD PTR [ebx+29452]
	mov DWORD PTR [ebx+12812], eax
	mov eax, DWORD PTR [ebx+29456]
	mov DWORD PTR [ebx+12816], eax
	mov eax, DWORD PTR [ebx+29460]
	mov DWORD PTR [ebx+12820], eax
	mov eax, DWORD PTR [ebx+29464]
	mov DWORD PTR [ebx+12824], eax
	mov eax, DWORD PTR [ebx+29468]
	mov DWORD PTR [ebx+12828], eax
	mov eax, DWORD PTR [ebx+29472]
	mov DWORD PTR [ebx+12832], eax
	mov eax, DWORD PTR [ebx+29476]
	mov DWORD PTR [ebx+12836], eax
	mov eax, DWORD PTR [ebx+29480]
	mov DWORD PTR [ebx+12840], eax
	mov eax, DWORD PTR [ebx+29484]
	mov DWORD PTR [ebx+12844], eax
	mov eax, DWORD PTR [ebx+29488]
	mov DWORD PTR [ebx+12848], eax
	mov eax, DWORD PTR [ebx+29492]
	mov DWORD PTR [ebx+12852], eax
	mov eax, DWORD PTR [ebx+29496]
	mov DWORD PTR [ebx+12856], eax
	mov eax, DWORD PTR [ebx+29500]
	mov DWORD PTR [ebx+12860], eax
	mov eax, DWORD PTR [ebx+29504]
	mov DWORD PTR [ebx+12864], eax
	mov eax, DWORD PTR [ebx+29508]
	mov DWORD PTR [ebx+12868], eax
	mov eax, DWORD PTR [ebx+29512]
	mov DWORD PTR [ebx+12872], eax
	mov eax, DWORD PTR [ebx+29516]
	mov DWORD PTR [ebx+12876], eax
	mov eax, DWORD PTR [ebx+29520]
	mov DWORD PTR [ebx+12880], eax
	mov eax, DWORD PTR [ebx+29524]
	mov DWORD PTR [ebx+12884], eax
	mov eax, DWORD PTR [ebx+29528]
	mov DWORD PTR [ebx+12888], eax
	mov eax, DWORD PTR [ebx+29532]
	mov DWORD PTR [ebx+12892], eax
	mov eax, DWORD PTR [ebx+29536]
	mov DWORD PTR [ebx+12896], eax
	mov eax, DWORD PTR [ebx+29540]
	mov DWORD PTR [ebx+12900], eax
	mov eax, DWORD PTR [ebx+29544]
	mov DWORD PTR [ebx+12904], eax
	mov eax, DWORD PTR [ebx+29548]
	mov DWORD PTR [ebx+12908], eax
	mov eax, DWORD PTR [ebx+29552]
	mov DWORD PTR [ebx+12912], eax
	mov eax, DWORD PTR [ebx+29556]
	mov DWORD PTR [ebx+12916], eax
	mov eax, DWORD PTR [ebx+29560]
	mov DWORD PTR [ebx+12920], eax
	mov eax, DWORD PTR [ebx+29564]
	mov DWORD PTR [ebx+12924], eax
	mov eax, DWORD PTR [ebx+29568]
	mov DWORD PTR [ebx+12928], eax
	mov eax, DWORD PTR [ebx+29572]
	mov DWORD PTR [ebx+12932], eax
	mov eax, DWORD PTR [ebx+29576]
	mov DWORD PTR [ebx+12936], eax
	mov eax, DWORD PTR [ebx+29580]
	mov DWORD PTR [ebx+12940], eax
	mov eax, DWORD PTR [ebx+29584]
	mov DWORD PTR [ebx+12944], eax
	mov eax, DWORD PTR [ebx+29588]
	mov DWORD PTR [ebx+12948], eax
	mov eax, DWORD PTR [ebx+29592]
	mov DWORD PTR [ebx+12952], eax
	mov eax, DWORD PTR [ebx+29596]
	mov DWORD PTR [ebx+12956], eax
	mov eax, DWORD PTR [ebx+29600]
	mov DWORD PTR [ebx+12960], eax
	mov eax, DWORD PTR [ebx+29604]
	mov DWORD PTR [ebx+12964], eax
	mov eax, DWORD PTR [ebx+29608]
	mov DWORD PTR [ebx+12968], eax
	mov eax, DWORD PTR [ebx+29612]
	mov DWORD PTR [ebx+12972], eax
	mov eax, DWORD PTR [ebx+29616]
	mov DWORD PTR [ebx+12976], eax
	mov eax, DWORD PTR [ebx+29620]
	mov DWORD PTR [ebx+12980], eax
	mov eax, DWORD PTR [ebx+29624]
	mov DWORD PTR [ebx+12984], eax
	mov eax, DWORD PTR [ebx+29628]
	mov DWORD PTR [ebx+12988], eax
	mov eax, DWORD PTR [ebx+29632]
	mov DWORD PTR [ebx+12992], eax
	mov eax, DWORD PTR [ebx+29636]
	mov DWORD PTR [ebx+12996], eax
	mov eax, DWORD PTR [ebx+29640]
	mov DWORD PTR [ebx+13000], eax
	mov eax, DWORD PTR [ebx+29644]
	mov DWORD PTR [ebx+13004], eax
	mov eax, DWORD PTR [ebx+29648]
	mov DWORD PTR [ebx+13008], eax
	mov eax, DWORD PTR [ebx+29652]
	mov DWORD PTR [ebx+13012], eax
	mov eax, DWORD PTR [ebx+29656]
	mov DWORD PTR [ebx+13016], eax
	mov eax, DWORD PTR [ebx+29660]
	mov DWORD PTR [ebx+13020], eax
	mov eax, DWORD PTR [ebx+29664]
	mov DWORD PTR [ebx+13024], eax
	mov eax, DWORD PTR [ebx+29668]
	mov DWORD PTR [ebx+13028], eax
	mov eax, DWORD PTR [ebx+29672]
	mov DWORD PTR [ebx+13032], eax
	mov eax, DWORD PTR [ebx+29676]
	mov DWORD PTR [ebx+13036], eax
	mov eax, DWORD PTR [ebx+29680]
	mov DWORD PTR [ebx+13040], eax
	mov eax, DWORD PTR [ebx+29684]
	mov DWORD PTR [ebx+13044], eax
	mov eax, DWORD PTR [ebx+29688]
	mov DWORD PTR [ebx+13048], eax
	mov eax, DWORD PTR [ebx+29692]
	mov DWORD PTR [ebx+13052], eax
	mov eax, DWORD PTR [ebx+29696]
	mov DWORD PTR [ebx+13056], eax
	mov eax, DWORD PTR [ebx+29700]
	mov DWORD PTR [ebx+13060], eax
	mov eax, DWORD PTR [ebx+29704]
	mov DWORD PTR [ebx+13064], eax
	mov eax, DWORD PTR [ebx+29708]
	mov DWORD PTR [ebx+13068], eax
	mov eax, DWORD PTR [ebx+29712]
	mov DWORD PTR [ebx+13072], eax
	mov eax, DWORD PTR [ebx+29716]
	mov DWORD PTR [ebx+13076], eax
	mov eax, DWORD PTR [ebx+29720]
	mov DWORD PTR [ebx+13080], eax
	mov eax, DWORD PTR [ebx+29724]
	mov DWORD PTR [ebx+13084], eax
	mov eax, DWORD PTR [ebx+29728]
	mov DWORD PTR [ebx+13088], eax
	mov eax, DWORD PTR [ebx+29732]
	mov DWORD PTR [ebx+13092], eax
	mov eax, DWORD PTR [ebx+29736]
	mov DWORD PTR [ebx+13096], eax
	mov eax, DWORD PTR [ebx+29740]
	mov DWORD PTR [ebx+13100], eax
	mov eax, DWORD PTR [ebx+29744]
	mov DWORD PTR [ebx+13104], eax
	mov eax, DWORD PTR [ebx+29748]
	mov DWORD PTR [ebx+13108], eax
	mov eax, DWORD PTR [ebx+29752]
	mov DWORD PTR [ebx+13112], eax
	mov eax, DWORD PTR [ebx+29756]
	mov DWORD PTR [ebx+13116], eax
	mov eax, DWORD PTR [ebx+29760]
	mov DWORD PTR [ebx+13120], eax
	mov eax, DWORD PTR [ebx+29764]
	mov DWORD PTR [ebx+13124], eax
	mov eax, DWORD PTR [ebx+29768]
	mov DWORD PTR [ebx+13128], eax
	mov eax, DWORD PTR [ebx+29772]
	mov DWORD PTR [ebx+13132], eax
	mov eax, DWORD PTR [ebx+29776]
	mov DWORD PTR [ebx+13136], eax
	mov eax, DWORD PTR [ebx+29780]
	mov DWORD PTR [ebx+13140], eax
	mov eax, DWORD PTR [ebx+29784]
	mov DWORD PTR [ebx+13144], eax
	mov eax, DWORD PTR [ebx+29788]
	mov DWORD PTR [ebx+13148], eax
	mov eax, DWORD PTR [ebx+29792]
	mov DWORD PTR [ebx+13152], eax
	mov eax, DWORD PTR [ebx+29796]
	mov DWORD PTR [ebx+13156], eax
	mov eax, DWORD PTR [ebx+29800]
	mov DWORD PTR [ebx+13160], eax
	mov eax, DWORD PTR [ebx+29804]
	mov DWORD PTR [ebx+13164], eax
	mov eax, DWORD PTR [ebx+29808]
	mov DWORD PTR [ebx+13168], eax
	mov eax, DWORD PTR [ebx+29812]
	mov DWORD PTR [ebx+13172], eax
	mov eax, DWORD PTR [ebx+29816]
	mov DWORD PTR [ebx+13176], eax
	mov eax, DWORD PTR [ebx+29820]
	mov DWORD PTR [ebx+13180], eax
	mov eax, DWORD PTR [ebx+29824]
	mov DWORD PTR [ebx+13184], eax
	mov eax, DWORD PTR [ebx+29828]
	mov DWORD PTR [ebx+13188], eax
	mov eax, DWORD PTR [ebx+29832]
	mov DWORD PTR [ebx+13192], eax
	mov eax, DWORD PTR [ebx+29836]
	mov DWORD PTR [ebx+13196], eax
	mov eax, DWORD PTR [ebx+29840]
	mov DWORD PTR [ebx+13200], eax
	mov eax, DWORD PTR [ebx+29844]
	mov DWORD PTR [ebx+13204], eax
	mov eax, DWORD PTR [ebx+29848]
	mov DWORD PTR [ebx+13208], eax
	mov eax, DWORD PTR [ebx+29852]
	mov DWORD PTR [ebx+13212], eax
	mov eax, DWORD PTR [ebx+29856]
	mov DWORD PTR [ebx+13216], eax
	mov eax, DWORD PTR [ebx+29860]
	mov DWORD PTR [ebx+13220], eax
	mov eax, DWORD PTR [ebx+29864]
	mov DWORD PTR [ebx+13224], eax
	mov eax, DWORD PTR [ebx+29868]
	mov DWORD PTR [ebx+13228], eax
	mov eax, DWORD PTR [ebx+29872]
	mov DWORD PTR [ebx+13232], eax
	mov eax, DWORD PTR [ebx+29876]
	mov DWORD PTR [ebx+13236], eax
	mov eax, DWORD PTR [ebx+29880]
	mov DWORD PTR [ebx+13240], eax
	mov eax, DWORD PTR [ebx+29884]
	mov DWORD PTR [ebx+13244], eax
	mov eax, DWORD PTR [ebx+29888]
	mov DWORD PTR [ebx+13248], eax
	mov eax, DWORD PTR [ebx+29892]
	mov DWORD PTR [ebx+13252], eax
	mov eax, DWORD PTR [ebx+29896]
	mov DWORD PTR [ebx+13256], eax
	mov eax, DWORD PTR [ebx+29900]
	mov DWORD PTR [ebx+13260], eax
	mov eax, DWORD PTR [ebx+29904]
	mov DWORD PTR [ebx+13264], eax
	mov eax, DWORD PTR [ebx+29908]
	mov DWORD PTR [ebx+13268], eax
	mov eax, DWORD PTR [ebx+29912]
	mov DWORD PTR [ebx+13272], eax
	mov eax, DWORD PTR [ebx+29916]
	mov DWORD PTR [ebx+13276], eax
	mov eax, DWORD PTR [ebx+29920]
	mov DWORD PTR [ebx+13280], eax
	mov eax, DWORD PTR [ebx+29924]
	mov DWORD PTR [ebx+13284], eax
	mov eax, DWORD PTR [ebx+29928]
	mov DWORD PTR [ebx+13288], eax
	mov eax, DWORD PTR [ebx+29932]
	mov DWORD PTR [ebx+13292], eax
	mov eax, DWORD PTR [ebx+29936]
	mov DWORD PTR [ebx+13296], eax
	mov eax, DWORD PTR [ebx+29940]
	mov DWORD PTR [ebx+13300], eax
	mov eax, DWORD PTR [ebx+29944]
	mov DWORD PTR [ebx+13304], eax
	mov eax, DWORD PTR [ebx+29948]
	mov DWORD PTR [ebx+13308], eax
	mov eax, DWORD PTR [ebx+29952]
	mov DWORD PTR [ebx+13312], eax
	mov eax, DWORD PTR [ebx+29956]
	mov DWORD PTR [ebx+13316], eax
	mov eax, DWORD PTR [ebx+29960]
	mov DWORD PTR [ebx+13320], eax
	mov eax, DWORD PTR [ebx+29964]
	mov DWORD PTR [ebx+13324], eax
	mov eax, DWORD PTR [ebx+29968]
	mov DWORD PTR [ebx+13328], eax
	mov eax, DWORD PTR [ebx+29972]
	mov DWORD PTR [ebx+13332], eax
	mov eax, DWORD PTR [ebx+29976]
	mov DWORD PTR [ebx+13336], eax
	mov eax, DWORD PTR [ebx+29980]
	mov DWORD PTR [ebx+13340], eax
	mov eax, DWORD PTR [ebx+29984]
	mov DWORD PTR [ebx+13344], eax
	mov eax, DWORD PTR [ebx+29988]
	mov DWORD PTR [ebx+13348], eax
	mov eax, DWORD PTR [ebx+29992]
	mov DWORD PTR [ebx+13352], eax
	mov eax, DWORD PTR [ebx+29996]
	mov DWORD PTR [ebx+13356], eax
	mov eax, DWORD PTR [ebx+30000]
	mov DWORD PTR [ebx+13360], eax
	mov eax, DWORD PTR [ebx+30004]
	mov DWORD PTR [ebx+13364], eax
	mov eax, DWORD PTR [ebx+30008]
	mov DWORD PTR [ebx+13368], eax
	mov eax, DWORD PTR [ebx+30012]
	mov DWORD PTR [ebx+13372], eax
	mov eax, DWORD PTR [ebx+30016]
	mov DWORD PTR [ebx+13376], eax
	mov eax, DWORD PTR [ebx+30020]
	mov DWORD PTR [ebx+13380], eax
	mov eax, DWORD PTR [ebx+30024]
	mov DWORD PTR [ebx+13384], eax
	mov eax, DWORD PTR [ebx+30028]
	mov DWORD PTR [ebx+13388], eax
	mov eax, DWORD PTR [ebx+30032]
	mov DWORD PTR [ebx+13392], eax
	mov eax, DWORD PTR [ebx+30036]
	mov DWORD PTR [ebx+13396], eax
	mov eax, DWORD PTR [ebx+30040]
	mov DWORD PTR [ebx+13400], eax
	mov eax, DWORD PTR [ebx+30044]
	mov DWORD PTR [ebx+13404], eax
	mov eax, DWORD PTR [ebx+30048]
	mov DWORD PTR [ebx+13408], eax
	mov eax, DWORD PTR [ebx+30052]
	mov DWORD PTR [ebx+13412], eax
	mov eax, DWORD PTR [ebx+30056]
	mov DWORD PTR [ebx+13416], eax
	mov eax, DWORD PTR [ebx+30060]
	mov DWORD PTR [ebx+13420], eax
	mov eax, DWORD PTR [ebx+30064]
	mov DWORD PTR [ebx+13424], eax
	mov eax, DWORD PTR [ebx+30068]
	mov DWORD PTR [ebx+13428], eax
	mov eax, DWORD PTR [ebx+30072]
	mov DWORD PTR [ebx+13432], eax
	mov eax, DWORD PTR [ebx+30076]
	mov DWORD PTR [ebx+13436], eax
	mov eax, DWORD PTR [ebx+30080]
	mov DWORD PTR [ebx+13440], eax
	mov eax, DWORD PTR [ebx+30084]
	mov DWORD PTR [ebx+13444], eax
	mov eax, DWORD PTR [ebx+30088]
	mov DWORD PTR [ebx+13448], eax
	mov eax, DWORD PTR [ebx+30092]
	mov DWORD PTR [ebx+13452], eax
	mov eax, DWORD PTR [ebx+30096]
	mov DWORD PTR [ebx+13456], eax
	mov eax, DWORD PTR [ebx+30100]
	mov DWORD PTR [ebx+13460], eax
	mov eax, DWORD PTR [ebx+30104]
	mov DWORD PTR [ebx+13464], eax
	mov eax, DWORD PTR [ebx+30108]
	mov DWORD PTR [ebx+13468], eax
	mov eax, DWORD PTR [ebx+30112]
	mov DWORD PTR [ebx+13472], eax
	mov eax, DWORD PTR [ebx+30116]
	mov DWORD PTR [ebx+13476], eax
	mov eax, DWORD PTR [ebx+30120]
	mov DWORD PTR [ebx+13480], eax
	mov eax, DWORD PTR [ebx+30124]
	mov DWORD PTR [ebx+13484], eax
	mov eax, DWORD PTR [ebx+30128]
	mov DWORD PTR [ebx+13488], eax
	mov eax, DWORD PTR [ebx+30132]
	mov DWORD PTR [ebx+13492], eax
	mov eax, DWORD PTR [ebx+30136]
	mov DWORD PTR [ebx+13496], eax
	mov eax, DWORD PTR [ebx+30140]
	mov DWORD PTR [ebx+13500], eax
	mov eax, DWORD PTR [ebx+30144]
	mov DWORD PTR [ebx+13504], eax
	mov eax, DWORD PTR [ebx+30148]
	mov DWORD PTR [ebx+13508], eax
	mov eax, DWORD PTR [ebx+30152]
	mov DWORD PTR [ebx+13512], eax
	mov eax, DWORD PTR [ebx+30156]
	mov DWORD PTR [ebx+13516], eax
	mov eax, DWORD PTR [ebx+30160]
	mov DWORD PTR [ebx+13520], eax
	mov eax, DWORD PTR [ebx+30164]
	mov DWORD PTR [ebx+13524], eax
	mov eax, DWORD PTR [ebx+30168]
	mov DWORD PTR [ebx+13528], eax
	mov eax, DWORD PTR [ebx+30172]
	mov DWORD PTR [ebx+13532], eax
	mov eax, DWORD PTR [ebx+30176]
	mov DWORD PTR [ebx+13536], eax
	mov eax, DWORD PTR [ebx+30180]
	mov DWORD PTR [ebx+13540], eax
	mov eax, DWORD PTR [ebx+30184]
	mov DWORD PTR [ebx+13544], eax
	mov eax, DWORD PTR [ebx+30188]
	mov DWORD PTR [ebx+13548], eax
	mov eax, DWORD PTR [ebx+30192]
	mov DWORD PTR [ebx+13552], eax
	mov eax, DWORD PTR [ebx+30196]
	mov DWORD PTR [ebx+13556], eax
	mov eax, DWORD PTR [ebx+30200]
	mov DWORD PTR [ebx+13560], eax
	mov eax, DWORD PTR [ebx+30204]
	mov DWORD PTR [ebx+13564], eax
	mov eax, DWORD PTR [ebx+30208]
	mov DWORD PTR [ebx+13568], eax
	mov eax, DWORD PTR [ebx+30212]
	mov DWORD PTR [ebx+13572], eax
	mov eax, DWORD PTR [ebx+30216]
	mov DWORD PTR [ebx+13576], eax
	mov eax, DWORD PTR [ebx+30220]
	mov DWORD PTR [ebx+13580], eax
	mov eax, DWORD PTR [ebx+30224]
	mov DWORD PTR [ebx+13584], eax
	mov eax, DWORD PTR [ebx+30228]
	mov DWORD PTR [ebx+13588], eax
	mov eax, DWORD PTR [ebx+30232]
	mov DWORD PTR [ebx+13592], eax
	mov eax, DWORD PTR [ebx+30236]
	mov DWORD PTR [ebx+13596], eax
	mov eax, DWORD PTR [ebx+30240]
	mov DWORD PTR [ebx+13600], eax
	mov eax, DWORD PTR [ebx+30244]
	mov DWORD PTR [ebx+13604], eax
	mov eax, DWORD PTR [ebx+30248]
	mov DWORD PTR [ebx+13608], eax
	mov eax, DWORD PTR [ebx+30252]
	mov DWORD PTR [ebx+13612], eax
	mov eax, DWORD PTR [ebx+30256]
	mov DWORD PTR [ebx+13616], eax
	mov eax, DWORD PTR [ebx+30260]
	mov DWORD PTR [ebx+13620], eax
	mov eax, DWORD PTR [ebx+30264]
	mov DWORD PTR [ebx+13624], eax
	mov eax, DWORD PTR [ebx+30268]
	mov DWORD PTR [ebx+13628], eax
	mov eax, DWORD PTR [ebx+30272]
	mov DWORD PTR [ebx+13632], eax
	mov eax, DWORD PTR [ebx+30276]
	mov DWORD PTR [ebx+13636], eax
	mov eax, DWORD PTR [ebx+30280]
	mov DWORD PTR [ebx+13640], eax
	mov eax, DWORD PTR [ebx+30284]
	mov DWORD PTR [ebx+13644], eax
	mov eax, DWORD PTR [ebx+30288]
	mov DWORD PTR [ebx+13648], eax
	mov eax, DWORD PTR [ebx+30292]
	mov DWORD PTR [ebx+13652], eax
	mov eax, DWORD PTR [ebx+30296]
	mov DWORD PTR [ebx+13656], eax
	mov eax, DWORD PTR [ebx+30300]
	mov DWORD PTR [ebx+13660], eax
	mov eax, DWORD PTR [ebx+2656]
	shr eax, 9
	mov ecx, esi
	imul ecx, ecx, 16
	mov eax, eax
	mov DWORD PTR [ebx+2912], eax
	mov eax, 0
	mov DWORD PTR [ebx+2952], eax
	mov eax, ecx
	mov DWORD PTR [ebx+2960], eax
	mov eax, 3
	mov DWORD PTR [ebx+2968], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebx+2976], eax
	mov edx, esi
	imul edx, edx, 480
	add edx, DWORD PTR [esp+20]
	mov ebp, edx
	add ebp, 320
	mov eax, ebx
	add eax, 12640
	mov ecx, 32
	mov edx, 9
	push ebp
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_levels_n32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, esi
	imul edx, edx, 32
	add edx, ebx
	mov eax, DWORD PTR [ebx+12640]
	mov DWORD PTR [edx+3872], eax
	mov eax, DWORD PTR [ebx+12644]
	mov DWORD PTR [edx+3876], eax
	mov eax, DWORD PTR [ebx+12648]
	mov DWORD PTR [edx+3880], eax
	mov eax, DWORD PTR [ebx+12652]
	mov DWORD PTR [edx+3884], eax
	mov eax, DWORD PTR [ebx+12656]
	mov DWORD PTR [edx+3888], eax
	mov eax, DWORD PTR [ebx+12660]
	mov DWORD PTR [edx+3892], eax
	mov eax, DWORD PTR [ebx+12664]
	mov DWORD PTR [edx+3896], eax
	mov eax, DWORD PTR [ebx+12668]
	mov DWORD PTR [edx+3900], eax
	add esi, 1
	cmp esi, 22
	jne 20b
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
