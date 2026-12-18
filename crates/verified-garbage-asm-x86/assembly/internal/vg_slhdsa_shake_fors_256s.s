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
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3360], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3184]
	movdqu XMMWORD PTR [ebx+3376], xmm1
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
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3488], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3184]
	movdqu XMMWORD PTR [ebx+3504], xmm1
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
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3616], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3184]
	movdqu XMMWORD PTR [ebx+3632], xmm1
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
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3744], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3184]
	movdqu XMMWORD PTR [ebx+3760], xmm1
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
	movdqu xmm1, XMMWORD PTR [ebx+3360]
	movdqu XMMWORD PTR [edx+12640], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3376]
	movdqu XMMWORD PTR [edx+12656], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3488]
	movdqu XMMWORD PTR [edx+12672], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3504]
	movdqu XMMWORD PTR [edx+12688], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3616]
	movdqu XMMWORD PTR [edx+12704], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3632]
	movdqu XMMWORD PTR [edx+12720], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3744]
	movdqu XMMWORD PTR [edx+12736], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3760]
	movdqu XMMWORD PTR [edx+12752], xmm1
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
	movdqu xmm1, XMMWORD PTR [ebx+12640]
	movdqu XMMWORD PTR [edx+29280], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+12656]
	movdqu XMMWORD PTR [edx+29296], xmm1
	add edi, 512
	cmp edi, 16384
	jne 21b
	movdqu xmm1, XMMWORD PTR [ebx+29280]
	movdqu XMMWORD PTR [ebx+12640], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29296]
	movdqu XMMWORD PTR [ebx+12656], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29312]
	movdqu XMMWORD PTR [ebx+12672], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29328]
	movdqu XMMWORD PTR [ebx+12688], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29344]
	movdqu XMMWORD PTR [ebx+12704], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29360]
	movdqu XMMWORD PTR [ebx+12720], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29376]
	movdqu XMMWORD PTR [ebx+12736], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29392]
	movdqu XMMWORD PTR [ebx+12752], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29408]
	movdqu XMMWORD PTR [ebx+12768], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29424]
	movdqu XMMWORD PTR [ebx+12784], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29440]
	movdqu XMMWORD PTR [ebx+12800], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29456]
	movdqu XMMWORD PTR [ebx+12816], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29472]
	movdqu XMMWORD PTR [ebx+12832], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29488]
	movdqu XMMWORD PTR [ebx+12848], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29504]
	movdqu XMMWORD PTR [ebx+12864], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29520]
	movdqu XMMWORD PTR [ebx+12880], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29536]
	movdqu XMMWORD PTR [ebx+12896], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29552]
	movdqu XMMWORD PTR [ebx+12912], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29568]
	movdqu XMMWORD PTR [ebx+12928], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29584]
	movdqu XMMWORD PTR [ebx+12944], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29600]
	movdqu XMMWORD PTR [ebx+12960], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29616]
	movdqu XMMWORD PTR [ebx+12976], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29632]
	movdqu XMMWORD PTR [ebx+12992], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29648]
	movdqu XMMWORD PTR [ebx+13008], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29664]
	movdqu XMMWORD PTR [ebx+13024], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29680]
	movdqu XMMWORD PTR [ebx+13040], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29696]
	movdqu XMMWORD PTR [ebx+13056], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29712]
	movdqu XMMWORD PTR [ebx+13072], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29728]
	movdqu XMMWORD PTR [ebx+13088], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29744]
	movdqu XMMWORD PTR [ebx+13104], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29760]
	movdqu XMMWORD PTR [ebx+13120], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29776]
	movdqu XMMWORD PTR [ebx+13136], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29792]
	movdqu XMMWORD PTR [ebx+13152], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29808]
	movdqu XMMWORD PTR [ebx+13168], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29824]
	movdqu XMMWORD PTR [ebx+13184], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29840]
	movdqu XMMWORD PTR [ebx+13200], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29856]
	movdqu XMMWORD PTR [ebx+13216], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29872]
	movdqu XMMWORD PTR [ebx+13232], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29888]
	movdqu XMMWORD PTR [ebx+13248], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29904]
	movdqu XMMWORD PTR [ebx+13264], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29920]
	movdqu XMMWORD PTR [ebx+13280], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29936]
	movdqu XMMWORD PTR [ebx+13296], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29952]
	movdqu XMMWORD PTR [ebx+13312], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29968]
	movdqu XMMWORD PTR [ebx+13328], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+29984]
	movdqu XMMWORD PTR [ebx+13344], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30000]
	movdqu XMMWORD PTR [ebx+13360], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30016]
	movdqu XMMWORD PTR [ebx+13376], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30032]
	movdqu XMMWORD PTR [ebx+13392], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30048]
	movdqu XMMWORD PTR [ebx+13408], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30064]
	movdqu XMMWORD PTR [ebx+13424], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30080]
	movdqu XMMWORD PTR [ebx+13440], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30096]
	movdqu XMMWORD PTR [ebx+13456], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30112]
	movdqu XMMWORD PTR [ebx+13472], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30128]
	movdqu XMMWORD PTR [ebx+13488], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30144]
	movdqu XMMWORD PTR [ebx+13504], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30160]
	movdqu XMMWORD PTR [ebx+13520], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30176]
	movdqu XMMWORD PTR [ebx+13536], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30192]
	movdqu XMMWORD PTR [ebx+13552], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30208]
	movdqu XMMWORD PTR [ebx+13568], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30224]
	movdqu XMMWORD PTR [ebx+13584], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30240]
	movdqu XMMWORD PTR [ebx+13600], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30256]
	movdqu XMMWORD PTR [ebx+13616], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30272]
	movdqu XMMWORD PTR [ebx+13632], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+30288]
	movdqu XMMWORD PTR [ebx+13648], xmm1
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
	movdqu xmm1, XMMWORD PTR [ebx+12640]
	movdqu XMMWORD PTR [edx+3872], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+12656]
	movdqu XMMWORD PTR [edx+3888], xmm1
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
	movdqu xmm1, XMMWORD PTR [ebx+3872]
	movdqu XMMWORD PTR [ebx+30496], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3888]
	movdqu XMMWORD PTR [ebx+30512], xmm1
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
