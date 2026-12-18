// The functions of `src/internal/vg_slhdsa_shake_fors_128f.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_fors_128f:
	push ebx
	push esi
	push edi
	push ebp
	mov eax, DWORD PTR [ebx+30304]
	bswap eax
	shr eax, 26
	and eax, 63
	mov DWORD PTR [ebx+31328], eax
	mov eax, DWORD PTR [ebx+30304]
	bswap eax
	shr eax, 20
	and eax, 63
	mov DWORD PTR [ebx+31336], eax
	mov eax, DWORD PTR [ebx+30305]
	bswap eax
	shr eax, 22
	and eax, 63
	mov DWORD PTR [ebx+31344], eax
	mov eax, DWORD PTR [ebx+30306]
	bswap eax
	shr eax, 24
	and eax, 63
	mov DWORD PTR [ebx+31352], eax
	mov eax, DWORD PTR [ebx+30307]
	bswap eax
	shr eax, 26
	and eax, 63
	mov DWORD PTR [ebx+31360], eax
	mov eax, DWORD PTR [ebx+30307]
	bswap eax
	shr eax, 20
	and eax, 63
	mov DWORD PTR [ebx+31368], eax
	mov eax, DWORD PTR [ebx+30308]
	bswap eax
	shr eax, 22
	and eax, 63
	mov DWORD PTR [ebx+31376], eax
	mov eax, DWORD PTR [ebx+30309]
	bswap eax
	shr eax, 24
	and eax, 63
	mov DWORD PTR [ebx+31384], eax
	mov eax, DWORD PTR [ebx+30310]
	bswap eax
	shr eax, 26
	and eax, 63
	mov DWORD PTR [ebx+31392], eax
	mov eax, DWORD PTR [ebx+30310]
	bswap eax
	shr eax, 20
	and eax, 63
	mov DWORD PTR [ebx+31400], eax
	mov eax, DWORD PTR [ebx+30311]
	bswap eax
	shr eax, 22
	and eax, 63
	mov DWORD PTR [ebx+31408], eax
	mov eax, DWORD PTR [ebx+30312]
	bswap eax
	shr eax, 24
	and eax, 63
	mov DWORD PTR [ebx+31416], eax
	mov eax, DWORD PTR [ebx+30313]
	bswap eax
	shr eax, 26
	and eax, 63
	mov DWORD PTR [ebx+31424], eax
	mov eax, DWORD PTR [ebx+30313]
	bswap eax
	shr eax, 20
	and eax, 63
	mov DWORD PTR [ebx+31432], eax
	mov eax, DWORD PTR [ebx+30314]
	bswap eax
	shr eax, 22
	and eax, 63
	mov DWORD PTR [ebx+31440], eax
	mov eax, DWORD PTR [ebx+30315]
	bswap eax
	shr eax, 24
	and eax, 63
	mov DWORD PTR [ebx+31448], eax
	mov eax, DWORD PTR [ebx+30316]
	bswap eax
	shr eax, 26
	and eax, 63
	mov DWORD PTR [ebx+31456], eax
	mov eax, DWORD PTR [ebx+30316]
	bswap eax
	shr eax, 20
	and eax, 63
	mov DWORD PTR [ebx+31464], eax
	mov eax, DWORD PTR [ebx+30317]
	bswap eax
	shr eax, 22
	and eax, 63
	mov DWORD PTR [ebx+31472], eax
	mov eax, DWORD PTR [ebx+30318]
	bswap eax
	shr eax, 24
	and eax, 63
	mov DWORD PTR [ebx+31480], eax
	mov eax, DWORD PTR [ebx+30319]
	bswap eax
	shr eax, 26
	and eax, 63
	mov DWORD PTR [ebx+31488], eax
	mov eax, DWORD PTR [ebx+30319]
	bswap eax
	shr eax, 20
	and eax, 63
	mov DWORD PTR [ebx+31496], eax
	mov eax, DWORD PTR [ebx+30320]
	bswap eax
	shr eax, 22
	and eax, 63
	mov DWORD PTR [ebx+31504], eax
	mov eax, DWORD PTR [ebx+30321]
	bswap eax
	shr eax, 24
	and eax, 63
	mov DWORD PTR [ebx+31512], eax
	mov eax, DWORD PTR [ebx+30322]
	bswap eax
	shr eax, 26
	and eax, 63
	mov DWORD PTR [ebx+31520], eax
	mov eax, DWORD PTR [ebx+30322]
	bswap eax
	shr eax, 20
	and eax, 63
	mov DWORD PTR [ebx+31528], eax
	mov eax, DWORD PTR [ebx+30323]
	bswap eax
	shr eax, 22
	and eax, 63
	mov DWORD PTR [ebx+31536], eax
	mov eax, DWORD PTR [ebx+30324]
	bswap eax
	shr eax, 24
	and eax, 63
	mov DWORD PTR [ebx+31544], eax
	mov eax, DWORD PTR [ebx+30325]
	bswap eax
	shr eax, 26
	and eax, 63
	mov DWORD PTR [ebx+31552], eax
	mov eax, DWORD PTR [ebx+30325]
	bswap eax
	shr eax, 20
	and eax, 63
	mov DWORD PTR [ebx+31560], eax
	mov eax, DWORD PTR [ebx+30326]
	bswap eax
	shr eax, 22
	and eax, 63
	mov DWORD PTR [ebx+31568], eax
	mov eax, DWORD PTR [ebx+30327]
	bswap eax
	shr eax, 24
	and eax, 63
	mov DWORD PTR [ebx+31576], eax
	mov eax, DWORD PTR [ebx+30328]
	bswap eax
	shr eax, 26
	and eax, 63
	mov DWORD PTR [ebx+31584], eax
	mov esi, 0
20:
	mov eax, esi
	imul eax, eax, 8
	add eax, ebx
	mov eax, DWORD PTR [eax+31328]
	mov DWORD PTR [ebx+2656], eax
	mov edx, esi
	imul edx, edx, 112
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
	mov edi, 0
21:
	mov ebp, 0
22:
	mov ecx, esi
	imul ecx, ecx, 64
	add ecx, edi
	add ecx, ebp
	mov eax, 6
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov edx, ecx
	add edx, 0
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [ebx+3344], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [ebx+3348], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [ebx+3352], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [ebx+3356], eax
	mov eax, 6
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov edx, ecx
	add edx, 1
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [ebx+3472], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [ebx+3476], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [ebx+3480], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [ebx+3484], eax
	mov eax, 6
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov edx, ecx
	add edx, 2
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [ebx+3600], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [ebx+3604], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [ebx+3608], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [ebx+3612], eax
	mov eax, 6
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov edx, ecx
	add edx, 3
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3724], eax
	mov eax, DWORD PTR [ebx+3168]
	mov DWORD PTR [ebx+3728], eax
	mov eax, DWORD PTR [ebx+3172]
	mov DWORD PTR [ebx+3732], eax
	mov eax, DWORD PTR [ebx+3176]
	mov DWORD PTR [ebx+3736], eax
	mov eax, DWORD PTR [ebx+3180]
	mov DWORD PTR [ebx+3740], eax
	mov eax, ebx
	add eax, 31648
	push eax
	mov eax, ebx
	add eax, 3296
	mov ecx, 128
	mov edx, 64
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_thash4_n16}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, esi
	imul edx, edx, 112
	add edx, DWORD PTR [esp+20]
	mov eax, edi
	add eax, ebp
	add eax, 0
	xor eax, DWORD PTR [ebx+2656]
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3344]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3348]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3352]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3356]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, edi
	add eax, ebp
	add eax, 1
	xor eax, DWORD PTR [ebx+2656]
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3472]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3476]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3480]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3484]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, edi
	add eax, ebp
	add eax, 2
	xor eax, DWORD PTR [ebx+2656]
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3600]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3604]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3608]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3612]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, edi
	add eax, ebp
	add eax, 3
	xor eax, DWORD PTR [ebx+2656]
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3728]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3732]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3736]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3740]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, ebx
	add eax, 31648
	push eax
	mov eax, ebx
	add eax, 3296
	mov ecx, 128
	mov edx, 64
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_thash4_n16}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, ebp
	imul edx, edx, 16
	add edx, ebx
	mov eax, DWORD PTR [ebx+3344]
	mov DWORD PTR [edx+12640], eax
	mov eax, DWORD PTR [ebx+3348]
	mov DWORD PTR [edx+12644], eax
	mov eax, DWORD PTR [ebx+3352]
	mov DWORD PTR [edx+12648], eax
	mov eax, DWORD PTR [ebx+3356]
	mov DWORD PTR [edx+12652], eax
	mov eax, DWORD PTR [ebx+3472]
	mov DWORD PTR [edx+12656], eax
	mov eax, DWORD PTR [ebx+3476]
	mov DWORD PTR [edx+12660], eax
	mov eax, DWORD PTR [ebx+3480]
	mov DWORD PTR [edx+12664], eax
	mov eax, DWORD PTR [ebx+3484]
	mov DWORD PTR [edx+12668], eax
	mov eax, DWORD PTR [ebx+3600]
	mov DWORD PTR [edx+12672], eax
	mov eax, DWORD PTR [ebx+3604]
	mov DWORD PTR [edx+12676], eax
	mov eax, DWORD PTR [ebx+3608]
	mov DWORD PTR [edx+12680], eax
	mov eax, DWORD PTR [ebx+3612]
	mov DWORD PTR [edx+12684], eax
	mov eax, DWORD PTR [ebx+3728]
	mov DWORD PTR [edx+12688], eax
	mov eax, DWORD PTR [ebx+3732]
	mov DWORD PTR [edx+12692], eax
	mov eax, DWORD PTR [ebx+3736]
	mov DWORD PTR [edx+12696], eax
	mov eax, DWORD PTR [ebx+3740]
	mov DWORD PTR [edx+12700], eax
	add ebp, 4
	cmp ebp, 64
	jb 22b
	mov ecx, esi
	imul ecx, ecx, 64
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
	imul edx, edx, 112
	add edx, DWORD PTR [esp+20]
	mov ebp, edx
	add ebp, 16
	mov eax, ebx
	add eax, 12640
	mov ecx, 64
	mov edx, 0
	push ebp
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_levels_n16}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, edi
	shr edx, 6
	imul edx, edx, 16
	add edx, ebx
	mov eax, DWORD PTR [ebx+12640]
	mov DWORD PTR [edx+29280], eax
	mov eax, DWORD PTR [ebx+12644]
	mov DWORD PTR [edx+29284], eax
	mov eax, DWORD PTR [ebx+12648]
	mov DWORD PTR [edx+29288], eax
	mov eax, DWORD PTR [ebx+12652]
	mov DWORD PTR [edx+29292], eax
	add edi, 64
	cmp edi, 64
	jne 21b
	mov edx, esi
	imul edx, edx, 16
	add edx, ebx
	mov eax, DWORD PTR [ebx+29280]
	mov DWORD PTR [edx+3856], eax
	mov eax, DWORD PTR [ebx+29284]
	mov DWORD PTR [edx+3860], eax
	mov eax, DWORD PTR [ebx+29288]
	mov DWORD PTR [edx+3864], eax
	mov eax, DWORD PTR [ebx+29292]
	mov DWORD PTR [edx+3868], eax
	add esi, 1
	cmp esi, 33
	jne 20b
	mov eax, 4
	bswap eax
	mov DWORD PTR [ebx+3840], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3844], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3848], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3852], eax
	mov eax, ebx
	add eax, 31648
	push eax
	mov eax, ebx
	add eax, 3808
	mov ecx, 2208
	mov edx, 576
	push edx
	push ecx
	push eax
	call {vg_slhdsa_shake_thash4_n16}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+3856]
	mov DWORD PTR [ebx+30496], eax
	mov eax, DWORD PTR [ebx+3860]
	mov DWORD PTR [ebx+30500], eax
	mov eax, DWORD PTR [ebx+3864]
	mov DWORD PTR [ebx+30504], eax
	mov eax, DWORD PTR [ebx+3868]
	mov DWORD PTR [ebx+30508], eax
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
