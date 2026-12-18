// The functions of `src/internal/vg_slhdsa_sha2_fors_128s_shani.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_fors_128s_shani:
	push ebx
	push esi
	push edi
	push ebp
	mov eax, DWORD PTR [ebx+30304]
	bswap eax
	shr eax, 20
	and eax, 4095
	mov DWORD PTR [ebx+31328], eax
	mov eax, DWORD PTR [ebx+30305]
	bswap eax
	shr eax, 16
	and eax, 4095
	mov DWORD PTR [ebx+31336], eax
	mov eax, DWORD PTR [ebx+30307]
	bswap eax
	shr eax, 20
	and eax, 4095
	mov DWORD PTR [ebx+31344], eax
	mov eax, DWORD PTR [ebx+30308]
	bswap eax
	shr eax, 16
	and eax, 4095
	mov DWORD PTR [ebx+31352], eax
	mov eax, DWORD PTR [ebx+30310]
	bswap eax
	shr eax, 20
	and eax, 4095
	mov DWORD PTR [ebx+31360], eax
	mov eax, DWORD PTR [ebx+30311]
	bswap eax
	shr eax, 16
	and eax, 4095
	mov DWORD PTR [ebx+31368], eax
	mov eax, DWORD PTR [ebx+30313]
	bswap eax
	shr eax, 20
	and eax, 4095
	mov DWORD PTR [ebx+31376], eax
	mov eax, DWORD PTR [ebx+30314]
	bswap eax
	shr eax, 16
	and eax, 4095
	mov DWORD PTR [ebx+31384], eax
	mov eax, DWORD PTR [ebx+30316]
	bswap eax
	shr eax, 20
	and eax, 4095
	mov DWORD PTR [ebx+31392], eax
	mov eax, DWORD PTR [ebx+30317]
	bswap eax
	shr eax, 16
	and eax, 4095
	mov DWORD PTR [ebx+31400], eax
	mov eax, DWORD PTR [ebx+30319]
	bswap eax
	shr eax, 20
	and eax, 4095
	mov DWORD PTR [ebx+31408], eax
	mov eax, DWORD PTR [ebx+30320]
	bswap eax
	shr eax, 16
	and eax, 4095
	mov DWORD PTR [ebx+31416], eax
	mov eax, DWORD PTR [ebx+30322]
	bswap eax
	shr eax, 20
	and eax, 4095
	mov DWORD PTR [ebx+31424], eax
	mov eax, DWORD PTR [ebx+30323]
	bswap eax
	shr eax, 16
	and eax, 4095
	mov DWORD PTR [ebx+31432], eax
	mov esi, 0
20:
	mov eax, esi
	imul eax, eax, 8
	add eax, ebx
	mov eax, DWORD PTR [eax+31328]
	mov DWORD PTR [ebx+2656], eax
	mov edx, esi
	imul edx, edx, 208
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
	mov edi, 0
21:
	mov ebp, 0
22:
	mov ecx, esi
	imul ecx, ecx, 4096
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
	call {vg_slhdsa_sha2_thash4_n16_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, esi
	imul edx, edx, 208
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
	call {vg_slhdsa_sha2_thash4_n16_shani}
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
	cmp ebp, 512
	jb 22b
	mov ecx, esi
	imul ecx, ecx, 4096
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
	imul edx, edx, 208
	add edx, DWORD PTR [esp+20]
	mov ebp, edx
	add ebp, 16
	mov eax, ebx
	add eax, 12640
	mov ecx, 512
	mov edx, 0
	push ebp
	push edx
	push ecx
	push eax
	call {vg_slhdsa_sha2_levels_n16_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, edi
	shr edx, 9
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
	add edi, 512
	cmp edi, 4096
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
	mov eax, DWORD PTR [ebx+2656]
	shr eax, 9
	mov ecx, esi
	imul ecx, ecx, 4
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
	imul edx, edx, 208
	add edx, DWORD PTR [esp+20]
	mov ebp, edx
	add ebp, 160
	mov eax, ebx
	add eax, 12640
	mov ecx, 8
	mov edx, 9
	push ebp
	push edx
	push ecx
	push eax
	call {vg_slhdsa_sha2_levels_n16_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, esi
	imul edx, edx, 16
	add edx, ebx
	mov eax, DWORD PTR [ebx+12640]
	mov DWORD PTR [edx+3856], eax
	mov eax, DWORD PTR [ebx+12644]
	mov DWORD PTR [edx+3860], eax
	mov eax, DWORD PTR [ebx+12648]
	mov DWORD PTR [edx+3864], eax
	mov eax, DWORD PTR [ebx+12652]
	mov DWORD PTR [edx+3868], eax
	add esi, 1
	cmp esi, 14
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
	mov edx, 272
	push edx
	push ecx
	push eax
	call {vg_slhdsa_sha2_thash4_n16_shani}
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
