// The functions of `src/internal/vg_slhdsa_sha2_wots4_n16_shani.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_wots4_n16_shani:
	push ebx
	push esi
	push edi
	push ebp
	mov ecx, DWORD PTR [esp+20]
	add ecx, 0
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3844], eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+3840], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3848], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3852], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+6052], eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+6048], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+6056], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+6060], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 2
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+8260], eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+8256], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+8264], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+8268], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 3
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+10468], eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+10464], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+10472], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+10476], eax
	mov esi, 0
20:
	mov eax, 5
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov eax, 0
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
	mov eax, 5
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov eax, 0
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
	mov eax, 5
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov eax, 0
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
	mov eax, 5
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov eax, 0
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
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov edi, 0
21:
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov ebp, esi
	imul ebp, ebp, 16
	add ebp, DWORD PTR [esp+24]
	mov eax, DWORD PTR [esp+20]
	add eax, 0
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3344]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3348]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3352]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3356]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 1
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3472]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3476]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3480]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3484]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 2
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3600]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3604]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3608]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3612]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 3
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3728]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3732]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3736]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3740]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, edi
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov eax, edi
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov eax, edi
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov eax, edi
	bswap eax
	mov DWORD PTR [ebx+3724], eax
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
	add edi, 1
	cmp edi, 15
	jne 21b
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov ebp, esi
	imul ebp, ebp, 16
	add ebp, DWORD PTR [esp+24]
	mov eax, DWORD PTR [esp+20]
	add eax, 0
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3344]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3348]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3352]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3356]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 1
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3472]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3476]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3480]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3484]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 2
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3600]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3604]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3608]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3612]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov eax, DWORD PTR [esp+20]
	add eax, 3
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [ebx+3728]
	xor eax, DWORD PTR [ebp]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [ebp], eax
	mov eax, DWORD PTR [ebx+3732]
	xor eax, DWORD PTR [ebp+4]
	and eax, ecx
	xor eax, DWORD PTR [ebp+4]
	mov DWORD PTR [ebp+4], eax
	mov eax, DWORD PTR [ebx+3736]
	xor eax, DWORD PTR [ebp+8]
	and eax, ecx
	xor eax, DWORD PTR [ebp+8]
	mov DWORD PTR [ebp+8], eax
	mov eax, DWORD PTR [ebx+3740]
	xor eax, DWORD PTR [ebp+12]
	and eax, ecx
	xor eax, DWORD PTR [ebp+12]
	mov DWORD PTR [ebp+12], eax
	mov edx, esi
	imul edx, edx, 16
	add edx, ebx
	mov eax, DWORD PTR [ebx+3344]
	mov DWORD PTR [edx+3856], eax
	mov eax, DWORD PTR [ebx+3348]
	mov DWORD PTR [edx+3860], eax
	mov eax, DWORD PTR [ebx+3352]
	mov DWORD PTR [edx+3864], eax
	mov eax, DWORD PTR [ebx+3356]
	mov DWORD PTR [edx+3868], eax
	mov eax, DWORD PTR [ebx+3472]
	mov DWORD PTR [edx+6064], eax
	mov eax, DWORD PTR [ebx+3476]
	mov DWORD PTR [edx+6068], eax
	mov eax, DWORD PTR [ebx+3480]
	mov DWORD PTR [edx+6072], eax
	mov eax, DWORD PTR [ebx+3484]
	mov DWORD PTR [edx+6076], eax
	mov eax, DWORD PTR [ebx+3600]
	mov DWORD PTR [edx+8272], eax
	mov eax, DWORD PTR [ebx+3604]
	mov DWORD PTR [edx+8276], eax
	mov eax, DWORD PTR [ebx+3608]
	mov DWORD PTR [edx+8280], eax
	mov eax, DWORD PTR [ebx+3612]
	mov DWORD PTR [edx+8284], eax
	mov eax, DWORD PTR [ebx+3728]
	mov DWORD PTR [edx+10480], eax
	mov eax, DWORD PTR [ebx+3732]
	mov DWORD PTR [edx+10484], eax
	mov eax, DWORD PTR [ebx+3736]
	mov DWORD PTR [edx+10488], eax
	mov eax, DWORD PTR [ebx+3740]
	mov DWORD PTR [edx+10492], eax
	add esi, 1
	cmp esi, 35
	jne 20b
	mov eax, ebx
	add eax, 31648
	push eax
	mov eax, ebx
	add eax, 3808
	mov ecx, 2208
	mov edx, 608
	push edx
	push ecx
	push eax
	call {vg_slhdsa_sha2_thash4_n16_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+20]
	imul edx, edx, 16
	add edx, ebx
	add edx, 12640
	mov eax, DWORD PTR [ebx+3856]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3860]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3864]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3868]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+6064]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+6068]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+6072]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+6076]
	mov DWORD PTR [edx+28], eax
	mov eax, DWORD PTR [ebx+8272]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [ebx+8276]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [ebx+8280]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [ebx+8284]
	mov DWORD PTR [edx+44], eax
	mov eax, DWORD PTR [ebx+10480]
	mov DWORD PTR [edx+48], eax
	mov eax, DWORD PTR [ebx+10484]
	mov DWORD PTR [edx+52], eax
	mov eax, DWORD PTR [ebx+10488]
	mov DWORD PTR [edx+56], eax
	mov eax, DWORD PTR [ebx+10492]
	mov DWORD PTR [edx+60], eax
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
