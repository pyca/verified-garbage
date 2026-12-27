// The functions of `src/internal/vg_slhdsa_sha2_wots4_n16_s96.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_wots4_n16_s96:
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
	mov eax, 16777216
	mov DWORD PTR [ebx+3840], eax
	mov eax, 0
	mov DWORD PTR [ebx+3848], eax
	mov eax, 0
	mov DWORD PTR [ebx+3852], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+6052], eax
	mov eax, 16777216
	mov DWORD PTR [ebx+6048], eax
	mov eax, 0
	mov DWORD PTR [ebx+6056], eax
	mov eax, 0
	mov DWORD PTR [ebx+6060], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 2
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+8260], eax
	mov eax, 16777216
	mov DWORD PTR [ebx+8256], eax
	mov eax, 0
	mov DWORD PTR [ebx+8264], eax
	mov eax, 0
	mov DWORD PTR [ebx+8268], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 3
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+10468], eax
	mov eax, 16777216
	mov DWORD PTR [ebx+10464], eax
	mov eax, 0
	mov DWORD PTR [ebx+10472], eax
	mov eax, 0
	mov DWORD PTR [ebx+10476], eax
	mov esi, 0
20:
	mov eax, 83886080
	mov DWORD PTR [ebx+3328], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov eax, 0
	mov DWORD PTR [ebx+3340], eax
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3344], xmm1
	mov eax, 83886080
	mov DWORD PTR [ebx+3456], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov eax, 0
	mov DWORD PTR [ebx+3468], eax
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3472], xmm1
	mov eax, 83886080
	mov DWORD PTR [ebx+3584], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov eax, 0
	mov DWORD PTR [ebx+3596], eax
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3600], xmm1
	mov eax, 83886080
	mov DWORD PTR [ebx+3712], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov eax, 0
	mov DWORD PTR [ebx+3724], eax
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3728], xmm1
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
	call {vg_slhdsa_sha2_thash4_n16_s132}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebx+3328], eax
	mov eax, 0
	mov DWORD PTR [ebx+3456], eax
	mov eax, 0
	mov DWORD PTR [ebx+3584], eax
	mov eax, 0
	mov DWORD PTR [ebx+3712], eax
	mov edi, 0
21:
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov eax, DWORD PTR [esp+20]
	add eax, 0
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, esi
	imul edx, edx, 16
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3344]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3348]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3352]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3356]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov eax, DWORD PTR [esp+20]
	add eax, 1
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, esi
	imul edx, edx, 16
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3472]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3476]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3480]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3484]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov eax, DWORD PTR [esp+20]
	add eax, 2
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, esi
	imul edx, edx, 16
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3600]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3604]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3608]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3612]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov eax, DWORD PTR [esp+20]
	add eax, 3
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, esi
	imul edx, edx, 16
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3728]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3732]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3736]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3740]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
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
	call {vg_slhdsa_sha2_thash4_n16_s132}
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
	mov eax, DWORD PTR [esp+20]
	add eax, 0
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, esi
	imul edx, edx, 16
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3344]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3348]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3352]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3356]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov eax, DWORD PTR [esp+20]
	add eax, 1
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, esi
	imul edx, edx, 16
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3472]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3476]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3480]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3484]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov eax, DWORD PTR [esp+20]
	add eax, 2
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, esi
	imul edx, edx, 16
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3600]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3604]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3608]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3612]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov ecx, ebx
	add ecx, esi
	movzx eax, BYTE PTR [ecx+30368]
	mov edx, edi
	xor edx, eax
	mov eax, DWORD PTR [esp+20]
	add eax, 3
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, esi
	imul edx, edx, 16
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3728]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3732]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3736]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3740]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov edx, esi
	imul edx, edx, 16
	add edx, ebx
	movdqu xmm1, XMMWORD PTR [ebx+3344]
	movdqu XMMWORD PTR [edx+3856], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3472]
	movdqu XMMWORD PTR [edx+6064], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3600]
	movdqu XMMWORD PTR [edx+8272], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3728]
	movdqu XMMWORD PTR [edx+10480], xmm1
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
	call {vg_slhdsa_sha2_thash4_n16_s132}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+20]
	imul edx, edx, 16
	add edx, ebx
	add edx, 12640
	movdqu xmm1, XMMWORD PTR [ebx+3856]
	movdqu XMMWORD PTR [edx], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+6064]
	movdqu XMMWORD PTR [edx+16], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+8272]
	movdqu XMMWORD PTR [edx+32], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+10480]
	movdqu XMMWORD PTR [edx+48], xmm1
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
