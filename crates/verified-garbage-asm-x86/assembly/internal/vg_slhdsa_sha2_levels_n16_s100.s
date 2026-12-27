// The functions of `src/internal/vg_slhdsa_sha2_levels_n16_s100.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_levels_n16_s100:
	push ebx
	push esi
	push edi
	push ebp
	mov esi, DWORD PTR [esp+24]
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebx+2920], eax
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
	mov edx, DWORD PTR [ebx+2920]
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
	mov ecx, DWORD PTR [ebx+2920]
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
	movdqu xmm1, XMMWORD PTR [edx]
	movdqu XMMWORD PTR [ebx+3344], xmm1
	movdqu xmm1, XMMWORD PTR [edx+16]
	movdqu XMMWORD PTR [ebx+3360], xmm1
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov ecx, DWORD PTR [ebx+2920]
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
	movdqu xmm1, XMMWORD PTR [edx+32]
	movdqu XMMWORD PTR [ebx+3472], xmm1
	movdqu xmm1, XMMWORD PTR [edx+48]
	movdqu XMMWORD PTR [ebx+3488], xmm1
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov ecx, DWORD PTR [ebx+2920]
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
	movdqu xmm1, XMMWORD PTR [edx+64]
	movdqu XMMWORD PTR [ebx+3600], xmm1
	movdqu xmm1, XMMWORD PTR [edx+80]
	movdqu XMMWORD PTR [ebx+3616], xmm1
	mov eax, DWORD PTR [ebx+2968]
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, DWORD PTR [ebx+2976]
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov ecx, DWORD PTR [ebx+2920]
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
	movdqu xmm1, XMMWORD PTR [edx+96]
	movdqu XMMWORD PTR [ebx+3728], xmm1
	movdqu xmm1, XMMWORD PTR [edx+112]
	movdqu XMMWORD PTR [ebx+3744], xmm1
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
	call {vg_slhdsa_sha2_thash4_n16_s136}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, edi
	imul edx, edx, 16
	add edx, DWORD PTR [esp+20]
	movdqu xmm1, XMMWORD PTR [ebx+3344]
	movdqu XMMWORD PTR [edx], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3472]
	movdqu XMMWORD PTR [edx+16], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3600]
	movdqu XMMWORD PTR [edx+32], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3728]
	movdqu XMMWORD PTR [edx+48], xmm1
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
	mov eax, DWORD PTR [ebx+2920]
	add eax, 1
	mov DWORD PTR [ebx+2920], eax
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
