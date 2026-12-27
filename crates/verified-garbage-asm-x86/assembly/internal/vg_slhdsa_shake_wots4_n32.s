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
	mov eax, 16777216
	mov DWORD PTR [ebx+3856], eax
	mov eax, 0
	mov DWORD PTR [ebx+3864], eax
	mov eax, 0
	mov DWORD PTR [ebx+3868], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3476], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+6068], eax
	mov eax, 16777216
	mov DWORD PTR [ebx+6064], eax
	mov eax, 0
	mov DWORD PTR [ebx+6072], eax
	mov eax, 0
	mov DWORD PTR [ebx+6076], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 2
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3604], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+8276], eax
	mov eax, 16777216
	mov DWORD PTR [ebx+8272], eax
	mov eax, 0
	mov DWORD PTR [ebx+8280], eax
	mov eax, 0
	mov DWORD PTR [ebx+8284], eax
	mov ecx, DWORD PTR [esp+20]
	add ecx, 3
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3732], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+10484], eax
	mov eax, 16777216
	mov DWORD PTR [ebx+10480], eax
	mov eax, 0
	mov DWORD PTR [ebx+10488], eax
	mov eax, 0
	mov DWORD PTR [ebx+10492], eax
	mov esi, 0
20:
	mov eax, 83886080
	mov DWORD PTR [ebx+3344], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3352], eax
	mov eax, 0
	mov DWORD PTR [ebx+3356], eax
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3360], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3184]
	movdqu XMMWORD PTR [ebx+3376], xmm1
	mov eax, 83886080
	mov DWORD PTR [ebx+3472], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3480], eax
	mov eax, 0
	mov DWORD PTR [ebx+3484], eax
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3488], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3184]
	movdqu XMMWORD PTR [ebx+3504], xmm1
	mov eax, 83886080
	mov DWORD PTR [ebx+3600], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3608], eax
	mov eax, 0
	mov DWORD PTR [ebx+3612], eax
	movdqu xmm1, XMMWORD PTR [ebx+3168]
	movdqu XMMWORD PTR [ebx+3616], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3184]
	movdqu XMMWORD PTR [ebx+3632], xmm1
	mov eax, 83886080
	mov DWORD PTR [ebx+3728], eax
	mov eax, esi
	bswap eax
	mov DWORD PTR [ebx+3736], eax
	mov eax, 0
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
	mov eax, 0
	mov DWORD PTR [ebx+3344], eax
	mov eax, 0
	mov DWORD PTR [ebx+3472], eax
	mov eax, 0
	mov DWORD PTR [ebx+3600], eax
	mov eax, 0
	mov DWORD PTR [ebx+3728], eax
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
	imul edx, edx, 32
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3360]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3364]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3368]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3372]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3376]
	xor eax, DWORD PTR [edx+16]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3380]
	xor eax, DWORD PTR [edx+20]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3384]
	xor eax, DWORD PTR [edx+24]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3388]
	xor eax, DWORD PTR [edx+28]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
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
	imul edx, edx, 32
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3488]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3492]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3496]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3500]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3504]
	xor eax, DWORD PTR [edx+16]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3508]
	xor eax, DWORD PTR [edx+20]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3512]
	xor eax, DWORD PTR [edx+24]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3516]
	xor eax, DWORD PTR [edx+28]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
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
	imul edx, edx, 32
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3616]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3620]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3624]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3628]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3632]
	xor eax, DWORD PTR [edx+16]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3636]
	xor eax, DWORD PTR [edx+20]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3640]
	xor eax, DWORD PTR [edx+24]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3644]
	xor eax, DWORD PTR [edx+28]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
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
	imul edx, edx, 32
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3744]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3748]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3752]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3756]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3760]
	xor eax, DWORD PTR [edx+16]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3764]
	xor eax, DWORD PTR [edx+20]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3768]
	xor eax, DWORD PTR [edx+24]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3772]
	xor eax, DWORD PTR [edx+28]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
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
	mov eax, DWORD PTR [esp+20]
	add eax, 0
	xor eax, DWORD PTR [esp+28]
	or eax, edx
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, esi
	imul edx, edx, 32
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3360]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3364]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3368]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3372]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3376]
	xor eax, DWORD PTR [edx+16]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3380]
	xor eax, DWORD PTR [edx+20]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3384]
	xor eax, DWORD PTR [edx+24]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3388]
	xor eax, DWORD PTR [edx+28]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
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
	imul edx, edx, 32
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3488]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3492]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3496]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3500]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3504]
	xor eax, DWORD PTR [edx+16]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3508]
	xor eax, DWORD PTR [edx+20]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3512]
	xor eax, DWORD PTR [edx+24]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3516]
	xor eax, DWORD PTR [edx+28]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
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
	imul edx, edx, 32
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3616]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3620]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3624]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3628]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3632]
	xor eax, DWORD PTR [edx+16]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3636]
	xor eax, DWORD PTR [edx+20]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3640]
	xor eax, DWORD PTR [edx+24]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3644]
	xor eax, DWORD PTR [edx+28]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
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
	imul edx, edx, 32
	add edx, DWORD PTR [esp+24]
	mov eax, DWORD PTR [ebx+3744]
	xor eax, DWORD PTR [edx]
	and eax, ecx
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ebx+3748]
	xor eax, DWORD PTR [edx+4]
	and eax, ecx
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ebx+3752]
	xor eax, DWORD PTR [edx+8]
	and eax, ecx
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ebx+3756]
	xor eax, DWORD PTR [edx+12]
	and eax, ecx
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [ebx+3760]
	xor eax, DWORD PTR [edx+16]
	and eax, ecx
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [ebx+3764]
	xor eax, DWORD PTR [edx+20]
	and eax, ecx
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [ebx+3768]
	xor eax, DWORD PTR [edx+24]
	and eax, ecx
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [ebx+3772]
	xor eax, DWORD PTR [edx+28]
	and eax, ecx
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov edx, esi
	imul edx, edx, 32
	add edx, ebx
	movdqu xmm1, XMMWORD PTR [ebx+3360]
	movdqu XMMWORD PTR [edx+3872], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3376]
	movdqu XMMWORD PTR [edx+3888], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3488]
	movdqu XMMWORD PTR [edx+6080], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3504]
	movdqu XMMWORD PTR [edx+6096], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3616]
	movdqu XMMWORD PTR [edx+8288], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3632]
	movdqu XMMWORD PTR [edx+8304], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3744]
	movdqu XMMWORD PTR [edx+10496], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3760]
	movdqu XMMWORD PTR [edx+10512], xmm1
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
	movdqu xmm1, XMMWORD PTR [ebx+3872]
	movdqu XMMWORD PTR [edx], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+3888]
	movdqu XMMWORD PTR [edx+16], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+6080]
	movdqu XMMWORD PTR [edx+32], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+6096]
	movdqu XMMWORD PTR [edx+48], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+8288]
	movdqu XMMWORD PTR [edx+64], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+8304]
	movdqu XMMWORD PTR [edx+80], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+10496]
	movdqu XMMWORD PTR [edx+96], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+10512]
	movdqu XMMWORD PTR [edx+112], xmm1
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
