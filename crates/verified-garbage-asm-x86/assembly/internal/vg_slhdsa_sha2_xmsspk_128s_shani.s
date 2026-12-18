// The functions of `src/internal/vg_slhdsa_sha2_xmsspk_128s_shani.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_xmsspk_128s_shani:
	push ebx
	push esi
	push edi
	push ebp
	mov edx, 0
	movzx eax, BYTE PTR [ebx+30496]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30368], al
	and ecx, 15
	mov BYTE PTR [ebx+30369], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30497]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30370], al
	and ecx, 15
	mov BYTE PTR [ebx+30371], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30498]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30372], al
	and ecx, 15
	mov BYTE PTR [ebx+30373], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30499]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30374], al
	and ecx, 15
	mov BYTE PTR [ebx+30375], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30500]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30376], al
	and ecx, 15
	mov BYTE PTR [ebx+30377], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30501]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30378], al
	and ecx, 15
	mov BYTE PTR [ebx+30379], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30502]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30380], al
	and ecx, 15
	mov BYTE PTR [ebx+30381], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30503]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30382], al
	and ecx, 15
	mov BYTE PTR [ebx+30383], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30504]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30384], al
	and ecx, 15
	mov BYTE PTR [ebx+30385], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30505]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30386], al
	and ecx, 15
	mov BYTE PTR [ebx+30387], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30506]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30388], al
	and ecx, 15
	mov BYTE PTR [ebx+30389], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30507]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30390], al
	and ecx, 15
	mov BYTE PTR [ebx+30391], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30508]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30392], al
	and ecx, 15
	mov BYTE PTR [ebx+30393], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30509]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30394], al
	and ecx, 15
	mov BYTE PTR [ebx+30395], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30510]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30396], al
	and ecx, 15
	mov BYTE PTR [ebx+30397], cl
	add edx, eax
	add edx, ecx
	movzx eax, BYTE PTR [ebx+30511]
	mov ecx, eax
	shr eax, 4
	mov BYTE PTR [ebx+30398], al
	and ecx, 15
	mov BYTE PTR [ebx+30399], cl
	add edx, eax
	add edx, ecx
	mov ecx, 480
	sub ecx, edx
	mov eax, ecx
	shr eax, 8
	and eax, 15
	mov BYTE PTR [ebx+30400], al
	mov eax, ecx
	shr eax, 4
	and eax, 15
	mov BYTE PTR [ebx+30401], al
	mov eax, ecx
	and eax, 15
	mov BYTE PTR [ebx+30402], al
	mov esi, 0
	mov eax, 0
	mov DWORD PTR [ebx+2528], eax
	mov ecx, 0
	mov esi, 0
20:
	mov edx, 0
21:
	mov eax, ebx
	add eax, edx
	movzx eax, BYTE PTR [eax+30368]
	xor eax, ecx
	sub eax, 1
	shr eax, 31
	mov edi, ebx
	add edi, esi
	mov BYTE PTR [edi+3040], dl
	add esi, eax
	add edx, 1
	cmp edx, 35
	jne 21b
	add ecx, 1
	cmp ecx, 16
	jne 20b
22:
	mov ecx, DWORD PTR [ebx+2528]
	add ecx, 0
	cmp ecx, 35
	jae 23f
	jmp 24f
23:
	mov ecx, 34
24:
	add ecx, ebx
	movzx ecx, BYTE PTR [ecx+3040]
	mov DWORD PTR [ebx+2560], ecx
	mov ecx, DWORD PTR [ebx+2528]
	add ecx, 1
	cmp ecx, 35
	jae 25f
	jmp 26f
25:
	mov ecx, 34
26:
	add ecx, ebx
	movzx ecx, BYTE PTR [ecx+3040]
	mov DWORD PTR [ebx+2568], ecx
	mov ecx, DWORD PTR [ebx+2528]
	add ecx, 2
	cmp ecx, 35
	jae 27f
	jmp 28f
27:
	mov ecx, 34
28:
	add ecx, ebx
	movzx ecx, BYTE PTR [ecx+3040]
	mov DWORD PTR [ebx+2576], ecx
	mov ecx, DWORD PTR [ebx+2528]
	add ecx, 3
	cmp ecx, 35
	jae 29f
	jmp 210f
29:
	mov ecx, 34
210:
	add ecx, ebx
	movzx ecx, BYTE PTR [ecx+3040]
	mov DWORD PTR [ebx+2584], ecx
	mov eax, 15
	mov DWORD PTR [ebx+2544], eax
	mov ecx, DWORD PTR [ebx+2560]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov esi, ecx
	imul esi, esi, 16
	add esi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3344], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3348], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3352], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3356], eax
	cmp edx, DWORD PTR [ebx+2544]
	jb 211f
	jmp 212f
211:
	mov DWORD PTR [ebx+2544], edx
212:
	mov ecx, DWORD PTR [ebx+2568]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov esi, ecx
	imul esi, esi, 16
	add esi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3472], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3476], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3480], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3484], eax
	cmp edx, DWORD PTR [ebx+2544]
	jb 213f
	jmp 214f
213:
	mov DWORD PTR [ebx+2544], edx
214:
	mov ecx, DWORD PTR [ebx+2576]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov esi, ecx
	imul esi, esi, 16
	add esi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3600], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3604], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3608], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3612], eax
	cmp edx, DWORD PTR [ebx+2544]
	jb 215f
	jmp 216f
215:
	mov DWORD PTR [ebx+2544], edx
216:
	mov ecx, DWORD PTR [ebx+2584]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov esi, ecx
	imul esi, esi, 16
	add esi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3728], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3732], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3736], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3740], eax
	cmp edx, DWORD PTR [ebx+2544]
	jb 217f
	jmp 218f
217:
	mov DWORD PTR [ebx+2544], edx
218:
	mov eax, DWORD PTR [ebx+2544]
	mov DWORD PTR [ebx+2536], eax
	cmp eax, 15
	jb 219f
	jmp 220f
219:
221:
	mov ecx, DWORD PTR [ebx+2536]
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov eax, ecx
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
	mov ecx, DWORD PTR [ebx+2560]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	cmp edx, DWORD PTR [ebx+2536]
	je 222f
	jb 223f
	mov esi, ecx
	imul esi, esi, 16
	add esi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3344], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3348], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3352], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3356], eax
223:
222:
	mov ecx, DWORD PTR [ebx+2568]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	cmp edx, DWORD PTR [ebx+2536]
	je 224f
	jb 225f
	mov esi, ecx
	imul esi, esi, 16
	add esi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3472], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3476], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3480], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3484], eax
225:
224:
	mov ecx, DWORD PTR [ebx+2576]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	cmp edx, DWORD PTR [ebx+2536]
	je 226f
	jb 227f
	mov esi, ecx
	imul esi, esi, 16
	add esi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3600], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3604], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3608], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3612], eax
227:
226:
	mov ecx, DWORD PTR [ebx+2584]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	cmp edx, DWORD PTR [ebx+2536]
	je 228f
	jb 229f
	mov esi, ecx
	imul esi, esi, 16
	add esi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3728], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3732], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3736], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3740], eax
229:
228:
	mov eax, DWORD PTR [ebx+2536]
	add eax, 1
	mov DWORD PTR [ebx+2536], eax
	cmp eax, 15
	jne 221b
220:
	mov ecx, DWORD PTR [ebx+2560]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	mov edx, ecx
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
	mov ecx, DWORD PTR [ebx+2568]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	mov edx, ecx
	imul edx, edx, 16
	add edx, ebx
	mov eax, DWORD PTR [ebx+3472]
	mov DWORD PTR [edx+3856], eax
	mov eax, DWORD PTR [ebx+3476]
	mov DWORD PTR [edx+3860], eax
	mov eax, DWORD PTR [ebx+3480]
	mov DWORD PTR [edx+3864], eax
	mov eax, DWORD PTR [ebx+3484]
	mov DWORD PTR [edx+3868], eax
	mov ecx, DWORD PTR [ebx+2576]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	mov edx, ecx
	imul edx, edx, 16
	add edx, ebx
	mov eax, DWORD PTR [ebx+3600]
	mov DWORD PTR [edx+3856], eax
	mov eax, DWORD PTR [ebx+3604]
	mov DWORD PTR [edx+3860], eax
	mov eax, DWORD PTR [ebx+3608]
	mov DWORD PTR [edx+3864], eax
	mov eax, DWORD PTR [ebx+3612]
	mov DWORD PTR [edx+3868], eax
	mov ecx, DWORD PTR [ebx+2584]
	mov edx, ecx
	add edx, ebx
	movzx edx, BYTE PTR [edx+30368]
	mov edx, ecx
	imul edx, edx, 16
	add edx, ebx
	mov eax, DWORD PTR [ebx+3728]
	mov DWORD PTR [edx+3856], eax
	mov eax, DWORD PTR [ebx+3732]
	mov DWORD PTR [edx+3860], eax
	mov eax, DWORD PTR [ebx+3736]
	mov DWORD PTR [edx+3864], eax
	mov eax, DWORD PTR [ebx+3740]
	mov DWORD PTR [edx+3868], eax
	mov eax, DWORD PTR [ebx+2528]
	add eax, 4
	mov DWORD PTR [ebx+2528], eax
	cmp eax, 35
	jb 22b
	mov eax, 1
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
	mov edx, 608
	push edx
	push ecx
	push eax
	call {vg_slhdsa_sha2_thash4_n16_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+3856]
	mov DWORD PTR [ebx+3344], eax
	mov eax, DWORD PTR [ebx+3860]
	mov DWORD PTR [ebx+3348], eax
	mov eax, DWORD PTR [ebx+3864]
	mov DWORD PTR [ebx+3352], eax
	mov eax, DWORD PTR [ebx+3868]
	mov DWORD PTR [ebx+3356], eax
	mov eax, 0
	mov DWORD PTR [ebx+2552], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebx+2592], eax
230:
	mov esi, DWORD PTR [ebx+2552]
	imul esi, esi, 16
	add esi, DWORD PTR [esp+20]
	add esi, 560
	mov eax, DWORD PTR [ebx+2592]
	and eax, 1
	je 231f
	mov eax, DWORD PTR [ebx+3344]
	mov DWORD PTR [ebx+3360], eax
	mov eax, DWORD PTR [ebx+3348]
	mov DWORD PTR [ebx+3364], eax
	mov eax, DWORD PTR [ebx+3352]
	mov DWORD PTR [ebx+3368], eax
	mov eax, DWORD PTR [ebx+3356]
	mov DWORD PTR [ebx+3372], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3344], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3348], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3352], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3356], eax
	jmp 232f
231:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3360], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3364], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3368], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3372], eax
232:
	mov eax, 2
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov ecx, DWORD PTR [ebx+2552]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov edx, DWORD PTR [ebx+2592]
	shr edx, 1
	mov DWORD PTR [ebx+2592], edx
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3340], eax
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
	call {vg_slhdsa_sha2_thash4_n16_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+2552]
	add eax, 1
	mov DWORD PTR [ebx+2552], eax
	cmp eax, 9
	jne 230b
	mov eax, DWORD PTR [ebx+3344]
	mov DWORD PTR [ebx+30496], eax
	mov eax, DWORD PTR [ebx+3348]
	mov DWORD PTR [ebx+30500], eax
	mov eax, DWORD PTR [ebx+3352]
	mov DWORD PTR [ebx+30504], eax
	mov eax, DWORD PTR [ebx+3356]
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
