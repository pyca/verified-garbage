// The functions of `src/internal/vg_slhdsa_sha2_forspk_128s_shani.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_forspk_128s_shani:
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
	mov eax, 0
	mov DWORD PTR [ebx+2656], eax
20:
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 0
	cmp ecx, 14
	jae 21f
	jmp 22f
21:
	mov ecx, 13
22:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
	mov eax, ecx
	imul eax, eax, 8
	add eax, ebx
	mov edx, DWORD PTR [eax+31328]
	mov eax, ecx
	imul eax, eax, 4096
	add edx, eax
	mov DWORD PTR [ebx+2672], edx
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3328], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3332], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3344], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3348], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3352], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3356], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 1
	cmp ecx, 14
	jae 23f
	jmp 24f
23:
	mov ecx, 13
24:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
	mov eax, ecx
	imul eax, eax, 8
	add eax, ebx
	mov edx, DWORD PTR [eax+31328]
	mov eax, ecx
	imul eax, eax, 4096
	add edx, eax
	mov DWORD PTR [ebx+2680], edx
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3456], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3460], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3472], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3476], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3480], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3484], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 2
	cmp ecx, 14
	jae 25f
	jmp 26f
25:
	mov ecx, 13
26:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
	mov eax, ecx
	imul eax, eax, 8
	add eax, ebx
	mov edx, DWORD PTR [eax+31328]
	mov eax, ecx
	imul eax, eax, 4096
	add edx, eax
	mov DWORD PTR [ebx+2688], edx
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3584], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3588], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3600], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3604], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3608], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3612], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 3
	cmp ecx, 14
	jae 27f
	jmp 28f
27:
	mov ecx, 13
28:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
	mov eax, ecx
	imul eax, eax, 8
	add eax, ebx
	mov edx, DWORD PTR [eax+31328]
	mov eax, ecx
	imul eax, eax, 4096
	add edx, eax
	mov DWORD PTR [ebx+2696], edx
	mov eax, 3
	bswap eax
	mov DWORD PTR [ebx+3712], eax
	mov eax, DWORD PTR [esp+24]
	bswap eax
	mov DWORD PTR [ebx+3716], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3724], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3728], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3732], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3736], eax
	mov eax, DWORD PTR [esi+12]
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
	mov DWORD PTR [ebx+2664], eax
29:
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 0
	cmp ecx, 14
	jae 210f
	jmp 211f
210:
	mov ecx, 13
211:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [ebx+2664]
	add edx, 1
	imul edx, edx, 16
	add esi, edx
	mov eax, DWORD PTR [ebx+2672]
	and eax, 1
	je 212f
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
	jmp 213f
212:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3360], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3364], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3368], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3372], eax
213:
	mov ecx, DWORD PTR [ebx+2664]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3336], eax
	mov edx, DWORD PTR [ebx+2672]
	shr edx, 1
	mov DWORD PTR [ebx+2672], edx
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3340], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 1
	cmp ecx, 14
	jae 214f
	jmp 215f
214:
	mov ecx, 13
215:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [ebx+2664]
	add edx, 1
	imul edx, edx, 16
	add esi, edx
	mov eax, DWORD PTR [ebx+2680]
	and eax, 1
	je 216f
	mov eax, DWORD PTR [ebx+3472]
	mov DWORD PTR [ebx+3488], eax
	mov eax, DWORD PTR [ebx+3476]
	mov DWORD PTR [ebx+3492], eax
	mov eax, DWORD PTR [ebx+3480]
	mov DWORD PTR [ebx+3496], eax
	mov eax, DWORD PTR [ebx+3484]
	mov DWORD PTR [ebx+3500], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3472], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3476], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3480], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3484], eax
	jmp 217f
216:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3488], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3492], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3496], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3500], eax
217:
	mov ecx, DWORD PTR [ebx+2664]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3464], eax
	mov edx, DWORD PTR [ebx+2680]
	shr edx, 1
	mov DWORD PTR [ebx+2680], edx
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3468], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 2
	cmp ecx, 14
	jae 218f
	jmp 219f
218:
	mov ecx, 13
219:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [ebx+2664]
	add edx, 1
	imul edx, edx, 16
	add esi, edx
	mov eax, DWORD PTR [ebx+2688]
	and eax, 1
	je 220f
	mov eax, DWORD PTR [ebx+3600]
	mov DWORD PTR [ebx+3616], eax
	mov eax, DWORD PTR [ebx+3604]
	mov DWORD PTR [ebx+3620], eax
	mov eax, DWORD PTR [ebx+3608]
	mov DWORD PTR [ebx+3624], eax
	mov eax, DWORD PTR [ebx+3612]
	mov DWORD PTR [ebx+3628], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3600], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3604], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3608], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3612], eax
	jmp 221f
220:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3616], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3620], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3624], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3628], eax
221:
	mov ecx, DWORD PTR [ebx+2664]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3592], eax
	mov edx, DWORD PTR [ebx+2688]
	shr edx, 1
	mov DWORD PTR [ebx+2688], edx
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3596], eax
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 3
	cmp ecx, 14
	jae 222f
	jmp 223f
222:
	mov ecx, 13
223:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [ebx+2664]
	add edx, 1
	imul edx, edx, 16
	add esi, edx
	mov eax, DWORD PTR [ebx+2696]
	and eax, 1
	je 224f
	mov eax, DWORD PTR [ebx+3728]
	mov DWORD PTR [ebx+3744], eax
	mov eax, DWORD PTR [ebx+3732]
	mov DWORD PTR [ebx+3748], eax
	mov eax, DWORD PTR [ebx+3736]
	mov DWORD PTR [ebx+3752], eax
	mov eax, DWORD PTR [ebx+3740]
	mov DWORD PTR [ebx+3756], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3728], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3732], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3736], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3740], eax
	jmp 225f
224:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3744], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3748], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3752], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3756], eax
225:
	mov ecx, DWORD PTR [ebx+2664]
	add ecx, 1
	mov eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3720], eax
	mov edx, DWORD PTR [ebx+2696]
	shr edx, 1
	mov DWORD PTR [ebx+2696], edx
	mov eax, edx
	bswap eax
	mov DWORD PTR [ebx+3724], eax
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
	mov eax, DWORD PTR [ebx+2664]
	add eax, 1
	mov DWORD PTR [ebx+2664], eax
	cmp eax, 12
	jne 29b
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 0
	cmp ecx, 14
	jae 226f
	jmp 227f
226:
	mov ecx, 13
227:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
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
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 1
	cmp ecx, 14
	jae 228f
	jmp 229f
228:
	mov ecx, 13
229:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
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
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 2
	cmp ecx, 14
	jae 230f
	jmp 231f
230:
	mov ecx, 13
231:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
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
	mov ecx, DWORD PTR [ebx+2656]
	add ecx, 3
	cmp ecx, 14
	jae 232f
	jmp 233f
232:
	mov ecx, 13
233:
	mov esi, ecx
	imul esi, esi, 208
	add esi, DWORD PTR [esp+20]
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
	mov eax, DWORD PTR [ebx+2656]
	add eax, 4
	mov DWORD PTR [ebx+2656], eax
	cmp eax, 14
	jb 20b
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
