// The functions of `src/internal/vg_mlkem_sample_ntt.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_sample_ntt:
	push ebx
	push esi
	push edi
	push ebp
	mov esi, DWORD PTR [esp+28]
	mov ebx, esi
	add ebx, 840
	mov eax, 0
	mov ecx, 50
20:
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub ecx, 1
	jne 20b
	mov eax, esi
	add eax, 840
	mov ecx, 168
	mov edx, 0
	mov ebx, DWORD PTR [esp+20]
	mov edi, esi
	add edi, 1040
	mov esi, 34
	push edi
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+28]
	mov eax, esi
	add eax, 840
	mov ecx, 168
	mov edx, 34
	mov ebx, 31
	mov edi, esi
	add edi, 1040
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_keccak_pad_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	add eax, 840
	mov ecx, 168
	mov edx, 0
	mov ebx, esi
	mov edi, esi
	add edi, 1040
	mov esi, 504
	push edi
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_keccak_squeeze_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+24]
	mov ecx, 0
	mov ebx, 168
21:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [esi+1]
	and edx, 15
	ror edx, 24
	add eax, edx
	cmp ecx, 256
	jb 22f
	jmp 23f
22:
	cmp eax, 3329
	jb 24f
	jmp 25f
24:
	mov DWORD PTR [edi], eax
	add edi, 4
	add ecx, 1
25:
	movzx eax, BYTE PTR [esi+1]
	shr eax, 4
	movzx edx, BYTE PTR [esi+2]
	ror edx, 28
	add eax, edx
	cmp ecx, 256
	jb 26f
	jmp 27f
26:
	cmp eax, 3329
	jb 28f
	jmp 29f
28:
	mov DWORD PTR [edi], eax
	add edi, 4
	add ecx, 1
29:
27:
23:
	add esi, 3
	sub ebx, 1
	jne 21b
	cmp ecx, 256
	jb 210f
	jmp 211f
210:
	mov esi, DWORD PTR [esp+28]
	mov ebx, esi
	add ebx, 840
	mov eax, 0
	mov ecx, 50
212:
	mov DWORD PTR [ebx], eax
	add ebx, 4
	sub ecx, 1
	jne 212b
	mov eax, esi
	add eax, 840
	mov ecx, 168
	mov edx, 0
	mov ebx, DWORD PTR [esp+20]
	mov edi, esi
	add edi, 1040
	mov esi, 34
	push edi
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_keccak_absorb_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+28]
	mov eax, esi
	add eax, 840
	mov ecx, 168
	mov edx, 34
	mov ebx, 31
	mov edi, esi
	add edi, 1040
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_keccak_pad_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	add eax, 840
	mov ecx, 168
	mov edx, 0
	mov ebx, esi
	mov edi, esi
	add edi, 1040
	mov esi, 840
	push edi
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_keccak_squeeze_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+24]
	mov ecx, 0
	mov ebx, 280
213:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [esi+1]
	and edx, 15
	ror edx, 24
	add eax, edx
	cmp ecx, 256
	jb 214f
	jmp 215f
214:
	cmp eax, 3329
	jb 216f
	jmp 217f
216:
	mov DWORD PTR [edi], eax
	add edi, 4
	add ecx, 1
217:
	movzx eax, BYTE PTR [esi+1]
	shr eax, 4
	movzx edx, BYTE PTR [esi+2]
	ror edx, 28
	add eax, edx
	cmp ecx, 256
	jb 218f
	jmp 219f
218:
	cmp eax, 3329
	jb 220f
	jmp 221f
220:
	mov DWORD PTR [edi], eax
	add edi, 4
	add ecx, 1
221:
219:
215:
	add esi, 3
	sub ebx, 1
	jne 213b
211:
	mov eax, ecx
	shr eax, 8
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
