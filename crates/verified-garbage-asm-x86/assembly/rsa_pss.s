// The functions of `src/rsa_pss.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pss_verify_precomputed:
	push ebp
	mov ebp, esp
	lea esp, [esp-76]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+132]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+64], eax
	push ebx
	push ebx
	push esi
	push edi
	lea esp, [esp-144]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+220]
	mov eax, DWORD PTR [edx+24]
	mov DWORD PTR [esp+56], eax
	mov edx, DWORD PTR [edx+20]
	cmp edx, 3
	je 20f
	jmp 21f
20:
	mov edx, 2
21:
	cmp edx, 4
	jb 22f
	mov edx, 4
22:
	cmp edx, 0
	je 23f
	cmp edx, 1
	je 25f
	cmp edx, 2
	je 27f
	mov edx, DWORD PTR [esp+196]
	mov edi, DWORD PTR [esp+200]
	mov eax, 0
	cmp eax, edi
	sbb eax, eax
	mov ebx, eax
	and ebx, 1
	mov DWORD PTR [esp+52], ebx
	xor eax, -1
	and edx, eax
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+168]
	movzx eax, BYTE PTR [esi]
	mov ebx, eax
	shr ebx, 1
	mov edi, ebx
	shr edi, 1
	or ebx, edi
	mov edi, ebx
	shr edi, 2
	or ebx, edi
	mov edi, ebx
	shr edi, 4
	or ebx, edi
	mov edi, ebx
	sub edi, 1
	shr edi, 31
	mov DWORD PTR [esp+40], edi
	mov esi, 0
	sub esi, edi
	and esi, 255
	or ebx, esi
	mov DWORD PTR [esp+44], ebx
	mov esi, ecx
	sub esi, edi
	sub esi, DWORD PTR [esp+56]
	sub esi, 1
	mov DWORD PTR [esp+48], esi
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov edi, esi
	sub edi, 1
	shr edi, 31
	or ebx, edi
	sub esi, 1
	sub esi, edx
	shr esi, 31
	or ebx, esi
	mov esi, edx
	shr esi, 31
	or ebx, esi
	test ebx, ebx
	jne 29f
	mov eax, DWORD PTR [esp+204]
	add eax, 1024
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+216]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+204]
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	mov edi, esi
	add edi, DWORD PTR [esp+168]
	sub edi, 1
	mov ebx, esi
	add ebx, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [edi]
	xor eax, 188
	movzx edx, BYTE PTR [esi]
	mov ecx, 0
	sub ecx, DWORD PTR [esp+40]
	and edx, ecx
	or eax, edx
	movzx edx, BYTE PTR [ebx]
	mov ecx, DWORD PTR [esp+44]
	xor ecx, 255
	and edx, ecx
	or eax, edx
	mov DWORD PTR [esp+112], eax
	mov eax, DWORD PTR [esp+204]
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
211:
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+204]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+204]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+204]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+204]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+204]
	add edx, 832
	mov esi, DWORD PTR [esp+204]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
212:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 212b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 211b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
213:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	or eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+140], eax
	mov eax, edi
	and eax, edx
	or eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+116], eax
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 213b
	mov eax, DWORD PTR [esp+112]
	mov edx, DWORD PTR [esp+140]
	xor edx, 1
	or eax, edx
	shr ebx, 31
	or eax, ebx
	mov edx, DWORD PTR [esp+48]
	sub edx, DWORD PTR [esp+116]
	sub edx, 1
	xor edx, DWORD PTR [esp+196]
	mov ecx, DWORD PTR [esp+52]
	sub ecx, 1
	and edx, ecx
	or eax, edx
	mov DWORD PTR [esp+112], eax
	mov eax, DWORD PTR [esp+52]
	test eax, eax
	je 214f
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
216:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 216b
	mov esi, DWORD PTR [esp+180]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
217:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 217b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+48]
218:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 218b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
219:
	mov esi, DWORD PTR [esp+204]
	add esi, 2056
	add esi, DWORD PTR [esp+56]
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
220:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 220b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 219b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, DWORD PTR [esp+56]
	add eax, 7
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, DWORD PTR [esp+56]
	add eax, 23
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 896
	mov ecx, 128
	mov eax, 0
221:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 221b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	mov DWORD PTR [ebx+120], ecx
	bswap eax
	mov DWORD PTR [ebx+124], eax
	mov eax, DWORD PTR [esp+92]
	add eax, 16
	shr eax, 7
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
222:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 7
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 127
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 222b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
223:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ebx, DWORD PTR [esp+204]
	add ebx, 576
	mov ecx, 128
224:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 224b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+204]
	add eax, 576
	mov esi, DWORD PTR [esp+204]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 512
	mov edi, DWORD PTR [esp+204]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
225:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 225b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 223b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 768
	mov eax, DWORD PTR [esp+204]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov edi, DWORD PTR [esp+204]
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, DWORD PTR [esp+56]
226:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 226b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 215f
214:
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
227:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 227b
	mov esi, DWORD PTR [esp+180]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
228:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 228b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 229f
230:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 230b
229:
	mov eax, DWORD PTR [esp+196]
	add eax, DWORD PTR [esp+56]
	add eax, 8
	mov DWORD PTR [esp+92], eax
	add eax, 16
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 896
	mov ecx, 128
	mov eax, 0
231:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 231b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	mov DWORD PTR [ebx+120], ecx
	bswap eax
	mov DWORD PTR [ebx+124], eax
	mov eax, DWORD PTR [esp+92]
	add eax, 16
	shr eax, 7
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
232:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 7
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 127
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 232b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
233:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ebx, DWORD PTR [esp+204]
	add ebx, 576
	mov ecx, 128
234:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 234b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+204]
	add eax, 576
	mov esi, DWORD PTR [esp+204]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 512
	mov edi, DWORD PTR [esp+204]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
235:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 235b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 233b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 768
	mov eax, DWORD PTR [esp+204]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov edi, DWORD PTR [esp+204]
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, DWORD PTR [esp+56]
236:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 236b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
215:
	jmp 210f
29:
	mov eax, 0
210:
	jmp 28f
27:
	mov edx, DWORD PTR [esp+196]
	mov edi, DWORD PTR [esp+200]
	mov eax, 0
	cmp eax, edi
	sbb eax, eax
	mov ebx, eax
	and ebx, 1
	mov DWORD PTR [esp+52], ebx
	xor eax, -1
	and edx, eax
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+168]
	movzx eax, BYTE PTR [esi]
	mov ebx, eax
	shr ebx, 1
	mov edi, ebx
	shr edi, 1
	or ebx, edi
	mov edi, ebx
	shr edi, 2
	or ebx, edi
	mov edi, ebx
	shr edi, 4
	or ebx, edi
	mov edi, ebx
	sub edi, 1
	shr edi, 31
	mov DWORD PTR [esp+40], edi
	mov esi, 0
	sub esi, edi
	and esi, 255
	or ebx, esi
	mov DWORD PTR [esp+44], ebx
	mov esi, ecx
	sub esi, edi
	sub esi, DWORD PTR [esp+56]
	sub esi, 1
	mov DWORD PTR [esp+48], esi
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov edi, esi
	sub edi, 1
	shr edi, 31
	or ebx, edi
	sub esi, 1
	sub esi, edx
	shr esi, 31
	or ebx, esi
	mov esi, edx
	shr esi, 31
	or ebx, esi
	test ebx, ebx
	jne 237f
	mov eax, DWORD PTR [esp+204]
	add eax, 1024
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+216]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+204]
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	mov edi, esi
	add edi, DWORD PTR [esp+168]
	sub edi, 1
	mov ebx, esi
	add ebx, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [edi]
	xor eax, 188
	movzx edx, BYTE PTR [esi]
	mov ecx, 0
	sub ecx, DWORD PTR [esp+40]
	and edx, ecx
	or eax, edx
	movzx edx, BYTE PTR [ebx]
	mov ecx, DWORD PTR [esp+44]
	xor ecx, 255
	and edx, ecx
	or eax, edx
	mov DWORD PTR [esp+112], eax
	mov eax, DWORD PTR [esp+204]
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
239:
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+204]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+204]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+204]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+204]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+204]
	add edx, 832
	mov esi, DWORD PTR [esp+204]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
240:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 240b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 239b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
241:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	or eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+140], eax
	mov eax, edi
	and eax, edx
	or eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+116], eax
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 241b
	mov eax, DWORD PTR [esp+112]
	mov edx, DWORD PTR [esp+140]
	xor edx, 1
	or eax, edx
	shr ebx, 31
	or eax, ebx
	mov edx, DWORD PTR [esp+48]
	sub edx, DWORD PTR [esp+116]
	sub edx, 1
	xor edx, DWORD PTR [esp+196]
	mov ecx, DWORD PTR [esp+52]
	sub ecx, 1
	and edx, ecx
	or eax, edx
	mov DWORD PTR [esp+112], eax
	mov eax, DWORD PTR [esp+52]
	test eax, eax
	je 242f
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
244:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 244b
	mov esi, DWORD PTR [esp+180]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
245:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 245b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+48]
246:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 246b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
247:
	mov esi, DWORD PTR [esp+204]
	add esi, 2056
	add esi, DWORD PTR [esp+56]
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
248:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 248b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 247b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, DWORD PTR [esp+56]
	add eax, 7
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, DWORD PTR [esp+56]
	add eax, 15
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 896
	mov ecx, 64
	mov eax, 0
249:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 249b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	mov DWORD PTR [ebx+56], ecx
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, DWORD PTR [esp+92]
	add eax, 8
	shr eax, 6
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
250:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 6
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 63
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 250b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
251:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ebx, DWORD PTR [esp+204]
	add ebx, 544
	mov ecx, 64
252:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 252b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+204]
	add eax, 544
	mov esi, DWORD PTR [esp+204]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 512
	mov edi, DWORD PTR [esp+204]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 32
253:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 253b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 251b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 768
	mov eax, DWORD PTR [esp+204]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov edi, DWORD PTR [esp+204]
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, DWORD PTR [esp+56]
254:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 254b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 243f
242:
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
255:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 255b
	mov esi, DWORD PTR [esp+180]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
256:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 256b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 257f
258:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 258b
257:
	mov eax, DWORD PTR [esp+196]
	add eax, DWORD PTR [esp+56]
	add eax, 8
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 896
	mov ecx, 64
	mov eax, 0
259:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 259b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	mov DWORD PTR [ebx+56], ecx
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, DWORD PTR [esp+92]
	add eax, 8
	shr eax, 6
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
260:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 6
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 63
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 260b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
261:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ebx, DWORD PTR [esp+204]
	add ebx, 544
	mov ecx, 64
262:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 262b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+204]
	add eax, 544
	mov esi, DWORD PTR [esp+204]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 512
	mov edi, DWORD PTR [esp+204]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 32
263:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 263b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 261b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 768
	mov eax, DWORD PTR [esp+204]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov edi, DWORD PTR [esp+204]
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, DWORD PTR [esp+56]
264:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 264b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
243:
	jmp 238f
237:
	mov eax, 0
238:
28:
	jmp 26f
25:
	mov edx, DWORD PTR [esp+196]
	mov edi, DWORD PTR [esp+200]
	mov eax, 0
	cmp eax, edi
	sbb eax, eax
	mov ebx, eax
	and ebx, 1
	mov DWORD PTR [esp+52], ebx
	xor eax, -1
	and edx, eax
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+168]
	movzx eax, BYTE PTR [esi]
	mov ebx, eax
	shr ebx, 1
	mov edi, ebx
	shr edi, 1
	or ebx, edi
	mov edi, ebx
	shr edi, 2
	or ebx, edi
	mov edi, ebx
	shr edi, 4
	or ebx, edi
	mov edi, ebx
	sub edi, 1
	shr edi, 31
	mov DWORD PTR [esp+40], edi
	mov esi, 0
	sub esi, edi
	and esi, 255
	or ebx, esi
	mov DWORD PTR [esp+44], ebx
	mov esi, ecx
	sub esi, edi
	sub esi, DWORD PTR [esp+56]
	sub esi, 1
	mov DWORD PTR [esp+48], esi
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov edi, esi
	sub edi, 1
	shr edi, 31
	or ebx, edi
	sub esi, 1
	sub esi, edx
	shr esi, 31
	or ebx, esi
	mov esi, edx
	shr esi, 31
	or ebx, esi
	test ebx, ebx
	jne 265f
	mov eax, DWORD PTR [esp+204]
	add eax, 1024
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+216]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+204]
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	mov edi, esi
	add edi, DWORD PTR [esp+168]
	sub edi, 1
	mov ebx, esi
	add ebx, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [edi]
	xor eax, 188
	movzx edx, BYTE PTR [esi]
	mov ecx, 0
	sub ecx, DWORD PTR [esp+40]
	and edx, ecx
	or eax, edx
	movzx edx, BYTE PTR [ebx]
	mov ecx, DWORD PTR [esp+44]
	xor ecx, 255
	and edx, ecx
	or eax, edx
	mov DWORD PTR [esp+112], eax
	mov eax, DWORD PTR [esp+204]
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
267:
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+204]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+204]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+204]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+204]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+204]
	add edx, 832
	mov esi, DWORD PTR [esp+204]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
268:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 268b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 267b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
269:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	or eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+140], eax
	mov eax, edi
	and eax, edx
	or eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+116], eax
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 269b
	mov eax, DWORD PTR [esp+112]
	mov edx, DWORD PTR [esp+140]
	xor edx, 1
	or eax, edx
	shr ebx, 31
	or eax, ebx
	mov edx, DWORD PTR [esp+48]
	sub edx, DWORD PTR [esp+116]
	sub edx, 1
	xor edx, DWORD PTR [esp+196]
	mov ecx, DWORD PTR [esp+52]
	sub ecx, 1
	and edx, ecx
	or eax, edx
	mov DWORD PTR [esp+112], eax
	mov eax, DWORD PTR [esp+52]
	test eax, eax
	je 270f
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
272:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 272b
	mov esi, DWORD PTR [esp+180]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
273:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 273b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+48]
274:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 274b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
275:
	mov esi, DWORD PTR [esp+204]
	add esi, 2056
	add esi, DWORD PTR [esp+56]
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
276:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 276b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 275b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, DWORD PTR [esp+56]
	add eax, 7
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, DWORD PTR [esp+56]
	add eax, 15
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 896
	mov ecx, 64
	mov eax, 0
277:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 277b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	mov DWORD PTR [ebx+56], ecx
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, DWORD PTR [esp+92]
	add eax, 8
	shr eax, 6
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
278:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 6
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 63
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 278b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
279:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ebx, DWORD PTR [esp+204]
	add ebx, 532
	mov ecx, 64
280:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 280b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+204]
	add eax, 532
	mov esi, DWORD PTR [esp+204]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 512
	mov edi, DWORD PTR [esp+204]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 20
281:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 281b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 279b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 768
	mov eax, DWORD PTR [esp+204]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov edi, DWORD PTR [esp+204]
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, DWORD PTR [esp+56]
282:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 282b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 271f
270:
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
283:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 283b
	mov esi, DWORD PTR [esp+180]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
284:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 284b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 285f
286:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 286b
285:
	mov eax, DWORD PTR [esp+196]
	add eax, DWORD PTR [esp+56]
	add eax, 8
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 896
	mov ecx, 64
	mov eax, 0
287:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 287b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	mov DWORD PTR [ebx+56], ecx
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, DWORD PTR [esp+92]
	add eax, 8
	shr eax, 6
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
288:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 6
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 63
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 288b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
289:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ebx, DWORD PTR [esp+204]
	add ebx, 532
	mov ecx, 64
290:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 290b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+204]
	add eax, 532
	mov esi, DWORD PTR [esp+204]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 512
	mov edi, DWORD PTR [esp+204]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 20
291:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 291b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 289b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 768
	mov eax, DWORD PTR [esp+204]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov edi, DWORD PTR [esp+204]
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, DWORD PTR [esp+56]
292:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 292b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
271:
	jmp 266f
265:
	mov eax, 0
266:
26:
	jmp 24f
23:
	mov edx, DWORD PTR [esp+196]
	mov edi, DWORD PTR [esp+200]
	mov eax, 0
	cmp eax, edi
	sbb eax, eax
	mov ebx, eax
	and ebx, 1
	mov DWORD PTR [esp+52], ebx
	xor eax, -1
	and edx, eax
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+168]
	movzx eax, BYTE PTR [esi]
	mov ebx, eax
	shr ebx, 1
	mov edi, ebx
	shr edi, 1
	or ebx, edi
	mov edi, ebx
	shr edi, 2
	or ebx, edi
	mov edi, ebx
	shr edi, 4
	or ebx, edi
	mov edi, ebx
	sub edi, 1
	shr edi, 31
	mov DWORD PTR [esp+40], edi
	mov esi, 0
	sub esi, edi
	and esi, 255
	or ebx, esi
	mov DWORD PTR [esp+44], ebx
	mov esi, ecx
	sub esi, edi
	sub esi, DWORD PTR [esp+56]
	sub esi, 1
	mov DWORD PTR [esp+48], esi
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov edi, esi
	sub edi, 1
	shr edi, 31
	or ebx, edi
	sub esi, 1
	sub esi, edx
	shr esi, 31
	or ebx, esi
	mov esi, edx
	shr esi, 31
	or ebx, esi
	test ebx, ebx
	jne 293f
	mov eax, DWORD PTR [esp+204]
	add eax, 1024
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+216]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+204]
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	mov edi, esi
	add edi, DWORD PTR [esp+168]
	sub edi, 1
	mov ebx, esi
	add ebx, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [edi]
	xor eax, 188
	movzx edx, BYTE PTR [esi]
	mov ecx, 0
	sub ecx, DWORD PTR [esp+40]
	and edx, ecx
	or eax, edx
	movzx edx, BYTE PTR [ebx]
	mov ecx, DWORD PTR [esp+44]
	xor ecx, 255
	and edx, ecx
	or eax, edx
	mov DWORD PTR [esp+112], eax
	mov eax, DWORD PTR [esp+204]
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
295:
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+204]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+204]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+204]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+204]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+204]
	add edx, 832
	mov esi, DWORD PTR [esp+204]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
296:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 296b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 295b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
297:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	or eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+140], eax
	mov eax, edi
	and eax, edx
	or eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+116], eax
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 297b
	mov eax, DWORD PTR [esp+112]
	mov edx, DWORD PTR [esp+140]
	xor edx, 1
	or eax, edx
	shr ebx, 31
	or eax, ebx
	mov edx, DWORD PTR [esp+48]
	sub edx, DWORD PTR [esp+116]
	sub edx, 1
	xor edx, DWORD PTR [esp+196]
	mov ecx, DWORD PTR [esp+52]
	sub ecx, 1
	and edx, ecx
	or eax, edx
	mov DWORD PTR [esp+112], eax
	mov eax, DWORD PTR [esp+52]
	test eax, eax
	je 298f
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2100:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2100b
	mov esi, DWORD PTR [esp+180]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
2101:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2101b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+48]
2102:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2102b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
2103:
	mov esi, DWORD PTR [esp+204]
	add esi, 2056
	add esi, DWORD PTR [esp+56]
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
2104:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2104b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 2103b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, DWORD PTR [esp+56]
	add eax, 7
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, DWORD PTR [esp+56]
	add eax, 15
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 896
	mov ecx, 64
	mov eax, 0
2105:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2105b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [ebx+56], eax
	mov DWORD PTR [ebx+60], ecx
	mov eax, DWORD PTR [esp+92]
	add eax, 8
	shr eax, 6
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2106:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 6
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 63
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2106b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2107:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ebx, DWORD PTR [esp+204]
	add ebx, 528
	mov ecx, 64
2108:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2108b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+204]
	add eax, 528
	mov esi, DWORD PTR [esp+204]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 512
	mov edi, DWORD PTR [esp+204]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 16
2109:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2109b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2107b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 768
	mov eax, DWORD PTR [esp+204]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov edi, DWORD PTR [esp+204]
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, DWORD PTR [esp+56]
2110:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2110b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 299f
298:
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2111:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2111b
	mov esi, DWORD PTR [esp+180]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
2112:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2112b
	mov esi, DWORD PTR [esp+204]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, DWORD PTR [esp+204]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 2113f
2114:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2114b
2113:
	mov eax, DWORD PTR [esp+196]
	add eax, DWORD PTR [esp+56]
	add eax, 8
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 896
	mov ecx, 64
	mov eax, 0
2115:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2115b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [ebx+56], eax
	mov DWORD PTR [ebx+60], ecx
	mov eax, DWORD PTR [esp+92]
	add eax, 8
	shr eax, 6
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+204]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2116:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 6
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 63
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2116b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2117:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+204]
	add esi, 2048
	mov ebx, DWORD PTR [esp+204]
	add ebx, 528
	mov ecx, 64
2118:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2118b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 512
	mov eax, DWORD PTR [esp+204]
	add eax, 528
	mov esi, DWORD PTR [esp+204]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 512
	mov edi, DWORD PTR [esp+204]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 16
2119:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2119b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2117b
	mov ebx, DWORD PTR [esp+204]
	add ebx, 768
	mov eax, DWORD PTR [esp+204]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+204]
	add esi, 832
	mov edi, DWORD PTR [esp+204]
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, DWORD PTR [esp+56]
2120:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2120b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
299:
	jmp 294f
293:
	mov eax, 0
294:
24:
	lea esp, [esp+144]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-260]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	movdqu XMMWORD PTR [esp+128], xmm0
	movdqu XMMWORD PTR [esp+144], xmm0
	movdqu XMMWORD PTR [esp+160], xmm0
	movdqu XMMWORD PTR [esp+176], xmm0
	movdqu XMMWORD PTR [esp+192], xmm0
	movdqu XMMWORD PTR [esp+208], xmm0
	movdqu XMMWORD PTR [esp+224], xmm0
	movdqu XMMWORD PTR [esp+240], xmm0
	mov DWORD PTR [esp+256], ecx
	lea esp, [esp+260]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	mov DWORD PTR [esp+44], ecx
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	mov DWORD PTR [esp+56], ecx
	mov DWORD PTR [esp+60], ecx
	mov DWORD PTR [esp+64], ecx
	lea esp, [esp+76]
	pop ebp
	ret
	.p2align 6

vg_rsa_pss_sign_precomputed:
	push ebp
	mov ebp, esp
	lea esp, [esp-108]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+132]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+152]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+156]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+160]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+88], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+208]
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+100], eax
	mov eax, DWORD PTR [esp+216]
	mov DWORD PTR [esp+104], eax
	push ebx
	push ebx
	push esi
	push edi
	lea esp, [esp-144]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+252]
	mov eax, DWORD PTR [edx+24]
	mov DWORD PTR [esp+56], eax
	mov edx, DWORD PTR [edx+20]
	cmp edx, 3
	je 20f
	jmp 21f
20:
	mov edx, 2
21:
	cmp edx, 4
	jb 22f
	mov edx, 4
22:
	cmp edx, 0
	je 23f
	cmp edx, 1
	je 25f
	cmp edx, 2
	je 27f
	mov esi, DWORD PTR [esp+172]
	mov ecx, DWORD PTR [esp+176]
	mov edx, DWORD PTR [esp+240]
	movzx eax, BYTE PTR [esi]
	mov ebx, eax
	shr ebx, 1
	mov edi, ebx
	shr edi, 1
	or ebx, edi
	mov edi, ebx
	shr edi, 2
	or ebx, edi
	mov edi, ebx
	shr edi, 4
	or ebx, edi
	mov edi, ebx
	sub edi, 1
	shr edi, 31
	mov DWORD PTR [esp+40], edi
	mov esi, 0
	sub esi, edi
	and esi, 255
	or ebx, esi
	mov DWORD PTR [esp+44], ebx
	mov esi, ecx
	sub esi, edi
	sub esi, DWORD PTR [esp+56]
	sub esi, 1
	mov DWORD PTR [esp+48], esi
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov edi, esi
	sub edi, 1
	shr edi, 31
	or ebx, edi
	sub esi, 1
	sub esi, edx
	shr esi, 31
	or ebx, esi
	mov esi, edx
	shr esi, 31
	or ebx, esi
	test ebx, ebx
	jne 29f
	mov esi, DWORD PTR [esp+244]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
211:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 211b
	mov esi, DWORD PTR [esp+228]
	mov ebx, DWORD PTR [esp+244]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
212:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 212b
	mov esi, DWORD PTR [esp+236]
	mov ebx, DWORD PTR [esp+244]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 213f
214:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 214b
213:
	mov eax, DWORD PTR [esp+240]
	add eax, DWORD PTR [esp+56]
	add eax, 8
	mov DWORD PTR [esp+92], eax
	add eax, 16
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 896
	mov ecx, 128
	mov eax, 0
215:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 215b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	mov DWORD PTR [ebx+120], ecx
	bswap eax
	mov DWORD PTR [ebx+124], eax
	mov eax, DWORD PTR [esp+92]
	add eax, 16
	shr eax, 7
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+244]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
216:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 7
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 127
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 216b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
217:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+244]
	add esi, 2048
	mov ebx, DWORD PTR [esp+244]
	add ebx, 576
	mov ecx, 128
218:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 218b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov eax, DWORD PTR [esp+244]
	add eax, 576
	mov esi, DWORD PTR [esp+244]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 512
	mov edi, DWORD PTR [esp+244]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
219:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 219b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 217b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 768
	mov eax, DWORD PTR [esp+244]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
220:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 220b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	sub ebx, DWORD PTR [esp+240]
	sub ebx, 1
	mov eax, 1
	mov BYTE PTR [ebx], al
	add ebx, 1
	mov esi, DWORD PTR [esp+236]
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 221f
222:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 222b
221:
	mov esi, DWORD PTR [esp+244]
	add esi, 832
	mov ebx, DWORD PTR [esp+244]
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, DWORD PTR [esp+56]
223:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 223b
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, DWORD PTR [esp+244]
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
224:
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+244]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+244]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+244]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+244]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+244]
	add edx, 832
	mov esi, DWORD PTR [esp+244]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+244]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
225:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 225b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 224b
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+244]
	add eax, 1024
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+244]
	add eax, 8192
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+248]
	sub eax, 1024
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+260]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+264]
	mov DWORD PTR [esp+84], eax
	call {vg_rsa_private_checked_precomputed}
	jmp 210f
29:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
226:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 226b
	mov eax, 0
210:
	jmp 28f
27:
	mov esi, DWORD PTR [esp+172]
	mov ecx, DWORD PTR [esp+176]
	mov edx, DWORD PTR [esp+240]
	movzx eax, BYTE PTR [esi]
	mov ebx, eax
	shr ebx, 1
	mov edi, ebx
	shr edi, 1
	or ebx, edi
	mov edi, ebx
	shr edi, 2
	or ebx, edi
	mov edi, ebx
	shr edi, 4
	or ebx, edi
	mov edi, ebx
	sub edi, 1
	shr edi, 31
	mov DWORD PTR [esp+40], edi
	mov esi, 0
	sub esi, edi
	and esi, 255
	or ebx, esi
	mov DWORD PTR [esp+44], ebx
	mov esi, ecx
	sub esi, edi
	sub esi, DWORD PTR [esp+56]
	sub esi, 1
	mov DWORD PTR [esp+48], esi
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov edi, esi
	sub edi, 1
	shr edi, 31
	or ebx, edi
	sub esi, 1
	sub esi, edx
	shr esi, 31
	or ebx, esi
	mov esi, edx
	shr esi, 31
	or ebx, esi
	test ebx, ebx
	jne 227f
	mov esi, DWORD PTR [esp+244]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
229:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 229b
	mov esi, DWORD PTR [esp+228]
	mov ebx, DWORD PTR [esp+244]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
230:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 230b
	mov esi, DWORD PTR [esp+236]
	mov ebx, DWORD PTR [esp+244]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 231f
232:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 232b
231:
	mov eax, DWORD PTR [esp+240]
	add eax, DWORD PTR [esp+56]
	add eax, 8
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 896
	mov ecx, 64
	mov eax, 0
233:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 233b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	mov DWORD PTR [ebx+56], ecx
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, DWORD PTR [esp+92]
	add eax, 8
	shr eax, 6
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+244]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
234:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 6
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 63
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 234b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
235:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+244]
	add esi, 2048
	mov ebx, DWORD PTR [esp+244]
	add ebx, 544
	mov ecx, 64
236:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 236b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov eax, DWORD PTR [esp+244]
	add eax, 544
	mov esi, DWORD PTR [esp+244]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 512
	mov edi, DWORD PTR [esp+244]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 32
237:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 237b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 235b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 768
	mov eax, DWORD PTR [esp+244]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
238:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 238b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	sub ebx, DWORD PTR [esp+240]
	sub ebx, 1
	mov eax, 1
	mov BYTE PTR [ebx], al
	add ebx, 1
	mov esi, DWORD PTR [esp+236]
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 239f
240:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 240b
239:
	mov esi, DWORD PTR [esp+244]
	add esi, 832
	mov ebx, DWORD PTR [esp+244]
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, DWORD PTR [esp+56]
241:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 241b
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, DWORD PTR [esp+244]
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
242:
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+244]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+244]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+244]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+244]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+244]
	add edx, 832
	mov esi, DWORD PTR [esp+244]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+244]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
243:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 243b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 242b
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+244]
	add eax, 1024
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+244]
	add eax, 8192
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+248]
	sub eax, 1024
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+260]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+264]
	mov DWORD PTR [esp+84], eax
	call {vg_rsa_private_checked_precomputed}
	jmp 228f
227:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
244:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 244b
	mov eax, 0
228:
28:
	jmp 26f
25:
	mov esi, DWORD PTR [esp+172]
	mov ecx, DWORD PTR [esp+176]
	mov edx, DWORD PTR [esp+240]
	movzx eax, BYTE PTR [esi]
	mov ebx, eax
	shr ebx, 1
	mov edi, ebx
	shr edi, 1
	or ebx, edi
	mov edi, ebx
	shr edi, 2
	or ebx, edi
	mov edi, ebx
	shr edi, 4
	or ebx, edi
	mov edi, ebx
	sub edi, 1
	shr edi, 31
	mov DWORD PTR [esp+40], edi
	mov esi, 0
	sub esi, edi
	and esi, 255
	or ebx, esi
	mov DWORD PTR [esp+44], ebx
	mov esi, ecx
	sub esi, edi
	sub esi, DWORD PTR [esp+56]
	sub esi, 1
	mov DWORD PTR [esp+48], esi
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov edi, esi
	sub edi, 1
	shr edi, 31
	or ebx, edi
	sub esi, 1
	sub esi, edx
	shr esi, 31
	or ebx, esi
	mov esi, edx
	shr esi, 31
	or ebx, esi
	test ebx, ebx
	jne 245f
	mov esi, DWORD PTR [esp+244]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
247:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 247b
	mov esi, DWORD PTR [esp+228]
	mov ebx, DWORD PTR [esp+244]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
248:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 248b
	mov esi, DWORD PTR [esp+236]
	mov ebx, DWORD PTR [esp+244]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 249f
250:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 250b
249:
	mov eax, DWORD PTR [esp+240]
	add eax, DWORD PTR [esp+56]
	add eax, 8
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 896
	mov ecx, 64
	mov eax, 0
251:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 251b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	mov DWORD PTR [ebx+56], ecx
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, DWORD PTR [esp+92]
	add eax, 8
	shr eax, 6
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+244]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
252:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 6
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 63
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 252b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
253:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+244]
	add esi, 2048
	mov ebx, DWORD PTR [esp+244]
	add ebx, 532
	mov ecx, 64
254:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 254b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov eax, DWORD PTR [esp+244]
	add eax, 532
	mov esi, DWORD PTR [esp+244]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 512
	mov edi, DWORD PTR [esp+244]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 20
255:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 255b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 253b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 768
	mov eax, DWORD PTR [esp+244]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
256:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 256b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	sub ebx, DWORD PTR [esp+240]
	sub ebx, 1
	mov eax, 1
	mov BYTE PTR [ebx], al
	add ebx, 1
	mov esi, DWORD PTR [esp+236]
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 257f
258:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 258b
257:
	mov esi, DWORD PTR [esp+244]
	add esi, 832
	mov ebx, DWORD PTR [esp+244]
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, DWORD PTR [esp+56]
259:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 259b
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, DWORD PTR [esp+244]
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
260:
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+244]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+244]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+244]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+244]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+244]
	add edx, 832
	mov esi, DWORD PTR [esp+244]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+244]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
261:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 261b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 260b
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+244]
	add eax, 1024
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+244]
	add eax, 8192
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+248]
	sub eax, 1024
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+260]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+264]
	mov DWORD PTR [esp+84], eax
	call {vg_rsa_private_checked_precomputed}
	jmp 246f
245:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
262:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 262b
	mov eax, 0
246:
26:
	jmp 24f
23:
	mov esi, DWORD PTR [esp+172]
	mov ecx, DWORD PTR [esp+176]
	mov edx, DWORD PTR [esp+240]
	movzx eax, BYTE PTR [esi]
	mov ebx, eax
	shr ebx, 1
	mov edi, ebx
	shr edi, 1
	or ebx, edi
	mov edi, ebx
	shr edi, 2
	or ebx, edi
	mov edi, ebx
	shr edi, 4
	or ebx, edi
	mov edi, ebx
	sub edi, 1
	shr edi, 31
	mov DWORD PTR [esp+40], edi
	mov esi, 0
	sub esi, edi
	and esi, 255
	or ebx, esi
	mov DWORD PTR [esp+44], ebx
	mov esi, ecx
	sub esi, edi
	sub esi, DWORD PTR [esp+56]
	sub esi, 1
	mov DWORD PTR [esp+48], esi
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov edi, esi
	sub edi, 1
	shr edi, 31
	or ebx, edi
	sub esi, 1
	sub esi, edx
	shr esi, 31
	or ebx, esi
	mov esi, edx
	shr esi, 31
	or ebx, esi
	test ebx, ebx
	jne 263f
	mov esi, DWORD PTR [esp+244]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
265:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 265b
	mov esi, DWORD PTR [esp+228]
	mov ebx, DWORD PTR [esp+244]
	add ebx, 2056
	mov ecx, DWORD PTR [esp+56]
266:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 266b
	mov esi, DWORD PTR [esp+236]
	mov ebx, DWORD PTR [esp+244]
	add ebx, 2056
	add ebx, DWORD PTR [esp+56]
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 267f
268:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 268b
267:
	mov eax, DWORD PTR [esp+240]
	add eax, DWORD PTR [esp+56]
	add eax, 8
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 896
	mov ecx, 64
	mov eax, 0
269:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 269b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 896
	mov eax, DWORD PTR [esp+92]
	mov ecx, 0
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	or ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [ebx+56], eax
	mov DWORD PTR [ebx+60], ecx
	mov eax, DWORD PTR [esp+92]
	add eax, 8
	shr eax, 6
	mov DWORD PTR [esp+136], eax
	mov esi, DWORD PTR [esp+244]
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
270:
	movzx eax, BYTE PTR [esi]
	mov edx, edi
	xor edx, DWORD PTR [esp+92]
	sub edx, 1
	sbb edx, edx
	and edx, 128
	or eax, edx
	mov edx, edi
	shr edx, 6
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, edi
	and ecx, 63
	sub ecx, edi
	add ecx, esi
	movzx ecx, BYTE PTR [ecx+4294966144]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 270b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
271:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, DWORD PTR [esp+244]
	add esi, 2048
	mov ebx, DWORD PTR [esp+244]
	add ebx, 528
	mov ecx, 64
272:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 272b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov eax, DWORD PTR [esp+244]
	add eax, 528
	mov esi, DWORD PTR [esp+244]
	mov ecx, 1
	mov edx, DWORD PTR [esp+132]
	mov edx, DWORD PTR [edx+12]
	push esi
	push ecx
	push eax
	push ebx
	call edx
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 512
	mov edi, DWORD PTR [esp+244]
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 16
273:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 273b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 271b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 768
	mov eax, DWORD PTR [esp+244]
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
274:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 274b
	mov ebx, DWORD PTR [esp+244]
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	sub ebx, DWORD PTR [esp+240]
	sub ebx, 1
	mov eax, 1
	mov BYTE PTR [ebx], al
	add ebx, 1
	mov esi, DWORD PTR [esp+236]
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 275f
276:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 276b
275:
	mov esi, DWORD PTR [esp+244]
	add esi, 832
	mov ebx, DWORD PTR [esp+244]
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, DWORD PTR [esp+56]
277:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 277b
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, DWORD PTR [esp+244]
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
278:
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+244]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+244]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+244]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+244]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+244]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+244]
	add edx, 832
	mov esi, DWORD PTR [esp+244]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+244]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
279:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 279b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 278b
	mov esi, DWORD PTR [esp+244]
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+244]
	add eax, 1024
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+244]
	add eax, 8192
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+248]
	sub eax, 1024
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+260]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+264]
	mov DWORD PTR [esp+84], eax
	call {vg_rsa_private_checked_precomputed}
	jmp 264f
263:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
280:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 280b
	mov eax, 0
264:
24:
	lea esp, [esp+144]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-3608]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+3584], xmm0
	mov DWORD PTR [esp+3600], ecx
	mov DWORD PTR [esp+3604], ecx
	mov ecx, esp
	add ecx, 3584
281:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 281b
	mov ecx, 0
	lea esp, [esp+3608]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	mov DWORD PTR [esp+44], ecx
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	mov DWORD PTR [esp+56], ecx
	mov DWORD PTR [esp+60], ecx
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	mov DWORD PTR [esp+72], ecx
	mov DWORD PTR [esp+76], ecx
	mov DWORD PTR [esp+80], ecx
	mov DWORD PTR [esp+84], ecx
	mov DWORD PTR [esp+88], ecx
	mov DWORD PTR [esp+92], ecx
	mov DWORD PTR [esp+96], ecx
	mov DWORD PTR [esp+100], ecx
	mov DWORD PTR [esp+104], ecx
	lea esp, [esp+108]
	pop ebp
	ret
	.p2align 6
