// The functions of `src/rsa_pss.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pss_verify_precomputed:
	push ebx
	push ebp
	push esi
	push edi
	lea esp, [esp-144]
	mov edx, DWORD PTR [esp+220]
	mov edx, DWORD PTR [edx+20]
	cmp edx, 0
	je 20f
	cmp edx, 1
	je 22f
	cmp edx, 2
	je 24f
	cmp edx, 3
	je 26f
	cmp edx, 4
	je 28f
	cmp edx, 5
	je 210f
	cmp edx, 6
	je 212f
	mov ebp, DWORD PTR [esp+204]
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
	sub esi, 33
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
	jne 214f
	mov eax, ebp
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
	mov eax, ebp
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, ebp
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
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 32
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
216:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
217:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 217b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 216b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
218:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	mov ebp, DWORD PTR [esp+140]
	or ebp, eax
	mov DWORD PTR [esp+140], ebp
	mov eax, edi
	and eax, edx
	mov ebp, DWORD PTR [esp+116]
	or ebp, eax
	mov DWORD PTR [esp+116], ebp
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 218b
	mov ebp, DWORD PTR [esp+204]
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
	je 219f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
221:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 221b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 32
222:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 222b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, ebp
	add ebx, 2088
	mov ecx, DWORD PTR [esp+48]
223:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 223b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
224:
	mov esi, ebp
	add esi, 2088
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
225:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 225b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 224b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, 39
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, 55
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
226:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 226b
	mov ebx, ebp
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
	mov esi, ebp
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
227:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 227b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
228:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
229:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 229b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
230:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 230b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 228b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 32
231:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 231b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 220f
219:
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
232:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 232b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 32
233:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 233b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, ebp
	add ebx, 2088
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 234f
235:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 235b
234:
	mov eax, DWORD PTR [esp+196]
	add eax, 40
	mov DWORD PTR [esp+92], eax
	add eax, 16
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
236:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 236b
	mov ebx, ebp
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
	mov esi, ebp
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
237:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 237b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
238:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
239:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 239b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
240:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 240b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 238b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 32
241:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 241b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
220:
	jmp 215f
214:
	mov eax, 0
215:
	jmp 213f
212:
	mov ebp, DWORD PTR [esp+204]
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
	sub esi, 29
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
	jne 242f
	mov eax, ebp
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
	mov eax, ebp
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, ebp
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
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 28
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
244:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
245:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 245b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 244b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
246:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	mov ebp, DWORD PTR [esp+140]
	or ebp, eax
	mov DWORD PTR [esp+140], ebp
	mov eax, edi
	and eax, edx
	mov ebp, DWORD PTR [esp+116]
	or ebp, eax
	mov DWORD PTR [esp+116], ebp
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 246b
	mov ebp, DWORD PTR [esp+204]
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
	je 247f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
249:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 249b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 28
250:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 250b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, ebp
	add ebx, 2084
	mov ecx, DWORD PTR [esp+48]
251:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 251b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
252:
	mov esi, ebp
	add esi, 2084
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
253:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 253b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 252b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, 35
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, 51
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
254:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 254b
	mov ebx, ebp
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
	mov esi, ebp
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
255:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 255b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
256:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
257:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 257b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
258:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 258b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 256b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 28
259:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 259b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 248f
247:
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
260:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 260b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 28
261:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 261b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, ebp
	add ebx, 2084
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 262f
263:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 263b
262:
	mov eax, DWORD PTR [esp+196]
	add eax, 36
	mov DWORD PTR [esp+92], eax
	add eax, 16
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
264:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 264b
	mov ebx, ebp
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
	mov esi, ebp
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
265:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 265b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
266:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
267:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 267b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
268:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 268b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 266b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 28
269:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 269b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
248:
	jmp 243f
242:
	mov eax, 0
243:
213:
	jmp 211f
210:
	mov ebp, DWORD PTR [esp+204]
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
	sub esi, 65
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
	jne 270f
	mov eax, ebp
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
	mov eax, ebp
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, ebp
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
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 64
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
272:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
273:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 273b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 272b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
274:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	mov ebp, DWORD PTR [esp+140]
	or ebp, eax
	mov DWORD PTR [esp+140], ebp
	mov eax, edi
	and eax, edx
	mov ebp, DWORD PTR [esp+116]
	or ebp, eax
	mov DWORD PTR [esp+116], ebp
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 274b
	mov ebp, DWORD PTR [esp+204]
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
	je 275f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
277:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 277b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 64
278:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 278b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, ebp
	add ebx, 2120
	mov ecx, DWORD PTR [esp+48]
279:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 279b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
280:
	mov esi, ebp
	add esi, 2120
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
281:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 281b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 280b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, 71
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, 87
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
282:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 282b
	mov ebx, ebp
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
	mov esi, ebp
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
283:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 283b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
284:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
285:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 285b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
286:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 286b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 284b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 64
287:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 287b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 276f
275:
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
288:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 288b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 64
289:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 289b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, ebp
	add ebx, 2120
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 290f
291:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 291b
290:
	mov eax, DWORD PTR [esp+196]
	add eax, 72
	mov DWORD PTR [esp+92], eax
	add eax, 16
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
292:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 292b
	mov ebx, ebp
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
	mov esi, ebp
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
293:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 293b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
294:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
295:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 295b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
296:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 296b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 294b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 64
297:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 297b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
276:
	jmp 271f
270:
	mov eax, 0
271:
211:
	jmp 29f
28:
	mov ebp, DWORD PTR [esp+204]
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
	sub esi, 49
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
	jne 298f
	mov eax, ebp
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
	mov eax, ebp
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, ebp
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
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 48
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
2100:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
2101:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 2101b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 2100b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
2102:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	mov ebp, DWORD PTR [esp+140]
	or ebp, eax
	mov DWORD PTR [esp+140], ebp
	mov eax, edi
	and eax, edx
	mov ebp, DWORD PTR [esp+116]
	or ebp, eax
	mov DWORD PTR [esp+116], ebp
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2102b
	mov ebp, DWORD PTR [esp+204]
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
	je 2103f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2105:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2105b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 48
2106:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2106b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, ebp
	add ebx, 2104
	mov ecx, DWORD PTR [esp+48]
2107:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2107b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
2108:
	mov esi, ebp
	add esi, 2104
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
2109:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2109b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 2108b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, 55
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, 71
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
2110:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2110b
	mov ebx, ebp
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
	mov esi, ebp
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
2111:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2111b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2112:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
2113:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2113b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
2114:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2114b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2112b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 48
2115:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2115b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 2104f
2103:
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2116:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2116b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 48
2117:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2117b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, ebp
	add ebx, 2104
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 2118f
2119:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2119b
2118:
	mov eax, DWORD PTR [esp+196]
	add eax, 56
	mov DWORD PTR [esp+92], eax
	add eax, 16
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
2120:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2120b
	mov ebx, ebp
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
	mov esi, ebp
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
2121:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2121b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2122:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
2123:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2123b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
2124:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2124b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2122b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 48
2125:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2125b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
2104:
	jmp 299f
298:
	mov eax, 0
299:
29:
	jmp 27f
26:
	mov ebp, DWORD PTR [esp+204]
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
	sub esi, 33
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
	jne 2126f
	mov eax, ebp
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
	mov eax, ebp
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, ebp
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
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 32
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
2128:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
2129:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 2129b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 2128b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
2130:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	mov ebp, DWORD PTR [esp+140]
	or ebp, eax
	mov DWORD PTR [esp+140], ebp
	mov eax, edi
	and eax, edx
	mov ebp, DWORD PTR [esp+116]
	or ebp, eax
	mov DWORD PTR [esp+116], ebp
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2130b
	mov ebp, DWORD PTR [esp+204]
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
	je 2131f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2133:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2133b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 32
2134:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2134b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, ebp
	add ebx, 2088
	mov ecx, DWORD PTR [esp+48]
2135:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2135b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
2136:
	mov esi, ebp
	add esi, 2088
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
2137:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2137b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 2136b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, 39
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, 47
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2138:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2138b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2139:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2139b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2140:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 544
	mov ecx, 64
2141:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2141b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 544
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 32
2142:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2142b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2140b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 32
2143:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2143b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 2132f
2131:
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2144:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2144b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 32
2145:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2145b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, ebp
	add ebx, 2088
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 2146f
2147:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2147b
2146:
	mov eax, DWORD PTR [esp+196]
	add eax, 40
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2148:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2148b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2149:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2149b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2150:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 544
	mov ecx, 64
2151:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2151b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 544
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 32
2152:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2152b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2150b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 32
2153:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2153b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
2132:
	jmp 2127f
2126:
	mov eax, 0
2127:
27:
	jmp 25f
24:
	mov ebp, DWORD PTR [esp+204]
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
	sub esi, 29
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
	jne 2154f
	mov eax, ebp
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
	mov eax, ebp
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, ebp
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
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 28
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
2156:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
2157:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 2157b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 2156b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
2158:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	mov ebp, DWORD PTR [esp+140]
	or ebp, eax
	mov DWORD PTR [esp+140], ebp
	mov eax, edi
	and eax, edx
	mov ebp, DWORD PTR [esp+116]
	or ebp, eax
	mov DWORD PTR [esp+116], ebp
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2158b
	mov ebp, DWORD PTR [esp+204]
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
	je 2159f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2161:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2161b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 28
2162:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2162b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, ebp
	add ebx, 2084
	mov ecx, DWORD PTR [esp+48]
2163:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2163b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
2164:
	mov esi, ebp
	add esi, 2084
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
2165:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2165b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 2164b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, 35
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, 43
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2166:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2166b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2167:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2167b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2168:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 544
	mov ecx, 64
2169:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2169b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 544
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 32
2170:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2170b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2168b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 28
2171:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2171b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 2160f
2159:
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2172:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2172b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 28
2173:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2173b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, ebp
	add ebx, 2084
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 2174f
2175:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2175b
2174:
	mov eax, DWORD PTR [esp+196]
	add eax, 36
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2176:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2176b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2177:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2177b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2178:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 544
	mov ecx, 64
2179:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2179b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 544
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 32
2180:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2180b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2178b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 28
2181:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2181b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
2160:
	jmp 2155f
2154:
	mov eax, 0
2155:
25:
	jmp 23f
22:
	mov ebp, DWORD PTR [esp+204]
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
	sub esi, 21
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
	jne 2182f
	mov eax, ebp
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
	mov eax, ebp
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, ebp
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
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 20
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
2184:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
2185:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 2185b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 2184b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
2186:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	mov ebp, DWORD PTR [esp+140]
	or ebp, eax
	mov DWORD PTR [esp+140], ebp
	mov eax, edi
	and eax, edx
	mov ebp, DWORD PTR [esp+116]
	or ebp, eax
	mov DWORD PTR [esp+116], ebp
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2186b
	mov ebp, DWORD PTR [esp+204]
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
	je 2187f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2189:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2189b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 20
2190:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2190b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, ebp
	add ebx, 2076
	mov ecx, DWORD PTR [esp+48]
2191:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2191b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
2192:
	mov esi, ebp
	add esi, 2076
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
2193:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2193b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 2192b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, 27
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, 35
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2194:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2194b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2195:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2195b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2196:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 532
	mov ecx, 64
2197:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2197b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 532
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 20
2198:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2198b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2196b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 20
2199:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2199b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 2188f
2187:
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2200:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2200b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 20
2201:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2201b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, ebp
	add ebx, 2076
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 2202f
2203:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2203b
2202:
	mov eax, DWORD PTR [esp+196]
	add eax, 28
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2204:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2204b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2205:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2205b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2206:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 532
	mov ecx, 64
2207:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2207b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 532
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 20
2208:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2208b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2206b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 20
2209:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2209b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
2188:
	jmp 2183f
2182:
	mov eax, 0
2183:
23:
	jmp 21f
20:
	mov ebp, DWORD PTR [esp+204]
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
	sub esi, 17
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
	jne 2210f
	mov eax, ebp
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
	mov eax, ebp
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+208]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov esi, ebp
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
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 16
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
2212:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
2213:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 2213b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 2212b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+44]
	mov BYTE PTR [esi], al
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ecx, DWORD PTR [esp+48]
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
2214:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	mov ebp, DWORD PTR [esp+140]
	or ebp, eax
	mov DWORD PTR [esp+140], ebp
	mov eax, edi
	and eax, edx
	mov ebp, DWORD PTR [esp+116]
	or ebp, eax
	mov DWORD PTR [esp+116], ebp
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2214b
	mov ebp, DWORD PTR [esp+204]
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
	je 2215f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2217:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2217b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 16
2218:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2218b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	mov ebx, ebp
	add ebx, 2072
	mov ecx, DWORD PTR [esp+48]
2219:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2219b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
2220:
	mov esi, ebp
	add esi, 2072
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+48]
2221:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2221b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 2220b
	mov eax, DWORD PTR [esp+48]
	sub eax, DWORD PTR [esp+116]
	add eax, 23
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+48]
	add eax, 31
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2222:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2222b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2223:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2223b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2224:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 528
	mov ecx, 64
2225:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2225b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 528
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 16
2226:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2226b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2224b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 16
2227:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2227b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
	jmp 2216f
2215:
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2228:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2228b
	mov esi, DWORD PTR [esp+180]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 16
2229:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2229b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+40]
	add esi, DWORD PTR [esp+48]
	sub esi, DWORD PTR [esp+196]
	mov ebx, ebp
	add ebx, 2072
	mov ecx, DWORD PTR [esp+196]
	test ecx, ecx
	je 2230f
2231:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2231b
2230:
	mov eax, DWORD PTR [esp+196]
	add eax, 24
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2232:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2232b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2233:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2233b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2234:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 528
	mov ecx, 64
2235:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2235b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 528
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 16
2236:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2236b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2234b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 832
	mov edi, ebp
	add edi, 1024
	add edi, DWORD PTR [esp+40]
	add edi, DWORD PTR [esp+48]
	mov edx, 0
	mov ecx, 16
2237:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2237b
	mov eax, DWORD PTR [esp+112]
	or eax, edx
	cmp eax, 1
	sbb eax, eax
	and eax, 1
2216:
	jmp 2211f
2210:
	mov eax, 0
2211:
21:
	lea esp, [esp+144]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp+8]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-260]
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
	ret
	.p2align 6

vg_rsa_pss_sign_precomputed:
	push ebx
	push ebp
	push esi
	push edi
	lea esp, [esp-144]
	mov edx, DWORD PTR [esp+252]
	mov edx, DWORD PTR [edx+20]
	cmp edx, 0
	je 20f
	cmp edx, 1
	je 22f
	cmp edx, 2
	je 24f
	cmp edx, 3
	je 26f
	cmp edx, 4
	je 28f
	cmp edx, 5
	je 210f
	cmp edx, 6
	je 212f
	mov ebp, DWORD PTR [esp+244]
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
	sub esi, 33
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
	jne 214f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
216:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 216b
	mov esi, DWORD PTR [esp+228]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 32
217:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 217b
	mov esi, DWORD PTR [esp+236]
	mov ebx, ebp
	add ebx, 2088
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 218f
219:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 219b
218:
	mov eax, DWORD PTR [esp+240]
	add eax, 40
	mov DWORD PTR [esp+92], eax
	add eax, 16
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
220:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 220b
	mov ebx, ebp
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
	mov esi, ebp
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
221:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 221b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
222:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
223:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 223b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
224:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 224b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 222b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
225:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 225b
	mov ebx, ebp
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
	je 226f
227:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 227b
226:
	mov esi, ebp
	add esi, 832
	mov ebx, ebp
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, 32
228:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 228b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 32
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
229:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
230:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 230b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 229b
	mov esi, ebp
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
	mov eax, ebp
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
	mov eax, ebp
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
	jmp 215f
214:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
231:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 231b
	mov eax, 0
215:
	jmp 213f
212:
	mov ebp, DWORD PTR [esp+244]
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
	sub esi, 29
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
	jne 232f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
234:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 234b
	mov esi, DWORD PTR [esp+228]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 28
235:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 235b
	mov esi, DWORD PTR [esp+236]
	mov ebx, ebp
	add ebx, 2084
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 236f
237:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 237b
236:
	mov eax, DWORD PTR [esp+240]
	add eax, 36
	mov DWORD PTR [esp+92], eax
	add eax, 16
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
238:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 238b
	mov ebx, ebp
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
	mov esi, ebp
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
239:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 239b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
240:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
241:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 241b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
242:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 242b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 240b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
243:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 243b
	mov ebx, ebp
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
	je 244f
245:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 245b
244:
	mov esi, ebp
	add esi, 832
	mov ebx, ebp
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, 28
246:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 246b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 28
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
247:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
248:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 248b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 247b
	mov esi, ebp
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
	mov eax, ebp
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
	mov eax, ebp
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
	jmp 233f
232:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
249:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 249b
	mov eax, 0
233:
213:
	jmp 211f
210:
	mov ebp, DWORD PTR [esp+244]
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
	sub esi, 65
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
	jne 250f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
252:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 252b
	mov esi, DWORD PTR [esp+228]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 64
253:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 253b
	mov esi, DWORD PTR [esp+236]
	mov ebx, ebp
	add ebx, 2120
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 254f
255:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 255b
254:
	mov eax, DWORD PTR [esp+240]
	add eax, 72
	mov DWORD PTR [esp+92], eax
	add eax, 16
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
256:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 256b
	mov ebx, ebp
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
	mov esi, ebp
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
257:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 257b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
258:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
259:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 259b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
260:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 260b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 258b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
261:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 261b
	mov ebx, ebp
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
	je 262f
263:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 263b
262:
	mov esi, ebp
	add esi, 832
	mov ebx, ebp
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, 64
264:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 264b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 64
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
265:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
266:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 266b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 265b
	mov esi, ebp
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
	mov eax, ebp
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
	mov eax, ebp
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
	jmp 251f
250:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
267:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 267b
	mov eax, 0
251:
211:
	jmp 29f
28:
	mov ebp, DWORD PTR [esp+244]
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
	sub esi, 49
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
	jne 268f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
270:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 270b
	mov esi, DWORD PTR [esp+228]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 48
271:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 271b
	mov esi, DWORD PTR [esp+236]
	mov ebx, ebp
	add ebx, 2104
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 272f
273:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 273b
272:
	mov eax, DWORD PTR [esp+240]
	add eax, 56
	mov DWORD PTR [esp+92], eax
	add eax, 16
	shr eax, 7
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 128
	mov eax, 0
274:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 274b
	mov ebx, ebp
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
	mov esi, ebp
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
275:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 275b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
276:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 576
	mov ecx, 128
277:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 277b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 576
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 64
278:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 278b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 276b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
279:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 279b
	mov ebx, ebp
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
	je 280f
281:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 281b
280:
	mov esi, ebp
	add esi, 832
	mov ebx, ebp
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, 48
282:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 282b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 48
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
283:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
284:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 284b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 283b
	mov esi, ebp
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
	mov eax, ebp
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
	mov eax, ebp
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
	jmp 269f
268:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
285:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 285b
	mov eax, 0
269:
29:
	jmp 27f
26:
	mov ebp, DWORD PTR [esp+244]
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
	sub esi, 33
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
	jne 286f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
288:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 288b
	mov esi, DWORD PTR [esp+228]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 32
289:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 289b
	mov esi, DWORD PTR [esp+236]
	mov ebx, ebp
	add ebx, 2088
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 290f
291:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 291b
290:
	mov eax, DWORD PTR [esp+240]
	add eax, 40
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
292:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 292b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
293:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 293b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
294:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 544
	mov ecx, 64
295:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 295b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 544
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 32
296:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 296b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 294b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
297:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 297b
	mov ebx, ebp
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
	je 298f
299:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 299b
298:
	mov esi, ebp
	add esi, 832
	mov ebx, ebp
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, 32
2100:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2100b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 32
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
2101:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
2102:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 2102b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 2101b
	mov esi, ebp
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
	mov eax, ebp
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
	mov eax, ebp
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
	jmp 287f
286:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
2103:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2103b
	mov eax, 0
287:
27:
	jmp 25f
24:
	mov ebp, DWORD PTR [esp+244]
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
	sub esi, 29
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
	jne 2104f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2106:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2106b
	mov esi, DWORD PTR [esp+228]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 28
2107:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2107b
	mov esi, DWORD PTR [esp+236]
	mov ebx, ebp
	add ebx, 2084
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 2108f
2109:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2109b
2108:
	mov eax, DWORD PTR [esp+240]
	add eax, 36
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2110:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2110b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2111:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2111b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2112:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 544
	mov ecx, 64
2113:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2113b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 544
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 32
2114:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2114b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2112b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
2115:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2115b
	mov ebx, ebp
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
	je 2116f
2117:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2117b
2116:
	mov esi, ebp
	add esi, 832
	mov ebx, ebp
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, 28
2118:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2118b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 28
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
2119:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
2120:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 2120b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 2119b
	mov esi, ebp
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
	mov eax, ebp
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
	mov eax, ebp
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
	jmp 2105f
2104:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
2121:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2121b
	mov eax, 0
2105:
25:
	jmp 23f
22:
	mov ebp, DWORD PTR [esp+244]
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
	sub esi, 21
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
	jne 2122f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2124:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2124b
	mov esi, DWORD PTR [esp+228]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 20
2125:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2125b
	mov esi, DWORD PTR [esp+236]
	mov ebx, ebp
	add ebx, 2076
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 2126f
2127:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2127b
2126:
	mov eax, DWORD PTR [esp+240]
	add eax, 28
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2128:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2128b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2129:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2129b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2130:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 532
	mov ecx, 64
2131:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2131b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 532
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 20
2132:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2132b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2130b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
2133:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2133b
	mov ebx, ebp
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
	je 2134f
2135:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2135b
2134:
	mov esi, ebp
	add esi, 832
	mov ebx, ebp
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, 20
2136:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2136b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 20
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
2137:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
2138:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 2138b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 2137b
	mov esi, ebp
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
	mov eax, ebp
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
	mov eax, ebp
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
	jmp 2123f
2122:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
2139:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2139b
	mov eax, 0
2123:
23:
	jmp 21f
20:
	mov ebp, DWORD PTR [esp+244]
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
	sub esi, 17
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
	jne 2140f
	mov esi, ebp
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
2142:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2142b
	mov esi, DWORD PTR [esp+228]
	mov ebx, ebp
	add ebx, 2056
	mov ecx, 16
2143:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2143b
	mov esi, DWORD PTR [esp+236]
	mov ebx, ebp
	add ebx, 2072
	mov ecx, DWORD PTR [esp+240]
	test ecx, ecx
	je 2144f
2145:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2145b
2144:
	mov eax, DWORD PTR [esp+240]
	add eax, 24
	mov DWORD PTR [esp+92], eax
	add eax, 8
	shr eax, 6
	add eax, 1
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+132], eax
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 896
	mov ecx, 64
	mov eax, 0
2146:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2146b
	mov ebx, ebp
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
	mov esi, ebp
	add esi, 2048
	mov edi, 0
	mov ebx, DWORD PTR [esp+96]
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
2147:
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
	add ecx, ebp
	movzx ecx, BYTE PTR [ecx+896]
	and ecx, edx
	or eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ebx, 1
	jne 2147b
	mov eax, 0
	mov DWORD PTR [esp+100], eax
2148:
	mov esi, DWORD PTR [esp+100]
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ebp
	add esi, 2048
	mov ebx, ebp
	add ebx, 528
	mov ecx, 64
2149:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2149b
	mov ebx, ebp
	add ebx, 512
	mov eax, ebp
	add eax, 528
	mov ecx, 1
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+12]
	push ebp
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, ebp
	add esi, 512
	mov edi, ebp
	add edi, 768
	mov edx, DWORD PTR [esp+100]
	xor edx, DWORD PTR [esp+136]
	sub edx, 1
	sbb edx, edx
	mov ecx, 16
2150:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	and eax, edx
	xor ebx, eax
	mov BYTE PTR [edi], bl
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 2150b
	mov eax, DWORD PTR [esp+100]
	add eax, 1
	mov DWORD PTR [esp+100], eax
	cmp eax, DWORD PTR [esp+96]
	jne 2148b
	mov ebx, ebp
	add ebx, 768
	mov eax, ebp
	add eax, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+16]
	push ebx
	call esi
	pop eax
	mov esi, ebp
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
2151:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2151b
	mov ebx, ebp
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
	je 2152f
2153:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2153b
2152:
	mov esi, ebp
	add esi, 832
	mov ebx, ebp
	add ebx, 1024
	add ebx, DWORD PTR [esp+40]
	add ebx, DWORD PTR [esp+48]
	mov ecx, 16
2154:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2154b
	mov esi, ebp
	add esi, 1024
	add esi, DWORD PTR [esp+176]
	sub esi, 1
	mov eax, 188
	mov BYTE PTR [esi], al
	mov eax, ebp
	add eax, 1024
	add eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+88], eax
	mov ecx, DWORD PTR [esp+48]
	mov DWORD PTR [esp+92], ecx
	add eax, ecx
	mov DWORD PTR [esp+80], eax
	mov eax, 16
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
2155:
	mov ebx, ebp
	add ebx, 512
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi]
	push ebx
	call esi
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov DWORD PTR [ebp+768], eax
	mov ebx, ebp
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, ebp
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+4]
	push ebp
	push ecx
	push edx
	push eax
	push edi
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, ebp
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, ebp
	add edx, 832
	mov esi, DWORD PTR [esp+132]
	mov esi, DWORD PTR [esi+8]
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call esi
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, ebp
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
2156:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 2156b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 2155b
	mov esi, ebp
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
	mov eax, ebp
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
	mov eax, ebp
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
	jmp 2141f
2140:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
2157:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2157b
	mov eax, 0
2141:
21:
	lea esp, [esp+144]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp+8]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-3608]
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
	movdqu XMMWORD PTR [esp+256], xmm0
	movdqu XMMWORD PTR [esp+272], xmm0
	movdqu XMMWORD PTR [esp+288], xmm0
	movdqu XMMWORD PTR [esp+304], xmm0
	movdqu XMMWORD PTR [esp+320], xmm0
	movdqu XMMWORD PTR [esp+336], xmm0
	movdqu XMMWORD PTR [esp+352], xmm0
	movdqu XMMWORD PTR [esp+368], xmm0
	movdqu XMMWORD PTR [esp+384], xmm0
	movdqu XMMWORD PTR [esp+400], xmm0
	movdqu XMMWORD PTR [esp+416], xmm0
	movdqu XMMWORD PTR [esp+432], xmm0
	movdqu XMMWORD PTR [esp+448], xmm0
	movdqu XMMWORD PTR [esp+464], xmm0
	movdqu XMMWORD PTR [esp+480], xmm0
	movdqu XMMWORD PTR [esp+496], xmm0
	movdqu XMMWORD PTR [esp+512], xmm0
	movdqu XMMWORD PTR [esp+528], xmm0
	movdqu XMMWORD PTR [esp+544], xmm0
	movdqu XMMWORD PTR [esp+560], xmm0
	movdqu XMMWORD PTR [esp+576], xmm0
	movdqu XMMWORD PTR [esp+592], xmm0
	movdqu XMMWORD PTR [esp+608], xmm0
	movdqu XMMWORD PTR [esp+624], xmm0
	movdqu XMMWORD PTR [esp+640], xmm0
	movdqu XMMWORD PTR [esp+656], xmm0
	movdqu XMMWORD PTR [esp+672], xmm0
	movdqu XMMWORD PTR [esp+688], xmm0
	movdqu XMMWORD PTR [esp+704], xmm0
	movdqu XMMWORD PTR [esp+720], xmm0
	movdqu XMMWORD PTR [esp+736], xmm0
	movdqu XMMWORD PTR [esp+752], xmm0
	movdqu XMMWORD PTR [esp+768], xmm0
	movdqu XMMWORD PTR [esp+784], xmm0
	movdqu XMMWORD PTR [esp+800], xmm0
	movdqu XMMWORD PTR [esp+816], xmm0
	movdqu XMMWORD PTR [esp+832], xmm0
	movdqu XMMWORD PTR [esp+848], xmm0
	movdqu XMMWORD PTR [esp+864], xmm0
	movdqu XMMWORD PTR [esp+880], xmm0
	movdqu XMMWORD PTR [esp+896], xmm0
	movdqu XMMWORD PTR [esp+912], xmm0
	movdqu XMMWORD PTR [esp+928], xmm0
	movdqu XMMWORD PTR [esp+944], xmm0
	movdqu XMMWORD PTR [esp+960], xmm0
	movdqu XMMWORD PTR [esp+976], xmm0
	movdqu XMMWORD PTR [esp+992], xmm0
	movdqu XMMWORD PTR [esp+1008], xmm0
	movdqu XMMWORD PTR [esp+1024], xmm0
	movdqu XMMWORD PTR [esp+1040], xmm0
	movdqu XMMWORD PTR [esp+1056], xmm0
	movdqu XMMWORD PTR [esp+1072], xmm0
	movdqu XMMWORD PTR [esp+1088], xmm0
	movdqu XMMWORD PTR [esp+1104], xmm0
	movdqu XMMWORD PTR [esp+1120], xmm0
	movdqu XMMWORD PTR [esp+1136], xmm0
	movdqu XMMWORD PTR [esp+1152], xmm0
	movdqu XMMWORD PTR [esp+1168], xmm0
	movdqu XMMWORD PTR [esp+1184], xmm0
	movdqu XMMWORD PTR [esp+1200], xmm0
	movdqu XMMWORD PTR [esp+1216], xmm0
	movdqu XMMWORD PTR [esp+1232], xmm0
	movdqu XMMWORD PTR [esp+1248], xmm0
	movdqu XMMWORD PTR [esp+1264], xmm0
	movdqu XMMWORD PTR [esp+1280], xmm0
	movdqu XMMWORD PTR [esp+1296], xmm0
	movdqu XMMWORD PTR [esp+1312], xmm0
	movdqu XMMWORD PTR [esp+1328], xmm0
	movdqu XMMWORD PTR [esp+1344], xmm0
	movdqu XMMWORD PTR [esp+1360], xmm0
	movdqu XMMWORD PTR [esp+1376], xmm0
	movdqu XMMWORD PTR [esp+1392], xmm0
	movdqu XMMWORD PTR [esp+1408], xmm0
	movdqu XMMWORD PTR [esp+1424], xmm0
	movdqu XMMWORD PTR [esp+1440], xmm0
	movdqu XMMWORD PTR [esp+1456], xmm0
	movdqu XMMWORD PTR [esp+1472], xmm0
	movdqu XMMWORD PTR [esp+1488], xmm0
	movdqu XMMWORD PTR [esp+1504], xmm0
	movdqu XMMWORD PTR [esp+1520], xmm0
	movdqu XMMWORD PTR [esp+1536], xmm0
	movdqu XMMWORD PTR [esp+1552], xmm0
	movdqu XMMWORD PTR [esp+1568], xmm0
	movdqu XMMWORD PTR [esp+1584], xmm0
	movdqu XMMWORD PTR [esp+1600], xmm0
	movdqu XMMWORD PTR [esp+1616], xmm0
	movdqu XMMWORD PTR [esp+1632], xmm0
	movdqu XMMWORD PTR [esp+1648], xmm0
	movdqu XMMWORD PTR [esp+1664], xmm0
	movdqu XMMWORD PTR [esp+1680], xmm0
	movdqu XMMWORD PTR [esp+1696], xmm0
	movdqu XMMWORD PTR [esp+1712], xmm0
	movdqu XMMWORD PTR [esp+1728], xmm0
	movdqu XMMWORD PTR [esp+1744], xmm0
	movdqu XMMWORD PTR [esp+1760], xmm0
	movdqu XMMWORD PTR [esp+1776], xmm0
	movdqu XMMWORD PTR [esp+1792], xmm0
	movdqu XMMWORD PTR [esp+1808], xmm0
	movdqu XMMWORD PTR [esp+1824], xmm0
	movdqu XMMWORD PTR [esp+1840], xmm0
	movdqu XMMWORD PTR [esp+1856], xmm0
	movdqu XMMWORD PTR [esp+1872], xmm0
	movdqu XMMWORD PTR [esp+1888], xmm0
	movdqu XMMWORD PTR [esp+1904], xmm0
	movdqu XMMWORD PTR [esp+1920], xmm0
	movdqu XMMWORD PTR [esp+1936], xmm0
	movdqu XMMWORD PTR [esp+1952], xmm0
	movdqu XMMWORD PTR [esp+1968], xmm0
	movdqu XMMWORD PTR [esp+1984], xmm0
	movdqu XMMWORD PTR [esp+2000], xmm0
	movdqu XMMWORD PTR [esp+2016], xmm0
	movdqu XMMWORD PTR [esp+2032], xmm0
	movdqu XMMWORD PTR [esp+2048], xmm0
	movdqu XMMWORD PTR [esp+2064], xmm0
	movdqu XMMWORD PTR [esp+2080], xmm0
	movdqu XMMWORD PTR [esp+2096], xmm0
	movdqu XMMWORD PTR [esp+2112], xmm0
	movdqu XMMWORD PTR [esp+2128], xmm0
	movdqu XMMWORD PTR [esp+2144], xmm0
	movdqu XMMWORD PTR [esp+2160], xmm0
	movdqu XMMWORD PTR [esp+2176], xmm0
	movdqu XMMWORD PTR [esp+2192], xmm0
	movdqu XMMWORD PTR [esp+2208], xmm0
	movdqu XMMWORD PTR [esp+2224], xmm0
	movdqu XMMWORD PTR [esp+2240], xmm0
	movdqu XMMWORD PTR [esp+2256], xmm0
	movdqu XMMWORD PTR [esp+2272], xmm0
	movdqu XMMWORD PTR [esp+2288], xmm0
	movdqu XMMWORD PTR [esp+2304], xmm0
	movdqu XMMWORD PTR [esp+2320], xmm0
	movdqu XMMWORD PTR [esp+2336], xmm0
	movdqu XMMWORD PTR [esp+2352], xmm0
	movdqu XMMWORD PTR [esp+2368], xmm0
	movdqu XMMWORD PTR [esp+2384], xmm0
	movdqu XMMWORD PTR [esp+2400], xmm0
	movdqu XMMWORD PTR [esp+2416], xmm0
	movdqu XMMWORD PTR [esp+2432], xmm0
	movdqu XMMWORD PTR [esp+2448], xmm0
	movdqu XMMWORD PTR [esp+2464], xmm0
	movdqu XMMWORD PTR [esp+2480], xmm0
	movdqu XMMWORD PTR [esp+2496], xmm0
	movdqu XMMWORD PTR [esp+2512], xmm0
	movdqu XMMWORD PTR [esp+2528], xmm0
	movdqu XMMWORD PTR [esp+2544], xmm0
	movdqu XMMWORD PTR [esp+2560], xmm0
	movdqu XMMWORD PTR [esp+2576], xmm0
	movdqu XMMWORD PTR [esp+2592], xmm0
	movdqu XMMWORD PTR [esp+2608], xmm0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	movdqu XMMWORD PTR [esp+2656], xmm0
	movdqu XMMWORD PTR [esp+2672], xmm0
	movdqu XMMWORD PTR [esp+2688], xmm0
	movdqu XMMWORD PTR [esp+2704], xmm0
	movdqu XMMWORD PTR [esp+2720], xmm0
	movdqu XMMWORD PTR [esp+2736], xmm0
	movdqu XMMWORD PTR [esp+2752], xmm0
	movdqu XMMWORD PTR [esp+2768], xmm0
	movdqu XMMWORD PTR [esp+2784], xmm0
	movdqu XMMWORD PTR [esp+2800], xmm0
	movdqu XMMWORD PTR [esp+2816], xmm0
	movdqu XMMWORD PTR [esp+2832], xmm0
	movdqu XMMWORD PTR [esp+2848], xmm0
	movdqu XMMWORD PTR [esp+2864], xmm0
	movdqu XMMWORD PTR [esp+2880], xmm0
	movdqu XMMWORD PTR [esp+2896], xmm0
	movdqu XMMWORD PTR [esp+2912], xmm0
	movdqu XMMWORD PTR [esp+2928], xmm0
	movdqu XMMWORD PTR [esp+2944], xmm0
	movdqu XMMWORD PTR [esp+2960], xmm0
	movdqu XMMWORD PTR [esp+2976], xmm0
	movdqu XMMWORD PTR [esp+2992], xmm0
	movdqu XMMWORD PTR [esp+3008], xmm0
	movdqu XMMWORD PTR [esp+3024], xmm0
	movdqu XMMWORD PTR [esp+3040], xmm0
	movdqu XMMWORD PTR [esp+3056], xmm0
	movdqu XMMWORD PTR [esp+3072], xmm0
	movdqu XMMWORD PTR [esp+3088], xmm0
	movdqu XMMWORD PTR [esp+3104], xmm0
	movdqu XMMWORD PTR [esp+3120], xmm0
	movdqu XMMWORD PTR [esp+3136], xmm0
	movdqu XMMWORD PTR [esp+3152], xmm0
	movdqu XMMWORD PTR [esp+3168], xmm0
	movdqu XMMWORD PTR [esp+3184], xmm0
	movdqu XMMWORD PTR [esp+3200], xmm0
	movdqu XMMWORD PTR [esp+3216], xmm0
	movdqu XMMWORD PTR [esp+3232], xmm0
	movdqu XMMWORD PTR [esp+3248], xmm0
	movdqu XMMWORD PTR [esp+3264], xmm0
	movdqu XMMWORD PTR [esp+3280], xmm0
	movdqu XMMWORD PTR [esp+3296], xmm0
	movdqu XMMWORD PTR [esp+3312], xmm0
	movdqu XMMWORD PTR [esp+3328], xmm0
	movdqu XMMWORD PTR [esp+3344], xmm0
	movdqu XMMWORD PTR [esp+3360], xmm0
	movdqu XMMWORD PTR [esp+3376], xmm0
	movdqu XMMWORD PTR [esp+3392], xmm0
	movdqu XMMWORD PTR [esp+3408], xmm0
	movdqu XMMWORD PTR [esp+3424], xmm0
	movdqu XMMWORD PTR [esp+3440], xmm0
	movdqu XMMWORD PTR [esp+3456], xmm0
	movdqu XMMWORD PTR [esp+3472], xmm0
	movdqu XMMWORD PTR [esp+3488], xmm0
	movdqu XMMWORD PTR [esp+3504], xmm0
	movdqu XMMWORD PTR [esp+3520], xmm0
	movdqu XMMWORD PTR [esp+3536], xmm0
	movdqu XMMWORD PTR [esp+3552], xmm0
	movdqu XMMWORD PTR [esp+3568], xmm0
	movdqu XMMWORD PTR [esp+3584], xmm0
	mov DWORD PTR [esp+3600], ecx
	mov DWORD PTR [esp+3604], ecx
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
	ret
	.p2align 6
