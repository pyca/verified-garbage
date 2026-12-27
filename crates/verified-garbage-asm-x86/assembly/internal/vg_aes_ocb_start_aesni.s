// The functions of `src/internal/vg_aes_ocb_start_aesni.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ocb_start_aesni:
	mov ebx, DWORD PTR [esi+176]
	mov eax, DWORD PTR [ebx+240]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [ebx+240]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [ebx+244]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [ebx+244]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [ebx+248]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [ebx+248]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [ebx+252]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [ebx+252]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+64]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+64]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+68]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+80], eax
	mov eax, DWORD PTR [esi+68]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+72]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+84], eax
	mov eax, DWORD PTR [esi+72]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+76]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+88], eax
	mov eax, DWORD PTR [esi+76]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+92], eax
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], eax
	mov DWORD PTR [esi+120], eax
	mov DWORD PTR [esi+124], eax
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+188]
	mov edx, esi
	add edx, 128
	sub edx, ecx
20:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 20b
	mov ecx, DWORD PTR [esi+188]
	mov edx, esi
	add edx, 127
	sub edx, ecx
	mov eax, 1
	mov BYTE PTR [edx], al
	mov eax, DWORD PTR [esi+212]
	and eax, 15
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	movzx ecx, BYTE PTR [esi+112]
	or ecx, eax
	mov BYTE PTR [esi+112], cl
	movzx eax, BYTE PTR [esi+127]
	mov ecx, eax
	and ecx, 63
	mov DWORD PTR [esi+216], ecx
	and eax, 192
	mov BYTE PTR [esi+127], al
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+112]
	bswap eax
	mov DWORD PTR [esi+240], eax
	mov eax, DWORD PTR [esi+116]
	bswap eax
	mov DWORD PTR [esi+244], eax
	mov eax, DWORD PTR [esi+120]
	bswap eax
	mov DWORD PTR [esi+248], eax
	mov eax, DWORD PTR [esi+124]
	bswap eax
	mov DWORD PTR [esi+252], eax
	mov eax, DWORD PTR [esi+240]
	mov ecx, eax
	ror ecx, 24
	and ecx, -256
	mov edx, DWORD PTR [esi+244]
	shr edx, 24
	or ecx, edx
	xor ecx, eax
	mov DWORD PTR [esi+256], ecx
	mov eax, DWORD PTR [esi+244]
	mov ecx, eax
	ror ecx, 24
	and ecx, -256
	mov edx, DWORD PTR [esi+248]
	shr edx, 24
	or ecx, edx
	xor ecx, eax
	mov DWORD PTR [esi+260], ecx
	mov eax, DWORD PTR [esi+216]
	and eax, 1
	mov ebx, 0
	sub ebx, eax
	mov eax, DWORD PTR [esi+240]
	mov ecx, eax
	ror ecx, 31
	and ecx, -2
	mov edx, DWORD PTR [esi+244]
	shr edx, 31
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+240], eax
	mov eax, DWORD PTR [esi+244]
	mov ecx, eax
	ror ecx, 31
	and ecx, -2
	mov edx, DWORD PTR [esi+248]
	shr edx, 31
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+244], eax
	mov eax, DWORD PTR [esi+248]
	mov ecx, eax
	ror ecx, 31
	and ecx, -2
	mov edx, DWORD PTR [esi+252]
	shr edx, 31
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+248], eax
	mov eax, DWORD PTR [esi+252]
	mov ecx, eax
	ror ecx, 31
	and ecx, -2
	mov edx, DWORD PTR [esi+256]
	shr edx, 31
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+252], eax
	mov eax, DWORD PTR [esi+256]
	mov ecx, eax
	ror ecx, 31
	and ecx, -2
	mov edx, DWORD PTR [esi+260]
	shr edx, 31
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+256], eax
	mov eax, DWORD PTR [esi+260]
	mov ecx, eax
	ror ecx, 31
	and ecx, -2
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+260], eax
	mov eax, DWORD PTR [esi+216]
	shr eax, 1
	and eax, 1
	mov ebx, 0
	sub ebx, eax
	mov eax, DWORD PTR [esi+240]
	mov ecx, eax
	ror ecx, 30
	and ecx, -4
	mov edx, DWORD PTR [esi+244]
	shr edx, 30
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+240], eax
	mov eax, DWORD PTR [esi+244]
	mov ecx, eax
	ror ecx, 30
	and ecx, -4
	mov edx, DWORD PTR [esi+248]
	shr edx, 30
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+244], eax
	mov eax, DWORD PTR [esi+248]
	mov ecx, eax
	ror ecx, 30
	and ecx, -4
	mov edx, DWORD PTR [esi+252]
	shr edx, 30
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+248], eax
	mov eax, DWORD PTR [esi+252]
	mov ecx, eax
	ror ecx, 30
	and ecx, -4
	mov edx, DWORD PTR [esi+256]
	shr edx, 30
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+252], eax
	mov eax, DWORD PTR [esi+256]
	mov ecx, eax
	ror ecx, 30
	and ecx, -4
	mov edx, DWORD PTR [esi+260]
	shr edx, 30
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+256], eax
	mov eax, DWORD PTR [esi+260]
	mov ecx, eax
	ror ecx, 30
	and ecx, -4
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+260], eax
	mov eax, DWORD PTR [esi+216]
	shr eax, 2
	and eax, 1
	mov ebx, 0
	sub ebx, eax
	mov eax, DWORD PTR [esi+240]
	mov ecx, eax
	ror ecx, 28
	and ecx, -16
	mov edx, DWORD PTR [esi+244]
	shr edx, 28
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+240], eax
	mov eax, DWORD PTR [esi+244]
	mov ecx, eax
	ror ecx, 28
	and ecx, -16
	mov edx, DWORD PTR [esi+248]
	shr edx, 28
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+244], eax
	mov eax, DWORD PTR [esi+248]
	mov ecx, eax
	ror ecx, 28
	and ecx, -16
	mov edx, DWORD PTR [esi+252]
	shr edx, 28
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+248], eax
	mov eax, DWORD PTR [esi+252]
	mov ecx, eax
	ror ecx, 28
	and ecx, -16
	mov edx, DWORD PTR [esi+256]
	shr edx, 28
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+252], eax
	mov eax, DWORD PTR [esi+256]
	mov ecx, eax
	ror ecx, 28
	and ecx, -16
	mov edx, DWORD PTR [esi+260]
	shr edx, 28
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+256], eax
	mov eax, DWORD PTR [esi+260]
	mov ecx, eax
	ror ecx, 28
	and ecx, -16
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+260], eax
	mov eax, DWORD PTR [esi+216]
	shr eax, 3
	and eax, 1
	mov ebx, 0
	sub ebx, eax
	mov eax, DWORD PTR [esi+240]
	mov ecx, eax
	ror ecx, 24
	and ecx, -256
	mov edx, DWORD PTR [esi+244]
	shr edx, 24
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+240], eax
	mov eax, DWORD PTR [esi+244]
	mov ecx, eax
	ror ecx, 24
	and ecx, -256
	mov edx, DWORD PTR [esi+248]
	shr edx, 24
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+244], eax
	mov eax, DWORD PTR [esi+248]
	mov ecx, eax
	ror ecx, 24
	and ecx, -256
	mov edx, DWORD PTR [esi+252]
	shr edx, 24
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+248], eax
	mov eax, DWORD PTR [esi+252]
	mov ecx, eax
	ror ecx, 24
	and ecx, -256
	mov edx, DWORD PTR [esi+256]
	shr edx, 24
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+252], eax
	mov eax, DWORD PTR [esi+256]
	mov ecx, eax
	ror ecx, 24
	and ecx, -256
	mov edx, DWORD PTR [esi+260]
	shr edx, 24
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+256], eax
	mov eax, DWORD PTR [esi+260]
	mov ecx, eax
	ror ecx, 24
	and ecx, -256
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+260], eax
	mov eax, DWORD PTR [esi+216]
	shr eax, 4
	and eax, 1
	mov ebx, 0
	sub ebx, eax
	mov eax, DWORD PTR [esi+240]
	mov ecx, eax
	ror ecx, 16
	and ecx, -65536
	mov edx, DWORD PTR [esi+244]
	shr edx, 16
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+240], eax
	mov eax, DWORD PTR [esi+244]
	mov ecx, eax
	ror ecx, 16
	and ecx, -65536
	mov edx, DWORD PTR [esi+248]
	shr edx, 16
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+244], eax
	mov eax, DWORD PTR [esi+248]
	mov ecx, eax
	ror ecx, 16
	and ecx, -65536
	mov edx, DWORD PTR [esi+252]
	shr edx, 16
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+248], eax
	mov eax, DWORD PTR [esi+252]
	mov ecx, eax
	ror ecx, 16
	and ecx, -65536
	mov edx, DWORD PTR [esi+256]
	shr edx, 16
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+252], eax
	mov eax, DWORD PTR [esi+256]
	mov ecx, eax
	ror ecx, 16
	and ecx, -65536
	mov edx, DWORD PTR [esi+260]
	shr edx, 16
	or ecx, edx
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+256], eax
	mov eax, DWORD PTR [esi+260]
	mov ecx, eax
	ror ecx, 16
	and ecx, -65536
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+260], eax
	mov eax, DWORD PTR [esi+216]
	shr eax, 5
	and eax, 1
	mov ebx, 0
	sub ebx, eax
	mov eax, DWORD PTR [esi+240]
	mov ecx, DWORD PTR [esi+244]
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+240], eax
	mov eax, DWORD PTR [esi+244]
	mov ecx, DWORD PTR [esi+248]
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+244], eax
	mov eax, DWORD PTR [esi+248]
	mov ecx, DWORD PTR [esi+252]
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+248], eax
	mov eax, DWORD PTR [esi+252]
	mov ecx, DWORD PTR [esi+256]
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+252], eax
	mov eax, DWORD PTR [esi+256]
	mov ecx, DWORD PTR [esi+260]
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+256], eax
	mov eax, DWORD PTR [esi+260]
	mov ecx, 0
	xor ecx, eax
	and ecx, ebx
	xor eax, ecx
	mov DWORD PTR [esi+260], eax
	mov eax, DWORD PTR [esi+240]
	bswap eax
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+244]
	bswap eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+248]
	bswap eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+252]
	bswap eax
	mov DWORD PTR [esi+28], eax
	mov DWORD PTR [esi+236], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+160], eax
	mov DWORD PTR [esi+164], eax
	mov DWORD PTR [esi+168], eax
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esi+192]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esi+196]
	mov ecx, eax
	and ecx, 15
	mov DWORD PTR [esi+276], ecx
	shr eax, 4
	mov DWORD PTR [esi+264], eax
	mov edi, 1
	test eax, eax
	je 21f
22:
	mov ebx, DWORD PTR [esi+264]
	cmp ebx, 8
	jb 23f
	mov ebx, 8
23:
	mov DWORD PTR [esi+272], ebx
	mov eax, esi
	add eax, 384
	mov DWORD PTR [esi+268], eax
24:
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 25f
	jmp 26f
25:
27:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 27b
26:
	mov eax, DWORD PTR [esi+160]
	xor eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esi+164]
	xor eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esi+168]
	xor eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esi+172]
	xor eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+172], eax
	mov edx, DWORD PTR [esi+268]
	mov ecx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [ecx]
	xor eax, DWORD PTR [esi+160]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [ecx+4]
	xor eax, DWORD PTR [esi+164]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [ecx+8]
	xor eax, DWORD PTR [esi+168]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [ecx+12]
	xor eax, DWORD PTR [esi+172]
	mov DWORD PTR [edx+12], eax
	add edx, 16
	mov DWORD PTR [esi+268], edx
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 1
	jne 24b
	mov edx, esi
	add edx, 384
	mov ebx, DWORD PTR [esi+272]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov ebx, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 384
28:
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [esi+60], eax
	add edx, 16
	sub ebx, 1
	jne 28b
	mov eax, DWORD PTR [esi+264]
	sub eax, DWORD PTR [esi+272]
	mov DWORD PTR [esi+264], eax
	jne 22b
21:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 29f
	mov ebx, DWORD PTR [esi+176]
	mov eax, DWORD PTR [esi+160]
	xor eax, DWORD PTR [ebx+240]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esi+164]
	xor eax, DWORD PTR [ebx+244]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esi+168]
	xor eax, DWORD PTR [ebx+248]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esi+172]
	xor eax, DWORD PTR [ebx+252]
	mov DWORD PTR [esi+172], eax
	mov eax, 0
	mov DWORD PTR [esi+384], eax
	mov DWORD PTR [esi+388], eax
	mov DWORD PTR [esi+392], eax
	mov DWORD PTR [esi+396], eax
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 384
	mov ecx, DWORD PTR [esi+276]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, 128
	mov BYTE PTR [edx], al
	mov eax, DWORD PTR [esi+384]
	xor eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+384], eax
	mov eax, DWORD PTR [esi+388]
	xor eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+388], eax
	mov eax, DWORD PTR [esi+392]
	xor eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+392], eax
	mov eax, DWORD PTR [esi+396]
	xor eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+396], eax
	mov edx, esi
	add edx, 384
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [esi+384]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [esi+388]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [esi+392]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [esi+396]
	mov DWORD PTR [esi+60], eax
29:
	ret
	.p2align 6
