// The functions of `src/chacha20poly1305.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_seal_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	lea esp, [esp-884]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+888]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+892]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+896]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+900]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+904]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+908]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+912]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+20]
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov edi, eax
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov eax, 1634760805
	mov DWORD PTR [edi+64], eax
	mov eax, 857760878
	mov DWORD PTR [edi+68], eax
	mov eax, 2036477234
	mov DWORD PTR [edi+72], eax
	mov eax, 1797285236
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [edi+80], eax
	mov eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+84], eax
	mov eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+88], eax
	mov eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+100], eax
	mov eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+104], eax
	mov eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+108], eax
	mov eax, 0
	mov DWORD PTR [edi+112], eax
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [edx+4]
	mov DWORD PTR [edi+120], eax
	mov eax, DWORD PTR [edx+8]
	mov DWORD PTR [edi+124], eax
	mov ecx, edi
	add ecx, 64
	mov edx, edi
	add edx, 128
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 20f
	push edx
	push ecx
	call {vg_chacha20_block}
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 128
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
	jmp 21f
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [edi+576], xmm0
	movdqu XMMWORD PTR [edi+592], xmm0
	movdqu XMMWORD PTR [edi+608], xmm0
	movdqu XMMWORD PTR [edi+624], xmm0
	movdqu XMMWORD PTR [edi+640], xmm0
	movdqu XMMWORD PTR [edi+656], xmm0
	movdqu XMMWORD PTR [edi+672], xmm0
	movdqu XMMWORD PTR [edi+688], xmm0
	movdqu XMMWORD PTR [edi+704], xmm0
	movdqu XMMWORD PTR [edi+720], xmm0
	movdqu XMMWORD PTR [edi+736], xmm0
	movdqu XMMWORD PTR [edi+752], xmm0
	movdqu XMMWORD PTR [edi+768], xmm0
	movdqu XMMWORD PTR [edi+784], xmm0
	movdqu XMMWORD PTR [edi+800], xmm0
	movdqu XMMWORD PTR [edi+816], xmm0
	mov eax, edi
	add eax, 64
	mov ecx, edi
	add ecx, 576
	mov edx, 256
	mov ebx, edi
	add ebx, 128
	mov esi, ecx
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 576
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
21:
	mov ebx, DWORD PTR [esp+12]
	mov esi, DWORD PTR [esp+16]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 22f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
23:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 23b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
22:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+32], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+40], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov DWORD PTR [edi+44], eax
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 24f
	mov eax, 1
	mov DWORD PTR [edi+112], eax
	mov eax, edi
	add eax, 64
	mov ecx, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 128
	mov esi, DWORD PTR [esp+32]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	jmp 25f
24:
	mov esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 640
	cmp ecx, 16
	jb 26f
27:
	movdqu xmm4, XMMWORD PTR [esi]
	movdqu xmm5, XMMWORD PTR [ebx]
	pxor xmm4, xmm5
	movdqu XMMWORD PTR [edx], xmm4
	add esi, 16
	add edx, 16
	add ebx, 16
	sub ecx, 16
	cmp ecx, 16
	jae 27b
26:
	test ecx, ecx
	je 28f
29:
	movzx eax, BYTE PTR [esi]
	xor eax, DWORD PTR [ebx]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	add ebx, 1
	sub ecx, 1
	jne 29b
28:
25:
	mov ebx, DWORD PTR [esp+20]
	mov esi, DWORD PTR [esp+24]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 210f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
211:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 211b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
210:
	mov eax, 1
	mov ecx, edi
	add ecx, 32
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov ebx, edi
	add ebx, 576
	mov ecx, DWORD PTR [esp+28]
	mov eax, 0
	mov esi, edi
	add esi, 448
	push ebx
	push ecx
	push eax
	push eax
	push esi
	call {vg_poly1305_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+4]
	mov edi, DWORD PTR [edi+8]
	lea esp, [esp+884]
	pxor xmm0, xmm0
	lea esp, [esp-1424]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1408], xmm0
	mov ecx, esp
	add ecx, 1408
212:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 212b
	mov ecx, 0
	lea esp, [esp+1424]
	mov eax, 0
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_chacha20_poly1305_open_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	lea esp, [esp-884]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+888]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+892]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+896]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+900]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+904]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+908]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+912]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+20]
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov edi, eax
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov eax, 1634760805
	mov DWORD PTR [edi+64], eax
	mov eax, 857760878
	mov DWORD PTR [edi+68], eax
	mov eax, 2036477234
	mov DWORD PTR [edi+72], eax
	mov eax, 1797285236
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [edi+80], eax
	mov eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+84], eax
	mov eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+88], eax
	mov eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+100], eax
	mov eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+104], eax
	mov eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+108], eax
	mov eax, 0
	mov DWORD PTR [edi+112], eax
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [edx+4]
	mov DWORD PTR [edi+120], eax
	mov eax, DWORD PTR [edx+8]
	mov DWORD PTR [edi+124], eax
	mov ecx, edi
	add ecx, 64
	mov edx, edi
	add edx, 128
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 20f
	push edx
	push ecx
	call {vg_chacha20_block}
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 128
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
	jmp 21f
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [edi+576], xmm0
	movdqu XMMWORD PTR [edi+592], xmm0
	movdqu XMMWORD PTR [edi+608], xmm0
	movdqu XMMWORD PTR [edi+624], xmm0
	movdqu XMMWORD PTR [edi+640], xmm0
	movdqu XMMWORD PTR [edi+656], xmm0
	movdqu XMMWORD PTR [edi+672], xmm0
	movdqu XMMWORD PTR [edi+688], xmm0
	movdqu XMMWORD PTR [edi+704], xmm0
	movdqu XMMWORD PTR [edi+720], xmm0
	movdqu XMMWORD PTR [edi+736], xmm0
	movdqu XMMWORD PTR [edi+752], xmm0
	movdqu XMMWORD PTR [edi+768], xmm0
	movdqu XMMWORD PTR [edi+784], xmm0
	movdqu XMMWORD PTR [edi+800], xmm0
	movdqu XMMWORD PTR [edi+816], xmm0
	mov eax, edi
	add eax, 64
	mov ecx, edi
	add ecx, 576
	mov edx, 256
	mov ebx, edi
	add ebx, 128
	mov esi, ecx
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 576
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
21:
	mov ebx, DWORD PTR [esp+12]
	mov esi, DWORD PTR [esp+16]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 22f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
23:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 23b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
22:
	mov ebx, DWORD PTR [esp+20]
	mov esi, DWORD PTR [esp+24]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 24f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
25:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 25b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
24:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+32], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+40], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov DWORD PTR [edi+44], eax
	mov eax, 1
	mov ecx, edi
	add ecx, 32
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 26f
	mov eax, 1
	mov DWORD PTR [edi+112], eax
	mov eax, edi
	add eax, 64
	mov ecx, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 128
	mov esi, DWORD PTR [esp+32]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	jmp 27f
26:
	mov esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 640
	cmp ecx, 16
	jb 28f
29:
	movdqu xmm4, XMMWORD PTR [esi]
	movdqu xmm5, XMMWORD PTR [ebx]
	pxor xmm4, xmm5
	movdqu XMMWORD PTR [edx], xmm4
	add esi, 16
	add edx, 16
	add ebx, 16
	sub ecx, 16
	cmp ecx, 16
	jae 29b
28:
	test ecx, ecx
	je 210f
211:
	movzx eax, BYTE PTR [esi]
	xor eax, DWORD PTR [ebx]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	add ebx, 1
	sub ecx, 1
	jne 211b
210:
27:
	mov ebx, edi
	add ebx, 576
	mov ecx, edi
	add ecx, 16
	mov eax, 0
	mov esi, edi
	add esi, 448
	push ebx
	push ecx
	push eax
	push eax
	push esi
	call {vg_poly1305_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+28]
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edx]
	mov ecx, DWORD PTR [edi+20]
	xor ecx, DWORD PTR [edx+4]
	or eax, ecx
	mov ecx, DWORD PTR [edi+24]
	xor ecx, DWORD PTR [edx+8]
	or eax, ecx
	mov ecx, DWORD PTR [edi+28]
	xor ecx, DWORD PTR [edx+12]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	cmp eax, 0
	je 212f
	jmp 213f
212:
	mov ecx, DWORD PTR [esp+32]
	mov edx, DWORD PTR [esp+24]
	cmp edx, 0
	je 214f
215:
	mov BYTE PTR [ecx], al
	add ecx, 1
	sub edx, 1
	jne 215b
214:
213:
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+4]
	mov edi, DWORD PTR [edi+8]
	lea esp, [esp+884]
	pxor xmm0, xmm0
	lea esp, [esp-1424]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1408], xmm0
	mov ecx, esp
	add ecx, 1408
216:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 216b
	mov ecx, 0
	lea esp, [esp+1424]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_chacha20_poly1305_open_to_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	lea esp, [esp-892]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+896]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+900]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+904]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+908]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+912]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+916]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+920]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+924]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+928]
	mov DWORD PTR [esp+36], eax
	mov eax, esp
	add eax, 44
	mov DWORD PTR [esp+40], eax
	mov ecx, DWORD PTR [esp+28]
	mov edx, DWORD PTR [esp+36]
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+28], edx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov edi, eax
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov eax, 1634760805
	mov DWORD PTR [edi+64], eax
	mov eax, 857760878
	mov DWORD PTR [edi+68], eax
	mov eax, 2036477234
	mov DWORD PTR [edi+72], eax
	mov eax, 1797285236
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [edi+80], eax
	mov eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+84], eax
	mov eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+88], eax
	mov eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+100], eax
	mov eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+104], eax
	mov eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+108], eax
	mov eax, 0
	mov DWORD PTR [edi+112], eax
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [edx+4]
	mov DWORD PTR [edi+120], eax
	mov eax, DWORD PTR [edx+8]
	mov DWORD PTR [edi+124], eax
	mov ecx, edi
	add ecx, 64
	mov edx, edi
	add edx, 128
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 20f
	push edx
	push ecx
	call {vg_chacha20_block}
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 128
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
	jmp 21f
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [edi+576], xmm0
	movdqu XMMWORD PTR [edi+592], xmm0
	movdqu XMMWORD PTR [edi+608], xmm0
	movdqu XMMWORD PTR [edi+624], xmm0
	movdqu XMMWORD PTR [edi+640], xmm0
	movdqu XMMWORD PTR [edi+656], xmm0
	movdqu XMMWORD PTR [edi+672], xmm0
	movdqu XMMWORD PTR [edi+688], xmm0
	movdqu XMMWORD PTR [edi+704], xmm0
	movdqu XMMWORD PTR [edi+720], xmm0
	movdqu XMMWORD PTR [edi+736], xmm0
	movdqu XMMWORD PTR [edi+752], xmm0
	movdqu XMMWORD PTR [edi+768], xmm0
	movdqu XMMWORD PTR [edi+784], xmm0
	movdqu XMMWORD PTR [edi+800], xmm0
	movdqu XMMWORD PTR [edi+816], xmm0
	mov eax, edi
	add eax, 64
	mov ecx, edi
	add ecx, 576
	mov edx, 256
	mov ebx, edi
	add ebx, 128
	mov esi, ecx
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 576
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
21:
	mov ebx, DWORD PTR [esp+12]
	mov esi, DWORD PTR [esp+16]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 22f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
23:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 23b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
22:
	mov ebx, DWORD PTR [esp+20]
	mov esi, DWORD PTR [esp+24]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 24f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
25:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 25b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
24:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+32], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+40], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov DWORD PTR [edi+44], eax
	mov eax, 1
	mov ecx, edi
	add ecx, 32
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 26f
	mov eax, 1
	mov DWORD PTR [edi+112], eax
	mov eax, edi
	add eax, 64
	mov ecx, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 128
	mov esi, DWORD PTR [esp+32]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	jmp 27f
26:
	mov esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 640
	cmp ecx, 16
	jb 28f
29:
	movdqu xmm4, XMMWORD PTR [esi]
	movdqu xmm5, XMMWORD PTR [ebx]
	pxor xmm4, xmm5
	movdqu XMMWORD PTR [edx], xmm4
	add esi, 16
	add edx, 16
	add ebx, 16
	sub ecx, 16
	cmp ecx, 16
	jae 29b
28:
	test ecx, ecx
	je 210f
211:
	movzx eax, BYTE PTR [esi]
	xor eax, DWORD PTR [ebx]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	add ebx, 1
	sub ecx, 1
	jne 211b
210:
27:
	mov ebx, edi
	add ebx, 576
	mov ecx, edi
	add ecx, 16
	mov eax, 0
	mov esi, edi
	add esi, 448
	push ebx
	push ecx
	push eax
	push eax
	push esi
	call {vg_poly1305_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+28]
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edx]
	mov ecx, DWORD PTR [edi+20]
	xor ecx, DWORD PTR [edx+4]
	or eax, ecx
	mov ecx, DWORD PTR [edi+24]
	xor ecx, DWORD PTR [edx+8]
	or eax, ecx
	mov ecx, DWORD PTR [edi+28]
	xor ecx, DWORD PTR [edx+12]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	cmp eax, 0
	je 212f
	jmp 213f
212:
	mov ecx, DWORD PTR [esp+32]
	mov edx, DWORD PTR [esp+24]
	cmp edx, 0
	je 214f
215:
	mov BYTE PTR [ecx], al
	add ecx, 1
	sub edx, 1
	jne 215b
214:
213:
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+4]
	mov edi, DWORD PTR [edi+8]
	lea esp, [esp+892]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-1432]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1408], xmm0
	mov DWORD PTR [esp+1424], ecx
	mov DWORD PTR [esp+1428], ecx
	mov ecx, esp
	add ecx, 1408
216:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 216b
	mov ecx, 0
	lea esp, [esp+1432]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_chacha20_poly1305_seal_gather_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	lea esp, [esp-48]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+36], ebx
	mov DWORD PTR [esp+40], esi
	mov DWORD PTR [esp+44], edi
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+24], eax
	mov esi, DWORD PTR [esp+68]
	mov ebx, DWORD PTR [esp+72]
	mov edx, DWORD PTR [esp+76]
	cmp ebx, 0
	je 20f
21:
	mov edi, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	shr ecx, 4
	cmp ecx, 0
	je 22f
23:
	movdqu xmm0, XMMWORD PTR [edi]
	movdqu XMMWORD PTR [edx], xmm0
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 23b
22:
	mov ecx, DWORD PTR [esi+4]
	shr ecx, 2
	and ecx, 3
	je 24f
25:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [edx], eax
	add edi, 4
	add edx, 4
	sub ecx, 1
	jne 25b
24:
	mov ecx, DWORD PTR [esi+4]
	and ecx, 3
	je 26f
27:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
	add esi, 8
	sub ebx, 1
	jne 21b
20:
	call {vg_chacha20_poly1305_seal_core_ssse3}
	mov ebx, DWORD PTR [esp+36]
	mov esi, DWORD PTR [esp+40]
	mov edi, DWORD PTR [esp+44]
	lea esp, [esp+48]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-1476]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+1472], ecx
	mov ecx, esp
	add ecx, 1472
28:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 28b
	mov ecx, 0
	lea esp, [esp+1476]
	mov eax, 0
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_chacha20_poly1305_seal:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	lea esp, [esp-884]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+888]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+892]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+896]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+900]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+904]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+908]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+912]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+20]
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov edi, eax
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov eax, 1634760805
	mov DWORD PTR [edi+64], eax
	mov eax, 857760878
	mov DWORD PTR [edi+68], eax
	mov eax, 2036477234
	mov DWORD PTR [edi+72], eax
	mov eax, 1797285236
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [edi+80], eax
	mov eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+84], eax
	mov eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+88], eax
	mov eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+100], eax
	mov eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+104], eax
	mov eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+108], eax
	mov eax, 0
	mov DWORD PTR [edi+112], eax
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [edx+4]
	mov DWORD PTR [edi+120], eax
	mov eax, DWORD PTR [edx+8]
	mov DWORD PTR [edi+124], eax
	mov ecx, edi
	add ecx, 64
	mov edx, edi
	add edx, 128
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 20f
	push edx
	push ecx
	call {vg_chacha20_block}
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 128
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
	jmp 21f
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [edi+576], xmm0
	movdqu XMMWORD PTR [edi+592], xmm0
	movdqu XMMWORD PTR [edi+608], xmm0
	movdqu XMMWORD PTR [edi+624], xmm0
	movdqu XMMWORD PTR [edi+640], xmm0
	movdqu XMMWORD PTR [edi+656], xmm0
	movdqu XMMWORD PTR [edi+672], xmm0
	movdqu XMMWORD PTR [edi+688], xmm0
	movdqu XMMWORD PTR [edi+704], xmm0
	movdqu XMMWORD PTR [edi+720], xmm0
	movdqu XMMWORD PTR [edi+736], xmm0
	movdqu XMMWORD PTR [edi+752], xmm0
	movdqu XMMWORD PTR [edi+768], xmm0
	movdqu XMMWORD PTR [edi+784], xmm0
	movdqu XMMWORD PTR [edi+800], xmm0
	movdqu XMMWORD PTR [edi+816], xmm0
	mov eax, edi
	add eax, 64
	mov ecx, edi
	add ecx, 576
	mov edx, 256
	mov ebx, edi
	add ebx, 128
	mov esi, ecx
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 576
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
21:
	mov ebx, DWORD PTR [esp+12]
	mov esi, DWORD PTR [esp+16]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 22f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
23:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 23b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
22:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+32], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+40], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov DWORD PTR [edi+44], eax
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 24f
	mov eax, 1
	mov DWORD PTR [edi+112], eax
	mov eax, edi
	add eax, 64
	mov ecx, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 128
	mov esi, DWORD PTR [esp+32]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor}
	pop eax
	pop eax
	pop eax
	pop eax
	jmp 25f
24:
	mov esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 640
	cmp ecx, 16
	jb 26f
27:
	movdqu xmm4, XMMWORD PTR [esi]
	movdqu xmm5, XMMWORD PTR [ebx]
	pxor xmm4, xmm5
	movdqu XMMWORD PTR [edx], xmm4
	add esi, 16
	add edx, 16
	add ebx, 16
	sub ecx, 16
	cmp ecx, 16
	jae 27b
26:
	test ecx, ecx
	je 28f
29:
	movzx eax, BYTE PTR [esi]
	xor eax, DWORD PTR [ebx]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	add ebx, 1
	sub ecx, 1
	jne 29b
28:
25:
	mov ebx, DWORD PTR [esp+20]
	mov esi, DWORD PTR [esp+24]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 210f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
211:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 211b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
210:
	mov eax, 1
	mov ecx, edi
	add ecx, 32
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov ebx, edi
	add ebx, 576
	mov ecx, DWORD PTR [esp+28]
	mov eax, 0
	mov esi, edi
	add esi, 448
	push ebx
	push ecx
	push eax
	push eax
	push esi
	call {vg_poly1305_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+4]
	mov edi, DWORD PTR [edi+8]
	lea esp, [esp+884]
	pxor xmm0, xmm0
	lea esp, [esp-1424]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1408], xmm0
	mov ecx, esp
	add ecx, 1408
212:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 212b
	mov ecx, 0
	lea esp, [esp+1424]
	mov eax, 0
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_chacha20_poly1305_open:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	lea esp, [esp-884]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+888]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+892]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+896]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+900]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+904]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+908]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+912]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+20]
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov edi, eax
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov eax, 1634760805
	mov DWORD PTR [edi+64], eax
	mov eax, 857760878
	mov DWORD PTR [edi+68], eax
	mov eax, 2036477234
	mov DWORD PTR [edi+72], eax
	mov eax, 1797285236
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [edi+80], eax
	mov eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+84], eax
	mov eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+88], eax
	mov eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+100], eax
	mov eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+104], eax
	mov eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+108], eax
	mov eax, 0
	mov DWORD PTR [edi+112], eax
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [edx+4]
	mov DWORD PTR [edi+120], eax
	mov eax, DWORD PTR [edx+8]
	mov DWORD PTR [edi+124], eax
	mov ecx, edi
	add ecx, 64
	mov edx, edi
	add edx, 128
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 20f
	push edx
	push ecx
	call {vg_chacha20_block}
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 128
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
	jmp 21f
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [edi+576], xmm0
	movdqu XMMWORD PTR [edi+592], xmm0
	movdqu XMMWORD PTR [edi+608], xmm0
	movdqu XMMWORD PTR [edi+624], xmm0
	movdqu XMMWORD PTR [edi+640], xmm0
	movdqu XMMWORD PTR [edi+656], xmm0
	movdqu XMMWORD PTR [edi+672], xmm0
	movdqu XMMWORD PTR [edi+688], xmm0
	movdqu XMMWORD PTR [edi+704], xmm0
	movdqu XMMWORD PTR [edi+720], xmm0
	movdqu XMMWORD PTR [edi+736], xmm0
	movdqu XMMWORD PTR [edi+752], xmm0
	movdqu XMMWORD PTR [edi+768], xmm0
	movdqu XMMWORD PTR [edi+784], xmm0
	movdqu XMMWORD PTR [edi+800], xmm0
	movdqu XMMWORD PTR [edi+816], xmm0
	mov eax, edi
	add eax, 64
	mov ecx, edi
	add ecx, 576
	mov edx, 256
	mov ebx, edi
	add ebx, 128
	mov esi, ecx
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 576
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
21:
	mov ebx, DWORD PTR [esp+12]
	mov esi, DWORD PTR [esp+16]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 22f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
23:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 23b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
22:
	mov ebx, DWORD PTR [esp+20]
	mov esi, DWORD PTR [esp+24]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 24f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
25:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 25b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
24:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+32], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+40], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov DWORD PTR [edi+44], eax
	mov eax, 1
	mov ecx, edi
	add ecx, 32
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 26f
	mov eax, 1
	mov DWORD PTR [edi+112], eax
	mov eax, edi
	add eax, 64
	mov ecx, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 128
	mov esi, DWORD PTR [esp+32]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor}
	pop eax
	pop eax
	pop eax
	pop eax
	jmp 27f
26:
	mov esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 640
	cmp ecx, 16
	jb 28f
29:
	movdqu xmm4, XMMWORD PTR [esi]
	movdqu xmm5, XMMWORD PTR [ebx]
	pxor xmm4, xmm5
	movdqu XMMWORD PTR [edx], xmm4
	add esi, 16
	add edx, 16
	add ebx, 16
	sub ecx, 16
	cmp ecx, 16
	jae 29b
28:
	test ecx, ecx
	je 210f
211:
	movzx eax, BYTE PTR [esi]
	xor eax, DWORD PTR [ebx]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	add ebx, 1
	sub ecx, 1
	jne 211b
210:
27:
	mov ebx, edi
	add ebx, 576
	mov ecx, edi
	add ecx, 16
	mov eax, 0
	mov esi, edi
	add esi, 448
	push ebx
	push ecx
	push eax
	push eax
	push esi
	call {vg_poly1305_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+28]
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edx]
	mov ecx, DWORD PTR [edi+20]
	xor ecx, DWORD PTR [edx+4]
	or eax, ecx
	mov ecx, DWORD PTR [edi+24]
	xor ecx, DWORD PTR [edx+8]
	or eax, ecx
	mov ecx, DWORD PTR [edi+28]
	xor ecx, DWORD PTR [edx+12]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	cmp eax, 0
	je 212f
	jmp 213f
212:
	mov ecx, DWORD PTR [esp+32]
	mov edx, DWORD PTR [esp+24]
	cmp edx, 0
	je 214f
215:
	mov BYTE PTR [ecx], al
	add ecx, 1
	sub edx, 1
	jne 215b
214:
213:
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+4]
	mov edi, DWORD PTR [edi+8]
	lea esp, [esp+884]
	pxor xmm0, xmm0
	lea esp, [esp-1424]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1408], xmm0
	mov ecx, esp
	add ecx, 1408
216:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 216b
	mov ecx, 0
	lea esp, [esp+1424]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_chacha20_poly1305_open_to:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	lea esp, [esp-892]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+896]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+900]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+904]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+908]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+912]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+916]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+920]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+924]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+928]
	mov DWORD PTR [esp+36], eax
	mov eax, esp
	add eax, 44
	mov DWORD PTR [esp+40], eax
	mov ecx, DWORD PTR [esp+28]
	mov edx, DWORD PTR [esp+36]
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+28], edx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov edi, eax
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov eax, 1634760805
	mov DWORD PTR [edi+64], eax
	mov eax, 857760878
	mov DWORD PTR [edi+68], eax
	mov eax, 2036477234
	mov DWORD PTR [edi+72], eax
	mov eax, 1797285236
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [edi+80], eax
	mov eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+84], eax
	mov eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+88], eax
	mov eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+92], eax
	mov eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+100], eax
	mov eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+104], eax
	mov eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+108], eax
	mov eax, 0
	mov DWORD PTR [edi+112], eax
	mov eax, DWORD PTR [edx]
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [edx+4]
	mov DWORD PTR [edi+120], eax
	mov eax, DWORD PTR [edx+8]
	mov DWORD PTR [edi+124], eax
	mov ecx, edi
	add ecx, 64
	mov edx, edi
	add edx, 128
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 20f
	push edx
	push ecx
	call {vg_chacha20_block}
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 128
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
	jmp 21f
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [edi+576], xmm0
	movdqu XMMWORD PTR [edi+592], xmm0
	movdqu XMMWORD PTR [edi+608], xmm0
	movdqu XMMWORD PTR [edi+624], xmm0
	movdqu XMMWORD PTR [edi+640], xmm0
	movdqu XMMWORD PTR [edi+656], xmm0
	movdqu XMMWORD PTR [edi+672], xmm0
	movdqu XMMWORD PTR [edi+688], xmm0
	movdqu XMMWORD PTR [edi+704], xmm0
	movdqu XMMWORD PTR [edi+720], xmm0
	movdqu XMMWORD PTR [edi+736], xmm0
	movdqu XMMWORD PTR [edi+752], xmm0
	movdqu XMMWORD PTR [edi+768], xmm0
	movdqu XMMWORD PTR [edi+784], xmm0
	movdqu XMMWORD PTR [edi+800], xmm0
	movdqu XMMWORD PTR [edi+816], xmm0
	mov eax, edi
	add eax, 64
	mov ecx, edi
	add ecx, 576
	mov edx, 256
	mov ebx, edi
	add ebx, 128
	mov esi, ecx
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, edi
	add ecx, 576
	mov edx, edi
	add edx, 448
	push ecx
	push edx
	call {vg_poly1305_init_core}
	pop eax
	pop eax
21:
	mov ebx, DWORD PTR [esp+12]
	mov esi, DWORD PTR [esp+16]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 22f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
23:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 23b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
22:
	mov ebx, DWORD PTR [esp+20]
	mov esi, DWORD PTR [esp+24]
	mov eax, esi
	shr eax, 4
	mov ecx, edi
	add ecx, 448
	push eax
	push ebx
	push ecx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov edx, esi
	and edx, 15
	je 24f
	sub esi, edx
	add esi, ebx
	mov eax, 0
	mov DWORD PTR [edi+48], eax
	mov DWORD PTR [edi+52], eax
	mov DWORD PTR [edi+56], eax
	mov DWORD PTR [edi+60], eax
	mov ecx, edi
	add ecx, 48
25:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ecx], al
	add esi, 1
	add ecx, 1
	sub edx, 1
	jne 25b
	mov eax, 1
	mov ecx, edi
	add ecx, 48
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
24:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+32], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+40], eax
	mov eax, 0
	mov DWORD PTR [edi+36], eax
	mov DWORD PTR [edi+44], eax
	mov eax, 1
	mov ecx, edi
	add ecx, 32
	mov edx, edi
	add edx, 448
	push eax
	push ecx
	push edx
	call {vg_poly1305_blocks}
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+24]
	sub eax, 1
	cmp eax, 192
	jb 26f
	mov eax, 1
	mov DWORD PTR [edi+112], eax
	mov eax, edi
	add eax, 64
	mov ecx, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 128
	mov esi, DWORD PTR [esp+32]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_chacha20_xor}
	pop eax
	pop eax
	pop eax
	pop eax
	jmp 27f
26:
	mov esi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+32]
	mov ecx, DWORD PTR [esp+24]
	mov ebx, edi
	add ebx, 640
	cmp ecx, 16
	jb 28f
29:
	movdqu xmm4, XMMWORD PTR [esi]
	movdqu xmm5, XMMWORD PTR [ebx]
	pxor xmm4, xmm5
	movdqu XMMWORD PTR [edx], xmm4
	add esi, 16
	add edx, 16
	add ebx, 16
	sub ecx, 16
	cmp ecx, 16
	jae 29b
28:
	test ecx, ecx
	je 210f
211:
	movzx eax, BYTE PTR [esi]
	xor eax, DWORD PTR [ebx]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	add ebx, 1
	sub ecx, 1
	jne 211b
210:
27:
	mov ebx, edi
	add ebx, 576
	mov ecx, edi
	add ecx, 16
	mov eax, 0
	mov esi, edi
	add esi, 448
	push ebx
	push ecx
	push eax
	push eax
	push esi
	call {vg_poly1305_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+28]
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edx]
	mov ecx, DWORD PTR [edi+20]
	xor ecx, DWORD PTR [edx+4]
	or eax, ecx
	mov ecx, DWORD PTR [edi+24]
	xor ecx, DWORD PTR [edx+8]
	or eax, ecx
	mov ecx, DWORD PTR [edi+28]
	xor ecx, DWORD PTR [edx+12]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	cmp eax, 0
	je 212f
	jmp 213f
212:
	mov ecx, DWORD PTR [esp+32]
	mov edx, DWORD PTR [esp+24]
	cmp edx, 0
	je 214f
215:
	mov BYTE PTR [ecx], al
	add ecx, 1
	sub edx, 1
	jne 215b
214:
213:
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+4]
	mov edi, DWORD PTR [edi+8]
	lea esp, [esp+892]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-1432]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1408], xmm0
	mov DWORD PTR [esp+1424], ecx
	mov DWORD PTR [esp+1428], ecx
	mov ecx, esp
	add ecx, 1408
216:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 216b
	mov ecx, 0
	lea esp, [esp+1432]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_chacha20_poly1305_seal_gather:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	lea esp, [esp-48]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+36], ebx
	mov DWORD PTR [esp+40], esi
	mov DWORD PTR [esp+44], edi
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+24], eax
	mov esi, DWORD PTR [esp+68]
	mov ebx, DWORD PTR [esp+72]
	mov edx, DWORD PTR [esp+76]
	cmp ebx, 0
	je 20f
21:
	mov edi, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	shr ecx, 4
	cmp ecx, 0
	je 22f
23:
	movdqu xmm0, XMMWORD PTR [edi]
	movdqu XMMWORD PTR [edx], xmm0
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 23b
22:
	mov ecx, DWORD PTR [esi+4]
	shr ecx, 2
	and ecx, 3
	je 24f
25:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [edx], eax
	add edi, 4
	add edx, 4
	sub ecx, 1
	jne 25b
24:
	mov ecx, DWORD PTR [esi+4]
	and ecx, 3
	je 26f
27:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
	add esi, 8
	sub ebx, 1
	jne 21b
20:
	call {vg_chacha20_poly1305_seal_core}
	mov ebx, DWORD PTR [esp+36]
	mov esi, DWORD PTR [esp+40]
	mov edi, DWORD PTR [esp+44]
	lea esp, [esp+48]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-1476]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+1472], ecx
	mov ecx, esp
	add ecx, 1472
28:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 28b
	mov ecx, 0
	lea esp, [esp+1476]
	mov eax, 0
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6
