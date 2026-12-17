// The functions of `src/internal/vg_sm4_ctr32.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_ctr32:
	lea esp, [esp-1496]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1500]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1504]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1508]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1512]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+1432], ebx
	mov DWORD PTR [eax+1436], esi
	mov DWORD PTR [eax+1440], edi
	mov DWORD PTR [eax+1444], ebp
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+1468], eax
	mov eax, 179
	mov edx, 0
	mov ecx, DWORD PTR [esp+4]
	push eax
	push edi
	push edx
	push ecx
	call {vg_sm4_prepare_keys}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+1448], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+1452], eax
	test eax, eax
	mov eax, DWORD PTR [edi+1452]
	cmp eax, 8
	jb 20f
21:
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+256], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+260], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+264], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+268], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+272], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+276], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+280], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+284], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+288], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+292], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+296], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+300], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+304], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+308], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+312], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+316], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+320], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+328], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+332], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+336], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+340], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+344], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+348], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+352], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+356], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+360], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+364], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+368], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+372], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+376], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+380], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, 179
	push eax
	push edi
	call {vg_sm4_crypt_prepared}
	pop eax
	pop eax
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebp
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+256]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+260]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+264]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+268]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+272]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+276]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+280]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+284]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [edi+288]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [edi+292]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [edi+296]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [edi+300]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [edi+304]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [edi+308]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [edi+312]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [edi+316]
	mov DWORD PTR [esi+60], eax
	mov eax, DWORD PTR [esi+64]
	xor eax, DWORD PTR [edi+320]
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [esi+68]
	xor eax, DWORD PTR [edi+324]
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+72]
	xor eax, DWORD PTR [edi+328]
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+76]
	xor eax, DWORD PTR [edi+332]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+80]
	xor eax, DWORD PTR [edi+336]
	mov DWORD PTR [esi+80], eax
	mov eax, DWORD PTR [esi+84]
	xor eax, DWORD PTR [edi+340]
	mov DWORD PTR [esi+84], eax
	mov eax, DWORD PTR [esi+88]
	xor eax, DWORD PTR [edi+344]
	mov DWORD PTR [esi+88], eax
	mov eax, DWORD PTR [esi+92]
	xor eax, DWORD PTR [edi+348]
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+96]
	xor eax, DWORD PTR [edi+352]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	xor eax, DWORD PTR [edi+356]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	xor eax, DWORD PTR [edi+360]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	xor eax, DWORD PTR [edi+364]
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [edi+368]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [edi+372]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [edi+376]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [edi+380]
	mov DWORD PTR [esi+124], eax
	add esi, 128
	sub ebp, 8
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebp
	cmp ebp, 8
	jae 21b
20:
	mov eax, DWORD PTR [edi+1452]
	cmp eax, 4
	jb 22f
23:
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+256], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+260], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+264], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+268], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+272], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+276], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+280], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+284], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+288], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+292], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+296], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+300], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+304], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+308], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+312], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+316], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, 179
	push eax
	push edi
	call {vg_sm4_crypt_prepared}
	pop eax
	pop eax
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebp
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+256]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+260]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+264]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+268]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+272]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+276]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+280]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+284]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [edi+288]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [edi+292]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [edi+296]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [edi+300]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [edi+304]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [edi+308]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [edi+312]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [edi+316]
	mov DWORD PTR [esi+60], eax
	add esi, 64
	sub ebp, 4
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebp
	cmp ebp, 4
	jae 23b
22:
	mov eax, DWORD PTR [edi+1452]
	cmp eax, 2
	jb 24f
25:
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+256], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+260], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+264], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+268], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+272], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+276], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+280], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+284], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, 179
	push eax
	push edi
	call {vg_sm4_crypt_prepared}
	pop eax
	pop eax
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebp
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+256]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+260]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+264]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+268]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+272]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+276]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+280]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+284]
	mov DWORD PTR [esi+28], eax
	add esi, 32
	sub ebp, 2
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebp
	cmp ebp, 2
	jae 25b
24:
	mov eax, DWORD PTR [edi+1452]
	test eax, eax
	je 26f
27:
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+256], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+260], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+264], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+268], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, 179
	push eax
	push edi
	call {vg_sm4_crypt_prepared}
	pop eax
	pop eax
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebp
	mov esi, DWORD PTR [edi+1448]
	mov ebp, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+256]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+260]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+264]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+268]
	mov DWORD PTR [esi+12], eax
	add esi, 16
	sub ebp, 1
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebp
	jne 27b
26:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [esi+12], eax
	mov ebx, DWORD PTR [edi+1432]
	mov esi, DWORD PTR [edi+1436]
	mov ebp, DWORD PTR [edi+1444]
	mov edi, DWORD PTR [edi+1440]
	pxor xmm0, xmm0
	mov ecx, 0
	mov ecx, esp
	add ecx, 1472
28:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx+24], xmm0
	movdqu XMMWORD PTR [ecx+40], xmm0
	movdqu XMMWORD PTR [ecx+56], xmm0
	movdqu XMMWORD PTR [ecx+72], xmm0
	cmp ecx, esp
	jne 28b
	mov ecx, 0
	lea esp, [esp+1496]
	ret
	.p2align 6
