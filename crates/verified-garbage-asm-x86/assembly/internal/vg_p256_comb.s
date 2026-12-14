// The functions of `src/internal/vg_p256_comb.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_comb:
	mov eax, 700759519
	mov DWORD PTR [edi+1344], eax
	mov eax, -660807838
	mov DWORD PTR [edi+1348], eax
	mov eax, 2021929104
	mov DWORD PTR [edi+1352], eax
	mov eax, -1393556019
	mov DWORD PTR [edi+1356], eax
	mov eax, -148820266
	mov DWORD PTR [edi+1360], eax
	mov eax, -442359637
	mov DWORD PTR [edi+1364], eax
	mov eax, 75974708
	mov DWORD PTR [edi+1368], eax
	mov eax, -600832483
	mov DWORD PTR [edi+1372], eax
	mov eax, 60611247
	mov DWORD PTR [edi+5136], eax
	mov eax, 205927741
	mov DWORD PTR [edi+5140], eax
	mov eax, 1491624315
	mov DWORD PTR [edi+5144], eax
	mov eax, 1125713234
	mov DWORD PTR [edi+5148], eax
	mov eax, 0
	mov DWORD PTR [edi+5152], eax
	mov eax, 0
	mov DWORD PTR [edi+5156], eax
	mov eax, -1
	mov DWORD PTR [edi+5160], eax
	mov eax, 0
	mov DWORD PTR [edi+5164], eax
	mov esi, 32
20:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+5136]
	mov ebx, esi
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, edi
	mov edx, eax
	and edx, 1
	mov BYTE PTR [ebx+3840], dl
	mov edx, eax
	shr edx, 1
	and edx, 1
	mov BYTE PTR [ebx+3841], dl
	mov edx, eax
	shr edx, 2
	and edx, 1
	mov BYTE PTR [ebx+3842], dl
	mov edx, eax
	shr edx, 3
	and edx, 1
	mov BYTE PTR [ebx+3843], dl
	mov edx, eax
	shr edx, 4
	and edx, 1
	mov BYTE PTR [ebx+3844], dl
	mov edx, eax
	shr edx, 5
	and edx, 1
	mov BYTE PTR [ebx+3845], dl
	mov edx, eax
	shr edx, 6
	and edx, 1
	mov BYTE PTR [ebx+3846], dl
	mov edx, eax
	shr edx, 7
	and edx, 1
	mov BYTE PTR [ebx+3847], dl
	test esi, esi
	jne 20b
	mov ecx, 0
	mov esi, 256
21:
	sub esi, 1
	mov ebx, 255
	sub ebx, esi
	add ebx, edi
	movzx eax, BYTE PTR [ebx+3840]
	movzx edx, BYTE PTR [ebx+4096]
	add eax, edx
	add eax, ecx
	mov ecx, eax
	shr ecx, 1
	and eax, 1
	mov BYTE PTR [ebx+3840], al
	test esi, esi
	jne 21b
	mov esi, 256
22:
	sub esi, 1
	mov ebx, 255
	sub ebx, esi
	add ebx, edi
	movzx eax, BYTE PTR [ebx+3840]
	movzx edx, BYTE PTR [ebx+4096]
	xor eax, edx
	and eax, ecx
	xor eax, edx
	mov BYTE PTR [ebx+3840], al
	test esi, esi
	jne 22b
	mov eax, -2117178025
	mov DWORD PTR [edi+5136], eax
	mov eax, -2044519778
	mov DWORD PTR [edi+5140], eax
	mov eax, 745812157
	mov DWORD PTR [edi+5144], eax
	mov eax, 562856617
	mov DWORD PTR [edi+5148], eax
	mov eax, 0
	mov DWORD PTR [edi+5152], eax
	mov eax, -2147483648
	mov DWORD PTR [edi+5156], eax
	mov eax, 2147483647
	mov DWORD PTR [edi+5160], eax
	mov eax, 0
	mov DWORD PTR [edi+5164], eax
	mov esi, 32
23:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+5136]
	mov ebx, esi
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, edi
	mov edx, eax
	and edx, 1
	mov BYTE PTR [ebx+4876], dl
	mov edx, eax
	shr edx, 1
	and edx, 1
	mov BYTE PTR [ebx+4877], dl
	mov edx, eax
	shr edx, 2
	and edx, 1
	mov BYTE PTR [ebx+4878], dl
	mov edx, eax
	shr edx, 3
	and edx, 1
	mov BYTE PTR [ebx+4879], dl
	mov edx, eax
	shr edx, 4
	and edx, 1
	mov BYTE PTR [ebx+4880], dl
	mov edx, eax
	shr edx, 5
	and edx, 1
	mov BYTE PTR [ebx+4881], dl
	mov edx, eax
	shr edx, 6
	and edx, 1
	mov BYTE PTR [ebx+4882], dl
	mov edx, eax
	shr edx, 7
	and edx, 1
	mov BYTE PTR [ebx+4883], dl
	test esi, esi
	jne 23b
	mov ecx, 0
	mov esi, 256
24:
	sub esi, 1
	mov ebx, 255
	sub ebx, esi
	add ebx, edi
	movzx eax, BYTE PTR [ebx+4876]
	movzx edx, BYTE PTR [ebx+3840]
	add eax, edx
	add eax, ecx
	mov ecx, eax
	shr ecx, 1
	and eax, 1
	mov BYTE PTR [ebx+4876], al
	test esi, esi
	jne 24b
	mov eax, 0
	mov BYTE PTR [edi+5132], al
	mov eax, DWORD PTR [edi+60]
	add eax, 73728
	mov DWORD PTR [edi+5196], eax
	mov esi, 0
	mov eax, esi
	and eax, 255
	mov ecx, 4
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	mov eax, 0
	add eax, eax
	movzx edx, BYTE PTR [ecx+5129]
	add eax, edx
	movzx edx, BYTE PTR [ecx+5131]
	sub edx, 1
	shr edx, 31
	xor eax, edx
	add eax, 1
	mov ebx, eax
	mov eax, esi
	mov ecx, 128
	mul ecx
	mov edx, DWORD PTR [edi+5196]
	add edx, eax
	call {vg_sel_s64_o0_c4_h2}
	movdqu XMMWORD PTR [edi+704], xmm0
	movdqu XMMWORD PTR [edi+720], xmm1
	movdqu XMMWORD PTR [edi+736], xmm2
	movdqu XMMWORD PTR [edi+752], xmm3
	mov eax, 1
	mov DWORD PTR [edi+768], eax
	mov eax, 0
	mov DWORD PTR [edi+772], eax
	mov eax, 0
	mov DWORD PTR [edi+776], eax
	mov eax, -1
	mov DWORD PTR [edi+780], eax
	mov eax, -1
	mov DWORD PTR [edi+784], eax
	mov eax, -1
	mov DWORD PTR [edi+788], eax
	mov eax, -2
	mov DWORD PTR [edi+792], eax
	mov eax, 0
	mov DWORD PTR [edi+796], eax
	mov ecx, ebx
	cmp ecx, 1
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+736]
	mov edx, DWORD PTR [edi+768]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+736], eax
	mov eax, DWORD PTR [edi+740]
	mov edx, DWORD PTR [edi+772]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+740], eax
	mov eax, DWORD PTR [edi+744]
	mov edx, DWORD PTR [edi+776]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+744], eax
	mov eax, DWORD PTR [edi+748]
	mov edx, DWORD PTR [edi+780]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+748], eax
	mov eax, DWORD PTR [edi+752]
	mov edx, DWORD PTR [edi+784]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+752], eax
	mov eax, DWORD PTR [edi+756]
	mov edx, DWORD PTR [edi+788]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+756], eax
	mov eax, DWORD PTR [edi+760]
	mov edx, DWORD PTR [edi+792]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+760], eax
	mov eax, DWORD PTR [edi+764]
	mov edx, DWORD PTR [edi+796]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+764], eax
	mov eax, DWORD PTR [edi+768]
	mov edx, DWORD PTR [edi+160]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+768], eax
	mov eax, DWORD PTR [edi+772]
	mov edx, DWORD PTR [edi+164]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+772], eax
	mov eax, DWORD PTR [edi+776]
	mov edx, DWORD PTR [edi+168]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+776], eax
	mov eax, DWORD PTR [edi+780]
	mov edx, DWORD PTR [edi+172]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+780], eax
	mov eax, DWORD PTR [edi+784]
	mov edx, DWORD PTR [edi+176]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+784], eax
	mov eax, DWORD PTR [edi+788]
	mov edx, DWORD PTR [edi+180]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+788], eax
	mov eax, DWORD PTR [edi+792]
	mov edx, DWORD PTR [edi+184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+792], eax
	mov eax, DWORD PTR [edi+796]
	mov edx, DWORD PTR [edi+188]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+796], eax
	mov eax, 736
	mov ecx, 160
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	mov ecx, 4
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	movzx eax, BYTE PTR [ecx+5131]
	sub eax, 1
	mov ecx, eax
	mov eax, DWORD PTR [edi+736]
	mov edx, DWORD PTR [edi+1024]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+736], eax
	mov eax, DWORD PTR [edi+740]
	mov edx, DWORD PTR [edi+1028]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+740], eax
	mov eax, DWORD PTR [edi+744]
	mov edx, DWORD PTR [edi+1032]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+744], eax
	mov eax, DWORD PTR [edi+748]
	mov edx, DWORD PTR [edi+1036]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+748], eax
	mov eax, DWORD PTR [edi+752]
	mov edx, DWORD PTR [edi+1040]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+752], eax
	mov eax, DWORD PTR [edi+756]
	mov edx, DWORD PTR [edi+1044]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+756], eax
	mov eax, DWORD PTR [edi+760]
	mov edx, DWORD PTR [edi+1048]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+760], eax
	mov eax, DWORD PTR [edi+764]
	mov edx, DWORD PTR [edi+1052]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+764], eax
	mov eax, DWORD PTR [edi+704]
	mov DWORD PTR [edi+512], eax
	mov eax, DWORD PTR [edi+708]
	mov DWORD PTR [edi+516], eax
	mov eax, DWORD PTR [edi+712]
	mov DWORD PTR [edi+520], eax
	mov eax, DWORD PTR [edi+716]
	mov DWORD PTR [edi+524], eax
	mov eax, DWORD PTR [edi+720]
	mov DWORD PTR [edi+528], eax
	mov eax, DWORD PTR [edi+724]
	mov DWORD PTR [edi+532], eax
	mov eax, DWORD PTR [edi+728]
	mov DWORD PTR [edi+536], eax
	mov eax, DWORD PTR [edi+732]
	mov DWORD PTR [edi+540], eax
	mov eax, DWORD PTR [edi+736]
	mov DWORD PTR [edi+544], eax
	mov eax, DWORD PTR [edi+740]
	mov DWORD PTR [edi+548], eax
	mov eax, DWORD PTR [edi+744]
	mov DWORD PTR [edi+552], eax
	mov eax, DWORD PTR [edi+748]
	mov DWORD PTR [edi+556], eax
	mov eax, DWORD PTR [edi+752]
	mov DWORD PTR [edi+560], eax
	mov eax, DWORD PTR [edi+756]
	mov DWORD PTR [edi+564], eax
	mov eax, DWORD PTR [edi+760]
	mov DWORD PTR [edi+568], eax
	mov eax, DWORD PTR [edi+764]
	mov DWORD PTR [edi+572], eax
	mov eax, DWORD PTR [edi+768]
	mov DWORD PTR [edi+576], eax
	mov eax, DWORD PTR [edi+772]
	mov DWORD PTR [edi+580], eax
	mov eax, DWORD PTR [edi+776]
	mov DWORD PTR [edi+584], eax
	mov eax, DWORD PTR [edi+780]
	mov DWORD PTR [edi+588], eax
	mov eax, DWORD PTR [edi+784]
	mov DWORD PTR [edi+592], eax
	mov eax, DWORD PTR [edi+788]
	mov DWORD PTR [edi+596], eax
	mov eax, DWORD PTR [edi+792]
	mov DWORD PTR [edi+600], eax
	mov eax, DWORD PTR [edi+796]
	mov DWORD PTR [edi+604], eax
	mov eax, 1
	mov DWORD PTR [edi+608], eax
	mov eax, 0
	mov DWORD PTR [edi+612], eax
	mov eax, 0
	mov DWORD PTR [edi+616], eax
	mov eax, -1
	mov DWORD PTR [edi+620], eax
	mov eax, -1
	mov DWORD PTR [edi+624], eax
	mov eax, -1
	mov DWORD PTR [edi+628], eax
	mov eax, -2
	mov DWORD PTR [edi+632], eax
	mov eax, 0
	mov DWORD PTR [edi+636], eax
	mov esi, 4194322
25:
	sub esi, 1
	mov eax, esi
	and eax, 255
	mov ecx, 14
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	mov eax, 0
	add eax, eax
	movzx edx, BYTE PTR [ecx+4886]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+4884]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+4882]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+4880]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+4878]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+4876]
	add eax, edx
	movzx edx, BYTE PTR [ecx+4888]
	sub edx, 1
	shr edx, 26
	xor eax, edx
	add eax, 1
	mov ebx, eax
	mov eax, esi
	mov ecx, 4096
	mul ecx
	mov edx, DWORD PTR [edi+60]
	add edx, eax
	call {vg_sel_s64_o0_c4_h64}
	movdqu XMMWORD PTR [edi+704], xmm0
	movdqu XMMWORD PTR [edi+720], xmm1
	movdqu XMMWORD PTR [edi+736], xmm2
	movdqu XMMWORD PTR [edi+752], xmm3
	mov eax, 1
	mov DWORD PTR [edi+768], eax
	mov eax, 0
	mov DWORD PTR [edi+772], eax
	mov eax, 0
	mov DWORD PTR [edi+776], eax
	mov eax, -1
	mov DWORD PTR [edi+780], eax
	mov eax, -1
	mov DWORD PTR [edi+784], eax
	mov eax, -1
	mov DWORD PTR [edi+788], eax
	mov eax, -2
	mov DWORD PTR [edi+792], eax
	mov eax, 0
	mov DWORD PTR [edi+796], eax
	mov ecx, ebx
	cmp ecx, 1
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+736]
	mov edx, DWORD PTR [edi+768]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+736], eax
	mov eax, DWORD PTR [edi+740]
	mov edx, DWORD PTR [edi+772]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+740], eax
	mov eax, DWORD PTR [edi+744]
	mov edx, DWORD PTR [edi+776]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+744], eax
	mov eax, DWORD PTR [edi+748]
	mov edx, DWORD PTR [edi+780]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+748], eax
	mov eax, DWORD PTR [edi+752]
	mov edx, DWORD PTR [edi+784]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+752], eax
	mov eax, DWORD PTR [edi+756]
	mov edx, DWORD PTR [edi+788]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+756], eax
	mov eax, DWORD PTR [edi+760]
	mov edx, DWORD PTR [edi+792]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+760], eax
	mov eax, DWORD PTR [edi+764]
	mov edx, DWORD PTR [edi+796]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+764], eax
	mov eax, DWORD PTR [edi+768]
	mov edx, DWORD PTR [edi+160]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+768], eax
	mov eax, DWORD PTR [edi+772]
	mov edx, DWORD PTR [edi+164]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+772], eax
	mov eax, DWORD PTR [edi+776]
	mov edx, DWORD PTR [edi+168]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+776], eax
	mov eax, DWORD PTR [edi+780]
	mov edx, DWORD PTR [edi+172]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+780], eax
	mov eax, DWORD PTR [edi+784]
	mov edx, DWORD PTR [edi+176]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+784], eax
	mov eax, DWORD PTR [edi+788]
	mov edx, DWORD PTR [edi+180]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+788], eax
	mov eax, DWORD PTR [edi+792]
	mov edx, DWORD PTR [edi+184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+792], eax
	mov eax, DWORD PTR [edi+796]
	mov edx, DWORD PTR [edi+188]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+796], eax
	mov eax, 736
	mov ecx, 160
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	mov ecx, 14
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	movzx eax, BYTE PTR [ecx+4888]
	sub eax, 1
	mov ecx, eax
	mov eax, DWORD PTR [edi+736]
	mov edx, DWORD PTR [edi+1024]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+736], eax
	mov eax, DWORD PTR [edi+740]
	mov edx, DWORD PTR [edi+1028]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+740], eax
	mov eax, DWORD PTR [edi+744]
	mov edx, DWORD PTR [edi+1032]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+744], eax
	mov eax, DWORD PTR [edi+748]
	mov edx, DWORD PTR [edi+1036]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+748], eax
	mov eax, DWORD PTR [edi+752]
	mov edx, DWORD PTR [edi+1040]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+752], eax
	mov eax, DWORD PTR [edi+756]
	mov edx, DWORD PTR [edi+1044]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+756], eax
	mov eax, DWORD PTR [edi+760]
	mov edx, DWORD PTR [edi+1048]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+760], eax
	mov eax, DWORD PTR [edi+764]
	mov edx, DWORD PTR [edi+1052]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+764], eax
	mov eax, 576
	mov ecx, 704
	mov edx, 800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 608
	mov ecx, 736
	mov edx, 832
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 512
	mov ecx, 800
	mov edx, 800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 544
	mov ecx, 832
	mov edx, 832
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 800
	mov ecx, 800
	mov edx, 864
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 864
	mov ecx, 800
	mov edx, 896
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 864
	mov ecx, 512
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 864
	mov ecx, 576
	mov edx, 576
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 608
	mov edx, 608
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 832
	mov ecx, 832
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 512
	mov ecx, 928
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 832
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 544
	mov edx, 896
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 928
	mov edx, 544
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	jne 25b
	mov eax, 544
	mov ecx, 544
	mov edx, 800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_add_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 800
	mov ecx, 800
	mov edx, 832
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 832
	mov ecx, 800
	mov edx, 960
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 544
	mov ecx, 960
	mov edx, 864
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 608
	mov ecx, 960
	mov edx, 608
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 832
	mov ecx, 512
	mov edx, 896
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 512
	mov ecx, 512
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 928
	mov edx, 800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_add_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 800
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_add_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 576
	mov ecx, 576
	mov edx, 800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 800
	mov ecx, 256
	mov edx, 800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 800
	mov ecx, 928
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_add_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 576
	mov ecx, 832
	mov edx, 576
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 928
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 512
	mov ecx, 896
	mov edx, 896
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 928
	mov edx, 896
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 864
	mov ecx, 896
	mov edx, 544
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, 0
	mov eax, esi
	and eax, 255
	mov ecx, 4
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	mov eax, 0
	add eax, eax
	movzx edx, BYTE PTR [ecx+5128]
	add eax, edx
	movzx edx, BYTE PTR [ecx+5130]
	sub edx, 1
	shr edx, 31
	xor eax, edx
	add eax, 1
	mov ebx, eax
	mov eax, esi
	mov ecx, 128
	mul ecx
	mov edx, DWORD PTR [edi+5196]
	add edx, eax
	call {vg_sel_s64_o0_c4_h2}
	movdqu XMMWORD PTR [edi+704], xmm0
	movdqu XMMWORD PTR [edi+720], xmm1
	movdqu XMMWORD PTR [edi+736], xmm2
	movdqu XMMWORD PTR [edi+752], xmm3
	mov eax, 1
	mov DWORD PTR [edi+768], eax
	mov eax, 0
	mov DWORD PTR [edi+772], eax
	mov eax, 0
	mov DWORD PTR [edi+776], eax
	mov eax, -1
	mov DWORD PTR [edi+780], eax
	mov eax, -1
	mov DWORD PTR [edi+784], eax
	mov eax, -1
	mov DWORD PTR [edi+788], eax
	mov eax, -2
	mov DWORD PTR [edi+792], eax
	mov eax, 0
	mov DWORD PTR [edi+796], eax
	mov ecx, ebx
	cmp ecx, 1
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+736]
	mov edx, DWORD PTR [edi+768]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+736], eax
	mov eax, DWORD PTR [edi+740]
	mov edx, DWORD PTR [edi+772]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+740], eax
	mov eax, DWORD PTR [edi+744]
	mov edx, DWORD PTR [edi+776]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+744], eax
	mov eax, DWORD PTR [edi+748]
	mov edx, DWORD PTR [edi+780]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+748], eax
	mov eax, DWORD PTR [edi+752]
	mov edx, DWORD PTR [edi+784]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+752], eax
	mov eax, DWORD PTR [edi+756]
	mov edx, DWORD PTR [edi+788]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+756], eax
	mov eax, DWORD PTR [edi+760]
	mov edx, DWORD PTR [edi+792]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+760], eax
	mov eax, DWORD PTR [edi+764]
	mov edx, DWORD PTR [edi+796]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+764], eax
	mov eax, DWORD PTR [edi+768]
	mov edx, DWORD PTR [edi+160]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+768], eax
	mov eax, DWORD PTR [edi+772]
	mov edx, DWORD PTR [edi+164]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+772], eax
	mov eax, DWORD PTR [edi+776]
	mov edx, DWORD PTR [edi+168]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+776], eax
	mov eax, DWORD PTR [edi+780]
	mov edx, DWORD PTR [edi+172]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+780], eax
	mov eax, DWORD PTR [edi+784]
	mov edx, DWORD PTR [edi+176]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+784], eax
	mov eax, DWORD PTR [edi+788]
	mov edx, DWORD PTR [edi+180]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+788], eax
	mov eax, DWORD PTR [edi+792]
	mov edx, DWORD PTR [edi+184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+792], eax
	mov eax, DWORD PTR [edi+796]
	mov edx, DWORD PTR [edi+188]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+796], eax
	mov eax, 736
	mov ecx, 160
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	mov ecx, 4
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	movzx eax, BYTE PTR [ecx+5130]
	sub eax, 1
	mov ecx, eax
	mov eax, DWORD PTR [edi+736]
	mov edx, DWORD PTR [edi+1024]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+736], eax
	mov eax, DWORD PTR [edi+740]
	mov edx, DWORD PTR [edi+1028]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+740], eax
	mov eax, DWORD PTR [edi+744]
	mov edx, DWORD PTR [edi+1032]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+744], eax
	mov eax, DWORD PTR [edi+748]
	mov edx, DWORD PTR [edi+1036]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+748], eax
	mov eax, DWORD PTR [edi+752]
	mov edx, DWORD PTR [edi+1040]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+752], eax
	mov eax, DWORD PTR [edi+756]
	mov edx, DWORD PTR [edi+1044]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+756], eax
	mov eax, DWORD PTR [edi+760]
	mov edx, DWORD PTR [edi+1048]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+760], eax
	mov eax, DWORD PTR [edi+764]
	mov edx, DWORD PTR [edi+1052]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+764], eax
	mov eax, 576
	mov ecx, 704
	mov edx, 800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 608
	mov ecx, 736
	mov edx, 832
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 512
	mov ecx, 800
	mov edx, 800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 544
	mov ecx, 832
	mov edx, 832
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 800
	mov ecx, 800
	mov edx, 864
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 864
	mov ecx, 800
	mov edx, 896
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 864
	mov ecx, 512
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 864
	mov ecx, 576
	mov edx, 576
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 608
	mov edx, 608
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 832
	mov ecx, 832
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 512
	mov ecx, 928
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 832
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 544
	mov edx, 896
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 928
	mov edx, 544
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, 18
26:
	sub esi, 1
	mov eax, esi
	and eax, 255
	mov ecx, 14
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	mov eax, 0
	add eax, eax
	movzx edx, BYTE PTR [ecx+4886]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+4884]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+4882]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+4880]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+4878]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+4876]
	add eax, edx
	movzx edx, BYTE PTR [ecx+4888]
	sub edx, 1
	shr edx, 26
	xor eax, edx
	add eax, 1
	mov ebx, eax
	mov eax, esi
	mov ecx, 4096
	mul ecx
	mov edx, DWORD PTR [edi+60]
	add edx, eax
	call {vg_sel_s64_o0_c4_h64}
	movdqu XMMWORD PTR [edi+704], xmm0
	movdqu XMMWORD PTR [edi+720], xmm1
	movdqu XMMWORD PTR [edi+736], xmm2
	movdqu XMMWORD PTR [edi+752], xmm3
	mov eax, 1
	mov DWORD PTR [edi+768], eax
	mov eax, 0
	mov DWORD PTR [edi+772], eax
	mov eax, 0
	mov DWORD PTR [edi+776], eax
	mov eax, -1
	mov DWORD PTR [edi+780], eax
	mov eax, -1
	mov DWORD PTR [edi+784], eax
	mov eax, -1
	mov DWORD PTR [edi+788], eax
	mov eax, -2
	mov DWORD PTR [edi+792], eax
	mov eax, 0
	mov DWORD PTR [edi+796], eax
	mov ecx, ebx
	cmp ecx, 1
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+736]
	mov edx, DWORD PTR [edi+768]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+736], eax
	mov eax, DWORD PTR [edi+740]
	mov edx, DWORD PTR [edi+772]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+740], eax
	mov eax, DWORD PTR [edi+744]
	mov edx, DWORD PTR [edi+776]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+744], eax
	mov eax, DWORD PTR [edi+748]
	mov edx, DWORD PTR [edi+780]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+748], eax
	mov eax, DWORD PTR [edi+752]
	mov edx, DWORD PTR [edi+784]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+752], eax
	mov eax, DWORD PTR [edi+756]
	mov edx, DWORD PTR [edi+788]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+756], eax
	mov eax, DWORD PTR [edi+760]
	mov edx, DWORD PTR [edi+792]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+760], eax
	mov eax, DWORD PTR [edi+764]
	mov edx, DWORD PTR [edi+796]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+764], eax
	mov eax, DWORD PTR [edi+768]
	mov edx, DWORD PTR [edi+160]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+768], eax
	mov eax, DWORD PTR [edi+772]
	mov edx, DWORD PTR [edi+164]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+772], eax
	mov eax, DWORD PTR [edi+776]
	mov edx, DWORD PTR [edi+168]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+776], eax
	mov eax, DWORD PTR [edi+780]
	mov edx, DWORD PTR [edi+172]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+780], eax
	mov eax, DWORD PTR [edi+784]
	mov edx, DWORD PTR [edi+176]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+784], eax
	mov eax, DWORD PTR [edi+788]
	mov edx, DWORD PTR [edi+180]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+788], eax
	mov eax, DWORD PTR [edi+792]
	mov edx, DWORD PTR [edi+184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+792], eax
	mov eax, DWORD PTR [edi+796]
	mov edx, DWORD PTR [edi+188]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+796], eax
	mov eax, 736
	mov ecx, 160
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	mov ecx, 14
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	movzx eax, BYTE PTR [ecx+4888]
	sub eax, 1
	mov ecx, eax
	mov eax, DWORD PTR [edi+736]
	mov edx, DWORD PTR [edi+1024]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+736], eax
	mov eax, DWORD PTR [edi+740]
	mov edx, DWORD PTR [edi+1028]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+740], eax
	mov eax, DWORD PTR [edi+744]
	mov edx, DWORD PTR [edi+1032]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+744], eax
	mov eax, DWORD PTR [edi+748]
	mov edx, DWORD PTR [edi+1036]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+748], eax
	mov eax, DWORD PTR [edi+752]
	mov edx, DWORD PTR [edi+1040]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+752], eax
	mov eax, DWORD PTR [edi+756]
	mov edx, DWORD PTR [edi+1044]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+756], eax
	mov eax, DWORD PTR [edi+760]
	mov edx, DWORD PTR [edi+1048]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+760], eax
	mov eax, DWORD PTR [edi+764]
	mov edx, DWORD PTR [edi+1052]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+764], eax
	mov eax, 576
	mov ecx, 704
	mov edx, 800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 608
	mov ecx, 736
	mov edx, 832
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 512
	mov ecx, 800
	mov edx, 800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 544
	mov ecx, 832
	mov edx, 832
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 800
	mov ecx, 800
	mov edx, 864
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 864
	mov ecx, 800
	mov edx, 896
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 864
	mov ecx, 512
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 864
	mov ecx, 576
	mov edx, 576
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 608
	mov edx, 608
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 832
	mov ecx, 832
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 512
	mov ecx, 928
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 928
	mov ecx, 832
	mov edx, 928
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 544
	mov edx, 896
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 896
	mov ecx, 928
	mov edx, 544
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	jne 26b
	mov eax, 608
	mov ecx, 512
	mov edx, 512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 576
	mov ecx, 544
	mov edx, 544
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 608
	mov ecx, 576
	mov edx, 576
	push eax
	push ecx
	push edx
	push edi
	call {vg_p256_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [edi+576]
	or eax, DWORD PTR [edi+580]
	or eax, DWORD PTR [edi+584]
	or eax, DWORD PTR [edi+588]
	or eax, DWORD PTR [edi+592]
	or eax, DWORD PTR [edi+596]
	or eax, DWORD PTR [edi+600]
	or eax, DWORD PTR [edi+604]
	mov ecx, 0
	sub ecx, eax
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+544]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+544], eax
	mov eax, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+548]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+548], eax
	mov eax, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+552]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+552], eax
	mov eax, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+556]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+556], eax
	mov eax, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+560]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+560], eax
	mov eax, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+564]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+564], eax
	mov eax, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+568]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+568], eax
	mov eax, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+572]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+572], eax
	xor ecx, -1
	mov eax, 1
	and eax, ecx
	or eax, DWORD PTR [edi+544]
	mov DWORD PTR [edi+544], eax
	mov eax, 0
	and eax, ecx
	or eax, DWORD PTR [edi+548]
	mov DWORD PTR [edi+548], eax
	mov eax, 0
	and eax, ecx
	or eax, DWORD PTR [edi+552]
	mov DWORD PTR [edi+552], eax
	mov eax, -1
	and eax, ecx
	or eax, DWORD PTR [edi+556]
	mov DWORD PTR [edi+556], eax
	mov eax, -1
	and eax, ecx
	or eax, DWORD PTR [edi+560]
	mov DWORD PTR [edi+560], eax
	mov eax, -1
	and eax, ecx
	or eax, DWORD PTR [edi+564]
	mov DWORD PTR [edi+564], eax
	mov eax, -2
	and eax, ecx
	or eax, DWORD PTR [edi+568]
	mov DWORD PTR [edi+568], eax
	mov eax, 0
	and eax, ecx
	or eax, DWORD PTR [edi+572]
	mov DWORD PTR [edi+572], eax
	mov eax, 0
	mov edx, DWORD PTR [edi+4876]
	xor edx, 256
	or eax, edx
	mov edx, DWORD PTR [edi+4880]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+4884]
	xor edx, 16777216
	or eax, edx
	mov edx, DWORD PTR [edi+4888]
	xor edx, 65793
	or eax, edx
	mov edx, DWORD PTR [edi+4892]
	xor edx, 16843008
	or eax, edx
	mov edx, DWORD PTR [edi+4896]
	xor edx, 16842752
	or eax, edx
	mov edx, DWORD PTR [edi+4900]
	xor edx, 1
	or eax, edx
	mov edx, DWORD PTR [edi+4904]
	xor edx, 16777216
	or eax, edx
	mov edx, DWORD PTR [edi+4908]
	xor edx, 16843008
	or eax, edx
	mov edx, DWORD PTR [edi+4912]
	xor edx, 16777217
	or eax, edx
	mov edx, DWORD PTR [edi+4916]
	xor edx, 16777472
	or eax, edx
	mov edx, DWORD PTR [edi+4920]
	xor edx, 1
	or eax, edx
	mov edx, DWORD PTR [edi+4924]
	xor edx, 257
	or eax, edx
	mov edx, DWORD PTR [edi+4928]
	xor edx, 256
	or eax, edx
	mov edx, DWORD PTR [edi+4932]
	xor edx, 65792
	or eax, edx
	mov edx, DWORD PTR [edi+4936]
	xor edx, 16777216
	or eax, edx
	mov edx, DWORD PTR [edi+4940]
	xor edx, 16842753
	or eax, edx
	mov edx, DWORD PTR [edi+4944]
	xor edx, 16777473
	or eax, edx
	mov edx, DWORD PTR [edi+4948]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+4952]
	xor edx, 257
	or eax, edx
	mov edx, DWORD PTR [edi+4956]
	xor edx, 65536
	or eax, edx
	mov edx, DWORD PTR [edi+4960]
	xor edx, 65793
	or eax, edx
	mov edx, DWORD PTR [edi+4964]
	xor edx, 16842752
	or eax, edx
	mov edx, DWORD PTR [edi+4968]
	xor edx, 256
	or eax, edx
	mov edx, DWORD PTR [edi+4972]
	xor edx, 16777217
	or eax, edx
	mov edx, DWORD PTR [edi+4976]
	xor edx, 16777472
	or eax, edx
	mov edx, DWORD PTR [edi+4980]
	xor edx, 256
	or eax, edx
	mov edx, DWORD PTR [edi+4984]
	xor edx, 16777216
	or eax, edx
	mov edx, DWORD PTR [edi+4988]
	xor edx, 16842752
	or eax, edx
	mov edx, DWORD PTR [edi+4992]
	xor edx, 16777216
	or eax, edx
	mov edx, DWORD PTR [edi+4996]
	xor edx, 1
	or eax, edx
	mov edx, DWORD PTR [edi+5000]
	xor edx, 256
	or eax, edx
	mov edx, DWORD PTR [edi+5004]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5008]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5012]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5016]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5020]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5024]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5028]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5032]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5036]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5040]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5044]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5048]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5052]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5056]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5060]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5064]
	xor edx, 16777216
	or eax, edx
	mov edx, DWORD PTR [edi+5068]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5072]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5076]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5080]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5084]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5088]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5092]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5096]
	xor edx, 65793
	or eax, edx
	mov edx, DWORD PTR [edi+5100]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5104]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5108]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5112]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5116]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5120]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5124]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5128]
	xor edx, 0
	or eax, edx
	mov ecx, 0
	sub ecx, eax
	sbb ecx, ecx
	xor ecx, -1
	mov eax, -1192390440
	mov DWORD PTR [edi+608], eax
	mov eax, -1670737037
	mov DWORD PTR [edi+612], eax
	mov eax, 1685687405
	mov DWORD PTR [edi+616], eax
	mov eax, 1339854756
	mov DWORD PTR [edi+620], eax
	mov eax, -1685202448
	mov DWORD PTR [edi+624], eax
	mov eax, -1982730972
	mov DWORD PTR [edi+628], eax
	mov eax, -360740321
	mov DWORD PTR [edi+632], eax
	mov eax, -610218148
	mov DWORD PTR [edi+636], eax
	mov eax, 71866456
	mov DWORD PTR [edi+640], eax
	mov eax, 1305051693
	mov DWORD PTR [edi+644], eax
	mov eax, 245986726
	mov DWORD PTR [edi+648], eax
	mov eax, -355428313
	mov DWORD PTR [edi+652], eax
	mov eax, 247258732
	mov DWORD PTR [edi+656], eax
	mov eax, -2080032362
	mov DWORD PTR [edi+660], eax
	mov eax, 655761009
	mov DWORD PTR [edi+664], eax
	mov eax, -149909904
	mov DWORD PTR [edi+668], eax
	mov eax, 1
	mov DWORD PTR [edi+672], eax
	mov eax, 0
	mov DWORD PTR [edi+676], eax
	mov eax, 0
	mov DWORD PTR [edi+680], eax
	mov eax, -1
	mov DWORD PTR [edi+684], eax
	mov eax, -1
	mov DWORD PTR [edi+688], eax
	mov eax, -1
	mov DWORD PTR [edi+692], eax
	mov eax, -2
	mov DWORD PTR [edi+696], eax
	mov eax, 0
	mov DWORD PTR [edi+700], eax
	mov eax, DWORD PTR [edi+512]
	mov edx, DWORD PTR [edi+608]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+512], eax
	mov eax, DWORD PTR [edi+516]
	mov edx, DWORD PTR [edi+612]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+516], eax
	mov eax, DWORD PTR [edi+520]
	mov edx, DWORD PTR [edi+616]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+520], eax
	mov eax, DWORD PTR [edi+524]
	mov edx, DWORD PTR [edi+620]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+524], eax
	mov eax, DWORD PTR [edi+528]
	mov edx, DWORD PTR [edi+624]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+528], eax
	mov eax, DWORD PTR [edi+532]
	mov edx, DWORD PTR [edi+628]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+532], eax
	mov eax, DWORD PTR [edi+536]
	mov edx, DWORD PTR [edi+632]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+536], eax
	mov eax, DWORD PTR [edi+540]
	mov edx, DWORD PTR [edi+636]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+540], eax
	mov eax, DWORD PTR [edi+544]
	mov edx, DWORD PTR [edi+640]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+544], eax
	mov eax, DWORD PTR [edi+548]
	mov edx, DWORD PTR [edi+644]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+548], eax
	mov eax, DWORD PTR [edi+552]
	mov edx, DWORD PTR [edi+648]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+552], eax
	mov eax, DWORD PTR [edi+556]
	mov edx, DWORD PTR [edi+652]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+556], eax
	mov eax, DWORD PTR [edi+560]
	mov edx, DWORD PTR [edi+656]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+560], eax
	mov eax, DWORD PTR [edi+564]
	mov edx, DWORD PTR [edi+660]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+564], eax
	mov eax, DWORD PTR [edi+568]
	mov edx, DWORD PTR [edi+664]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+568], eax
	mov eax, DWORD PTR [edi+572]
	mov edx, DWORD PTR [edi+668]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+572], eax
	mov eax, DWORD PTR [edi+576]
	mov edx, DWORD PTR [edi+672]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+576], eax
	mov eax, DWORD PTR [edi+580]
	mov edx, DWORD PTR [edi+676]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+580], eax
	mov eax, DWORD PTR [edi+584]
	mov edx, DWORD PTR [edi+680]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+584], eax
	mov eax, DWORD PTR [edi+588]
	mov edx, DWORD PTR [edi+684]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+588], eax
	mov eax, DWORD PTR [edi+592]
	mov edx, DWORD PTR [edi+688]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+592], eax
	mov eax, DWORD PTR [edi+596]
	mov edx, DWORD PTR [edi+692]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+596], eax
	mov eax, DWORD PTR [edi+600]
	mov edx, DWORD PTR [edi+696]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+600], eax
	mov eax, DWORD PTR [edi+604]
	mov edx, DWORD PTR [edi+700]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+604], eax
	mov eax, 0
	mov edx, DWORD PTR [edi+4876]
	xor edx, 16842753
	or eax, edx
	mov edx, DWORD PTR [edi+4880]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+4884]
	xor edx, 65793
	or eax, edx
	mov edx, DWORD PTR [edi+4888]
	xor edx, 16777216
	or eax, edx
	mov edx, DWORD PTR [edi+4892]
	xor edx, 1
	or eax, edx
	mov edx, DWORD PTR [edi+4896]
	xor edx, 257
	or eax, edx
	mov edx, DWORD PTR [edi+4900]
	xor edx, 16843008
	or eax, edx
	mov edx, DWORD PTR [edi+4904]
	xor edx, 65793
	or eax, edx
	mov edx, DWORD PTR [edi+4908]
	xor edx, 1
	or eax, edx
	mov edx, DWORD PTR [edi+4912]
	xor edx, 65792
	or eax, edx
	mov edx, DWORD PTR [edi+4916]
	xor edx, 65537
	or eax, edx
	mov edx, DWORD PTR [edi+4920]
	xor edx, 16843008
	or eax, edx
	mov edx, DWORD PTR [edi+4924]
	xor edx, 16842752
	or eax, edx
	mov edx, DWORD PTR [edi+4928]
	xor edx, 16842753
	or eax, edx
	mov edx, DWORD PTR [edi+4932]
	xor edx, 16777217
	or eax, edx
	mov edx, DWORD PTR [edi+4936]
	xor edx, 65793
	or eax, edx
	mov edx, DWORD PTR [edi+4940]
	xor edx, 256
	or eax, edx
	mov edx, DWORD PTR [edi+4944]
	xor edx, 65536
	or eax, edx
	mov edx, DWORD PTR [edi+4948]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+4952]
	xor edx, 16842752
	or eax, edx
	mov edx, DWORD PTR [edi+4956]
	xor edx, 16777473
	or eax, edx
	mov edx, DWORD PTR [edi+4960]
	xor edx, 16777216
	or eax, edx
	mov edx, DWORD PTR [edi+4964]
	xor edx, 257
	or eax, edx
	mov edx, DWORD PTR [edi+4968]
	xor edx, 16842753
	or eax, edx
	mov edx, DWORD PTR [edi+4972]
	xor edx, 65792
	or eax, edx
	mov edx, DWORD PTR [edi+4976]
	xor edx, 65537
	or eax, edx
	mov edx, DWORD PTR [edi+4980]
	xor edx, 16842753
	or eax, edx
	mov edx, DWORD PTR [edi+4984]
	xor edx, 65793
	or eax, edx
	mov edx, DWORD PTR [edi+4988]
	xor edx, 257
	or eax, edx
	mov edx, DWORD PTR [edi+4992]
	xor edx, 65793
	or eax, edx
	mov edx, DWORD PTR [edi+4996]
	xor edx, 16843008
	or eax, edx
	mov edx, DWORD PTR [edi+5000]
	xor edx, 16842753
	or eax, edx
	mov edx, DWORD PTR [edi+5004]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5008]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5012]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5016]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5020]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5024]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5028]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5032]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5036]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5040]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5044]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5048]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5052]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5056]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5060]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5064]
	xor edx, 65793
	or eax, edx
	mov edx, DWORD PTR [edi+5068]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5072]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5076]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5080]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5084]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5088]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5092]
	xor edx, 0
	or eax, edx
	mov edx, DWORD PTR [edi+5096]
	xor edx, 16777216
	or eax, edx
	mov edx, DWORD PTR [edi+5100]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5104]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5108]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5112]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5116]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5120]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5124]
	xor edx, 16843009
	or eax, edx
	mov edx, DWORD PTR [edi+5128]
	xor edx, 16843009
	or eax, edx
	mov ecx, 0
	sub ecx, eax
	sbb ecx, ecx
	xor ecx, -1
	mov eax, -71866457
	mov DWORD PTR [edi+640], eax
	mov eax, -1305051694
	mov DWORD PTR [edi+644], eax
	mov eax, -245986727
	mov DWORD PTR [edi+648], eax
	mov eax, 355428313
	mov DWORD PTR [edi+652], eax
	mov eax, -247258733
	mov DWORD PTR [edi+656], eax
	mov eax, 2080032361
	mov DWORD PTR [edi+660], eax
	mov eax, -655761009
	mov DWORD PTR [edi+664], eax
	mov eax, 149909902
	mov DWORD PTR [edi+668], eax
	mov eax, DWORD PTR [edi+512]
	mov edx, DWORD PTR [edi+608]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+512], eax
	mov eax, DWORD PTR [edi+516]
	mov edx, DWORD PTR [edi+612]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+516], eax
	mov eax, DWORD PTR [edi+520]
	mov edx, DWORD PTR [edi+616]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+520], eax
	mov eax, DWORD PTR [edi+524]
	mov edx, DWORD PTR [edi+620]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+524], eax
	mov eax, DWORD PTR [edi+528]
	mov edx, DWORD PTR [edi+624]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+528], eax
	mov eax, DWORD PTR [edi+532]
	mov edx, DWORD PTR [edi+628]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+532], eax
	mov eax, DWORD PTR [edi+536]
	mov edx, DWORD PTR [edi+632]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+536], eax
	mov eax, DWORD PTR [edi+540]
	mov edx, DWORD PTR [edi+636]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+540], eax
	mov eax, DWORD PTR [edi+544]
	mov edx, DWORD PTR [edi+640]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+544], eax
	mov eax, DWORD PTR [edi+548]
	mov edx, DWORD PTR [edi+644]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+548], eax
	mov eax, DWORD PTR [edi+552]
	mov edx, DWORD PTR [edi+648]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+552], eax
	mov eax, DWORD PTR [edi+556]
	mov edx, DWORD PTR [edi+652]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+556], eax
	mov eax, DWORD PTR [edi+560]
	mov edx, DWORD PTR [edi+656]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+560], eax
	mov eax, DWORD PTR [edi+564]
	mov edx, DWORD PTR [edi+660]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+564], eax
	mov eax, DWORD PTR [edi+568]
	mov edx, DWORD PTR [edi+664]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+568], eax
	mov eax, DWORD PTR [edi+572]
	mov edx, DWORD PTR [edi+668]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+572], eax
	mov eax, DWORD PTR [edi+576]
	mov edx, DWORD PTR [edi+672]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+576], eax
	mov eax, DWORD PTR [edi+580]
	mov edx, DWORD PTR [edi+676]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+580], eax
	mov eax, DWORD PTR [edi+584]
	mov edx, DWORD PTR [edi+680]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+584], eax
	mov eax, DWORD PTR [edi+588]
	mov edx, DWORD PTR [edi+684]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+588], eax
	mov eax, DWORD PTR [edi+592]
	mov edx, DWORD PTR [edi+688]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+592], eax
	mov eax, DWORD PTR [edi+596]
	mov edx, DWORD PTR [edi+692]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+596], eax
	mov eax, DWORD PTR [edi+600]
	mov edx, DWORD PTR [edi+696]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+600], eax
	mov eax, DWORD PTR [edi+604]
	mov edx, DWORD PTR [edi+700]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+604], eax
	ret
	.p2align 6
