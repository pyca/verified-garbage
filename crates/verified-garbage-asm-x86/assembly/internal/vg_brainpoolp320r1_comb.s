// The functions of `src/internal/vg_brainpoolp320r1_comb.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_comb:
	mov eax, 1550791936
	mov DWORD PTR [edi+1664], eax
	mov eax, 1642259846
	mov DWORD PTR [edi+1668], eax
	mov eax, 1885706431
	mov DWORD PTR [edi+1672], eax
	mov eax, -1626685503
	mov DWORD PTR [edi+1676], eax
	mov eax, -718237428
	mov DWORD PTR [edi+1680], eax
	mov eax, 1441072705
	mov DWORD PTR [edi+1684], eax
	mov eax, -1009565093
	mov DWORD PTR [edi+1688], eax
	mov eax, -235477864
	mov DWORD PTR [edi+1692], eax
	mov eax, 253778633
	mov DWORD PTR [edi+1696], eax
	mov eax, 317161758
	mov DWORD PTR [edi+1700], eax
	mov eax, -1153798929
	mov DWORD PTR [edi+5392], eax
	mov eax, 2037295780
	mov DWORD PTR [edi+5396], eax
	mov eax, 293185302
	mov DWORD PTR [edi+5400], eax
	mov eax, -759705288
	mov DWORD PTR [edi+5404], eax
	mov eax, 1232137564
	mov DWORD PTR [edi+5408], eax
	mov eax, 108015706
	mov DWORD PTR [edi+5412], eax
	mov eax, 771628954
	mov DWORD PTR [edi+5416], eax
	mov eax, 516130721
	mov DWORD PTR [edi+5420], eax
	mov eax, -918310840
	mov DWORD PTR [edi+5424], eax
	mov eax, 748796127
	mov DWORD PTR [edi+5428], eax
	mov esi, 40
20:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+5392]
	mov ebx, esi
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, edi
	mov edx, eax
	and edx, 1
	mov BYTE PTR [ebx+3776], dl
	mov edx, eax
	shr edx, 1
	and edx, 1
	mov BYTE PTR [ebx+3777], dl
	mov edx, eax
	shr edx, 2
	and edx, 1
	mov BYTE PTR [ebx+3778], dl
	mov edx, eax
	shr edx, 3
	and edx, 1
	mov BYTE PTR [ebx+3779], dl
	mov edx, eax
	shr edx, 4
	and edx, 1
	mov BYTE PTR [ebx+3780], dl
	mov edx, eax
	shr edx, 5
	and edx, 1
	mov BYTE PTR [ebx+3781], dl
	mov edx, eax
	shr edx, 6
	and edx, 1
	mov BYTE PTR [ebx+3782], dl
	mov edx, eax
	shr edx, 7
	and edx, 1
	mov BYTE PTR [ebx+3783], dl
	test esi, esi
	jne 20b
	mov ecx, 0
	mov esi, 320
21:
	sub esi, 1
	mov ebx, 319
	sub ebx, esi
	add ebx, edi
	movzx eax, BYTE PTR [ebx+3776]
	movzx edx, BYTE PTR [ebx+4096]
	add eax, edx
	add eax, ecx
	mov ecx, eax
	shr ecx, 1
	and eax, 1
	mov BYTE PTR [ebx+3776], al
	test esi, esi
	jne 21b
	mov esi, 320
22:
	sub esi, 1
	mov ebx, 319
	sub ebx, esi
	add ebx, edi
	movzx eax, BYTE PTR [ebx+3776]
	movzx edx, BYTE PTR [ebx+4096]
	xor eax, edx
	and eax, ecx
	xor eax, edx
	mov BYTE PTR [ebx+3776], al
	test esi, esi
	jne 22b
	mov eax, 1570584183
	mov DWORD PTR [edi+5392], eax
	mov eax, 1018647890
	mov DWORD PTR [edi+5396], eax
	mov eax, 146592651
	mov DWORD PTR [edi+5400], eax
	mov eax, 1767631004
	mov DWORD PTR [edi+5404], eax
	mov eax, 616068782
	mov DWORD PTR [edi+5408], eax
	mov eax, 54007853
	mov DWORD PTR [edi+5412], eax
	mov eax, -1761669171
	mov DWORD PTR [edi+5416], eax
	mov eax, 258065360
	mov DWORD PTR [edi+5420], eax
	mov eax, -459155420
	mov DWORD PTR [edi+5424], eax
	mov eax, 374398063
	mov DWORD PTR [edi+5428], eax
	mov esi, 40
23:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+5392]
	mov ebx, esi
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, edi
	mov edx, eax
	and edx, 1
	mov BYTE PTR [ebx+5068], dl
	mov edx, eax
	shr edx, 1
	and edx, 1
	mov BYTE PTR [ebx+5069], dl
	mov edx, eax
	shr edx, 2
	and edx, 1
	mov BYTE PTR [ebx+5070], dl
	mov edx, eax
	shr edx, 3
	and edx, 1
	mov BYTE PTR [ebx+5071], dl
	mov edx, eax
	shr edx, 4
	and edx, 1
	mov BYTE PTR [ebx+5072], dl
	mov edx, eax
	shr edx, 5
	and edx, 1
	mov BYTE PTR [ebx+5073], dl
	mov edx, eax
	shr edx, 6
	and edx, 1
	mov BYTE PTR [ebx+5074], dl
	mov edx, eax
	shr edx, 7
	and edx, 1
	mov BYTE PTR [ebx+5075], dl
	test esi, esi
	jne 23b
	mov ecx, 0
	mov esi, 320
24:
	sub esi, 1
	mov ebx, 319
	sub ebx, esi
	add ebx, edi
	movzx eax, BYTE PTR [ebx+5068]
	movzx edx, BYTE PTR [ebx+3776]
	add eax, edx
	add eax, ecx
	mov ecx, eax
	shr ecx, 1
	and eax, 1
	mov BYTE PTR [ebx+5068], al
	test esi, esi
	jne 24b
	mov eax, 0
	mov BYTE PTR [edi+5388], al
	mov eax, DWORD PTR [edi+60]
	add eax, 66560
	mov DWORD PTR [edi+5452], eax
	mov esi, 0
	mov eax, esi
	and eax, 255
	mov ecx, 8
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	mov eax, 0
	add eax, eax
	movzx edx, BYTE PTR [ecx+5385]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5383]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5381]
	add eax, edx
	movzx edx, BYTE PTR [ecx+5387]
	sub edx, 1
	shr edx, 29
	xor eax, edx
	add eax, 1
	mov ebx, eax
	mov eax, esi
	mov ecx, 640
	mul ecx
	mov edx, DWORD PTR [edi+5452]
	add edx, eax
	call {vg_sel_s80_o0_c5_h8}
	movdqu XMMWORD PTR [edi+864], xmm0
	movdqu XMMWORD PTR [edi+880], xmm1
	movdqu XMMWORD PTR [edi+896], xmm2
	movdqu XMMWORD PTR [edi+912], xmm3
	movdqu XMMWORD PTR [edi+928], xmm4
	mov eax, 239915481
	mov DWORD PTR [edi+944], eax
	mov eax, 53210446
	mov DWORD PTR [edi+948], eax
	mov eax, -2022960169
	mov DWORD PTR [edi+952], eax
	mov eax, -1335015917
	mov DWORD PTR [edi+956], eax
	mov eax, 151777808
	mov DWORD PTR [edi+960], eax
	mov eax, 108015705
	mov DWORD PTR [edi+964], eax
	mov eax, 771628954
	mov DWORD PTR [edi+968], eax
	mov eax, 516130721
	mov DWORD PTR [edi+972], eax
	mov eax, -918310840
	mov DWORD PTR [edi+976], eax
	mov eax, 748796127
	mov DWORD PTR [edi+980], eax
	mov ecx, ebx
	cmp ecx, 1
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+904]
	mov edx, DWORD PTR [edi+944]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+904], eax
	mov eax, DWORD PTR [edi+908]
	mov edx, DWORD PTR [edi+948]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+908], eax
	mov eax, DWORD PTR [edi+912]
	mov edx, DWORD PTR [edi+952]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+912], eax
	mov eax, DWORD PTR [edi+916]
	mov edx, DWORD PTR [edi+956]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+916], eax
	mov eax, DWORD PTR [edi+920]
	mov edx, DWORD PTR [edi+960]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [edi+924]
	mov edx, DWORD PTR [edi+964]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+924], eax
	mov eax, DWORD PTR [edi+928]
	mov edx, DWORD PTR [edi+968]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [edi+932]
	mov edx, DWORD PTR [edi+972]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+932], eax
	mov eax, DWORD PTR [edi+936]
	mov edx, DWORD PTR [edi+976]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+936], eax
	mov eax, DWORD PTR [edi+940]
	mov edx, DWORD PTR [edi+980]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+940], eax
	mov eax, DWORD PTR [edi+944]
	mov edx, DWORD PTR [edi+184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+944], eax
	mov eax, DWORD PTR [edi+948]
	mov edx, DWORD PTR [edi+188]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+948], eax
	mov eax, DWORD PTR [edi+952]
	mov edx, DWORD PTR [edi+192]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+952], eax
	mov eax, DWORD PTR [edi+956]
	mov edx, DWORD PTR [edi+196]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+956], eax
	mov eax, DWORD PTR [edi+960]
	mov edx, DWORD PTR [edi+200]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+960], eax
	mov eax, DWORD PTR [edi+964]
	mov edx, DWORD PTR [edi+204]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+964], eax
	mov eax, DWORD PTR [edi+968]
	mov edx, DWORD PTR [edi+208]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+968], eax
	mov eax, DWORD PTR [edi+972]
	mov edx, DWORD PTR [edi+212]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+972], eax
	mov eax, DWORD PTR [edi+976]
	mov edx, DWORD PTR [edi+216]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+976], eax
	mov eax, DWORD PTR [edi+980]
	mov edx, DWORD PTR [edi+220]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+980], eax
	mov eax, 904
	mov ecx, 184
	mov edx, 1264
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	mov ecx, 8
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	movzx eax, BYTE PTR [ecx+5387]
	sub eax, 1
	mov ecx, eax
	mov eax, DWORD PTR [edi+904]
	mov edx, DWORD PTR [edi+1264]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+904], eax
	mov eax, DWORD PTR [edi+908]
	mov edx, DWORD PTR [edi+1268]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+908], eax
	mov eax, DWORD PTR [edi+912]
	mov edx, DWORD PTR [edi+1272]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+912], eax
	mov eax, DWORD PTR [edi+916]
	mov edx, DWORD PTR [edi+1276]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+916], eax
	mov eax, DWORD PTR [edi+920]
	mov edx, DWORD PTR [edi+1280]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [edi+924]
	mov edx, DWORD PTR [edi+1284]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+924], eax
	mov eax, DWORD PTR [edi+928]
	mov edx, DWORD PTR [edi+1288]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [edi+932]
	mov edx, DWORD PTR [edi+1292]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+932], eax
	mov eax, DWORD PTR [edi+936]
	mov edx, DWORD PTR [edi+1296]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+936], eax
	mov eax, DWORD PTR [edi+940]
	mov edx, DWORD PTR [edi+1300]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+940], eax
	mov eax, DWORD PTR [edi+864]
	mov DWORD PTR [edi+624], eax
	mov eax, DWORD PTR [edi+868]
	mov DWORD PTR [edi+628], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+632], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+636], eax
	mov eax, DWORD PTR [edi+880]
	mov DWORD PTR [edi+640], eax
	mov eax, DWORD PTR [edi+884]
	mov DWORD PTR [edi+644], eax
	mov eax, DWORD PTR [edi+888]
	mov DWORD PTR [edi+648], eax
	mov eax, DWORD PTR [edi+892]
	mov DWORD PTR [edi+652], eax
	mov eax, DWORD PTR [edi+896]
	mov DWORD PTR [edi+656], eax
	mov eax, DWORD PTR [edi+900]
	mov DWORD PTR [edi+660], eax
	mov eax, DWORD PTR [edi+904]
	mov DWORD PTR [edi+664], eax
	mov eax, DWORD PTR [edi+908]
	mov DWORD PTR [edi+668], eax
	mov eax, DWORD PTR [edi+912]
	mov DWORD PTR [edi+672], eax
	mov eax, DWORD PTR [edi+916]
	mov DWORD PTR [edi+676], eax
	mov eax, DWORD PTR [edi+920]
	mov DWORD PTR [edi+680], eax
	mov eax, DWORD PTR [edi+924]
	mov DWORD PTR [edi+684], eax
	mov eax, DWORD PTR [edi+928]
	mov DWORD PTR [edi+688], eax
	mov eax, DWORD PTR [edi+932]
	mov DWORD PTR [edi+692], eax
	mov eax, DWORD PTR [edi+936]
	mov DWORD PTR [edi+696], eax
	mov eax, DWORD PTR [edi+940]
	mov DWORD PTR [edi+700], eax
	mov eax, DWORD PTR [edi+944]
	mov DWORD PTR [edi+704], eax
	mov eax, DWORD PTR [edi+948]
	mov DWORD PTR [edi+708], eax
	mov eax, DWORD PTR [edi+952]
	mov DWORD PTR [edi+712], eax
	mov eax, DWORD PTR [edi+956]
	mov DWORD PTR [edi+716], eax
	mov eax, DWORD PTR [edi+960]
	mov DWORD PTR [edi+720], eax
	mov eax, DWORD PTR [edi+964]
	mov DWORD PTR [edi+724], eax
	mov eax, DWORD PTR [edi+968]
	mov DWORD PTR [edi+728], eax
	mov eax, DWORD PTR [edi+972]
	mov DWORD PTR [edi+732], eax
	mov eax, DWORD PTR [edi+976]
	mov DWORD PTR [edi+736], eax
	mov eax, DWORD PTR [edi+980]
	mov DWORD PTR [edi+740], eax
	mov eax, 239915481
	mov DWORD PTR [edi+744], eax
	mov eax, 53210446
	mov DWORD PTR [edi+748], eax
	mov eax, -2022960169
	mov DWORD PTR [edi+752], eax
	mov eax, -1335015917
	mov DWORD PTR [edi+756], eax
	mov eax, 151777808
	mov DWORD PTR [edi+760], eax
	mov eax, 108015705
	mov DWORD PTR [edi+764], eax
	mov eax, 771628954
	mov DWORD PTR [edi+768], eax
	mov eax, 516130721
	mov DWORD PTR [edi+772], eax
	mov eax, -918310840
	mov DWORD PTR [edi+776], eax
	mov eax, 748796127
	mov DWORD PTR [edi+780], eax
	mov esi, 4194330
25:
	sub esi, 1
	mov eax, esi
	and eax, 255
	mov ecx, 12
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	mov eax, 0
	add eax, eax
	movzx edx, BYTE PTR [ecx+5076]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5074]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5072]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5070]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5068]
	add eax, edx
	movzx edx, BYTE PTR [ecx+5078]
	sub edx, 1
	shr edx, 27
	xor eax, edx
	add eax, 1
	mov ebx, eax
	mov eax, esi
	and eax, 255
	mov ecx, 2560
	mul ecx
	mov edx, DWORD PTR [edi+60]
	add edx, eax
	call {vg_sel_s80_o0_c5_h32}
	movdqu XMMWORD PTR [edi+864], xmm0
	movdqu XMMWORD PTR [edi+880], xmm1
	movdqu XMMWORD PTR [edi+896], xmm2
	movdqu XMMWORD PTR [edi+912], xmm3
	movdqu XMMWORD PTR [edi+928], xmm4
	mov eax, 239915481
	mov DWORD PTR [edi+944], eax
	mov eax, 53210446
	mov DWORD PTR [edi+948], eax
	mov eax, -2022960169
	mov DWORD PTR [edi+952], eax
	mov eax, -1335015917
	mov DWORD PTR [edi+956], eax
	mov eax, 151777808
	mov DWORD PTR [edi+960], eax
	mov eax, 108015705
	mov DWORD PTR [edi+964], eax
	mov eax, 771628954
	mov DWORD PTR [edi+968], eax
	mov eax, 516130721
	mov DWORD PTR [edi+972], eax
	mov eax, -918310840
	mov DWORD PTR [edi+976], eax
	mov eax, 748796127
	mov DWORD PTR [edi+980], eax
	mov ecx, ebx
	cmp ecx, 1
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+904]
	mov edx, DWORD PTR [edi+944]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+904], eax
	mov eax, DWORD PTR [edi+908]
	mov edx, DWORD PTR [edi+948]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+908], eax
	mov eax, DWORD PTR [edi+912]
	mov edx, DWORD PTR [edi+952]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+912], eax
	mov eax, DWORD PTR [edi+916]
	mov edx, DWORD PTR [edi+956]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+916], eax
	mov eax, DWORD PTR [edi+920]
	mov edx, DWORD PTR [edi+960]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [edi+924]
	mov edx, DWORD PTR [edi+964]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+924], eax
	mov eax, DWORD PTR [edi+928]
	mov edx, DWORD PTR [edi+968]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [edi+932]
	mov edx, DWORD PTR [edi+972]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+932], eax
	mov eax, DWORD PTR [edi+936]
	mov edx, DWORD PTR [edi+976]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+936], eax
	mov eax, DWORD PTR [edi+940]
	mov edx, DWORD PTR [edi+980]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+940], eax
	mov eax, DWORD PTR [edi+944]
	mov edx, DWORD PTR [edi+184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+944], eax
	mov eax, DWORD PTR [edi+948]
	mov edx, DWORD PTR [edi+188]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+948], eax
	mov eax, DWORD PTR [edi+952]
	mov edx, DWORD PTR [edi+192]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+952], eax
	mov eax, DWORD PTR [edi+956]
	mov edx, DWORD PTR [edi+196]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+956], eax
	mov eax, DWORD PTR [edi+960]
	mov edx, DWORD PTR [edi+200]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+960], eax
	mov eax, DWORD PTR [edi+964]
	mov edx, DWORD PTR [edi+204]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+964], eax
	mov eax, DWORD PTR [edi+968]
	mov edx, DWORD PTR [edi+208]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+968], eax
	mov eax, DWORD PTR [edi+972]
	mov edx, DWORD PTR [edi+212]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+972], eax
	mov eax, DWORD PTR [edi+976]
	mov edx, DWORD PTR [edi+216]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+976], eax
	mov eax, DWORD PTR [edi+980]
	mov edx, DWORD PTR [edi+220]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+980], eax
	mov eax, 904
	mov ecx, 184
	mov edx, 1264
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	mov ecx, 12
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	movzx eax, BYTE PTR [ecx+5078]
	sub eax, 1
	mov ecx, eax
	mov eax, DWORD PTR [edi+904]
	mov edx, DWORD PTR [edi+1264]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+904], eax
	mov eax, DWORD PTR [edi+908]
	mov edx, DWORD PTR [edi+1268]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+908], eax
	mov eax, DWORD PTR [edi+912]
	mov edx, DWORD PTR [edi+1272]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+912], eax
	mov eax, DWORD PTR [edi+916]
	mov edx, DWORD PTR [edi+1276]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+916], eax
	mov eax, DWORD PTR [edi+920]
	mov edx, DWORD PTR [edi+1280]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [edi+924]
	mov edx, DWORD PTR [edi+1284]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+924], eax
	mov eax, DWORD PTR [edi+928]
	mov edx, DWORD PTR [edi+1288]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [edi+932]
	mov edx, DWORD PTR [edi+1292]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+932], eax
	mov eax, DWORD PTR [edi+936]
	mov edx, DWORD PTR [edi+1296]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+936], eax
	mov eax, DWORD PTR [edi+940]
	mov edx, DWORD PTR [edi+1300]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+940], eax
	mov eax, 704
	mov ecx, 864
	mov edx, 984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 744
	mov ecx, 904
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 624
	mov ecx, 984
	mov edx, 984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 664
	mov ecx, 1024
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 984
	mov ecx, 984
	mov edx, 1064
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1064
	mov ecx, 984
	mov edx, 1104
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1064
	mov ecx, 624
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1064
	mov ecx, 704
	mov edx, 704
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 744
	mov edx, 744
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1024
	mov ecx, 1024
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 624
	mov ecx, 1144
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 1024
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 664
	mov edx, 1104
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 1144
	mov edx, 664
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	jne 25b
	mov eax, 664
	mov ecx, 664
	mov edx, 984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_add_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 984
	mov ecx, 984
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1024
	mov ecx, 984
	mov edx, 1184
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 664
	mov ecx, 1184
	mov edx, 1064
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 744
	mov ecx, 1184
	mov edx, 744
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1024
	mov ecx, 624
	mov edx, 1104
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 624
	mov ecx, 624
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 1144
	mov edx, 984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_add_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 984
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_add_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 704
	mov ecx, 704
	mov edx, 984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 984
	mov ecx, 304
	mov edx, 984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 984
	mov ecx, 1144
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_add_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 704
	mov ecx, 1024
	mov edx, 704
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 1144
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 624
	mov ecx, 1104
	mov edx, 1104
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 1144
	mov edx, 1104
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1064
	mov ecx, 1104
	mov edx, 664
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, 0
	mov eax, esi
	and eax, 255
	mov ecx, 8
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	mov eax, 0
	add eax, eax
	movzx edx, BYTE PTR [ecx+5384]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5382]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5380]
	add eax, edx
	movzx edx, BYTE PTR [ecx+5386]
	sub edx, 1
	shr edx, 29
	xor eax, edx
	add eax, 1
	mov ebx, eax
	mov eax, esi
	mov ecx, 640
	mul ecx
	mov edx, DWORD PTR [edi+5452]
	add edx, eax
	call {vg_sel_s80_o0_c5_h8}
	movdqu XMMWORD PTR [edi+864], xmm0
	movdqu XMMWORD PTR [edi+880], xmm1
	movdqu XMMWORD PTR [edi+896], xmm2
	movdqu XMMWORD PTR [edi+912], xmm3
	movdqu XMMWORD PTR [edi+928], xmm4
	mov eax, 239915481
	mov DWORD PTR [edi+944], eax
	mov eax, 53210446
	mov DWORD PTR [edi+948], eax
	mov eax, -2022960169
	mov DWORD PTR [edi+952], eax
	mov eax, -1335015917
	mov DWORD PTR [edi+956], eax
	mov eax, 151777808
	mov DWORD PTR [edi+960], eax
	mov eax, 108015705
	mov DWORD PTR [edi+964], eax
	mov eax, 771628954
	mov DWORD PTR [edi+968], eax
	mov eax, 516130721
	mov DWORD PTR [edi+972], eax
	mov eax, -918310840
	mov DWORD PTR [edi+976], eax
	mov eax, 748796127
	mov DWORD PTR [edi+980], eax
	mov ecx, ebx
	cmp ecx, 1
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+904]
	mov edx, DWORD PTR [edi+944]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+904], eax
	mov eax, DWORD PTR [edi+908]
	mov edx, DWORD PTR [edi+948]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+908], eax
	mov eax, DWORD PTR [edi+912]
	mov edx, DWORD PTR [edi+952]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+912], eax
	mov eax, DWORD PTR [edi+916]
	mov edx, DWORD PTR [edi+956]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+916], eax
	mov eax, DWORD PTR [edi+920]
	mov edx, DWORD PTR [edi+960]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [edi+924]
	mov edx, DWORD PTR [edi+964]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+924], eax
	mov eax, DWORD PTR [edi+928]
	mov edx, DWORD PTR [edi+968]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [edi+932]
	mov edx, DWORD PTR [edi+972]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+932], eax
	mov eax, DWORD PTR [edi+936]
	mov edx, DWORD PTR [edi+976]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+936], eax
	mov eax, DWORD PTR [edi+940]
	mov edx, DWORD PTR [edi+980]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+940], eax
	mov eax, DWORD PTR [edi+944]
	mov edx, DWORD PTR [edi+184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+944], eax
	mov eax, DWORD PTR [edi+948]
	mov edx, DWORD PTR [edi+188]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+948], eax
	mov eax, DWORD PTR [edi+952]
	mov edx, DWORD PTR [edi+192]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+952], eax
	mov eax, DWORD PTR [edi+956]
	mov edx, DWORD PTR [edi+196]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+956], eax
	mov eax, DWORD PTR [edi+960]
	mov edx, DWORD PTR [edi+200]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+960], eax
	mov eax, DWORD PTR [edi+964]
	mov edx, DWORD PTR [edi+204]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+964], eax
	mov eax, DWORD PTR [edi+968]
	mov edx, DWORD PTR [edi+208]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+968], eax
	mov eax, DWORD PTR [edi+972]
	mov edx, DWORD PTR [edi+212]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+972], eax
	mov eax, DWORD PTR [edi+976]
	mov edx, DWORD PTR [edi+216]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+976], eax
	mov eax, DWORD PTR [edi+980]
	mov edx, DWORD PTR [edi+220]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+980], eax
	mov eax, 904
	mov ecx, 184
	mov edx, 1264
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	mov ecx, 8
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	movzx eax, BYTE PTR [ecx+5386]
	sub eax, 1
	mov ecx, eax
	mov eax, DWORD PTR [edi+904]
	mov edx, DWORD PTR [edi+1264]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+904], eax
	mov eax, DWORD PTR [edi+908]
	mov edx, DWORD PTR [edi+1268]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+908], eax
	mov eax, DWORD PTR [edi+912]
	mov edx, DWORD PTR [edi+1272]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+912], eax
	mov eax, DWORD PTR [edi+916]
	mov edx, DWORD PTR [edi+1276]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+916], eax
	mov eax, DWORD PTR [edi+920]
	mov edx, DWORD PTR [edi+1280]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [edi+924]
	mov edx, DWORD PTR [edi+1284]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+924], eax
	mov eax, DWORD PTR [edi+928]
	mov edx, DWORD PTR [edi+1288]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [edi+932]
	mov edx, DWORD PTR [edi+1292]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+932], eax
	mov eax, DWORD PTR [edi+936]
	mov edx, DWORD PTR [edi+1296]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+936], eax
	mov eax, DWORD PTR [edi+940]
	mov edx, DWORD PTR [edi+1300]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+940], eax
	mov eax, 704
	mov ecx, 864
	mov edx, 984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 744
	mov ecx, 904
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 624
	mov ecx, 984
	mov edx, 984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 664
	mov ecx, 1024
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 984
	mov ecx, 984
	mov edx, 1064
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1064
	mov ecx, 984
	mov edx, 1104
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1064
	mov ecx, 624
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1064
	mov ecx, 704
	mov edx, 704
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 744
	mov edx, 744
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1024
	mov ecx, 1024
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 624
	mov ecx, 1144
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 1024
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 664
	mov edx, 1104
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 1144
	mov edx, 664
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, 26
26:
	sub esi, 1
	mov eax, esi
	and eax, 255
	mov ecx, 12
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	mov eax, 0
	add eax, eax
	movzx edx, BYTE PTR [ecx+5076]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5074]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5072]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5070]
	add eax, edx
	add eax, eax
	movzx edx, BYTE PTR [ecx+5068]
	add eax, edx
	movzx edx, BYTE PTR [ecx+5078]
	sub edx, 1
	shr edx, 27
	xor eax, edx
	add eax, 1
	mov ebx, eax
	mov eax, esi
	and eax, 255
	mov ecx, 2560
	mul ecx
	mov edx, DWORD PTR [edi+60]
	add edx, eax
	call {vg_sel_s80_o0_c5_h32}
	movdqu XMMWORD PTR [edi+864], xmm0
	movdqu XMMWORD PTR [edi+880], xmm1
	movdqu XMMWORD PTR [edi+896], xmm2
	movdqu XMMWORD PTR [edi+912], xmm3
	movdqu XMMWORD PTR [edi+928], xmm4
	mov eax, 239915481
	mov DWORD PTR [edi+944], eax
	mov eax, 53210446
	mov DWORD PTR [edi+948], eax
	mov eax, -2022960169
	mov DWORD PTR [edi+952], eax
	mov eax, -1335015917
	mov DWORD PTR [edi+956], eax
	mov eax, 151777808
	mov DWORD PTR [edi+960], eax
	mov eax, 108015705
	mov DWORD PTR [edi+964], eax
	mov eax, 771628954
	mov DWORD PTR [edi+968], eax
	mov eax, 516130721
	mov DWORD PTR [edi+972], eax
	mov eax, -918310840
	mov DWORD PTR [edi+976], eax
	mov eax, 748796127
	mov DWORD PTR [edi+980], eax
	mov ecx, ebx
	cmp ecx, 1
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+904]
	mov edx, DWORD PTR [edi+944]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+904], eax
	mov eax, DWORD PTR [edi+908]
	mov edx, DWORD PTR [edi+948]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+908], eax
	mov eax, DWORD PTR [edi+912]
	mov edx, DWORD PTR [edi+952]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+912], eax
	mov eax, DWORD PTR [edi+916]
	mov edx, DWORD PTR [edi+956]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+916], eax
	mov eax, DWORD PTR [edi+920]
	mov edx, DWORD PTR [edi+960]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [edi+924]
	mov edx, DWORD PTR [edi+964]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+924], eax
	mov eax, DWORD PTR [edi+928]
	mov edx, DWORD PTR [edi+968]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [edi+932]
	mov edx, DWORD PTR [edi+972]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+932], eax
	mov eax, DWORD PTR [edi+936]
	mov edx, DWORD PTR [edi+976]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+936], eax
	mov eax, DWORD PTR [edi+940]
	mov edx, DWORD PTR [edi+980]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+940], eax
	mov eax, DWORD PTR [edi+944]
	mov edx, DWORD PTR [edi+184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+944], eax
	mov eax, DWORD PTR [edi+948]
	mov edx, DWORD PTR [edi+188]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+948], eax
	mov eax, DWORD PTR [edi+952]
	mov edx, DWORD PTR [edi+192]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+952], eax
	mov eax, DWORD PTR [edi+956]
	mov edx, DWORD PTR [edi+196]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+956], eax
	mov eax, DWORD PTR [edi+960]
	mov edx, DWORD PTR [edi+200]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+960], eax
	mov eax, DWORD PTR [edi+964]
	mov edx, DWORD PTR [edi+204]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+964], eax
	mov eax, DWORD PTR [edi+968]
	mov edx, DWORD PTR [edi+208]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+968], eax
	mov eax, DWORD PTR [edi+972]
	mov edx, DWORD PTR [edi+212]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+972], eax
	mov eax, DWORD PTR [edi+976]
	mov edx, DWORD PTR [edi+216]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+976], eax
	mov eax, DWORD PTR [edi+980]
	mov edx, DWORD PTR [edi+220]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+980], eax
	mov eax, 904
	mov ecx, 184
	mov edx, 1264
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	mov ecx, 12
	mul ecx
	mov ecx, eax
	mov eax, esi
	shr eax, 22
	add ecx, eax
	add ecx, edi
	movzx eax, BYTE PTR [ecx+5078]
	sub eax, 1
	mov ecx, eax
	mov eax, DWORD PTR [edi+904]
	mov edx, DWORD PTR [edi+1264]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+904], eax
	mov eax, DWORD PTR [edi+908]
	mov edx, DWORD PTR [edi+1268]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+908], eax
	mov eax, DWORD PTR [edi+912]
	mov edx, DWORD PTR [edi+1272]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+912], eax
	mov eax, DWORD PTR [edi+916]
	mov edx, DWORD PTR [edi+1276]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+916], eax
	mov eax, DWORD PTR [edi+920]
	mov edx, DWORD PTR [edi+1280]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [edi+924]
	mov edx, DWORD PTR [edi+1284]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+924], eax
	mov eax, DWORD PTR [edi+928]
	mov edx, DWORD PTR [edi+1288]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [edi+932]
	mov edx, DWORD PTR [edi+1292]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+932], eax
	mov eax, DWORD PTR [edi+936]
	mov edx, DWORD PTR [edi+1296]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+936], eax
	mov eax, DWORD PTR [edi+940]
	mov edx, DWORD PTR [edi+1300]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+940], eax
	mov eax, 704
	mov ecx, 864
	mov edx, 984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 744
	mov ecx, 904
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 624
	mov ecx, 984
	mov edx, 984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 664
	mov ecx, 1024
	mov edx, 1024
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 984
	mov ecx, 984
	mov edx, 1064
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1064
	mov ecx, 984
	mov edx, 1104
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1064
	mov ecx, 624
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1064
	mov ecx, 704
	mov edx, 704
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 744
	mov edx, 744
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1024
	mov ecx, 1024
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 624
	mov ecx, 1144
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1144
	mov ecx, 1024
	mov edx, 1144
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 664
	mov edx, 1104
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1104
	mov ecx, 1144
	mov edx, 664
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_sub_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, esi
	and eax, 255
	jne 26b
	mov eax, 744
	mov ecx, 624
	mov edx, 624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 704
	mov ecx, 664
	mov edx, 664
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 744
	mov ecx, 704
	mov edx, 704
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [edi+704]
	or eax, DWORD PTR [edi+708]
	or eax, DWORD PTR [edi+712]
	or eax, DWORD PTR [edi+716]
	or eax, DWORD PTR [edi+720]
	or eax, DWORD PTR [edi+724]
	or eax, DWORD PTR [edi+728]
	or eax, DWORD PTR [edi+732]
	or eax, DWORD PTR [edi+736]
	or eax, DWORD PTR [edi+740]
	mov ecx, 0
	sub ecx, eax
	sbb ecx, ecx
	mov eax, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+664]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+664], eax
	mov eax, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+668]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+668], eax
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [edi+672]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+672], eax
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [edi+676]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+676], eax
	mov eax, DWORD PTR [edi+200]
	mov edx, DWORD PTR [edi+680]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+680], eax
	mov eax, DWORD PTR [edi+204]
	mov edx, DWORD PTR [edi+684]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+684], eax
	mov eax, DWORD PTR [edi+208]
	mov edx, DWORD PTR [edi+688]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+688], eax
	mov eax, DWORD PTR [edi+212]
	mov edx, DWORD PTR [edi+692]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+692], eax
	mov eax, DWORD PTR [edi+216]
	mov edx, DWORD PTR [edi+696]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+696], eax
	mov eax, DWORD PTR [edi+220]
	mov edx, DWORD PTR [edi+700]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+700], eax
	xor ecx, -1
	mov eax, 239915481
	and eax, ecx
	or eax, DWORD PTR [edi+664]
	mov DWORD PTR [edi+664], eax
	mov eax, 53210446
	and eax, ecx
	or eax, DWORD PTR [edi+668]
	mov DWORD PTR [edi+668], eax
	mov eax, -2022960169
	and eax, ecx
	or eax, DWORD PTR [edi+672]
	mov DWORD PTR [edi+672], eax
	mov eax, -1335015917
	and eax, ecx
	or eax, DWORD PTR [edi+676]
	mov DWORD PTR [edi+676], eax
	mov eax, 151777808
	and eax, ecx
	or eax, DWORD PTR [edi+680]
	mov DWORD PTR [edi+680], eax
	mov eax, 108015705
	and eax, ecx
	or eax, DWORD PTR [edi+684]
	mov DWORD PTR [edi+684], eax
	mov eax, 771628954
	and eax, ecx
	or eax, DWORD PTR [edi+688]
	mov DWORD PTR [edi+688], eax
	mov eax, 516130721
	and eax, ecx
	or eax, DWORD PTR [edi+692]
	mov DWORD PTR [edi+692], eax
	mov eax, -918310840
	and eax, ecx
	or eax, DWORD PTR [edi+696]
	mov DWORD PTR [edi+696], eax
	mov eax, 748796127
	and eax, ecx
	or eax, DWORD PTR [edi+700]
	mov DWORD PTR [edi+700], eax
	ret
	.p2align 6
