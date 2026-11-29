// The functions of `src/sm4_gcm.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_gcm_init_aesni:
	lea esp, [esp-2576]
	mov eax, DWORD PTR [esp+2580]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2584]
	mov DWORD PTR [esp+8], eax
	mov eax, esp
	add eax, 16
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov edx, esi
	push edx
	push eax
	call {vg_sm4_expand_key_core_aesni}
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov eax, esi
	mov edx, ebp
	add edx, 96
	mov ebx, esi
	add ebx, 240
	mov edi, 1
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2576]
	pxor xmm0, xmm0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-32]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	lea esp, [esp+32]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_init:
	lea esp, [esp-2576]
	mov eax, DWORD PTR [esp+2580]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2584]
	mov DWORD PTR [esp+8], eax
	mov eax, esp
	add eax, 16
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov edx, esi
	push edx
	push eax
	call {vg_sm4_expand_key_core}
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov eax, esi
	mov edx, ebp
	add edx, 96
	mov ebx, esi
	add ebx, 240
	mov edi, 1
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2576]
	pxor xmm0, xmm0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-32]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	lea esp, [esp+32]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_init_pclmul:
	lea esp, [esp-2584]
	mov eax, DWORD PTR [esp+2588]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2592]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2596]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+16]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+192], eax
	mov eax, 0
	mov DWORD PTR [ebp+188], eax
	mov eax, DWORD PTR [ebp+192]
	cmp eax, 12
	je 20f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 22f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 23f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, eax
25:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 27f
	jmp 28f
27:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
28:
23:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 29f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
29:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 210f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
210:
22:
	mov eax, DWORD PTR [ebp+192]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 212f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
213:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 213b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
212:
	mov eax, DWORD PTR [ebp+188]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+192]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	jmp 21f
20:
	mov edi, DWORD PTR [ebp+272]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov eax, 16777216
	mov DWORD PTR [esi+12], eax
21:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2584]
	pxor xmm0, xmm0
	lea esp, [esp-2608]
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
	lea esp, [esp+2608]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_aad_pclmul:
	lea esp, [esp-2592]
	mov eax, DWORD PTR [esp+2596]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 21f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 22f
	jmp 23f
22:
	mov ecx, eax
23:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
24:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 25f
	jmp 26f
25:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
26:
21:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 27f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
27:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 28f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
28:
20:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2592]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2616]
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
	mov DWORD PTR [esp+2608], ecx
	mov DWORD PTR [esp+2612], ecx
	lea esp, [esp+2616]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_encrypt_aesni_pclmul:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 21f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 22f
	jmp 23f
22:
	mov ecx, eax
23:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
21:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 25f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
25:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 26f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
27:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
20:
	mov eax, DWORD PTR [ebp+172]
	test eax, eax
	je 28f
	mov eax, DWORD PTR [ebp+160]
	or eax, DWORD PTR [ebp+164]
	je 29f
	jmp 210f
29:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 211f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
211:
210:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 213f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 214f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 215f
	jmp 216f
215:
	mov ecx, eax
216:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 218f
	jmp 219f
218:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
219:
214:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 220f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
220:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 221f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
222:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
213:
28:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt_aesni_pclmul:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [ebp+172]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [ebp+160]
	or eax, DWORD PTR [ebp+164]
	je 21f
	jmp 22f
21:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
24:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
23:
22:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 25f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 26f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, eax
28:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 210f
	jmp 211f
210:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
211:
26:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 212f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
212:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 213f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
213:
25:
20:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 215f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 216f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 217f
	jmp 218f
217:
	mov ecx, eax
218:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
219:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 219b
216:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 220f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
220:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 221f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
215:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_finish_aesni_pclmul:
	lea esp, [esp-2596]
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+152]
	mov edx, DWORD PTR [ebp+160]
	or edx, DWORD PTR [ebp+164]
	je 20f
	jmp 21f
20:
	mov eax, ecx
21:
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 22f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
23:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 23b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
22:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebp]
	mov ecx, DWORD PTR [ebp+4]
	mov edx, DWORD PTR [ebp+8]
	mov ebx, DWORD PTR [ebp+12]
	mov edi, DWORD PTR [ebp+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2596]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-52]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_verify_aesni_pclmul:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+180], eax
	mov ecx, 0
	mov ebx, DWORD PTR [ebp+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [ebp+196], eax
	mov DWORD PTR [ebp+200], eax
	mov DWORD PTR [ebp+204], eax
	mov DWORD PTR [ebp+208], eax
	mov edi, DWORD PTR [ebp+212]
	mov edx, ebp
	add edx, 196
	mov ecx, DWORD PTR [ebp+180]
25:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+152]
	mov edx, DWORD PTR [ebp+160]
	or edx, DWORD PTR [ebp+164]
	je 26f
	jmp 27f
26:
	mov eax, ecx
27:
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 28f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
28:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebp+240], eax
	mov DWORD PTR [ebp+244], eax
	mov DWORD PTR [ebp+248], eax
	mov DWORD PTR [ebp+252], eax
	mov edi, ebp
	add edi, 0
	mov edx, ebp
	add edx, 240
	mov ecx, DWORD PTR [ebp+180]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [ebp+240]
	xor eax, DWORD PTR [ebp+196]
	mov ecx, DWORD PTR [ebp+244]
	xor ecx, DWORD PTR [ebp+200]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+248]
	xor ecx, DWORD PTR [ebp+204]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+252]
	xor ecx, DWORD PTR [ebp+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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

vg_sm4_gcm_seal_aesni_pclmul:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, ebp
	add esi, 16
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+212], eax
	mov eax, 0
	mov DWORD PTR [ebp+188], eax
	mov eax, DWORD PTR [ebp+192]
	cmp eax, 12
	je 20f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 22f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 23f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, eax
25:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 27f
	jmp 28f
27:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
28:
23:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 29f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
29:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 210f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
210:
22:
	mov eax, DWORD PTR [ebp+192]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 212f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
213:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 213b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
212:
	mov eax, DWORD PTR [ebp+188]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+192]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	jmp 21f
20:
	mov edi, DWORD PTR [ebp+272]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov eax, 16777216
	mov DWORD PTR [esi+12], eax
21:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebp+176]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+152]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 214f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 215f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 216f
	jmp 217f
216:
	mov ecx, eax
217:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 219f
	jmp 220f
219:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
220:
215:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 221f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
221:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 222f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
222:
214:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 224f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
225:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 225b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
224:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 226f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 227f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 228f
	jmp 229f
228:
	mov ecx, eax
229:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
230:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
227:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 231f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
231:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 232f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
233:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 233b
232:
226:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 234f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 235f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 236f
	jmp 237f
236:
	mov ecx, eax
237:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
238:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 238b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 239f
	jmp 240f
239:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
240:
235:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 241f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
241:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 242f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
242:
234:
	mov eax, DWORD PTR [ebp+172]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 244f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
244:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+172]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebp]
	mov ecx, DWORD PTR [ebp+4]
	mov edx, DWORD PTR [ebp+8]
	mov ebx, DWORD PTR [ebp+12]
	mov edi, DWORD PTR [ebp+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_open_aesni_pclmul:
	lea esp, [esp-2616]
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2652]
	mov DWORD PTR [esp+36], eax
	mov eax, esp
	add eax, 44
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, ebp
	add esi, 16
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [ebp+180], eax
	mov eax, 0
	mov DWORD PTR [ebp+188], eax
	mov ecx, 0
	mov ebx, DWORD PTR [ebp+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [ebp+192]
	cmp eax, 12
	je 25f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 27f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 28f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 29f
	jmp 210f
29:
	mov ecx, eax
210:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 212f
	jmp 213f
212:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
213:
28:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 214f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
214:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 215f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
216:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
215:
27:
	mov eax, DWORD PTR [ebp+192]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
217:
	mov eax, DWORD PTR [ebp+188]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+192]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	jmp 26f
25:
	mov edi, DWORD PTR [ebp+272]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov eax, 16777216
	mov DWORD PTR [esi+12], eax
26:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebp+176]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+152]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 219f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 220f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 221f
	jmp 222f
221:
	mov ecx, eax
222:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 224f
	jmp 225f
224:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
225:
220:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 226f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
226:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 227f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
228:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 228b
227:
219:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 229f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
230:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
229:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 231f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 232f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 233f
	jmp 234f
233:
	mov ecx, eax
234:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
235:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 235b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 236f
	jmp 237f
236:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
237:
232:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 238f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
238:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 239f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
240:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 240b
239:
231:
	mov eax, DWORD PTR [ebp+172]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 241f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
242:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 242b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
241:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+172]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp+112], eax
	mov DWORD PTR [ebp+116], ecx
	mov DWORD PTR [ebp+120], edx
	mov DWORD PTR [ebp+124], ebx
	mov ebx, ebp
	add ebx, 112
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebp+196], eax
	mov DWORD PTR [ebp+200], eax
	mov DWORD PTR [ebp+204], eax
	mov DWORD PTR [ebp+208], eax
	mov edi, DWORD PTR [ebp+212]
	mov edx, ebp
	add edx, 196
	mov ecx, DWORD PTR [ebp+180]
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 0
	mov DWORD PTR [ebp+240], eax
	mov DWORD PTR [ebp+244], eax
	mov DWORD PTR [ebp+248], eax
	mov DWORD PTR [ebp+252], eax
	mov edi, ebp
	add edi, 112
	mov edx, ebp
	add edx, 240
	mov ecx, DWORD PTR [ebp+180]
244:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
	mov eax, DWORD PTR [ebp+240]
	xor eax, DWORD PTR [ebp+196]
	mov ecx, DWORD PTR [ebp+244]
	xor ecx, DWORD PTR [ebp+200]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+248]
	xor ecx, DWORD PTR [ebp+204]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+252]
	xor ecx, DWORD PTR [ebp+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [ebp+184], eax
	test eax, eax
	je 245f
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 246f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 247f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 248f
	jmp 249f
248:
	mov ecx, eax
249:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
250:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 250b
247:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 251f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
251:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 252f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
253:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 253b
252:
246:
245:
	mov eax, DWORD PTR [ebp+184]
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2616]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-72]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	lea esp, [esp+72]
	lea esp, [esp+4080]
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

vg_sm4_gcm_stream_encrypt_pclmul:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 21f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 22f
	jmp 23f
22:
	mov ecx, eax
23:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
21:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 25f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
25:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 26f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
27:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
20:
	mov eax, DWORD PTR [ebp+172]
	test eax, eax
	je 28f
	mov eax, DWORD PTR [ebp+160]
	or eax, DWORD PTR [ebp+164]
	je 29f
	jmp 210f
29:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 211f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
211:
210:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 213f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 214f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 215f
	jmp 216f
215:
	mov ecx, eax
216:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 218f
	jmp 219f
218:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
219:
214:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 220f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
220:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 221f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
222:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
213:
28:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt_pclmul:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [ebp+172]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [ebp+160]
	or eax, DWORD PTR [ebp+164]
	je 21f
	jmp 22f
21:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
24:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
23:
22:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 25f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 26f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, eax
28:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 210f
	jmp 211f
210:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
211:
26:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 212f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
212:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 213f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
213:
25:
20:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 215f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 216f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 217f
	jmp 218f
217:
	mov ecx, eax
218:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
219:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 219b
216:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 220f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
220:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 221f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
215:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_finish_pclmul:
	lea esp, [esp-2596]
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+152]
	mov edx, DWORD PTR [ebp+160]
	or edx, DWORD PTR [ebp+164]
	je 20f
	jmp 21f
20:
	mov eax, ecx
21:
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 22f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
23:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 23b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
22:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebp]
	mov ecx, DWORD PTR [ebp+4]
	mov edx, DWORD PTR [ebp+8]
	mov ebx, DWORD PTR [ebp+12]
	mov edi, DWORD PTR [ebp+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2596]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-52]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_verify_pclmul:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+180], eax
	mov ecx, 0
	mov ebx, DWORD PTR [ebp+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [ebp+196], eax
	mov DWORD PTR [ebp+200], eax
	mov DWORD PTR [ebp+204], eax
	mov DWORD PTR [ebp+208], eax
	mov edi, DWORD PTR [ebp+212]
	mov edx, ebp
	add edx, 196
	mov ecx, DWORD PTR [ebp+180]
25:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+152]
	mov edx, DWORD PTR [ebp+160]
	or edx, DWORD PTR [ebp+164]
	je 26f
	jmp 27f
26:
	mov eax, ecx
27:
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 28f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
28:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebp+240], eax
	mov DWORD PTR [ebp+244], eax
	mov DWORD PTR [ebp+248], eax
	mov DWORD PTR [ebp+252], eax
	mov edi, ebp
	add edi, 0
	mov edx, ebp
	add edx, 240
	mov ecx, DWORD PTR [ebp+180]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [ebp+240]
	xor eax, DWORD PTR [ebp+196]
	mov ecx, DWORD PTR [ebp+244]
	xor ecx, DWORD PTR [ebp+200]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+248]
	xor ecx, DWORD PTR [ebp+204]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+252]
	xor ecx, DWORD PTR [ebp+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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

vg_sm4_gcm_seal_pclmul:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, ebp
	add esi, 16
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+212], eax
	mov eax, 0
	mov DWORD PTR [ebp+188], eax
	mov eax, DWORD PTR [ebp+192]
	cmp eax, 12
	je 20f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 22f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 23f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, eax
25:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 27f
	jmp 28f
27:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
28:
23:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 29f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
29:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 210f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
210:
22:
	mov eax, DWORD PTR [ebp+192]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 212f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
213:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 213b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
212:
	mov eax, DWORD PTR [ebp+188]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+192]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	jmp 21f
20:
	mov edi, DWORD PTR [ebp+272]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov eax, 16777216
	mov DWORD PTR [esi+12], eax
21:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebp+176]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+152]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 214f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 215f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 216f
	jmp 217f
216:
	mov ecx, eax
217:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 219f
	jmp 220f
219:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
220:
215:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 221f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
221:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 222f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
222:
214:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 224f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
225:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 225b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
224:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 226f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 227f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 228f
	jmp 229f
228:
	mov ecx, eax
229:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
230:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
227:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 231f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
231:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 232f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
233:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 233b
232:
226:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 234f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 235f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 236f
	jmp 237f
236:
	mov ecx, eax
237:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
238:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 238b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 239f
	jmp 240f
239:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
240:
235:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 241f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
241:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 242f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
242:
234:
	mov eax, DWORD PTR [ebp+172]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 244f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
244:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+172]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebp]
	mov ecx, DWORD PTR [ebp+4]
	mov edx, DWORD PTR [ebp+8]
	mov ebx, DWORD PTR [ebp+12]
	mov edi, DWORD PTR [ebp+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_open_pclmul:
	lea esp, [esp-2616]
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2652]
	mov DWORD PTR [esp+36], eax
	mov eax, esp
	add eax, 44
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, ebp
	add esi, 16
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [ebp+180], eax
	mov eax, 0
	mov DWORD PTR [ebp+188], eax
	mov ecx, 0
	mov ebx, DWORD PTR [ebp+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [ebp+192]
	cmp eax, 12
	je 25f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 27f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 28f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 29f
	jmp 210f
29:
	mov ecx, eax
210:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 212f
	jmp 213f
212:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
213:
28:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 214f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
214:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 215f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
216:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
215:
27:
	mov eax, DWORD PTR [ebp+192]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
217:
	mov eax, DWORD PTR [ebp+188]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+192]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	jmp 26f
25:
	mov edi, DWORD PTR [ebp+272]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov eax, 16777216
	mov DWORD PTR [esi+12], eax
26:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebp+176]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+152]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 219f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 220f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 221f
	jmp 222f
221:
	mov ecx, eax
222:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 224f
	jmp 225f
224:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
225:
220:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 226f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
226:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 227f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
228:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 228b
227:
219:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 229f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
230:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
229:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 231f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 232f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 233f
	jmp 234f
233:
	mov ecx, eax
234:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
235:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 235b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 236f
	jmp 237f
236:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
237:
232:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 238f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
238:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 239f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
240:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 240b
239:
231:
	mov eax, DWORD PTR [ebp+172]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 241f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
242:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 242b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
241:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+172]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp+112], eax
	mov DWORD PTR [ebp+116], ecx
	mov DWORD PTR [ebp+120], edx
	mov DWORD PTR [ebp+124], ebx
	mov ebx, ebp
	add ebx, 112
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebp+196], eax
	mov DWORD PTR [ebp+200], eax
	mov DWORD PTR [ebp+204], eax
	mov DWORD PTR [ebp+208], eax
	mov edi, DWORD PTR [ebp+212]
	mov edx, ebp
	add edx, 196
	mov ecx, DWORD PTR [ebp+180]
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 0
	mov DWORD PTR [ebp+240], eax
	mov DWORD PTR [ebp+244], eax
	mov DWORD PTR [ebp+248], eax
	mov DWORD PTR [ebp+252], eax
	mov edi, ebp
	add edi, 112
	mov edx, ebp
	add edx, 240
	mov ecx, DWORD PTR [ebp+180]
244:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
	mov eax, DWORD PTR [ebp+240]
	xor eax, DWORD PTR [ebp+196]
	mov ecx, DWORD PTR [ebp+244]
	xor ecx, DWORD PTR [ebp+200]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+248]
	xor ecx, DWORD PTR [ebp+204]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+252]
	xor ecx, DWORD PTR [ebp+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [ebp+184], eax
	test eax, eax
	je 245f
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 246f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 247f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 248f
	jmp 249f
248:
	mov ecx, eax
249:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
250:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 250b
247:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 251f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
251:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 252f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
253:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 253b
252:
246:
245:
	mov eax, DWORD PTR [ebp+184]
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2616]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-72]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	lea esp, [esp+72]
	lea esp, [esp+4080]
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

vg_sm4_gcm_stream_init:
	lea esp, [esp-2584]
	mov eax, DWORD PTR [esp+2588]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2592]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2596]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+16]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+192], eax
	mov eax, 0
	mov DWORD PTR [ebp+188], eax
	mov eax, DWORD PTR [ebp+192]
	cmp eax, 12
	je 20f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 22f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 23f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, eax
25:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 27f
	jmp 28f
27:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
28:
23:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 29f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
29:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 210f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
210:
22:
	mov eax, DWORD PTR [ebp+192]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 212f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
213:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 213b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
212:
	mov eax, DWORD PTR [ebp+188]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+192]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	jmp 21f
20:
	mov edi, DWORD PTR [ebp+272]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov eax, 16777216
	mov DWORD PTR [esi+12], eax
21:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2584]
	pxor xmm0, xmm0
	lea esp, [esp-2608]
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
	lea esp, [esp+2608]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_aad:
	lea esp, [esp-2592]
	mov eax, DWORD PTR [esp+2596]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 21f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 22f
	jmp 23f
22:
	mov ecx, eax
23:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
24:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 25f
	jmp 26f
25:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
26:
21:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 27f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
27:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 28f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
28:
20:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2592]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2616]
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
	mov DWORD PTR [esp+2608], ecx
	mov DWORD PTR [esp+2612], ecx
	lea esp, [esp+2616]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_encrypt_aesni:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 21f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 22f
	jmp 23f
22:
	mov ecx, eax
23:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
21:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 25f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
25:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 26f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
27:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
20:
	mov eax, DWORD PTR [ebp+172]
	test eax, eax
	je 28f
	mov eax, DWORD PTR [ebp+160]
	or eax, DWORD PTR [ebp+164]
	je 29f
	jmp 210f
29:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 211f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
211:
210:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 213f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 214f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 215f
	jmp 216f
215:
	mov ecx, eax
216:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 218f
	jmp 219f
218:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
219:
214:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 220f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
220:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 221f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
222:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
213:
28:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt_aesni:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [ebp+172]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [ebp+160]
	or eax, DWORD PTR [ebp+164]
	je 21f
	jmp 22f
21:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
24:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
23:
22:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 25f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 26f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, eax
28:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 210f
	jmp 211f
210:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
211:
26:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 212f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
212:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 213f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
213:
25:
20:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 215f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 216f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 217f
	jmp 218f
217:
	mov ecx, eax
218:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
219:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 219b
216:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 220f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
220:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 221f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
215:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_finish_aesni:
	lea esp, [esp-2596]
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+152]
	mov edx, DWORD PTR [ebp+160]
	or edx, DWORD PTR [ebp+164]
	je 20f
	jmp 21f
20:
	mov eax, ecx
21:
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 22f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
23:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 23b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
22:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebp]
	mov ecx, DWORD PTR [ebp+4]
	mov edx, DWORD PTR [ebp+8]
	mov ebx, DWORD PTR [ebp+12]
	mov edi, DWORD PTR [ebp+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2596]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-52]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_verify_aesni:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+180], eax
	mov ecx, 0
	mov ebx, DWORD PTR [ebp+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [ebp+196], eax
	mov DWORD PTR [ebp+200], eax
	mov DWORD PTR [ebp+204], eax
	mov DWORD PTR [ebp+208], eax
	mov edi, DWORD PTR [ebp+212]
	mov edx, ebp
	add edx, 196
	mov ecx, DWORD PTR [ebp+180]
25:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+152]
	mov edx, DWORD PTR [ebp+160]
	or edx, DWORD PTR [ebp+164]
	je 26f
	jmp 27f
26:
	mov eax, ecx
27:
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 28f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
28:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebp+240], eax
	mov DWORD PTR [ebp+244], eax
	mov DWORD PTR [ebp+248], eax
	mov DWORD PTR [ebp+252], eax
	mov edi, ebp
	add edi, 0
	mov edx, ebp
	add edx, 240
	mov ecx, DWORD PTR [ebp+180]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [ebp+240]
	xor eax, DWORD PTR [ebp+196]
	mov ecx, DWORD PTR [ebp+244]
	xor ecx, DWORD PTR [ebp+200]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+248]
	xor ecx, DWORD PTR [ebp+204]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+252]
	xor ecx, DWORD PTR [ebp+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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

vg_sm4_gcm_seal_aesni:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, ebp
	add esi, 16
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+212], eax
	mov eax, 0
	mov DWORD PTR [ebp+188], eax
	mov eax, DWORD PTR [ebp+192]
	cmp eax, 12
	je 20f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 22f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 23f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, eax
25:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 27f
	jmp 28f
27:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
28:
23:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 29f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
29:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 210f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
210:
22:
	mov eax, DWORD PTR [ebp+192]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 212f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
213:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 213b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
212:
	mov eax, DWORD PTR [ebp+188]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+192]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	jmp 21f
20:
	mov edi, DWORD PTR [ebp+272]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov eax, 16777216
	mov DWORD PTR [esi+12], eax
21:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebp+176]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+152]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 214f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 215f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 216f
	jmp 217f
216:
	mov ecx, eax
217:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 219f
	jmp 220f
219:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
220:
215:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 221f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
221:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 222f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
222:
214:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 224f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
225:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 225b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
224:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 226f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 227f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 228f
	jmp 229f
228:
	mov ecx, eax
229:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
230:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
227:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 231f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
231:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 232f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
233:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 233b
232:
226:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 234f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 235f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 236f
	jmp 237f
236:
	mov ecx, eax
237:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
238:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 238b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 239f
	jmp 240f
239:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
240:
235:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 241f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
241:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 242f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
242:
234:
	mov eax, DWORD PTR [ebp+172]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 244f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
244:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+172]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebp]
	mov ecx, DWORD PTR [ebp+4]
	mov edx, DWORD PTR [ebp+8]
	mov ebx, DWORD PTR [ebp+12]
	mov edi, DWORD PTR [ebp+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_open_aesni:
	lea esp, [esp-2616]
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2652]
	mov DWORD PTR [esp+36], eax
	mov eax, esp
	add eax, 44
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, ebp
	add esi, 16
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [ebp+180], eax
	mov eax, 0
	mov DWORD PTR [ebp+188], eax
	mov ecx, 0
	mov ebx, DWORD PTR [ebp+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [ebp+192]
	cmp eax, 12
	je 25f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 27f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 28f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 29f
	jmp 210f
29:
	mov ecx, eax
210:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 212f
	jmp 213f
212:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
213:
28:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 214f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
214:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 215f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
216:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
215:
27:
	mov eax, DWORD PTR [ebp+192]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
217:
	mov eax, DWORD PTR [ebp+188]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+192]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	jmp 26f
25:
	mov edi, DWORD PTR [ebp+272]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov eax, 16777216
	mov DWORD PTR [esi+12], eax
26:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebp+176]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+152]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 219f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 220f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 221f
	jmp 222f
221:
	mov ecx, eax
222:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 224f
	jmp 225f
224:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
225:
220:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 226f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
226:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 227f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
228:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 228b
227:
219:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 229f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
230:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
229:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 231f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 232f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 233f
	jmp 234f
233:
	mov ecx, eax
234:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
235:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 235b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 236f
	jmp 237f
236:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
237:
232:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 238f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
238:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 239f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
240:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 240b
239:
231:
	mov eax, DWORD PTR [ebp+172]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 241f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
242:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 242b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
241:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+172]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp+112], eax
	mov DWORD PTR [ebp+116], ecx
	mov DWORD PTR [ebp+120], edx
	mov DWORD PTR [ebp+124], ebx
	mov ebx, ebp
	add ebx, 112
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebp+196], eax
	mov DWORD PTR [ebp+200], eax
	mov DWORD PTR [ebp+204], eax
	mov DWORD PTR [ebp+208], eax
	mov edi, DWORD PTR [ebp+212]
	mov edx, ebp
	add edx, 196
	mov ecx, DWORD PTR [ebp+180]
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 0
	mov DWORD PTR [ebp+240], eax
	mov DWORD PTR [ebp+244], eax
	mov DWORD PTR [ebp+248], eax
	mov DWORD PTR [ebp+252], eax
	mov edi, ebp
	add edi, 112
	mov edx, ebp
	add edx, 240
	mov ecx, DWORD PTR [ebp+180]
244:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
	mov eax, DWORD PTR [ebp+240]
	xor eax, DWORD PTR [ebp+196]
	mov ecx, DWORD PTR [ebp+244]
	xor ecx, DWORD PTR [ebp+200]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+248]
	xor ecx, DWORD PTR [ebp+204]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+252]
	xor ecx, DWORD PTR [ebp+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [ebp+184], eax
	test eax, eax
	je 245f
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 246f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 247f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 248f
	jmp 249f
248:
	mov ecx, eax
249:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
250:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 250b
247:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 251f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
251:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 252f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
253:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 253b
252:
246:
245:
	mov eax, DWORD PTR [ebp+184]
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2616]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-72]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	lea esp, [esp+72]
	lea esp, [esp+4080]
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

vg_sm4_gcm_stream_encrypt:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 21f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 22f
	jmp 23f
22:
	mov ecx, eax
23:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
21:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 25f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
25:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 26f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
27:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
20:
	mov eax, DWORD PTR [ebp+172]
	test eax, eax
	je 28f
	mov eax, DWORD PTR [ebp+160]
	or eax, DWORD PTR [ebp+164]
	je 29f
	jmp 210f
29:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 211f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
211:
210:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 213f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 214f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 215f
	jmp 216f
215:
	mov ecx, eax
216:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 218f
	jmp 219f
218:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
219:
214:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 220f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
220:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 221f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
222:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
213:
28:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [ebp+172]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [ebp+160]
	or eax, DWORD PTR [ebp+164]
	je 21f
	jmp 22f
21:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
24:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
23:
22:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 25f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 26f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, eax
28:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 210f
	jmp 211f
210:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
211:
26:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 212f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
212:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 213f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
213:
25:
20:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+160]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 215f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 216f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 217f
	jmp 218f
217:
	mov ecx, eax
218:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
219:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 219b
216:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 220f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
220:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 221f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
215:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_finish:
	lea esp, [esp-2596]
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+152]
	mov edx, DWORD PTR [ebp+160]
	or edx, DWORD PTR [ebp+164]
	je 20f
	jmp 21f
20:
	mov eax, ecx
21:
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 22f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
23:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 23b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
22:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebp]
	mov ecx, DWORD PTR [ebp+4]
	mov edx, DWORD PTR [ebp+8]
	mov ebx, DWORD PTR [ebp+12]
	mov edi, DWORD PTR [ebp+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2596]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-52]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_stream_verify:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+180], eax
	mov ecx, 0
	mov ebx, DWORD PTR [ebp+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [ebp+196], eax
	mov DWORD PTR [ebp+200], eax
	mov DWORD PTR [ebp+204], eax
	mov DWORD PTR [ebp+208], eax
	mov edi, DWORD PTR [ebp+212]
	mov edx, ebp
	add edx, 196
	mov ecx, DWORD PTR [ebp+180]
25:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+152]
	mov edx, DWORD PTR [ebp+160]
	or edx, DWORD PTR [ebp+164]
	je 26f
	jmp 27f
26:
	mov eax, ecx
27:
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 28f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
28:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+160]
	mov ecx, DWORD PTR [ebp+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebp+240], eax
	mov DWORD PTR [ebp+244], eax
	mov DWORD PTR [ebp+248], eax
	mov DWORD PTR [ebp+252], eax
	mov edi, ebp
	add edi, 0
	mov edx, ebp
	add edx, 240
	mov ecx, DWORD PTR [ebp+180]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [ebp+240]
	xor eax, DWORD PTR [ebp+196]
	mov ecx, DWORD PTR [ebp+244]
	xor ecx, DWORD PTR [ebp+200]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+248]
	xor ecx, DWORD PTR [ebp+204]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+252]
	xor ecx, DWORD PTR [ebp+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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

vg_sm4_gcm_seal:
	lea esp, [esp-2600]
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, ebp
	add esi, 16
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+212], eax
	mov eax, 0
	mov DWORD PTR [ebp+188], eax
	mov eax, DWORD PTR [ebp+192]
	cmp eax, 12
	je 20f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 22f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 23f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, eax
25:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 27f
	jmp 28f
27:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
28:
23:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 29f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
29:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 210f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
210:
22:
	mov eax, DWORD PTR [ebp+192]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 212f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
213:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 213b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
212:
	mov eax, DWORD PTR [ebp+188]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+192]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	jmp 21f
20:
	mov edi, DWORD PTR [ebp+272]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov eax, 16777216
	mov DWORD PTR [esi+12], eax
21:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebp+176]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+152]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 214f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 215f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 216f
	jmp 217f
216:
	mov ecx, eax
217:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 219f
	jmp 220f
219:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
220:
215:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 221f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
221:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 222f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
222:
214:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 224f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
225:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 225b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
224:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 226f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 227f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 228f
	jmp 229f
228:
	mov ecx, eax
229:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
230:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
227:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 231f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
231:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 232f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
233:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 233b
232:
226:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 234f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 235f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 236f
	jmp 237f
236:
	mov ecx, eax
237:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
238:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 238b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 239f
	jmp 240f
239:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
240:
235:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 241f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
241:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 242f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
242:
234:
	mov eax, DWORD PTR [ebp+172]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 244f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
244:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+172]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp], eax
	mov DWORD PTR [ebp+4], ecx
	mov DWORD PTR [ebp+8], edx
	mov DWORD PTR [ebp+12], ebx
	mov ebx, ebp
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebp]
	mov ecx, DWORD PTR [ebp+4]
	mov edx, DWORD PTR [ebp+8]
	mov ebx, DWORD PTR [ebp+12]
	mov edi, DWORD PTR [ebp+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-56]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	ret
	.p2align 6

vg_sm4_gcm_open:
	lea esp, [esp-2616]
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2652]
	mov DWORD PTR [esp+36], eax
	mov eax, esp
	add eax, 44
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov DWORD PTR [eax+140], ebp
	mov ebp, eax
	mov esi, ebp
	add esi, 16
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [ebp+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [ebp+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [ebp+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [ebp+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [ebp+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [ebp+212], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [ebp+180], eax
	mov eax, 0
	mov DWORD PTR [ebp+188], eax
	mov ecx, 0
	mov ebx, DWORD PTR [ebp+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [ebp+192]
	cmp eax, 12
	je 25f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 27f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 28f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 29f
	jmp 210f
29:
	mov ecx, eax
210:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 212f
	jmp 213f
212:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
213:
28:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 214f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
214:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 215f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
216:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
215:
27:
	mov eax, DWORD PTR [ebp+192]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
217:
	mov eax, DWORD PTR [ebp+188]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+192]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 0
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	jmp 26f
25:
	mov edi, DWORD PTR [ebp+272]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov eax, 16777216
	mov DWORD PTR [esi+12], eax
26:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [ebp+176]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+152]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 219f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 220f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 221f
	jmp 222f
221:
	mov ecx, eax
222:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 224f
	jmp 225f
224:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
225:
220:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 226f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
226:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 227f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
228:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 228b
227:
219:
	mov eax, DWORD PTR [ebp+152]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 229f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
230:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
229:
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 231f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 232f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 233f
	jmp 234f
233:
	mov ecx, eax
234:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, DWORD PTR [ebp+280]
	add eax, ecx
	mov DWORD PTR [ebp+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
235:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 235b
	mov eax, DWORD PTR [ebp+280]
	cmp eax, 16
	je 236f
	jmp 237f
236:
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
237:
232:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 238f
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
238:
	mov ecx, DWORD PTR [ebp+276]
	test ecx, ecx
	je 239f
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 32
240:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 240b
239:
231:
	mov eax, DWORD PTR [ebp+172]
	and eax, 15
	mov DWORD PTR [ebp+280], eax
	mov ecx, DWORD PTR [ebp+280]
	test ecx, ecx
	je 241f
	mov eax, 0
	mov DWORD PTR [ebp+96], eax
	mov DWORD PTR [ebp+100], eax
	mov DWORD PTR [ebp+104], eax
	mov DWORD PTR [ebp+108], eax
	mov edi, esi
	add edi, 32
	mov edx, ebp
	add edx, 96
242:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 242b
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
241:
	mov eax, DWORD PTR [ebp+152]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+96], ecx
	mov DWORD PTR [ebp+100], eax
	mov eax, DWORD PTR [ebp+172]
	mov ecx, DWORD PTR [ebp+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [ebp+104], ecx
	mov DWORD PTR [ebp+108], eax
	mov ebx, ebp
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	add eax, 240
	mov edx, esi
	add edx, 16
	add ebp, 512
	push ebp
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub ebp, 512
	mov eax, DWORD PTR [esi+16]
	mov ecx, DWORD PTR [esi+20]
	mov edx, DWORD PTR [esi+24]
	mov ebx, DWORD PTR [esi+28]
	mov DWORD PTR [ebp+112], eax
	mov DWORD PTR [ebp+116], ecx
	mov DWORD PTR [ebp+120], edx
	mov DWORD PTR [ebp+124], ebx
	mov ebx, ebp
	add ebx, 112
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [ebp+196], eax
	mov DWORD PTR [ebp+200], eax
	mov DWORD PTR [ebp+204], eax
	mov DWORD PTR [ebp+208], eax
	mov edi, DWORD PTR [ebp+212]
	mov edx, ebp
	add edx, 196
	mov ecx, DWORD PTR [ebp+180]
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 0
	mov DWORD PTR [ebp+240], eax
	mov DWORD PTR [ebp+244], eax
	mov DWORD PTR [ebp+248], eax
	mov DWORD PTR [ebp+252], eax
	mov edi, ebp
	add edi, 112
	mov edx, ebp
	add edx, 240
	mov ecx, DWORD PTR [ebp+180]
244:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
	mov eax, DWORD PTR [ebp+240]
	xor eax, DWORD PTR [ebp+196]
	mov ecx, DWORD PTR [ebp+244]
	xor ecx, DWORD PTR [ebp+200]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+248]
	xor ecx, DWORD PTR [ebp+204]
	or eax, ecx
	mov ecx, DWORD PTR [ebp+252]
	xor ecx, DWORD PTR [ebp+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [ebp+184], eax
	test eax, eax
	je 245f
	mov eax, DWORD PTR [ebp+168]
	mov DWORD PTR [ebp+272], eax
	mov eax, DWORD PTR [ebp+172]
	mov DWORD PTR [ebp+276], eax
	mov eax, 0
	mov DWORD PTR [ebp+280], eax
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 246f
	mov eax, DWORD PTR [ebp+280]
	test eax, eax
	je 247f
	mov ecx, 16
	sub ecx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	cmp eax, ecx
	jb 248f
	jmp 249f
248:
	mov ecx, eax
249:
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	add edx, DWORD PTR [ebp+280]
	mov eax, DWORD PTR [ebp+276]
	sub eax, ecx
	mov DWORD PTR [ebp+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [ebp+272], eax
250:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 250b
247:
	mov ebx, DWORD PTR [ebp+272]
	mov edi, DWORD PTR [ebp+276]
	shr edi, 4
	mov eax, DWORD PTR [ebp+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [ebp+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [ebp+272], eax
	test edi, edi
	je 251f
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
251:
	mov eax, DWORD PTR [ebp+276]
	test eax, eax
	je 252f
	mov eax, 0
	mov DWORD PTR [esi+64], eax
	mov DWORD PTR [esi+68], eax
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+76], eax
	mov ebx, esi
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [ebp+144]
	mov edx, esi
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [ebp+272]
	mov edx, esi
	add edx, 64
	mov ecx, DWORD PTR [ebp+276]
253:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 253b
252:
246:
245:
	mov eax, DWORD PTR [ebp+184]
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [ebp+128]
	mov esi, DWORD PTR [ebp+132]
	mov edi, DWORD PTR [ebp+136]
	mov ebp, DWORD PTR [ebp+140]
	lea esp, [esp+2616]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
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
	movdqu XMMWORD PTR [esp+3600], xmm0
	movdqu XMMWORD PTR [esp+3616], xmm0
	movdqu XMMWORD PTR [esp+3632], xmm0
	movdqu XMMWORD PTR [esp+3648], xmm0
	movdqu XMMWORD PTR [esp+3664], xmm0
	movdqu XMMWORD PTR [esp+3680], xmm0
	movdqu XMMWORD PTR [esp+3696], xmm0
	movdqu XMMWORD PTR [esp+3712], xmm0
	movdqu XMMWORD PTR [esp+3728], xmm0
	movdqu XMMWORD PTR [esp+3744], xmm0
	movdqu XMMWORD PTR [esp+3760], xmm0
	movdqu XMMWORD PTR [esp+3776], xmm0
	movdqu XMMWORD PTR [esp+3792], xmm0
	movdqu XMMWORD PTR [esp+3808], xmm0
	movdqu XMMWORD PTR [esp+3824], xmm0
	movdqu XMMWORD PTR [esp+3840], xmm0
	movdqu XMMWORD PTR [esp+3856], xmm0
	movdqu XMMWORD PTR [esp+3872], xmm0
	movdqu XMMWORD PTR [esp+3888], xmm0
	movdqu XMMWORD PTR [esp+3904], xmm0
	movdqu XMMWORD PTR [esp+3920], xmm0
	movdqu XMMWORD PTR [esp+3936], xmm0
	movdqu XMMWORD PTR [esp+3952], xmm0
	movdqu XMMWORD PTR [esp+3968], xmm0
	movdqu XMMWORD PTR [esp+3984], xmm0
	movdqu XMMWORD PTR [esp+4000], xmm0
	movdqu XMMWORD PTR [esp+4016], xmm0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	lea esp, [esp-72]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	lea esp, [esp+72]
	lea esp, [esp+4080]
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
