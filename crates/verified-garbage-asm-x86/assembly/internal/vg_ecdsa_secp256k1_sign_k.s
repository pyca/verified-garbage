// The functions of `src/internal/vg_ecdsa_secp256k1_sign_k.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_secp256k1_sign_k:
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_SECP256K1_COMB}
	pop ecx
	mov edx, DWORD PTR [esp+20]
	mov DWORD PTR [edx+60], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov DWORD PTR [eax+12], ebp
	mov edi, eax
	mov ebx, DWORD PTR [esp+16]
	mov eax, DWORD PTR [ebx+28]
	bswap eax
	mov DWORD PTR [edi+1056], eax
	mov eax, DWORD PTR [ebx+24]
	bswap eax
	mov DWORD PTR [edi+1060], eax
	mov eax, DWORD PTR [ebx+20]
	bswap eax
	mov DWORD PTR [edi+1064], eax
	mov eax, DWORD PTR [ebx+16]
	bswap eax
	mov DWORD PTR [edi+1068], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	mov DWORD PTR [edi+1072], eax
	mov eax, DWORD PTR [ebx+8]
	bswap eax
	mov DWORD PTR [edi+1076], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [edi+1080], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edi+1084], eax
	mov ebx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ebx+28]
	bswap eax
	mov DWORD PTR [edi+1088], eax
	mov eax, DWORD PTR [ebx+24]
	bswap eax
	mov DWORD PTR [edi+1092], eax
	mov eax, DWORD PTR [ebx+20]
	bswap eax
	mov DWORD PTR [edi+1096], eax
	mov eax, DWORD PTR [ebx+16]
	bswap eax
	mov DWORD PTR [edi+1100], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	mov DWORD PTR [edi+1104], eax
	mov eax, DWORD PTR [ebx+8]
	bswap eax
	mov DWORD PTR [edi+1108], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [edi+1112], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edi+1116], eax
	mov ebx, DWORD PTR [esp+12]
	mov eax, DWORD PTR [ebx+28]
	bswap eax
	mov DWORD PTR [edi+1120], eax
	mov eax, DWORD PTR [ebx+24]
	bswap eax
	mov DWORD PTR [edi+1124], eax
	mov eax, DWORD PTR [ebx+20]
	bswap eax
	mov DWORD PTR [edi+1128], eax
	mov eax, DWORD PTR [ebx+16]
	bswap eax
	mov DWORD PTR [edi+1132], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	mov DWORD PTR [edi+1136], eax
	mov eax, DWORD PTR [ebx+8]
	bswap eax
	mov DWORD PTR [edi+1140], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [edi+1144], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edi+1148], eax
	call {vg_secp256k1_consts}
	mov esi, 32
20:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+1056]
	mov ebx, esi
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, edi
	mov edx, eax
	and edx, 1
	mov BYTE PTR [ebx+4096], dl
	mov edx, eax
	shr edx, 1
	and edx, 1
	mov BYTE PTR [ebx+4097], dl
	mov edx, eax
	shr edx, 2
	and edx, 1
	mov BYTE PTR [ebx+4098], dl
	mov edx, eax
	shr edx, 3
	and edx, 1
	mov BYTE PTR [ebx+4099], dl
	mov edx, eax
	shr edx, 4
	and edx, 1
	mov BYTE PTR [ebx+4100], dl
	mov edx, eax
	shr edx, 5
	and edx, 1
	mov BYTE PTR [ebx+4101], dl
	mov edx, eax
	shr edx, 6
	and edx, 1
	mov BYTE PTR [ebx+4102], dl
	mov edx, eax
	shr edx, 7
	and edx, 1
	mov BYTE PTR [ebx+4103], dl
	test esi, esi
	jne 20b
	call {vg_secp256k1_comb}
	mov eax, -769313487
	mov DWORD PTR [edi+1856], eax
	mov eax, 0
	mov DWORD PTR [edi+1860], eax
	mov eax, -1779011328
	mov DWORD PTR [edi+1864], eax
	mov eax, 733078327
	mov DWORD PTR [edi+1868], eax
	mov eax, 750336
	mov DWORD PTR [edi+1872], eax
	mov eax, 256
	mov DWORD PTR [edi+1876], eax
	mov eax, 0
	mov DWORD PTR [edi+1880], eax
	mov eax, 0
	mov DWORD PTR [edi+1884], eax
	mov eax, 0
	mov DWORD PTR [edi+1888], eax
	mov eax, -977
	mov DWORD PTR [edi+1892], eax
	mov eax, 1779011326
	mov DWORD PTR [edi+1896], eax
	mov eax, -733078328
	mov DWORD PTR [edi+1900], eax
	mov eax, -750337
	mov DWORD PTR [edi+1904], eax
	mov eax, -257
	mov DWORD PTR [edi+1908], eax
	mov eax, -1
	mov DWORD PTR [edi+1912], eax
	mov eax, -1
	mov DWORD PTR [edi+1916], eax
	mov eax, -1
	mov DWORD PTR [edi+1920], eax
	call {vg_inv256_mod_p}
	mov eax, 1672
	mov ecx, 1608
	mov edx, 992
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 992
	mov ecx, 512
	mov edx, 1152
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 192
	mov ecx, 1152
	mov edx, 1184
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 160
	mov ecx, 1184
	mov edx, 1216
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_add_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 384
	mov ecx, 1056
	mov edx, 1248
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	call {vg_ec4_check_d}
	call {vg_ec4_check_k}
	mov edx, DWORD PTR [edi+1216]
	or edx, DWORD PTR [edi+1220]
	or edx, DWORD PTR [edi+1224]
	or edx, DWORD PTR [edi+1228]
	or edx, DWORD PTR [edi+1232]
	or edx, DWORD PTR [edi+1236]
	or edx, DWORD PTR [edi+1240]
	or edx, DWORD PTR [edi+1244]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+1472]
	and eax, edx
	mov DWORD PTR [edi+1472], eax
	mov eax, 1435021631
	mov DWORD PTR [edi+1856], eax
	mov eax, -1302669848
	mov DWORD PTR [edi+1860], eax
	mov eax, -1760888161
	mov DWORD PTR [edi+1864], eax
	mov eax, 1729451016
	mov DWORD PTR [edi+1868], eax
	mov eax, -1387238329
	mov DWORD PTR [edi+1872], eax
	mov eax, -1842979492
	mov DWORD PTR [edi+1876], eax
	mov eax, -793585044
	mov DWORD PTR [edi+1880], eax
	mov eax, -1290582031
	mov DWORD PTR [edi+1884], eax
	mov eax, -284070479
	mov DWORD PTR [edi+1888], eax
	mov eax, 500919129
	mov DWORD PTR [edi+1892], eax
	mov eax, 684155885
	mov DWORD PTR [edi+1896], eax
	mov eax, 1211321395
	mov DWORD PTR [edi+1900], eax
	mov eax, 224293023
	mov DWORD PTR [edi+1904], eax
	mov eax, 1842979490
	mov DWORD PTR [edi+1908], eax
	mov eax, 793585043
	mov DWORD PTR [edi+1912], eax
	mov eax, 1290582030
	mov DWORD PTR [edi+1916], eax
	mov eax, 284070478
	mov DWORD PTR [edi+1920], eax
	call {vg_inv256_mod_n}
	mov eax, 1672
	mov ecx, 1608
	mov edx, 992
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 384
	mov ecx, 1216
	mov edx, 1280
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 384
	mov ecx, 1088
	mov edx, 1312
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 384
	mov ecx, 1120
	mov edx, 1344
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1312
	mov ecx, 1280
	mov edx, 1376
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1344
	mov ecx, 1376
	mov edx, 1376
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_add_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1376
	mov ecx, 992
	mov edx, 1408
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 192
	mov ecx, 1408
	mov edx, 1440
	push eax
	push ecx
	push edx
	push edi
	call {vg_secp256k1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [edi+1440]
	or edx, DWORD PTR [edi+1444]
	or edx, DWORD PTR [edi+1448]
	or edx, DWORD PTR [edi+1452]
	or edx, DWORD PTR [edi+1456]
	or edx, DWORD PTR [edi+1460]
	or edx, DWORD PTR [edi+1464]
	or edx, DWORD PTR [edi+1468]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+1472]
	and eax, edx
	mov DWORD PTR [edi+1472], eax
	mov ecx, DWORD PTR [edi+1472]
	mov ebx, DWORD PTR [esp+4]
	mov eax, DWORD PTR [edi+1216]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [edi+1220]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+24], eax
	mov eax, DWORD PTR [edi+1224]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+20], eax
	mov eax, DWORD PTR [edi+1228]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [edi+1232]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+12], eax
	mov eax, DWORD PTR [edi+1236]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [edi+1240]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [edi+1244]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [edi+1440]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, DWORD PTR [edi+1444]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [edi+1448]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [edi+1452]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [edi+1456]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+44], eax
	mov eax, DWORD PTR [edi+1460]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+40], eax
	mov eax, DWORD PTR [edi+1464]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+36], eax
	mov eax, DWORD PTR [edi+1468]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+32], eax
	mov eax, ecx
	and eax, 1
	mov edx, edi
	mov ebx, DWORD PTR [edx]
	mov esi, DWORD PTR [edx+4]
	mov ebp, DWORD PTR [edx+12]
	mov edi, DWORD PTR [edx+8]
	ret
	.p2align 6
