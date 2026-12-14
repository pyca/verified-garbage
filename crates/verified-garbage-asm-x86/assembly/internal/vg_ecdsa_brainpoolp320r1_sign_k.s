// The functions of `src/internal/vg_ecdsa_brainpoolp320r1_sign_k.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp320r1_sign_k:
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_BRAINPOOLP320R1_COMB}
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
	mov eax, DWORD PTR [ebx+36]
	bswap eax
	mov DWORD PTR [edi+1304], eax
	mov eax, DWORD PTR [ebx+32]
	bswap eax
	mov DWORD PTR [edi+1308], eax
	mov eax, DWORD PTR [ebx+28]
	bswap eax
	mov DWORD PTR [edi+1312], eax
	mov eax, DWORD PTR [ebx+24]
	bswap eax
	mov DWORD PTR [edi+1316], eax
	mov eax, DWORD PTR [ebx+20]
	bswap eax
	mov DWORD PTR [edi+1320], eax
	mov eax, DWORD PTR [ebx+16]
	bswap eax
	mov DWORD PTR [edi+1324], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	mov DWORD PTR [edi+1328], eax
	mov eax, DWORD PTR [ebx+8]
	bswap eax
	mov DWORD PTR [edi+1332], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [edi+1336], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edi+1340], eax
	mov ebx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ebx+36]
	bswap eax
	mov DWORD PTR [edi+1344], eax
	mov eax, DWORD PTR [ebx+32]
	bswap eax
	mov DWORD PTR [edi+1348], eax
	mov eax, DWORD PTR [ebx+28]
	bswap eax
	mov DWORD PTR [edi+1352], eax
	mov eax, DWORD PTR [ebx+24]
	bswap eax
	mov DWORD PTR [edi+1356], eax
	mov eax, DWORD PTR [ebx+20]
	bswap eax
	mov DWORD PTR [edi+1360], eax
	mov eax, DWORD PTR [ebx+16]
	bswap eax
	mov DWORD PTR [edi+1364], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	mov DWORD PTR [edi+1368], eax
	mov eax, DWORD PTR [ebx+8]
	bswap eax
	mov DWORD PTR [edi+1372], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [edi+1376], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edi+1380], eax
	mov ebx, DWORD PTR [esp+12]
	mov eax, DWORD PTR [ebx+36]
	bswap eax
	mov DWORD PTR [edi+1384], eax
	mov eax, DWORD PTR [ebx+32]
	bswap eax
	mov DWORD PTR [edi+1388], eax
	mov eax, DWORD PTR [ebx+28]
	bswap eax
	mov DWORD PTR [edi+1392], eax
	mov eax, DWORD PTR [ebx+24]
	bswap eax
	mov DWORD PTR [edi+1396], eax
	mov eax, DWORD PTR [ebx+20]
	bswap eax
	mov DWORD PTR [edi+1400], eax
	mov eax, DWORD PTR [ebx+16]
	bswap eax
	mov DWORD PTR [edi+1404], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	mov DWORD PTR [edi+1408], eax
	mov eax, DWORD PTR [ebx+8]
	bswap eax
	mov DWORD PTR [edi+1412], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [edi+1416], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edi+1420], eax
	call {vg_brainpoolp320r1_consts}
	mov esi, 40
20:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+1304]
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
	mov esi, 40
21:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+544]
	mov ebx, esi
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, edi
	mov edx, eax
	and edx, 1
	mov BYTE PTR [ebx+4420], dl
	mov edx, eax
	shr edx, 1
	and edx, 1
	mov BYTE PTR [ebx+4421], dl
	mov edx, eax
	shr edx, 2
	and edx, 1
	mov BYTE PTR [ebx+4422], dl
	mov edx, eax
	shr edx, 3
	and edx, 1
	mov BYTE PTR [ebx+4423], dl
	mov edx, eax
	shr edx, 4
	and edx, 1
	mov BYTE PTR [ebx+4424], dl
	mov edx, eax
	shr edx, 5
	and edx, 1
	mov BYTE PTR [ebx+4425], dl
	mov edx, eax
	shr edx, 6
	and edx, 1
	mov BYTE PTR [ebx+4426], dl
	mov edx, eax
	shr edx, 7
	and edx, 1
	mov BYTE PTR [ebx+4427], dl
	test esi, esi
	jne 21b
	mov esi, 40
22:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+584]
	mov ebx, esi
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, edi
	mov edx, eax
	and edx, 1
	mov BYTE PTR [ebx+4744], dl
	mov edx, eax
	shr edx, 1
	and edx, 1
	mov BYTE PTR [ebx+4745], dl
	mov edx, eax
	shr edx, 2
	and edx, 1
	mov BYTE PTR [ebx+4746], dl
	mov edx, eax
	shr edx, 3
	and edx, 1
	mov BYTE PTR [ebx+4747], dl
	mov edx, eax
	shr edx, 4
	and edx, 1
	mov BYTE PTR [ebx+4748], dl
	mov edx, eax
	shr edx, 5
	and edx, 1
	mov BYTE PTR [ebx+4749], dl
	mov edx, eax
	shr edx, 6
	and edx, 1
	mov BYTE PTR [ebx+4750], dl
	mov edx, eax
	shr edx, 7
	and edx, 1
	mov BYTE PTR [ebx+4751], dl
	test esi, esi
	jne 22b
	call {vg_brainpoolp320r1_comb}
	mov eax, DWORD PTR [edi+264]
	mov DWORD PTR [edi+1224], eax
	mov eax, DWORD PTR [edi+268]
	mov DWORD PTR [edi+1228], eax
	mov eax, DWORD PTR [edi+272]
	mov DWORD PTR [edi+1232], eax
	mov eax, DWORD PTR [edi+276]
	mov DWORD PTR [edi+1236], eax
	mov eax, DWORD PTR [edi+280]
	mov DWORD PTR [edi+1240], eax
	mov eax, DWORD PTR [edi+284]
	mov DWORD PTR [edi+1244], eax
	mov eax, DWORD PTR [edi+288]
	mov DWORD PTR [edi+1248], eax
	mov eax, DWORD PTR [edi+292]
	mov DWORD PTR [edi+1252], eax
	mov eax, DWORD PTR [edi+296]
	mov DWORD PTR [edi+1256], eax
	mov eax, DWORD PTR [edi+300]
	mov DWORD PTR [edi+1260], eax
	mov esi, 320
23:
	sub esi, 1
	mov eax, 1224
	mov ecx, 1224
	mov edx, 1224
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
	mov ecx, 1224
	mov edx, 1264
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+4420]
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1224]
	mov edx, DWORD PTR [edi+1264]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1224], eax
	mov eax, DWORD PTR [edi+1228]
	mov edx, DWORD PTR [edi+1268]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1228], eax
	mov eax, DWORD PTR [edi+1232]
	mov edx, DWORD PTR [edi+1272]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1232], eax
	mov eax, DWORD PTR [edi+1236]
	mov edx, DWORD PTR [edi+1276]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1236], eax
	mov eax, DWORD PTR [edi+1240]
	mov edx, DWORD PTR [edi+1280]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1240], eax
	mov eax, DWORD PTR [edi+1244]
	mov edx, DWORD PTR [edi+1284]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1244], eax
	mov eax, DWORD PTR [edi+1248]
	mov edx, DWORD PTR [edi+1288]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1248], eax
	mov eax, DWORD PTR [edi+1252]
	mov edx, DWORD PTR [edi+1292]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1252], eax
	mov eax, DWORD PTR [edi+1256]
	mov edx, DWORD PTR [edi+1296]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1256], eax
	mov eax, DWORD PTR [edi+1260]
	mov edx, DWORD PTR [edi+1300]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1260], eax
	test esi, esi
	jne 23b
	mov eax, 1224
	mov ecx, 624
	mov edx, 1424
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 224
	mov ecx, 1424
	mov edx, 1464
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 184
	mov ecx, 1464
	mov edx, 1504
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_add_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 464
	mov ecx, 1304
	mov edx, 1544
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	call {vg_ec5_check_d}
	call {vg_ec5_check_k}
	mov edx, DWORD PTR [edi+1504]
	or edx, DWORD PTR [edi+1508]
	or edx, DWORD PTR [edi+1512]
	or edx, DWORD PTR [edi+1516]
	or edx, DWORD PTR [edi+1520]
	or edx, DWORD PTR [edi+1524]
	or edx, DWORD PTR [edi+1528]
	or edx, DWORD PTR [edi+1532]
	or edx, DWORD PTR [edi+1536]
	or edx, DWORD PTR [edi+1540]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+1824]
	and eax, edx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+504]
	mov DWORD PTR [edi+1224], eax
	mov eax, DWORD PTR [edi+508]
	mov DWORD PTR [edi+1228], eax
	mov eax, DWORD PTR [edi+512]
	mov DWORD PTR [edi+1232], eax
	mov eax, DWORD PTR [edi+516]
	mov DWORD PTR [edi+1236], eax
	mov eax, DWORD PTR [edi+520]
	mov DWORD PTR [edi+1240], eax
	mov eax, DWORD PTR [edi+524]
	mov DWORD PTR [edi+1244], eax
	mov eax, DWORD PTR [edi+528]
	mov DWORD PTR [edi+1248], eax
	mov eax, DWORD PTR [edi+532]
	mov DWORD PTR [edi+1252], eax
	mov eax, DWORD PTR [edi+536]
	mov DWORD PTR [edi+1256], eax
	mov eax, DWORD PTR [edi+540]
	mov DWORD PTR [edi+1260], eax
	mov esi, 320
24:
	sub esi, 1
	mov eax, 1224
	mov ecx, 1224
	mov edx, 1224
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1544
	mov ecx, 1224
	mov edx, 1264
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+4744]
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1224]
	mov edx, DWORD PTR [edi+1264]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1224], eax
	mov eax, DWORD PTR [edi+1228]
	mov edx, DWORD PTR [edi+1268]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1228], eax
	mov eax, DWORD PTR [edi+1232]
	mov edx, DWORD PTR [edi+1272]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1232], eax
	mov eax, DWORD PTR [edi+1236]
	mov edx, DWORD PTR [edi+1276]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1236], eax
	mov eax, DWORD PTR [edi+1240]
	mov edx, DWORD PTR [edi+1280]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1240], eax
	mov eax, DWORD PTR [edi+1244]
	mov edx, DWORD PTR [edi+1284]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1244], eax
	mov eax, DWORD PTR [edi+1248]
	mov edx, DWORD PTR [edi+1288]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1248], eax
	mov eax, DWORD PTR [edi+1252]
	mov edx, DWORD PTR [edi+1292]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1252], eax
	mov eax, DWORD PTR [edi+1256]
	mov edx, DWORD PTR [edi+1296]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1256], eax
	mov eax, DWORD PTR [edi+1260]
	mov edx, DWORD PTR [edi+1300]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1260], eax
	test esi, esi
	jne 24b
	mov eax, 464
	mov ecx, 1504
	mov edx, 1584
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 464
	mov ecx, 1344
	mov edx, 1624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 464
	mov ecx, 1384
	mov edx, 1664
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1624
	mov ecx, 1584
	mov edx, 1704
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1664
	mov ecx, 1704
	mov edx, 1704
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_add_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1704
	mov ecx, 1224
	mov edx, 1744
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 224
	mov ecx, 1744
	mov edx, 1784
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp320r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [edi+1784]
	or edx, DWORD PTR [edi+1788]
	or edx, DWORD PTR [edi+1792]
	or edx, DWORD PTR [edi+1796]
	or edx, DWORD PTR [edi+1800]
	or edx, DWORD PTR [edi+1804]
	or edx, DWORD PTR [edi+1808]
	or edx, DWORD PTR [edi+1812]
	or edx, DWORD PTR [edi+1816]
	or edx, DWORD PTR [edi+1820]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+1824]
	and eax, edx
	mov DWORD PTR [edi+1824], eax
	mov ecx, DWORD PTR [edi+1824]
	mov ebx, DWORD PTR [esp+4]
	mov eax, DWORD PTR [edi+1504]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+36], eax
	mov eax, DWORD PTR [edi+1508]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+32], eax
	mov eax, DWORD PTR [edi+1512]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [edi+1516]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+24], eax
	mov eax, DWORD PTR [edi+1520]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+20], eax
	mov eax, DWORD PTR [edi+1524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [edi+1528]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+12], eax
	mov eax, DWORD PTR [edi+1532]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [edi+1536]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [edi+1540]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [edi+1784]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+76], eax
	mov eax, DWORD PTR [edi+1788]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+72], eax
	mov eax, DWORD PTR [edi+1792]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+68], eax
	mov eax, DWORD PTR [edi+1796]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+64], eax
	mov eax, DWORD PTR [edi+1800]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, DWORD PTR [edi+1804]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [edi+1808]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [edi+1812]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [edi+1816]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+44], eax
	mov eax, DWORD PTR [edi+1820]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+40], eax
	mov eax, ecx
	and eax, 1
	mov edx, edi
	mov ebx, DWORD PTR [edx]
	mov esi, DWORD PTR [edx+4]
	mov ebp, DWORD PTR [edx+12]
	mov edi, DWORD PTR [edx+8]
	ret
	.p2align 6
