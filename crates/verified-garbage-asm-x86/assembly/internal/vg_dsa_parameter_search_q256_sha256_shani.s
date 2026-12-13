// The functions of `src/internal/vg_dsa_parameter_search_q256_sha256_shani.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_parameter_search_q256_sha256_shani:
20:
	mov eax, DWORD PTR [edi+7176]
	cmp eax, 0
	je 21f
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 32
	jb 23f
	mov ecx, DWORD PTR [edi+7244]
	mov eax, DWORD PTR [edi+7188]
	add eax, ecx
	mov DWORD PTR [edi+7172], eax
	add ecx, 32
	mov DWORD PTR [edi+7196], ecx
	mov esi, DWORD PTR [edi+7172]
	mov ebx, edi
	add ebx, 7328
	mov ecx, 32
25:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 25b
	mov ebx, edi
	add ebx, 7296
	mov ecx, 1779033703
	mov DWORD PTR [ebx], ecx
	mov ecx, -1150833019
	mov DWORD PTR [ebx+4], ecx
	mov ecx, 1013904242
	mov DWORD PTR [ebx+8], ecx
	mov ecx, -1521486534
	mov DWORD PTR [ebx+12], ecx
	mov ecx, 1359893119
	mov DWORD PTR [ebx+16], ecx
	mov ecx, -1694144372
	mov DWORD PTR [ebx+20], ecx
	mov ecx, 528734635
	mov DWORD PTR [ebx+24], ecx
	mov ecx, 1541459225
	mov DWORD PTR [ebx+28], ecx
	mov ecx, 128
	mov DWORD PTR [ebx+64], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+68], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+72], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+76], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+80], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+84], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+88], ecx
	mov ecx, 65536
	mov DWORD PTR [ebx+92], ecx
	mov eax, ebx
	add eax, 32
	mov ebp, edi
	add ebp, 7424
	mov ecx, 1
	push ebp
	push ecx
	push eax
	push ebx
	call {vg_sha256_compress_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, edi
	add ebx, 7296
	mov eax, edi
	add eax, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [ebx]
	bswap ecx
	mov DWORD PTR [eax], ecx
	mov ecx, DWORD PTR [ebx+4]
	bswap ecx
	mov DWORD PTR [eax+4], ecx
	mov ecx, DWORD PTR [ebx+8]
	bswap ecx
	mov DWORD PTR [eax+8], ecx
	mov ecx, DWORD PTR [ebx+12]
	bswap ecx
	mov DWORD PTR [eax+12], ecx
	mov ecx, DWORD PTR [ebx+16]
	bswap ecx
	mov DWORD PTR [eax+16], ecx
	mov ecx, DWORD PTR [ebx+20]
	bswap ecx
	mov DWORD PTR [eax+20], ecx
	mov ecx, DWORD PTR [ebx+24]
	bswap ecx
	mov DWORD PTR [eax+24], ecx
	mov ecx, DWORD PTR [ebx+28]
	bswap ecx
	mov DWORD PTR [eax+28], ecx
	mov edx, edi
	add edx, DWORD PTR [esp+44]
	movzx eax, BYTE PTR [edx]
	or eax, 128
	mov BYTE PTR [edx], al
	movzx eax, BYTE PTR [edx+31]
	or eax, 1
	mov BYTE PTR [edx+31], al
	mov esi, edi
	add esi, DWORD PTR [esp+44]
	mov ebx, edi
	add ebx, 16448
	mov ecx, 32
26:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 26b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 27f
	jmp 28f
27:
	mov edx, DWORD PTR [edi+7188]
28:
	mov eax, edi
	add eax, 14848
	mov ecx, 1480
	mov ebp, edi
	add ebp, 7200
	push ebp
	push ebx
	push edx
	push ecx
	push eax
	call {vg_dsa_probable_prime_256}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	mov DWORD PTR [edi+7208], eax
	cmp eax, 0
	je 29f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
29:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 210f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 212f
	jmp 213f
212:
	mov eax, 0
	mov DWORD PTR [edi+7212], eax
	mov eax, 1
	mov DWORD PTR [edi+7216], eax
	mov eax, 4
	mov DWORD PTR [edi+7220], eax
214:
	mov eax, edi
	add eax, DWORD PTR [esp+48]
	mov DWORD PTR [edi+7988], eax
	mov eax, 0
	mov DWORD PTR [edi+7984], eax
215:
	mov esi, DWORD PTR [edi+7172]
	mov ebx, edi
	add ebx, 7328
	mov ecx, 32
216:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 216b
	mov edx, edi
	add edx, 7359
	mov ecx, DWORD PTR [edi+7216]
	add ecx, DWORD PTR [edi+7984]
	mov esi, 32
217:
	movzx eax, BYTE PTR [edx]
	add eax, ecx
	mov BYTE PTR [edx], al
	shr eax, 8
	mov ecx, eax
	sub edx, 1
	sub esi, 1
	cmp esi, 0
	jne 217b
	mov esi, DWORD PTR [edi+7988]
	mov ebx, edi
	add ebx, 7296
	mov ecx, 1779033703
	mov DWORD PTR [ebx], ecx
	mov ecx, -1150833019
	mov DWORD PTR [ebx+4], ecx
	mov ecx, 1013904242
	mov DWORD PTR [ebx+8], ecx
	mov ecx, -1521486534
	mov DWORD PTR [ebx+12], ecx
	mov ecx, 1359893119
	mov DWORD PTR [ebx+16], ecx
	mov ecx, -1694144372
	mov DWORD PTR [ebx+20], ecx
	mov ecx, 528734635
	mov DWORD PTR [ebx+24], ecx
	mov ecx, 1541459225
	mov DWORD PTR [ebx+28], ecx
	mov ecx, 128
	mov DWORD PTR [ebx+64], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+68], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+72], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+76], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+80], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+84], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+88], ecx
	mov ecx, 65536
	mov DWORD PTR [ebx+92], ecx
	mov eax, ebx
	add eax, 32
	mov ebp, edi
	add ebp, 7424
	mov ecx, 1
	push ebp
	push ecx
	push eax
	push ebx
	call {vg_sha256_compress_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, edi
	add ebx, 7296
	mov eax, esi
	mov ecx, DWORD PTR [ebx]
	bswap ecx
	mov DWORD PTR [eax], ecx
	mov ecx, DWORD PTR [ebx+4]
	bswap ecx
	mov DWORD PTR [eax+4], ecx
	mov ecx, DWORD PTR [ebx+8]
	bswap ecx
	mov DWORD PTR [eax+8], ecx
	mov ecx, DWORD PTR [ebx+12]
	bswap ecx
	mov DWORD PTR [eax+12], ecx
	mov ecx, DWORD PTR [ebx+16]
	bswap ecx
	mov DWORD PTR [eax+16], ecx
	mov ecx, DWORD PTR [ebx+20]
	bswap ecx
	mov DWORD PTR [eax+20], ecx
	mov ecx, DWORD PTR [ebx+24]
	bswap ecx
	mov DWORD PTR [eax+24], ecx
	mov ecx, DWORD PTR [ebx+28]
	bswap ecx
	mov DWORD PTR [eax+28], ecx
	mov eax, DWORD PTR [edi+7988]
	sub eax, 32
	mov DWORD PTR [edi+7988], eax
	mov eax, DWORD PTR [edi+7984]
	add eax, 1
	mov DWORD PTR [edi+7984], eax
	cmp eax, DWORD PTR [esp+16]
	jne 215b
	movzx eax, BYTE PTR [edi+8032]
	or eax, 128
	mov BYTE PTR [edi+8032], al
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	movzx eax, BYTE PTR [edx+8031]
	or eax, 1
	mov BYTE PTR [edx+8031], al
	mov esi, edi
	add esi, 8032
	mov ecx, DWORD PTR [esp+4]
	mov eax, 0
	mov ebp, edi
218:
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 218b
	mov ebx, edi
	add ebx, 9728
	add esi, ecx
	sub esi, 1
219:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 219b
	mov esi, edi
	add esi, 8032
	mov ecx, DWORD PTR [esp+4]
	mov eax, 0
	mov ebp, edi
220:
	mov DWORD PTR [ebp+11328], eax
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 220b
	mov ebx, edi
	add ebx, 11328
	add esi, ecx
	sub esi, 1
221:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 221b
	mov esi, edi
	add esi, DWORD PTR [esp+44]
	mov ecx, 32
	mov eax, 0
	mov ebp, edi
222:
	mov DWORD PTR [ebp+12928], eax
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 222b
	mov ebx, edi
	add ebx, 12928
	add esi, ecx
	sub esi, 1
223:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 223b
	mov eax, 0
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	mov DWORD PTR [edx+12928], eax
	mov ecx, 0
	mov ebp, edi
224:
	mov eax, DWORD PTR [ebp+12928]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12928]
	mov DWORD PTR [ebp+10528], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+8]
	cmp ebp, edx
	jne 224b
	mov eax, 0
	mov ebp, edi
225:
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+8]
	cmp ebp, edx
	jne 225b
	mov esi, DWORD PTR [esp+12]
226:
	mov ecx, 0
	mov ebp, edi
227:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 227b
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	mov ebp, edi
228:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 228b
	mov ecx, 0
	mov ebp, edi
229:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+8]
	cmp ebp, edx
	jne 229b
	mov ecx, 0
	mov ebp, edi
230:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+8]
	cmp ebp, edx
	jne 230b
	mov eax, DWORD PTR [edi+10128]
	add eax, ebx
	mov DWORD PTR [edi+10128], eax
	mov ecx, 0
	mov ebp, edi
231:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10528]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+8]
	cmp ebp, edx
	jne 231b
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov ebp, edi
232:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+8]
	cmp ebp, edx
	jne 232b
	mov eax, DWORD PTR [edi+9728]
	add eax, ebx
	mov DWORD PTR [edi+9728], eax
	sub esi, 1
	cmp esi, 0
	jne 226b
	mov ecx, 0
	mov ebp, edi
233:
	mov eax, DWORD PTR [ebp+11328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+11728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 233b
	mov ecx, 0
	mov ebp, edi
234:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+12128], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 234b
	mov eax, 0
	mov ebp, edi
235:
	mov DWORD PTR [ebp+12528], eax
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 235b
	mov eax, 1
	mov DWORD PTR [edi+12528], eax
	mov ecx, 0
	mov ebp, edi
236:
	mov eax, DWORD PTR [ebp+11728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12528]
	mov DWORD PTR [ebp+13728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 236b
	mov ebx, edi
	add ebx, 8448
	mov ecx, DWORD PTR [esp+4]
	mov esi, edi
	add esi, 13728
	add esi, ecx
	sub esi, 1
237:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 237b
	movzx eax, BYTE PTR [edi+8448]
	and eax, 128
	cmp eax, 0
	je 238f
	mov esi, edi
	add esi, 8448
	mov ebx, edi
	add ebx, DWORD PTR [esp+52]
	mov ecx, DWORD PTR [esp+4]
239:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 239b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 240f
	jmp 241f
240:
	mov edx, DWORD PTR [edi+7188]
241:
	mov eax, edi
	add eax, 14848
	mov ecx, 1480
	mov ebp, edi
	add ebp, 7200
	mov esi, DWORD PTR [esp+4]
	cmp esi, 256
	je 242f
	push ebp
	push ebx
	push edx
	push ecx
	push eax
	call {vg_dsa_probable_prime_3072}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	jmp 243f
242:
	push ebp
	push ebx
	push edx
	push ecx
	push eax
	call {vg_dsa_probable_prime_2048}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
243:
	mov DWORD PTR [edi+7208], eax
	cmp eax, 0
	je 244f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
244:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 245f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 247f
	jmp 248f
247:
	mov eax, 1
	mov DWORD PTR [edi+7220], eax
248:
	jmp 246f
245:
	mov eax, 0
	mov DWORD PTR [edi+7220], eax
246:
238:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 249f
	jmp 250f
249:
	mov eax, DWORD PTR [edi+7212]
	add eax, 1
	mov DWORD PTR [edi+7212], eax
	mov ecx, DWORD PTR [edi+7216]
	add ecx, DWORD PTR [esp+16]
	mov DWORD PTR [edi+7216], ecx
	cmp eax, DWORD PTR [esp+20]
	je 251f
	jmp 252f
251:
	mov eax, 2
	mov DWORD PTR [edi+7220], eax
252:
250:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 214b
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 0
	je 253f
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 1
	je 255f
	jmp 256f
255:
	mov ecx, DWORD PTR [edi+7196]
	mov eax, DWORD PTR [edi+7188]
	add eax, ecx
	mov DWORD PTR [edi+7248], eax
	mov eax, DWORD PTR [edi+7192]
	sub eax, ecx
	mov DWORD PTR [edi+7252], eax
	cmp eax, DWORD PTR [esp+24]
	jb 257f
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+7252], eax
257:
	mov eax, DWORD PTR [edi+7248]
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7252]
	mov DWORD PTR [edi+7228], eax
	mov eax, 4
	mov DWORD PTR [edi+7232], eax
258:
	mov eax, DWORD PTR [edi+7228]
	cmp eax, DWORD PTR [esp+4]
	jb 259f
	mov esi, DWORD PTR [edi+7224]
	mov ecx, DWORD PTR [esp+4]
	mov eax, 0
	mov ebp, edi
261:
	mov DWORD PTR [ebp+13328], eax
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 261b
	mov ebx, edi
	add ebx, 13328
	add esi, ecx
	sub esi, 1
262:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 262b
	mov ecx, 0
	mov ebp, edi
263:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+13328]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 263b
	mov DWORD PTR [edi+7240], ecx
	mov ecx, 0
	mov ebp, edi
264:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+11728]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, DWORD PTR [esp+4]
	cmp ebp, edx
	jne 264b
	and ecx, DWORD PTR [edi+7240]
	cmp ecx, 0
	je 265f
	mov eax, DWORD PTR [esp+4]
	cmp eax, 256
	je 266f
	mov ecx, 0
	mov ebp, edi
268:
	mov eax, DWORD PTR [ebp+13728]
	mov edx, DWORD PTR [ebp+13728]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+64], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 268b
	mov ecx, 0
	mov ebp, edi
269:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, DWORD PTR [ebp+13328]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3944], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 269b
	mov ecx, 0
	mov ebp, edi
270:
	mov eax, DWORD PTR [ebp+12128]
	mov edx, DWORD PTR [ebp+12128]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 356
	cmp ebp, edx
	jne 270b
	mov eax, 356
	push eax
	push edi
	call {vg_dsa_pow_48}
	pop eax
	pop eax
	mov ecx, 0
	mov ebp, edi
271:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4720]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 271b
	cmp ecx, 0
	je 272f
	mov ebx, edi
	add ebx, 8864
	mov ecx, 384
	mov esi, edi
	add esi, 4720
	add esi, ecx
	sub esi, 1
273:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 273b
	mov eax, 1
	mov DWORD PTR [edi+7232], eax
272:
	jmp 267f
266:
	mov ecx, 0
	mov ebp, edi
274:
	mov eax, DWORD PTR [ebp+13728]
	mov edx, DWORD PTR [ebp+13728]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+64], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 274b
	mov ecx, 0
	mov ebp, edi
275:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, DWORD PTR [ebp+13328]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2664], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 275b
	mov ecx, 0
	mov ebp, edi
276:
	mov eax, DWORD PTR [ebp+12128]
	mov edx, DWORD PTR [ebp+12128]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 276b
	mov eax, 228
	push eax
	push edi
	call {vg_dsa_pow_32}
	pop eax
	pop eax
	mov ecx, 0
	mov ebp, edi
277:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3184]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 277b
	cmp ecx, 0
	je 278f
	mov ebx, edi
	add ebx, 8736
	mov ecx, 256
	mov esi, edi
	add esi, 3184
	add esi, ecx
	sub esi, 1
279:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 279b
	mov eax, 1
	mov DWORD PTR [edi+7232], eax
278:
267:
265:
	mov eax, DWORD PTR [edi+7224]
	add eax, DWORD PTR [esp+4]
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7228]
	sub eax, DWORD PTR [esp+4]
	mov DWORD PTR [edi+7228], eax
	jmp 260f
259:
	mov eax, 2
	mov DWORD PTR [edi+7232], eax
260:
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 4
	je 258b
	mov eax, DWORD PTR [edi+7224]
	mov ecx, DWORD PTR [edi+7188]
	sub eax, ecx
	mov DWORD PTR [edi+7196], eax
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 1
	je 280f
	mov eax, DWORD PTR [edi+7252]
	cmp eax, DWORD PTR [esp+24]
	jb 282f
	jmp 283f
282:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
283:
	jmp 281f
280:
	mov eax, edi
	add eax, 8448
	mov ecx, DWORD PTR [esp+28]
	mov edx, DWORD PTR [esp+4]
	mov ebx, 32
	mov esi, edi
	add esi, 26880
	mov ebp, DWORD PTR [esp+32]
	push ebp
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_dsa_check_parameters}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	cmp eax, 1
	je 284f
	jmp 285f
284:
	mov eax, 1
	mov DWORD PTR [edi+7236], eax
285:
281:
256:
	jmp 254f
253:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
254:
213:
	jmp 211f
210:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
211:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 286f
	jmp 287f
286:
	mov eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7244], eax
	mov eax, DWORD PTR [edi+7176]
	sub eax, 1
	mov DWORD PTR [edi+7176], eax
287:
	jmp 24f
23:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
24:
	jmp 22f
21:
	mov eax, 3
	mov DWORD PTR [edi+7236], eax
22:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 20b
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 288f
	mov esi, DWORD PTR [edi+7168]
	mov ecx, DWORD PTR [esp+28]
	mov eax, 0
290:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 290b
	jmp 289f
288:
	mov ebx, DWORD PTR [edi+7168]
	mov esi, edi
	add esi, 8448
	mov ecx, DWORD PTR [esp+28]
291:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 291b
289:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 292f
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 2
	je 294f
	mov edx, 0
	mov ecx, 0
	mov ebx, DWORD PTR [edi+7184]
	mov DWORD PTR [ebx], edx
	mov DWORD PTR [ebx+24], ecx
	mov eax, 0
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+28], eax
	mov ebx, DWORD PTR [edi+7180]
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [edi+7244]
	mov DWORD PTR [ebx], eax
	mov eax, 3
	jmp 295f
294:
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, DWORD PTR [esp+36]
	jb 296f
	mov edx, 0
	mov ecx, 0
	mov ebx, DWORD PTR [edi+7184]
	mov DWORD PTR [ebx], edx
	mov DWORD PTR [ebx+24], ecx
	mov eax, 0
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+28], eax
	mov ebx, DWORD PTR [edi+7180]
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [edi+7244]
	mov DWORD PTR [ebx], eax
	mov eax, 3
	jmp 297f
296:
	cmp eax, DWORD PTR [esp+40]
	jb 298f
	jmp 299f
298:
	mov eax, DWORD PTR [esp+40]
299:
	add eax, eax
	cmp eax, DWORD PTR [esp+36]
	jb 2100f
	mov eax, DWORD PTR [esp+36]
2100:
	mov ecx, eax
	mov edx, DWORD PTR [edi+7176]
	mov ebx, DWORD PTR [edi+7184]
	mov DWORD PTR [ebx], edx
	mov DWORD PTR [ebx+24], ecx
	mov eax, 0
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+28], eax
	mov ebx, DWORD PTR [edi+7180]
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [edi+7244]
	mov DWORD PTR [ebx], eax
	mov eax, 0
297:
295:
	jmp 293f
292:
	mov edx, 0
	mov ecx, 0
	mov ebx, DWORD PTR [edi+7184]
	mov DWORD PTR [ebx], edx
	mov DWORD PTR [ebx+24], ecx
	mov eax, 0
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+28], eax
	mov ebx, DWORD PTR [edi+7180]
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [edi+7196]
	mov DWORD PTR [ebx], eax
	mov eax, 1
293:
	ret
	.p2align 6
