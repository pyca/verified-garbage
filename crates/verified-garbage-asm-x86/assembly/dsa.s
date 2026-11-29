// The functions of `src/dsa.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_generate_key:
	lea esp, [esp-120]
	mov DWORD PTR [esp+44], ebx
	mov DWORD PTR [esp+48], esi
	mov DWORD PTR [esp+52], edi
	mov DWORD PTR [esp+56], ebp
	mov eax, 0
	mov DWORD PTR [esp+60], eax
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+160]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp+20], eax
	lea esp, [esp-4]
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+8256], ebx
	mov DWORD PTR [eax+8260], ebp
	mov DWORD PTR [eax+8264], esi
	mov DWORD PTR [eax+8268], edi
	mov edi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [edi+8192], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+8228], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+8232], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+8236], eax
	mov eax, DWORD PTR [edi+8192]
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8196], eax
	add eax, DWORD PTR [edi+8232]
	mov DWORD PTR [edi+8200], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8204], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8208], eax
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 128
	je 20f
	mov eax, 0
	cmp eax, 1
	jmp 21f
20:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
21:
	je 22f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 24f
	mov eax, 0
	cmp eax, 1
	jmp 25f
24:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 28
25:
	je 26f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 28f
	mov eax, 0
	cmp eax, 1
	jmp 29f
28:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
29:
	je 210f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 384
	je 212f
	mov eax, 0
	cmp eax, 1
	jmp 213f
212:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
213:
	je 214f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 216f
	mov eax, 0
	cmp eax, 1
	jmp 217f
216:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
217:
	je 218f
	mov eax, 0
	jmp 219f
218:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
220:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 220b
	mov eax, 0
	mov ebp, edi
221:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 221b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
222:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 222b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
223:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 223b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
224:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 224b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
225:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 225b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
226:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 226b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
228:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 228b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
229:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 229b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
230:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 230b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
231:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 231b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 232f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
234:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 234b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
235:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 235b
	mov ecx, 0
	mov ebp, edi
236:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 236b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
237:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 237b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
238:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 238b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
239:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 239b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
240:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 240b
	mov eax, 0
	mov ebp, edi
241:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 241b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
242:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 242b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
243:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 243b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
244:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 244b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
245:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 245b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
246:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 246b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
247:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 247b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
248:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 248b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
249:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 249b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
250:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 250b
	mov eax, 0
	mov ebp, edi
251:
	mov DWORD PTR [ebp+4244], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
	jne 251b
	mov eax, 3136
	push eax
	push edi
	call {vg_dsa_comb_prepare_32_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
252:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 252b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
253:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 253b
	mov eax, 0
	mov ebp, edi
254:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 254b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
255:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 255b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
256:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 256b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 233f
232:
	mov eax, 0
233:
219:
	jmp 215f
214:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
257:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 257b
	mov eax, 0
	mov ebp, edi
258:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 258b
	mov eax, -2147483648
	mov DWORD PTR [edi+6396], eax
	mov ecx, 0
	mov ebp, edi
259:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 259b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
260:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 260b
	mov eax, 1
	mov DWORD PTR [edi+6400], eax
	mov ecx, 0
	mov ebp, edi
261:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 261b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
262:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 262b
	mov eax, -2147483648
	mov DWORD PTR [edi+6524], eax
	mov ecx, 0
	mov ebp, edi
263:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 263b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
264:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 264b
	mov eax, 1
	mov DWORD PTR [edi+6528], eax
	mov ecx, 0
	mov ebp, edi
265:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 265b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+36], edx
	mov eax, 0
	mov ebp, edi
266:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 266b
	mov eax, -2147483648
	mov DWORD PTR [edi+6652], eax
	mov ecx, 0
	mov ebp, edi
267:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 267b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
268:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 268b
	mov eax, 0
	mov ebp, edi
269:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 269b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
270:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 270b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
271:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 271b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
272:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 272b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
273:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 273b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
274:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 274b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
275:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 275b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
276:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 276b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
277:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 277b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
278:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 278b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 279f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
281:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 281b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
282:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 282b
	mov ecx, 0
	mov ebp, edi
283:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 283b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
284:
	or ecx, DWORD PTR [ebp+3944]
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 284b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
285:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 285b
	mov eax, 2
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
286:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 286b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
287:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 287b
	mov eax, 0
	mov ebp, edi
288:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 288b
	mov eax, 1
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
289:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	mov DWORD PTR [ebp+4720], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 289b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
290:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 290b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
291:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 291b
	mov esi, edi
	add esi, 14944
	mov ebx, 384
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
292:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 292b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
293:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 293b
	mov ecx, 0
	mov ebp, edi
294:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 294b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
295:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 295b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
296:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 296b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
297:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 297b
	mov eax, 0
	mov ebp, edi
298:
	mov DWORD PTR [ebp+6304], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
	jne 298b
	mov eax, 3680
	push eax
	push edi
	call {vg_dsa_comb_prepare_48_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
299:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 299b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2100:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2100b
	mov eax, 0
	mov ebp, edi
2101:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2101b
	mov eax, 1
	mov DWORD PTR [edi+6272], eax
	mov ecx, 0
	mov ebp, edi
2102:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2102b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2103:
	mov eax, DWORD PTR [ebp+6272]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3944]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2103b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 280f
279:
	mov eax, 0
280:
215:
	jmp 211f
210:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2104:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2104b
	mov eax, 0
	mov ebp, edi
2105:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2105b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2106:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2106b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2107:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2107b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2108:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2108b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2109:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2109b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2110:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2110b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2111:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2111b
	mov eax, 0
	mov ebp, edi
2112:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2112b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2113:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2113b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2114:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2114b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2115:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2115b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2116:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2116b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2117:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2117b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2118:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2118b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2119:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2119b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2120:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2120b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2121:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2121b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2122f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2124:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2124b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2125:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2125b
	mov ecx, 0
	mov ebp, edi
2126:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2126b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2127:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2127b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2128:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2128b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2129:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2129b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2130:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2130b
	mov eax, 0
	mov ebp, edi
2131:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2131b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2132:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2132b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2133:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2133b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2134:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2134b
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2135:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2135b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2136:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2136b
	mov ecx, 0
	mov ebp, edi
2137:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2137b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2138:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2138b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2139:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2139b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2140:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2140b
	mov eax, 0
	mov ebp, edi
2141:
	mov DWORD PTR [ebp+4256], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
	jne 2141b
	mov eax, 3136
	push eax
	push edi
	call {vg_dsa_comb_prepare_32_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2142:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2142b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2143:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2143b
	mov eax, 0
	mov ebp, edi
2144:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2144b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
2145:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2145b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2146:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2146b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2123f
2122:
	mov eax, 0
2123:
211:
	jmp 27f
26:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2147:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2147b
	mov eax, 0
	mov ebp, edi
2148:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2148b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2149:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2149b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2150:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2150b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2151:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2151b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2152:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2152b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2153:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2153b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2154:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2154b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov ebp, edi
2155:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2155b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2156:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2156b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2157:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2157b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2158:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2158b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2159:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2159b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2160:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2160b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2161:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2161b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2162:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2162b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2163:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2163b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2164:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2164b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2165f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2167:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2167b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2168:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2168b
	mov ecx, 0
	mov ebp, edi
2169:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2169b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2170:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2170b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2171:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2171b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2172:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2172b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2173:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2173b
	mov eax, 0
	mov ebp, edi
2174:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2174b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2175:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2175b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2176:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2176b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2177:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2177b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2178:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2178b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2179:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2179b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
2180:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2180b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2181:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2181b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2182:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2182b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2183:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2183b
	mov eax, 0
	mov ebp, edi
2184:
	mov DWORD PTR [ebp+4252], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 2184b
	mov eax, 3136
	push eax
	push edi
	call {vg_dsa_comb_prepare_32_7}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2185:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2185b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2186:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2186b
	mov eax, 0
	mov ebp, edi
2187:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2187b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
2188:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2188b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2189:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2189b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2166f
2165:
	mov eax, 0
2166:
27:
	jmp 23f
22:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2190:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2190b
	mov eax, 0
	mov ebp, edi
2191:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2191b
	mov eax, -2147483648
	mov DWORD PTR [edi+2300], eax
	mov ecx, 0
	mov ebp, edi
2192:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2192b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+32], edx
	mov edx, 0
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2193:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2193b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
2194:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2194b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
2195:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2195b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2196:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2196b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
2197:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2197b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2198f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2200:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2200b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2201:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2201b
	mov ecx, 0
	mov ebp, edi
2202:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2202b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2203:
	or ecx, DWORD PTR [ebp+1384]
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2203b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2204:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2204b
	mov eax, 2
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2205:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2205b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2206:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2206b
	mov eax, 0
	mov ebp, edi
2207:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2207b
	mov eax, 1
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2208:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	mov DWORD PTR [ebp+1648], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2208b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2209:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2209b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2210:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2210b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 128
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2211:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2211b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2212:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2212b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2213:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2213b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2214:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2214b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2215:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2215b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2216:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2216b
	mov eax, 0
	mov ebp, edi
2217:
	mov DWORD PTR [ebp+2196], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
	jne 2217b
	mov eax, 1696
	push eax
	push edi
	call {vg_dsa_comb_prepare_16_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2218:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2218b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2219:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2219b
	mov eax, 0
	mov ebp, edi
2220:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2220b
	mov eax, 1
	mov DWORD PTR [edi+2176], eax
	mov ecx, 0
	mov ebp, edi
2221:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2221b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2222:
	mov eax, DWORD PTR [ebp+2176]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1384]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2222b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2199f
2198:
	mov eax, 0
2199:
23:
	mov ebx, DWORD PTR [edi+8256]
	mov ebp, DWORD PTR [edi+8260]
	mov esi, DWORD PTR [edi+8264]
	mov edi, DWORD PTR [edi+8268]
	lea esp, [esp+4]
	cmp eax, 0
	je 2223f
	mov eax, 0
	mov DWORD PTR [esp+88], eax
	mov DWORD PTR [esp+92], eax
	mov DWORD PTR [esp+96], eax
	mov DWORD PTR [esp+100], eax
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
	mov DWORD PTR [esp+112], eax
	mov DWORD PTR [esp+116], eax
	mov esi, DWORD PTR [esp+136]
	add esi, DWORD PTR [esp+144]
	mov ecx, DWORD PTR [esp+148]
	mov ebx, 0
	mov edx, 0
2224:
	movzx eax, BYTE PTR [esi]
	test ebx, ebx
	je 2225f
	jmp 2226f
2225:
	test eax, eax
	jne 2227f
	jmp 2228f
2227:
	mov ebx, ecx
	mov edx, eax
2228:
2226:
	add esi, 1
	sub ecx, 1
	jne 2224b
	mov esi, DWORD PTR [esp+136]
	add esi, DWORD PTR [esp+144]
	add esi, DWORD PTR [esp+148]
	sub esi, ebx
	mov DWORD PTR [esp+72], esi
	mov DWORD PTR [esp+76], ebx
	mov ebp, 255
	cmp edx, 128
	jb 2229f
	jmp 2230f
2229:
	mov ebp, 127
2230:
	cmp edx, 64
	jb 2231f
	jmp 2232f
2231:
	mov ebp, 63
2232:
	cmp edx, 32
	jb 2233f
	jmp 2234f
2233:
	mov ebp, 31
2234:
	cmp edx, 16
	jb 2235f
	jmp 2236f
2235:
	mov ebp, 15
2236:
	cmp edx, 8
	jb 2237f
	jmp 2238f
2237:
	mov ebp, 7
2238:
	cmp edx, 4
	jb 2239f
	jmp 2240f
2239:
	mov ebp, 3
2240:
	cmp edx, 2
	jb 2241f
	jmp 2242f
2241:
	mov ebp, 1
2242:
	mov DWORD PTR [esp+80], ebp
	mov eax, 0
	cmp ebx, 2
	jae 2243f
	jmp 2244f
2243:
	mov eax, 1
2244:
	cmp edx, 2
	jae 2245f
	jmp 2246f
2245:
	mov eax, 1
2246:
	cmp eax, 0
	je 2247f
	mov eax, 128
	mov DWORD PTR [esp+68], eax
	mov eax, 4
	mov DWORD PTR [esp+84], eax
2249:
	mov eax, DWORD PTR [esp+156]
	sub eax, DWORD PTR [esp+60]
	cmp eax, DWORD PTR [esp+76]
	jb 2250f
	mov esi, DWORD PTR [esp+152]
	add esi, DWORD PTR [esp+60]
	mov ecx, DWORD PTR [esp+76]
	mov edx, esp
	add edx, 88
	add edx, DWORD PTR [esp+148]
	sub edx, ecx
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+80]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2252f
	jmp 2253f
2252:
2254:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2254b
2253:
	mov eax, DWORD PTR [esp+60]
	add eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+60], eax
	mov edx, esp
	add edx, 88
	add edx, DWORD PTR [esp+148]
	mov esi, DWORD PTR [esp+72]
	mov ecx, DWORD PTR [esp+76]
	add esi, ecx
	mov ebx, 0
	mov edi, 0
2255:
	sub edx, 1
	sub esi, 1
	movzx eax, BYTE PTR [edx]
	or edi, eax
	movzx ebp, BYTE PTR [esi]
	add ebp, ebx
	sub eax, ebp
	shr eax, 31
	mov ebx, eax
	sub ecx, 1
	jne 2255b
	mov eax, 0
	sub eax, edi
	sbb eax, eax
	and ebx, eax
	test ebx, ebx
	jne 2256f
	mov eax, DWORD PTR [esp+68]
	sub eax, 1
	mov DWORD PTR [esp+68], eax
	je 2258f
	jmp 2259f
2258:
	mov DWORD PTR [esp+84], eax
2259:
	jmp 2257f
2256:
	mov eax, 1
	mov DWORD PTR [esp+84], eax
2257:
	jmp 2251f
2250:
	mov eax, 2
	mov DWORD PTR [esp+84], eax
2251:
	mov eax, DWORD PTR [esp+84]
	cmp eax, 4
	je 2249b
	mov eax, DWORD PTR [esp+84]
	cmp eax, 1
	je 2260f
	jmp 2261f
2260:
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 88
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+160]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-4]
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+8256], ebx
	mov DWORD PTR [eax+8260], ebp
	mov DWORD PTR [eax+8264], esi
	mov DWORD PTR [eax+8268], edi
	mov edi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [edi+8224], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+8192], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [edi+8228], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [edi+8232], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [edi+8236], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+8216], eax
	mov eax, DWORD PTR [edi+8192]
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8196], eax
	add eax, DWORD PTR [edi+8232]
	mov DWORD PTR [edi+8200], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8204], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8208], eax
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 128
	je 2262f
	mov eax, 0
	cmp eax, 1
	jmp 2263f
2262:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
2263:
	je 2264f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 2266f
	mov eax, 0
	cmp eax, 1
	jmp 2267f
2266:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 28
2267:
	je 2268f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 2270f
	mov eax, 0
	cmp eax, 1
	jmp 2271f
2270:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
2271:
	je 2272f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 384
	je 2274f
	mov eax, 0
	cmp eax, 1
	jmp 2275f
2274:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
2275:
	je 2276f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 2278f
	mov eax, 0
	cmp eax, 1
	jmp 2279f
2278:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
2279:
	je 2280f
	mov eax, 0
	jmp 2281f
2280:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2282:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2282b
	mov eax, 0
	mov ebp, edi
2283:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2283b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2284:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2284b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2285:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2285b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2286:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2286b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2287:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2287b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2288:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2288b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2289:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2289b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
2290:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2290b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
2291:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2291b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2292:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2292b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
2293:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2293b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2294f
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2296:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2296b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2297:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2297b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2298:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2298b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2299:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2299b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2300:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2300b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2301:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2301b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2302:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2302b
	mov eax, 0
	mov ebp, edi
2303:
	mov DWORD PTR [ebp+4244], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
	jne 2303b
	mov eax, 3136
	push eax
	push edi
	call {vg_dsa_comb_pow_32_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 15328
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2304:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2304b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2305:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2305b
	mov esi, edi
	add esi, 15328
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2306:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2306b
	mov ecx, 0
	mov ebp, edi
2307:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2307b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2308:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2308b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2309:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2309b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2310:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2310b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov ebx, DWORD PTR [edi+8244]
	mov edx, DWORD PTR [edi+8224]
	mov esi, DWORD PTR [edi+8192]
	mov ecx, 532
2311:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2311b
	mov esi, edi
	add esi, 15328
	mov ecx, 256
2312:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2312b
	mov esi, DWORD PTR [edi+8216]
	mov ecx, 20
2313:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2313b
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2295f
2294:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, 808
	mov eax, 0
2314:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2314b
2295:
2281:
	jmp 2277f
2276:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2315:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2315b
	mov eax, 0
	mov ebp, edi
2316:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2316b
	mov eax, -2147483648
	mov DWORD PTR [edi+6396], eax
	mov ecx, 0
	mov ebp, edi
2317:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2317b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2318:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2318b
	mov eax, 1
	mov DWORD PTR [edi+6400], eax
	mov ecx, 0
	mov ebp, edi
2319:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2319b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2320:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2320b
	mov eax, -2147483648
	mov DWORD PTR [edi+6524], eax
	mov ecx, 0
	mov ebp, edi
2321:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2321b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2322:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2322b
	mov eax, 1
	mov DWORD PTR [edi+6528], eax
	mov ecx, 0
	mov ebp, edi
2323:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2323b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+36], edx
	mov eax, 0
	mov ebp, edi
2324:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2324b
	mov eax, -2147483648
	mov DWORD PTR [edi+6652], eax
	mov ecx, 0
	mov ebp, edi
2325:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2325b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2326:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2326b
	mov eax, 0
	mov ebp, edi
2327:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2327b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2328:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2328b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2329:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2329b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2330:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2330b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2331:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2331b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2332:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2332b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2333:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2333b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2334:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2334b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2335:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2335b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2336:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2336b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2337f
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2339:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2339b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2340:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2340b
	mov ecx, 0
	mov ebp, edi
2341:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2341b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2342:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2342b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2343:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2343b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2344:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2344b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2345:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2345b
	mov eax, 0
	mov ebp, edi
2346:
	mov DWORD PTR [ebp+6304], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
	jne 2346b
	mov eax, 3680
	push eax
	push edi
	call {vg_dsa_comb_pow_48_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 15328
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2347:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2347b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2348:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2348b
	mov esi, edi
	add esi, 15328
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2349:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2349b
	mov ecx, 0
	mov ebp, edi
2350:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2350b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2351:
	or ecx, DWORD PTR [ebp+3944]
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2351b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2352:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2352b
	mov eax, 2
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
2353:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2353b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov ebx, DWORD PTR [edi+8244]
	mov edx, DWORD PTR [edi+8224]
	mov esi, DWORD PTR [edi+8192]
	mov ecx, 800
2354:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2354b
	mov esi, edi
	add esi, 15328
	mov ecx, 384
2355:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2355b
	mov esi, DWORD PTR [edi+8216]
	mov ecx, 32
2356:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2356b
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2338f
2337:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, 1216
	mov eax, 0
2357:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2357b
2338:
2277:
	jmp 2273f
2272:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2358:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2358b
	mov eax, 0
	mov ebp, edi
2359:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2359b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2360:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2360b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2361:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2361b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2362:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2362b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2363:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2363b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2364:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2364b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2365:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2365b
	mov eax, 0
	mov ebp, edi
2366:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2366b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2367:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2367b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2368:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2368b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2369:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2369b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2370:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2370b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2371:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2371b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2372:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2372b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2373:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2373b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2374:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2374b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2375:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2375b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2376f
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2378:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2378b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2379:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2379b
	mov ecx, 0
	mov ebp, edi
2380:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2380b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2381:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2381b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2382:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2382b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2383:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2383b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2384:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2384b
	mov eax, 0
	mov ebp, edi
2385:
	mov DWORD PTR [ebp+4256], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
	jne 2385b
	mov eax, 3136
	push eax
	push edi
	call {vg_dsa_comb_pow_32_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 15328
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2386:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2386b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2387:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2387b
	mov esi, edi
	add esi, 15328
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2388:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2388b
	mov ecx, 0
	mov ebp, edi
2389:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2389b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2390:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2390b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2391:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2391b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2392:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2392b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov ebx, DWORD PTR [edi+8244]
	mov edx, DWORD PTR [edi+8224]
	mov esi, DWORD PTR [edi+8192]
	mov ecx, 544
2393:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2393b
	mov esi, edi
	add esi, 15328
	mov ecx, 256
2394:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2394b
	mov esi, DWORD PTR [edi+8216]
	mov ecx, 32
2395:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2395b
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2377f
2376:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, 832
	mov eax, 0
2396:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2396b
2377:
2273:
	jmp 2269f
2268:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2397:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2397b
	mov eax, 0
	mov ebp, edi
2398:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2398b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2399:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2399b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2400:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2400b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2401:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2401b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2402:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2402b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2403:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2403b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2404:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2404b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov ebp, edi
2405:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2405b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2406:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2406b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2407:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2407b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2408:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2408b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2409:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2409b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2410:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2410b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2411:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2411b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2412:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2412b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2413:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2413b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2414:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2414b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2415f
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2417:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2417b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2418:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2418b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
2419:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2419b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2420:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2420b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2421:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2421b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2422:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2422b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2423:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2423b
	mov eax, 0
	mov ebp, edi
2424:
	mov DWORD PTR [ebp+4252], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 2424b
	mov eax, 3136
	push eax
	push edi
	call {vg_dsa_comb_pow_32_7}
	pop eax
	pop eax
	mov esi, edi
	add esi, 15328
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2425:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2425b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2426:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2426b
	mov esi, edi
	add esi, 15328
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2427:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2427b
	mov ecx, 0
	mov ebp, edi
2428:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2428b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2429:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2429b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2430:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2430b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2431:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2431b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov ebx, DWORD PTR [edi+8244]
	mov edx, DWORD PTR [edi+8224]
	mov esi, DWORD PTR [edi+8192]
	mov ecx, 540
2432:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2432b
	mov esi, edi
	add esi, 15328
	mov ecx, 256
2433:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2433b
	mov esi, DWORD PTR [edi+8216]
	mov ecx, 28
2434:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2434b
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2416f
2415:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, 824
	mov eax, 0
2435:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2435b
2416:
2269:
	jmp 2265f
2264:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2436:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2436b
	mov eax, 0
	mov ebp, edi
2437:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2437b
	mov eax, -2147483648
	mov DWORD PTR [edi+2300], eax
	mov ecx, 0
	mov ebp, edi
2438:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2438b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+32], edx
	mov edx, 0
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2439:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2439b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
2440:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2440b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
2441:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2441b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2442:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2442b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
2443:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2443b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2444f
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2446:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2446b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2447:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2447b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2448:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2448b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2449:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2449b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2450:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2450b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2451:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2451b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2452:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2452b
	mov eax, 0
	mov ebp, edi
2453:
	mov DWORD PTR [ebp+2196], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
	jne 2453b
	mov eax, 1696
	push eax
	push edi
	call {vg_dsa_comb_pow_16_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 15328
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2454:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2454b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2455:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2455b
	mov esi, edi
	add esi, 15328
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2456:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2456b
	mov ecx, 0
	mov ebp, edi
2457:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2457b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2458:
	or ecx, DWORD PTR [ebp+1384]
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2458b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2459:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2459b
	mov eax, 2
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2460:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2460b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov ebx, DWORD PTR [edi+8244]
	mov edx, DWORD PTR [edi+8224]
	mov esi, DWORD PTR [edi+8192]
	mov ecx, 276
2461:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2461b
	mov esi, edi
	add esi, 15328
	mov ecx, 128
2462:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2462b
	mov esi, DWORD PTR [edi+8216]
	mov ecx, 20
2463:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2463b
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2445f
2444:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, 424
	mov eax, 0
2464:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2464b
2445:
2265:
	mov ebx, DWORD PTR [edi+8256]
	mov ebp, DWORD PTR [edi+8260]
	mov esi, DWORD PTR [edi+8264]
	mov edi, DWORD PTR [edi+8268]
	lea esp, [esp+4]
	mov DWORD PTR [esp+84], eax
2261:
	jmp 2248f
2247:
	mov DWORD PTR [esp+84], eax
2248:
2223:
	mov eax, DWORD PTR [esp+84]
	cmp eax, 1
	jne 2465f
	jmp 2466f
2465:
	mov esi, DWORD PTR [esp+124]
	mov ecx, DWORD PTR [esp+128]
	mov eax, 0
2467:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2467b
2466:
	mov eax, 0
	mov DWORD PTR [esp+88], eax
	mov DWORD PTR [esp+92], eax
	mov DWORD PTR [esp+96], eax
	mov DWORD PTR [esp+100], eax
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
	mov DWORD PTR [esp+112], eax
	mov DWORD PTR [esp+116], eax
	mov edx, DWORD PTR [esp+132]
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [edx], eax
	mov eax, 0
	mov DWORD PTR [edx+4], eax
	mov ebx, DWORD PTR [esp+44]
	mov esi, DWORD PTR [esp+48]
	mov edi, DWORD PTR [esp+52]
	mov ebp, DWORD PTR [esp+56]
	mov eax, DWORD PTR [esp+84]
	lea esp, [esp+120]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-232]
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
	mov DWORD PTR [esp+224], ecx
	mov DWORD PTR [esp+228], ecx
	lea esp, [esp+232]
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

vg_dsa_derive_key:
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+8256], ebx
	mov DWORD PTR [eax+8260], ebp
	mov DWORD PTR [eax+8264], esi
	mov DWORD PTR [eax+8268], edi
	mov edi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [edi+8224], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+8192], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [edi+8228], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [edi+8232], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [edi+8236], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+8216], eax
	mov eax, DWORD PTR [edi+8192]
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8196], eax
	add eax, DWORD PTR [edi+8232]
	mov DWORD PTR [edi+8200], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8204], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8208], eax
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 128
	je 20f
	mov eax, 0
	cmp eax, 1
	jmp 21f
20:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
21:
	je 22f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 24f
	mov eax, 0
	cmp eax, 1
	jmp 25f
24:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 28
25:
	je 26f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 28f
	mov eax, 0
	cmp eax, 1
	jmp 29f
28:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
29:
	je 210f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 384
	je 212f
	mov eax, 0
	cmp eax, 1
	jmp 213f
212:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
213:
	je 214f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 216f
	mov eax, 0
	cmp eax, 1
	jmp 217f
216:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
217:
	je 218f
	mov eax, 0
	jmp 219f
218:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
220:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 220b
	mov eax, 0
	mov ebp, edi
221:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 221b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
222:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 222b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
223:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 223b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
224:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 224b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
225:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 225b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
226:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 226b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
228:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 228b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
229:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 229b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
230:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 230b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
231:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 231b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 232f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
234:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 234b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
235:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 235b
	mov ecx, 0
	mov ebp, edi
236:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 236b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
237:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 237b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
238:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 238b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
239:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 239b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
240:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 240b
	mov eax, 0
	mov ebp, edi
241:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 241b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
242:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 242b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
243:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 243b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
244:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 244b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
245:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 245b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
246:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 246b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
247:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 247b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
248:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 248b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
249:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 249b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
250:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 250b
	mov eax, 0
	mov ebp, edi
251:
	mov DWORD PTR [ebp+4244], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
	jne 251b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
252:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 252b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
253:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 253b
	mov eax, 0
	mov ebp, edi
254:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 254b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
255:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 255b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
256:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 256b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
257:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 257b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
258:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 258b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
259:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 259b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
260:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 260b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
261:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 261b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
262:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 262b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
263:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 263b
	mov eax, 0
	mov ebp, edi
264:
	mov DWORD PTR [ebp+4244], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
	jne 264b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 15328
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
265:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 265b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
266:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 266b
	mov esi, edi
	add esi, 15328
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
267:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 267b
	mov ecx, 0
	mov ebp, edi
268:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 268b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
269:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 269b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
270:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 270b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
271:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 271b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov ebx, DWORD PTR [edi+8244]
	mov edx, DWORD PTR [edi+8224]
	mov esi, DWORD PTR [edi+8192]
	mov ecx, 532
272:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 272b
	mov esi, edi
	add esi, 15328
	mov ecx, 256
273:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 273b
	mov esi, DWORD PTR [edi+8216]
	mov ecx, 20
274:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 274b
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 233f
232:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, 808
	mov eax, 0
275:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 275b
233:
219:
	jmp 215f
214:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
276:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 276b
	mov eax, 0
	mov ebp, edi
277:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 277b
	mov eax, -2147483648
	mov DWORD PTR [edi+6396], eax
	mov ecx, 0
	mov ebp, edi
278:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 278b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
279:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 279b
	mov eax, 1
	mov DWORD PTR [edi+6400], eax
	mov ecx, 0
	mov ebp, edi
280:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 280b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
281:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 281b
	mov eax, -2147483648
	mov DWORD PTR [edi+6524], eax
	mov ecx, 0
	mov ebp, edi
282:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 282b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
283:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 283b
	mov eax, 1
	mov DWORD PTR [edi+6528], eax
	mov ecx, 0
	mov ebp, edi
284:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 284b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+36], edx
	mov eax, 0
	mov ebp, edi
285:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 285b
	mov eax, -2147483648
	mov DWORD PTR [edi+6652], eax
	mov ecx, 0
	mov ebp, edi
286:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 286b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
287:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 287b
	mov eax, 0
	mov ebp, edi
288:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 288b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
289:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 289b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
290:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 290b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
291:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 291b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
292:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 292b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
293:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 293b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
294:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 294b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
295:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 295b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
296:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 296b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
297:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 297b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 298f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2100:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2100b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2101:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2101b
	mov ecx, 0
	mov ebp, edi
2102:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2102b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2103:
	or ecx, DWORD PTR [ebp+3944]
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2103b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2104:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2104b
	mov eax, 2
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
2105:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2105b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2106:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2106b
	mov eax, 0
	mov ebp, edi
2107:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2107b
	mov eax, 1
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
2108:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	mov DWORD PTR [ebp+4720], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2108b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2109:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2109b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2110:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2110b
	mov esi, edi
	add esi, 14944
	mov ebx, 384
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2111:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2111b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2112:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2112b
	mov ecx, 0
	mov ebp, edi
2113:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2113b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2114:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2114b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2115:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2115b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2116:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2116b
	mov eax, 0
	mov ebp, edi
2117:
	mov DWORD PTR [ebp+6304], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
	jne 2117b
	mov eax, 881
	push eax
	push edi
	call {vg_dsa_pow_48_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2118:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2118b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2119:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2119b
	mov eax, 0
	mov ebp, edi
2120:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2120b
	mov eax, 1
	mov DWORD PTR [edi+6272], eax
	mov ecx, 0
	mov ebp, edi
2121:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2121b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2122:
	mov eax, DWORD PTR [ebp+6272]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3944]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2122b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2123:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2123b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2124:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2124b
	mov ecx, 0
	mov ebp, edi
2125:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2125b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2126:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2126b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2127:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2127b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2128:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2128b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2129:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2129b
	mov eax, 0
	mov ebp, edi
2130:
	mov DWORD PTR [ebp+6304], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
	jne 2130b
	mov eax, 881
	push eax
	push edi
	call {vg_dsa_pow_48_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 15328
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2131:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2131b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2132:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2132b
	mov esi, edi
	add esi, 15328
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2133:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2133b
	mov ecx, 0
	mov ebp, edi
2134:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2134b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2135:
	or ecx, DWORD PTR [ebp+3944]
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2135b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2136:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2136b
	mov eax, 2
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
2137:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2137b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov ebx, DWORD PTR [edi+8244]
	mov edx, DWORD PTR [edi+8224]
	mov esi, DWORD PTR [edi+8192]
	mov ecx, 800
2138:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2138b
	mov esi, edi
	add esi, 15328
	mov ecx, 384
2139:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2139b
	mov esi, DWORD PTR [edi+8216]
	mov ecx, 32
2140:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2140b
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 299f
298:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, 1216
	mov eax, 0
2141:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2141b
299:
215:
	jmp 211f
210:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2142:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2142b
	mov eax, 0
	mov ebp, edi
2143:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2143b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2144:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2144b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2145:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2145b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2146:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2146b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2147:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2147b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2148:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2148b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2149:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2149b
	mov eax, 0
	mov ebp, edi
2150:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2150b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2151:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2151b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2152:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2152b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2153:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2153b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2154:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2154b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2155:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2155b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2156:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2156b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2157:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2157b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2158:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2158b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2159:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2159b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2160f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2162:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2162b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2163:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2163b
	mov ecx, 0
	mov ebp, edi
2164:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2164b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2165:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2165b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2166:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2166b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2167:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2167b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2168:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2168b
	mov eax, 0
	mov ebp, edi
2169:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2169b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2170:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2170b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2171:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2171b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2172:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2172b
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2173:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2173b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2174:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2174b
	mov ecx, 0
	mov ebp, edi
2175:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2175b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2176:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2176b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2177:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2177b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2178:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2178b
	mov eax, 0
	mov ebp, edi
2179:
	mov DWORD PTR [ebp+4256], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
	jne 2179b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2180:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2180b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2181:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2181b
	mov eax, 0
	mov ebp, edi
2182:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2182b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
2183:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2183b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2184:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2184b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2185:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2185b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2186:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2186b
	mov ecx, 0
	mov ebp, edi
2187:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2187b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2188:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2188b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2189:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2189b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2190:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2190b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2191:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2191b
	mov eax, 0
	mov ebp, edi
2192:
	mov DWORD PTR [ebp+4256], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
	jne 2192b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 15328
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2193:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2193b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2194:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2194b
	mov esi, edi
	add esi, 15328
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2195:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2195b
	mov ecx, 0
	mov ebp, edi
2196:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2196b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2197:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2197b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2198:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2198b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2199:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2199b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov ebx, DWORD PTR [edi+8244]
	mov edx, DWORD PTR [edi+8224]
	mov esi, DWORD PTR [edi+8192]
	mov ecx, 544
2200:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2200b
	mov esi, edi
	add esi, 15328
	mov ecx, 256
2201:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2201b
	mov esi, DWORD PTR [edi+8216]
	mov ecx, 32
2202:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2202b
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2161f
2160:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, 832
	mov eax, 0
2203:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2203b
2161:
211:
	jmp 27f
26:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2204:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2204b
	mov eax, 0
	mov ebp, edi
2205:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2205b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2206:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2206b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2207:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2207b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2208:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2208b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2209:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2209b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2210:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2210b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2211:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2211b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov ebp, edi
2212:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2212b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2213:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2213b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2214:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2214b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2215:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2215b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2216:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2216b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2217:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2217b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2218:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2218b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2219:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2219b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2220:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2220b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2221:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2221b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2222f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2224b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2225:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2225b
	mov ecx, 0
	mov ebp, edi
2226:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2226b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2227:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2227b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2228:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2228b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2229:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2229b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2230:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2230b
	mov eax, 0
	mov ebp, edi
2231:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2231b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2232:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2232b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2233:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2233b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2234:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2234b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2235:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2235b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2236:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2236b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
2237:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2237b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2238:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2238b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2239:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2239b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2240:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2240b
	mov eax, 0
	mov ebp, edi
2241:
	mov DWORD PTR [ebp+4252], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 2241b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_7}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2242:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2242b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2243:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2243b
	mov eax, 0
	mov ebp, edi
2244:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2244b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
2245:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2245b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2246:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2246b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2247:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2247b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2248:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2248b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
2249:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2249b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2250:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2250b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2251:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2251b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2252:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2252b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2253:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2253b
	mov eax, 0
	mov ebp, edi
2254:
	mov DWORD PTR [ebp+4252], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 2254b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_7}
	pop eax
	pop eax
	mov esi, edi
	add esi, 15328
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2255:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2255b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2256:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2256b
	mov esi, edi
	add esi, 15328
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2257:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2257b
	mov ecx, 0
	mov ebp, edi
2258:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2258b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2259:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2259b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2260:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2260b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2261:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2261b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov ebx, DWORD PTR [edi+8244]
	mov edx, DWORD PTR [edi+8224]
	mov esi, DWORD PTR [edi+8192]
	mov ecx, 540
2262:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2262b
	mov esi, edi
	add esi, 15328
	mov ecx, 256
2263:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2263b
	mov esi, DWORD PTR [edi+8216]
	mov ecx, 28
2264:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2264b
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2223f
2222:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, 824
	mov eax, 0
2265:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2265b
2223:
27:
	jmp 23f
22:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2266:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2266b
	mov eax, 0
	mov ebp, edi
2267:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2267b
	mov eax, -2147483648
	mov DWORD PTR [edi+2300], eax
	mov ecx, 0
	mov ebp, edi
2268:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2268b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+32], edx
	mov edx, 0
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2269:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2269b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
2270:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2270b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
2271:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2271b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2272:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2272b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
2273:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2273b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2274f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2276:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2276b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2277:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2277b
	mov ecx, 0
	mov ebp, edi
2278:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2278b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2279:
	or ecx, DWORD PTR [ebp+1384]
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2279b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2280:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2280b
	mov eax, 2
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2281:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2281b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2282:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2282b
	mov eax, 0
	mov ebp, edi
2283:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2283b
	mov eax, 1
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2284:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	mov DWORD PTR [ebp+1648], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2284b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2285:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2285b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2286:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2286b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 128
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2287:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2287b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2288:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2288b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2289:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2289b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2290:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2290b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2291:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2291b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2292:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2292b
	mov eax, 0
	mov ebp, edi
2293:
	mov DWORD PTR [ebp+2196], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
	jne 2293b
	mov eax, 305
	push eax
	push edi
	call {vg_dsa_pow_16_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2294:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2294b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2295:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2295b
	mov eax, 0
	mov ebp, edi
2296:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2296b
	mov eax, 1
	mov DWORD PTR [edi+2176], eax
	mov ecx, 0
	mov ebp, edi
2297:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2297b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2298:
	mov eax, DWORD PTR [ebp+2176]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1384]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2298b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2299:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2299b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2300:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2300b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2301:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2301b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2302:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2302b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2303:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2303b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2304:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2304b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2305:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2305b
	mov eax, 0
	mov ebp, edi
2306:
	mov DWORD PTR [ebp+2196], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
	jne 2306b
	mov eax, 305
	push eax
	push edi
	call {vg_dsa_pow_16_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 15328
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2307:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2307b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2308:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2308b
	mov esi, edi
	add esi, 15328
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2309:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2309b
	mov ecx, 0
	mov ebp, edi
2310:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2310b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2311:
	or ecx, DWORD PTR [ebp+1384]
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2311b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2312:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2312b
	mov eax, 2
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2313:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2313b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov ebx, DWORD PTR [edi+8244]
	mov edx, DWORD PTR [edi+8224]
	mov esi, DWORD PTR [edi+8192]
	mov ecx, 276
2314:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2314b
	mov esi, edi
	add esi, 15328
	mov ecx, 128
2315:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2315b
	mov esi, DWORD PTR [edi+8216]
	mov ecx, 20
2316:
	movzx eax, BYTE PTR [esi]
	and eax, ebx
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 2316b
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2275f
2274:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, 424
	mov eax, 0
2317:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2317b
2275:
23:
	mov ebx, DWORD PTR [edi+8256]
	mov ebp, DWORD PTR [edi+8260]
	mov esi, DWORD PTR [edi+8264]
	mov edi, DWORD PTR [edi+8268]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-108]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	mov DWORD PTR [esp+96], ecx
	mov DWORD PTR [esp+100], ecx
	mov DWORD PTR [esp+104], ecx
	lea esp, [esp+108]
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

vg_dsa_validate_private_key:
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+8256], ebx
	mov DWORD PTR [eax+8260], ebp
	mov DWORD PTR [eax+8264], esi
	mov DWORD PTR [eax+8268], edi
	mov edi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [edi+8192], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+8228], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+8232], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+8236], eax
	mov eax, DWORD PTR [edi+8192]
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8196], eax
	add eax, DWORD PTR [edi+8232]
	mov DWORD PTR [edi+8200], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8204], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8208], eax
	mov eax, DWORD PTR [edi+8208]
	mov DWORD PTR [edi+8216], eax
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 128
	je 20f
	mov eax, 0
	cmp eax, 1
	jmp 21f
20:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
21:
	je 22f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 24f
	mov eax, 0
	cmp eax, 1
	jmp 25f
24:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 28
25:
	je 26f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 28f
	mov eax, 0
	cmp eax, 1
	jmp 29f
28:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
29:
	je 210f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 384
	je 212f
	mov eax, 0
	cmp eax, 1
	jmp 213f
212:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
213:
	je 214f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 216f
	mov eax, 0
	cmp eax, 1
	jmp 217f
216:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
217:
	je 218f
	mov eax, 0
	jmp 219f
218:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
220:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 220b
	mov eax, 0
	mov ebp, edi
221:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 221b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
222:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 222b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
223:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 223b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
224:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 224b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
225:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 225b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
226:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 226b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
228:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 228b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
229:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 229b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
230:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 230b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
231:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 231b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 232f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
234:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 234b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
235:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 235b
	mov ecx, 0
	mov ebp, edi
236:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 236b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
237:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 237b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
238:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 238b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
239:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 239b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
240:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 240b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
241:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 241b
	mov ecx, 0
	mov ebp, edi
242:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 242b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
243:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 243b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
244:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 244b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
245:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 245b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
246:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 246b
	mov eax, 0
	mov ebp, edi
247:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 247b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
248:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 248b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
249:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 249b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
250:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 250b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
251:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 251b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
252:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 252b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
253:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 253b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
254:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 254b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
255:
	mov DWORD PTR [ebp+456], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 255b
	mov eax, 2
	mov DWORD PTR [edi+456], eax
	mov ecx, 0
	mov ebp, edi
256:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+456]
	mov DWORD PTR [ebp+400], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 256b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
257:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 257b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
258:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 258b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
259:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 259b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
260:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 260b
	mov eax, 0
	mov ebp, edi
261:
	mov DWORD PTR [ebp+4244], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
	jne 261b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
262:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 262b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
263:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 263b
	mov eax, 0
	mov ebp, edi
264:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 264b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
265:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 265b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
266:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 266b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
267:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 267b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
268:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 268b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
269:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 269b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
270:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 270b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
271:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 271b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
272:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 272b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
273:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 273b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
274:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 274b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
275:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 275b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
276:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 276b
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
277:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 277b
	mov eax, 0
	mov ebp, edi
278:
	mov DWORD PTR [ebp+4244], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
	jne 278b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
279:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 279b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
280:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 280b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
281:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 281b
	mov ecx, 0
	mov ebp, edi
282:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 282b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
283:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 283b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 233f
232:
	mov eax, 0
233:
219:
	jmp 215f
214:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
284:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 284b
	mov eax, 0
	mov ebp, edi
285:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 285b
	mov eax, -2147483648
	mov DWORD PTR [edi+6396], eax
	mov ecx, 0
	mov ebp, edi
286:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 286b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
287:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 287b
	mov eax, 1
	mov DWORD PTR [edi+6400], eax
	mov ecx, 0
	mov ebp, edi
288:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 288b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
289:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 289b
	mov eax, -2147483648
	mov DWORD PTR [edi+6524], eax
	mov ecx, 0
	mov ebp, edi
290:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 290b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
291:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 291b
	mov eax, 1
	mov DWORD PTR [edi+6528], eax
	mov ecx, 0
	mov ebp, edi
292:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 292b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+36], edx
	mov eax, 0
	mov ebp, edi
293:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 293b
	mov eax, -2147483648
	mov DWORD PTR [edi+6652], eax
	mov ecx, 0
	mov ebp, edi
294:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 294b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
295:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 295b
	mov eax, 0
	mov ebp, edi
296:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 296b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
297:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 297b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
298:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 298b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
299:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 299b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2100:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2100b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2101:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2101b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2102:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2102b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2103:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2103b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2104:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2104b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2105:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2105b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2106f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2108:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2108b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2109:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2109b
	mov ecx, 0
	mov ebp, edi
2110:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2110b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2111:
	or ecx, DWORD PTR [ebp+3944]
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2111b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2112:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2112b
	mov eax, 2
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
2113:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2113b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2114:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2114b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2115:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2115b
	mov ecx, 0
	mov ebp, edi
2116:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2116b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2117:
	or ecx, DWORD PTR [ebp+3944]
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2117b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2118:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2118b
	mov eax, 2
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
2119:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2119b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2120:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2120b
	mov eax, 0
	mov ebp, edi
2121:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2121b
	mov eax, 1
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
2122:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	mov DWORD PTR [ebp+4720], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2122b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2123:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2123b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2124:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2124b
	mov esi, edi
	add esi, 14944
	mov ebx, 384
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2125:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2125b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2126:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2126b
	mov ecx, 0
	mov ebp, edi
2127:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2127b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2128:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2128b
	mov eax, 0
	mov ebp, edi
2129:
	mov DWORD PTR [ebp+568], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2129b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov ebp, edi
2130:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+568]
	mov DWORD PTR [ebp+496], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2130b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2131:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2131b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2132:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2132b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2133:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2133b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2134:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2134b
	mov eax, 0
	mov ebp, edi
2135:
	mov DWORD PTR [ebp+6304], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
	jne 2135b
	mov eax, 881
	push eax
	push edi
	call {vg_dsa_pow_48_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2136:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2136b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2137:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2137b
	mov eax, 0
	mov ebp, edi
2138:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2138b
	mov eax, 1
	mov DWORD PTR [edi+6272], eax
	mov ecx, 0
	mov ebp, edi
2139:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2139b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2140:
	mov eax, DWORD PTR [ebp+6272]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3944]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2140b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2141:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2141b
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2142:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2142b
	mov ecx, 0
	mov ebp, edi
2143:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2143b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2144:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2144b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2145:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2145b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2146:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2146b
	mov ecx, 0
	mov ebp, edi
2147:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2147b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2148:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2148b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2149:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2149b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2150:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2150b
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2151:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2151b
	mov eax, 0
	mov ebp, edi
2152:
	mov DWORD PTR [ebp+6304], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
	jne 2152b
	mov eax, 881
	push eax
	push edi
	call {vg_dsa_pow_48_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2153:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2153b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2154:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2154b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2155:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2155b
	mov ecx, 0
	mov ebp, edi
2156:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2156b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2157:
	mov eax, DWORD PTR [ebp+6272]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3944]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2157b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2107f
2106:
	mov eax, 0
2107:
215:
	jmp 211f
210:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2158:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2158b
	mov eax, 0
	mov ebp, edi
2159:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2159b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2160:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2160b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2161:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2161b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2162:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2162b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2163:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2163b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2164:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2164b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2165:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2165b
	mov eax, 0
	mov ebp, edi
2166:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2166b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2167:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2167b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2168:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2168b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2169:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2169b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2170:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2170b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2171:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2171b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2172:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2172b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2173:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2173b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2174:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2174b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2175:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2175b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2176f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2178:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2178b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2179:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2179b
	mov ecx, 0
	mov ebp, edi
2180:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2180b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2181:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2181b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2182:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2182b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2183:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2183b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2184:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2184b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2185:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2185b
	mov ecx, 0
	mov ebp, edi
2186:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2186b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2187:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2187b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2188:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2188b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2189:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2189b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2190:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2190b
	mov eax, 0
	mov ebp, edi
2191:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2191b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2192:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2192b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2193:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2193b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2194:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2194b
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2195:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2195b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2196:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2196b
	mov ecx, 0
	mov ebp, edi
2197:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2197b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2198:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2198b
	mov eax, 0
	mov ebp, edi
2199:
	mov DWORD PTR [ebp+568], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2199b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov ebp, edi
2200:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+568]
	mov DWORD PTR [ebp+496], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2200b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2201:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2201b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2202:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2202b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2203:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2203b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2204:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2204b
	mov eax, 0
	mov ebp, edi
2205:
	mov DWORD PTR [ebp+4256], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
	jne 2205b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2206:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2206b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2207:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2207b
	mov eax, 0
	mov ebp, edi
2208:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2208b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
2209:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2209b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2210:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2210b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2211:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2211b
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2212:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2212b
	mov ecx, 0
	mov ebp, edi
2213:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2213b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2214:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2214b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2215:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2215b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2216:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2216b
	mov ecx, 0
	mov ebp, edi
2217:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2217b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2218:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2218b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2219:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2219b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2220:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2220b
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2221:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2221b
	mov eax, 0
	mov ebp, edi
2222:
	mov DWORD PTR [ebp+4256], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
	jne 2222b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2223:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2223b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2224b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2225:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2225b
	mov ecx, 0
	mov ebp, edi
2226:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2226b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2227:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2227b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2177f
2176:
	mov eax, 0
2177:
211:
	jmp 27f
26:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2228:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2228b
	mov eax, 0
	mov ebp, edi
2229:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2229b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2230:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2230b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2231:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2231b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2232:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2232b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2233:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2233b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2234:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2234b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2235:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2235b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov ebp, edi
2236:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2236b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2237:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2237b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2238:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2238b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2239:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2239b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2240:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2240b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2241:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2241b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2242:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2242b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2243:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2243b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2244:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2244b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2245:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2245b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2246f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2248:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2248b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2249:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2249b
	mov ecx, 0
	mov ebp, edi
2250:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2250b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2251:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2251b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2252:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2252b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2253:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2253b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2254:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2254b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2255:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2255b
	mov ecx, 0
	mov ebp, edi
2256:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2256b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2257:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2257b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2258:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2258b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2259:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2259b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2260:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2260b
	mov eax, 0
	mov ebp, edi
2261:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2261b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2262:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2262b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2263:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2263b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2264:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2264b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2265:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2265b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2266:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2266b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
2267:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2267b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2268:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2268b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov ebp, edi
2269:
	mov DWORD PTR [ebp+568], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2269b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov ebp, edi
2270:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+568]
	mov DWORD PTR [ebp+496], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2270b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2271:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2271b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2272:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2272b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2273:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2273b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2274:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2274b
	mov eax, 0
	mov ebp, edi
2275:
	mov DWORD PTR [ebp+4252], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 2275b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_7}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2276:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2276b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2277:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2277b
	mov eax, 0
	mov ebp, edi
2278:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2278b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
2279:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2279b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2280:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2280b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2281:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2281b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2282:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2282b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
2283:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2283b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2284:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2284b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2285:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2285b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2286:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2286b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
2287:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2287b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2288:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2288b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2289:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2289b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2290:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2290b
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2291:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2291b
	mov eax, 0
	mov ebp, edi
2292:
	mov DWORD PTR [ebp+4252], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 2292b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_7}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2293:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2293b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2294:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2294b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2295:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2295b
	mov ecx, 0
	mov ebp, edi
2296:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2296b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2297:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2297b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2247f
2246:
	mov eax, 0
2247:
27:
	jmp 23f
22:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2298:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2298b
	mov eax, 0
	mov ebp, edi
2299:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2299b
	mov eax, -2147483648
	mov DWORD PTR [edi+2300], eax
	mov ecx, 0
	mov ebp, edi
2300:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2300b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+32], edx
	mov edx, 0
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2301:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2301b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
2302:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2302b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
2303:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2303b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2304:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2304b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
2305:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2305b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2306f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2308:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2308b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2309:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2309b
	mov ecx, 0
	mov ebp, edi
2310:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2310b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2311:
	or ecx, DWORD PTR [ebp+1384]
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2311b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2312:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2312b
	mov eax, 2
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2313:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2313b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2314:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2314b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2315:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2315b
	mov ecx, 0
	mov ebp, edi
2316:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2316b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2317:
	or ecx, DWORD PTR [ebp+1384]
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2317b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2318:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2318b
	mov eax, 2
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2319:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2319b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2320:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2320b
	mov eax, 0
	mov ebp, edi
2321:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2321b
	mov eax, 1
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2322:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	mov DWORD PTR [ebp+1648], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2322b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2323:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2323b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2324:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2324b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 128
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2325:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2325b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2326:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2326b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2327:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2327b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2328:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2328b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
2329:
	mov DWORD PTR [ebp+456], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2329b
	mov eax, 2
	mov DWORD PTR [edi+456], eax
	mov ecx, 0
	mov ebp, edi
2330:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+456]
	mov DWORD PTR [ebp+400], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2330b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2331:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2331b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2332:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2332b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2333:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2333b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2334:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2334b
	mov eax, 0
	mov ebp, edi
2335:
	mov DWORD PTR [ebp+2196], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
	jne 2335b
	mov eax, 305
	push eax
	push edi
	call {vg_dsa_pow_16_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2336:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2336b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2337:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2337b
	mov eax, 0
	mov ebp, edi
2338:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2338b
	mov eax, 1
	mov DWORD PTR [edi+2176], eax
	mov ecx, 0
	mov ebp, edi
2339:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2339b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2340:
	mov eax, DWORD PTR [ebp+2176]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1384]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2340b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2341:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2341b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2342:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2342b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2343:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2343b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2344:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2344b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2345:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2345b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2346:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2346b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2347:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2347b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2348:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2348b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2349:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2349b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2350:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2350b
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2351:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2351b
	mov eax, 0
	mov ebp, edi
2352:
	mov DWORD PTR [ebp+2196], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
	jne 2352b
	mov eax, 305
	push eax
	push edi
	call {vg_dsa_pow_16_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2353:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2353b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2354:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2354b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2355:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2355b
	mov ecx, 0
	mov ebp, edi
2356:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2356b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2357:
	mov eax, DWORD PTR [ebp+2176]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1384]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2357b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2307f
2306:
	mov eax, 0
2307:
23:
	mov ebx, DWORD PTR [edi+8256]
	mov ebp, DWORD PTR [edi+8260]
	mov esi, DWORD PTR [edi+8264]
	mov edi, DWORD PTR [edi+8268]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-108]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	mov DWORD PTR [esp+96], ecx
	mov DWORD PTR [esp+100], ecx
	mov DWORD PTR [esp+104], ecx
	lea esp, [esp+108]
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

vg_dsa_sign_random_prevalidated:
	lea esp, [esp-120]
	mov DWORD PTR [esp+44], ebx
	mov DWORD PTR [esp+48], esi
	mov DWORD PTR [esp+52], edi
	mov DWORD PTR [esp+56], ebp
	mov eax, 0
	mov DWORD PTR [esp+60], eax
	mov eax, 8
	mov DWORD PTR [esp+64], eax
	mov eax, 0
	mov DWORD PTR [esp+88], eax
	mov DWORD PTR [esp+92], eax
	mov DWORD PTR [esp+96], eax
	mov DWORD PTR [esp+100], eax
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
	mov DWORD PTR [esp+112], eax
	mov DWORD PTR [esp+116], eax
	mov esi, DWORD PTR [esp+136]
	add esi, DWORD PTR [esp+144]
	mov ecx, DWORD PTR [esp+148]
	mov ebx, 0
	mov edx, 0
20:
	movzx eax, BYTE PTR [esi]
	test ebx, ebx
	je 21f
	jmp 22f
21:
	test eax, eax
	jne 23f
	jmp 24f
23:
	mov ebx, ecx
	mov edx, eax
24:
22:
	add esi, 1
	sub ecx, 1
	jne 20b
	mov esi, DWORD PTR [esp+136]
	add esi, DWORD PTR [esp+144]
	add esi, DWORD PTR [esp+148]
	sub esi, ebx
	mov DWORD PTR [esp+72], esi
	mov DWORD PTR [esp+76], ebx
	mov ebp, 255
	cmp edx, 128
	jb 25f
	jmp 26f
25:
	mov ebp, 127
26:
	cmp edx, 64
	jb 27f
	jmp 28f
27:
	mov ebp, 63
28:
	cmp edx, 32
	jb 29f
	jmp 210f
29:
	mov ebp, 31
210:
	cmp edx, 16
	jb 211f
	jmp 212f
211:
	mov ebp, 15
212:
	cmp edx, 8
	jb 213f
	jmp 214f
213:
	mov ebp, 7
214:
	cmp edx, 4
	jb 215f
	jmp 216f
215:
	mov ebp, 3
216:
	cmp edx, 2
	jb 217f
	jmp 218f
217:
	mov ebp, 1
218:
	mov DWORD PTR [esp+80], ebp
	mov eax, 0
	cmp ebx, 2
	jae 219f
	jmp 220f
219:
	mov eax, 1
220:
	cmp edx, 2
	jae 221f
	jmp 222f
221:
	mov eax, 1
222:
	cmp eax, 0
	je 223f
225:
	mov eax, 128
	mov DWORD PTR [esp+68], eax
	mov eax, 4
	mov DWORD PTR [esp+84], eax
226:
	mov eax, DWORD PTR [esp+164]
	sub eax, DWORD PTR [esp+60]
	cmp eax, DWORD PTR [esp+76]
	jb 227f
	mov esi, DWORD PTR [esp+160]
	add esi, DWORD PTR [esp+60]
	mov ecx, DWORD PTR [esp+76]
	mov edx, esp
	add edx, 88
	add edx, DWORD PTR [esp+148]
	sub edx, ecx
	movzx eax, BYTE PTR [esi]
	and eax, DWORD PTR [esp+80]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 229f
	jmp 230f
229:
231:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 231b
230:
	mov eax, DWORD PTR [esp+60]
	add eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+60], eax
	mov edx, esp
	add edx, 88
	add edx, DWORD PTR [esp+148]
	mov esi, DWORD PTR [esp+72]
	mov ecx, DWORD PTR [esp+76]
	add esi, ecx
	mov ebx, 0
	mov edi, 0
232:
	sub edx, 1
	sub esi, 1
	movzx eax, BYTE PTR [edx]
	or edi, eax
	movzx ebp, BYTE PTR [esi]
	add ebp, ebx
	sub eax, ebp
	shr eax, 31
	mov ebx, eax
	sub ecx, 1
	jne 232b
	mov eax, 0
	sub eax, edi
	sbb eax, eax
	and ebx, eax
	test ebx, ebx
	jne 233f
	mov eax, DWORD PTR [esp+68]
	sub eax, 1
	mov DWORD PTR [esp+68], eax
	je 235f
	jmp 236f
235:
	mov DWORD PTR [esp+84], eax
236:
	jmp 234f
233:
	mov eax, 1
	mov DWORD PTR [esp+84], eax
234:
	jmp 228f
227:
	mov eax, 2
	mov DWORD PTR [esp+84], eax
228:
	mov eax, DWORD PTR [esp+84]
	cmp eax, 4
	je 226b
	mov eax, DWORD PTR [esp+84]
	cmp eax, 1
	je 237f
	jmp 238f
237:
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 88
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+152]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+156]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+40], eax
	call {vg_dsa_sign_prevalidated}
	mov DWORD PTR [esp+84], eax
	cmp eax, 0
	je 239f
	jmp 240f
239:
	mov eax, DWORD PTR [esp+64]
	sub eax, 1
	mov DWORD PTR [esp+64], eax
	jne 241f
	jmp 242f
241:
	mov eax, 4
	mov DWORD PTR [esp+84], eax
242:
240:
238:
	mov eax, DWORD PTR [esp+84]
	cmp eax, 4
	je 225b
	jmp 224f
223:
	mov DWORD PTR [esp+84], eax
224:
	mov eax, DWORD PTR [esp+84]
	cmp eax, 1
	jne 243f
	jmp 244f
243:
	mov esi, DWORD PTR [esp+124]
	mov ecx, DWORD PTR [esp+128]
	mov eax, 0
245:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 245b
244:
	mov eax, 0
	mov DWORD PTR [esp+88], eax
	mov DWORD PTR [esp+92], eax
	mov DWORD PTR [esp+96], eax
	mov DWORD PTR [esp+100], eax
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
	mov DWORD PTR [esp+112], eax
	mov DWORD PTR [esp+116], eax
	mov edx, DWORD PTR [esp+132]
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [edx], eax
	mov eax, 0
	mov DWORD PTR [edx+4], eax
	mov ebx, DWORD PTR [esp+44]
	mov esi, DWORD PTR [esp+48]
	mov edi, DWORD PTR [esp+52]
	mov ebp, DWORD PTR [esp+56]
	mov eax, DWORD PTR [esp+84]
	lea esp, [esp+120]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-232]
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
	mov DWORD PTR [esp+224], ecx
	mov DWORD PTR [esp+228], ecx
	lea esp, [esp+232]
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

vg_dsa_validate_public_key:
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+8256], ebx
	mov DWORD PTR [eax+8260], ebp
	mov DWORD PTR [eax+8264], esi
	mov DWORD PTR [eax+8268], edi
	mov edi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [edi+8192], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+8228], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+8232], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+8236], eax
	mov eax, DWORD PTR [edi+8192]
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8196], eax
	add eax, DWORD PTR [edi+8232]
	mov DWORD PTR [edi+8200], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8204], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8208], eax
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 128
	je 20f
	mov eax, 0
	cmp eax, 1
	jmp 21f
20:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
21:
	je 22f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 24f
	mov eax, 0
	cmp eax, 1
	jmp 25f
24:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 28
25:
	je 26f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 28f
	mov eax, 0
	cmp eax, 1
	jmp 29f
28:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
29:
	je 210f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 384
	je 212f
	mov eax, 0
	cmp eax, 1
	jmp 213f
212:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
213:
	je 214f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 216f
	mov eax, 0
	cmp eax, 1
	jmp 217f
216:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
217:
	je 218f
	mov eax, 0
	jmp 219f
218:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
220:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 220b
	mov eax, 0
	mov ebp, edi
221:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 221b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
222:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 222b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
223:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 223b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
224:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 224b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
225:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 225b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
226:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 226b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
228:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 228b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
229:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 229b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
230:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 230b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
231:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 231b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 232f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
234:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 234b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
235:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 235b
	mov ecx, 0
	mov ebp, edi
236:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 236b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
237:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 237b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
238:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 238b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
239:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 239b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
240:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 240b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
241:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 241b
	mov ecx, 0
	mov ebp, edi
242:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 242b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
243:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 243b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
244:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 244b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
245:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 245b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
246:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 246b
	mov eax, 0
	mov ebp, edi
247:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 247b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
248:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 248b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
249:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 249b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
250:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 250b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
251:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 251b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
252:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 252b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
253:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 253b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
254:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 254b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
255:
	mov DWORD PTR [ebp+456], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 255b
	mov eax, 2
	mov DWORD PTR [edi+456], eax
	mov ecx, 0
	mov ebp, edi
256:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+456]
	mov DWORD PTR [ebp+400], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 256b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
257:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 257b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
258:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 258b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
259:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 259b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
260:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 260b
	mov eax, 0
	mov ebp, edi
261:
	mov DWORD PTR [ebp+4244], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
	jne 261b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
262:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 262b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
263:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 263b
	mov eax, 0
	mov ebp, edi
264:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 264b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
265:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 265b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
266:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 266b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
267:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 267b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
268:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 268b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
269:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 269b
	mov eax, 0
	mov ebp, edi
270:
	mov DWORD PTR [ebp+4244], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
	jne 270b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
271:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 271b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
272:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 272b
	mov eax, 0
	mov ebp, edi
273:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 273b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
274:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 274b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
275:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 275b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 233f
232:
	mov eax, 0
233:
219:
	jmp 215f
214:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
276:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 276b
	mov eax, 0
	mov ebp, edi
277:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 277b
	mov eax, -2147483648
	mov DWORD PTR [edi+6396], eax
	mov ecx, 0
	mov ebp, edi
278:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 278b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
279:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 279b
	mov eax, 1
	mov DWORD PTR [edi+6400], eax
	mov ecx, 0
	mov ebp, edi
280:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 280b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
281:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 281b
	mov eax, -2147483648
	mov DWORD PTR [edi+6524], eax
	mov ecx, 0
	mov ebp, edi
282:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 282b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
283:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 283b
	mov eax, 1
	mov DWORD PTR [edi+6528], eax
	mov ecx, 0
	mov ebp, edi
284:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 284b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+36], edx
	mov eax, 0
	mov ebp, edi
285:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 285b
	mov eax, -2147483648
	mov DWORD PTR [edi+6652], eax
	mov ecx, 0
	mov ebp, edi
286:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 286b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
287:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 287b
	mov eax, 0
	mov ebp, edi
288:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 288b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
289:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 289b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
290:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 290b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
291:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 291b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
292:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 292b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
293:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 293b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
294:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 294b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
295:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 295b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
296:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 296b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
297:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 297b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 298f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2100:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2100b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2101:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2101b
	mov ecx, 0
	mov ebp, edi
2102:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2102b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2103:
	or ecx, DWORD PTR [ebp+3944]
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2103b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2104:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2104b
	mov eax, 2
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
2105:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2105b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2106:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2106b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2107:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2107b
	mov ecx, 0
	mov ebp, edi
2108:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2108b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2109:
	or ecx, DWORD PTR [ebp+3944]
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2109b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2110:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2110b
	mov eax, 2
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
2111:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2111b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2112:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2112b
	mov eax, 0
	mov ebp, edi
2113:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2113b
	mov eax, 1
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov ebp, edi
2114:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+5496]
	mov DWORD PTR [ebp+4720], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2114b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2115:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2115b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2116:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2116b
	mov esi, edi
	add esi, 14944
	mov ebx, 384
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2117:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2117b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2118:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2118b
	mov ecx, 0
	mov ebp, edi
2119:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2119b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2120:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2120b
	mov eax, 0
	mov ebp, edi
2121:
	mov DWORD PTR [ebp+568], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2121b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov ebp, edi
2122:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+568]
	mov DWORD PTR [ebp+496], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2122b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2123:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2123b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2124:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2124b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2125:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2125b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2126:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2126b
	mov eax, 0
	mov ebp, edi
2127:
	mov DWORD PTR [ebp+6304], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
	jne 2127b
	mov eax, 881
	push eax
	push edi
	call {vg_dsa_pow_48_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2128:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2128b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2129:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2129b
	mov eax, 0
	mov ebp, edi
2130:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2130b
	mov eax, 1
	mov DWORD PTR [edi+6272], eax
	mov ecx, 0
	mov ebp, edi
2131:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2131b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2132:
	mov eax, DWORD PTR [ebp+6272]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3944]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2132b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2133:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2133b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2134:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2134b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2135:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2135b
	mov eax, 0
	mov ebp, edi
2136:
	mov DWORD PTR [ebp+6304], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
	jne 2136b
	mov eax, 881
	push eax
	push edi
	call {vg_dsa_pow_48_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2137:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2137b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2138:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2138b
	mov eax, 0
	mov ebp, edi
2139:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2139b
	mov eax, 1
	mov DWORD PTR [edi+6272], eax
	mov ecx, 0
	mov ebp, edi
2140:
	mov eax, DWORD PTR [ebp+3944]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2140b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2141:
	mov eax, DWORD PTR [ebp+6272]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3944]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2141b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 299f
298:
	mov eax, 0
299:
215:
	jmp 211f
210:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2142:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2142b
	mov eax, 0
	mov ebp, edi
2143:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2143b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2144:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2144b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2145:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2145b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2146:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2146b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2147:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2147b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2148:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2148b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2149:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2149b
	mov eax, 0
	mov ebp, edi
2150:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2150b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2151:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2151b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2152:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2152b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2153:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2153b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2154:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2154b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2155:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2155b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2156:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2156b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2157:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2157b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2158:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2158b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2159:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2159b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2160f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2162:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2162b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2163:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2163b
	mov ecx, 0
	mov ebp, edi
2164:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2164b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2165:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2165b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2166:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2166b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2167:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2167b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2168:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2168b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2169:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2169b
	mov ecx, 0
	mov ebp, edi
2170:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2170b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2171:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2171b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2172:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2172b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2173:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2173b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2174:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2174b
	mov eax, 0
	mov ebp, edi
2175:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2175b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2176:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2176b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2177:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2177b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2178:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2178b
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2179:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2179b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2180:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2180b
	mov ecx, 0
	mov ebp, edi
2181:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2181b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2182:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2182b
	mov eax, 0
	mov ebp, edi
2183:
	mov DWORD PTR [ebp+568], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2183b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov ebp, edi
2184:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+568]
	mov DWORD PTR [ebp+496], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2184b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2185:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2185b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2186:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2186b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2187:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2187b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2188:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2188b
	mov eax, 0
	mov ebp, edi
2189:
	mov DWORD PTR [ebp+4256], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
	jne 2189b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2190:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2190b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2191:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2191b
	mov eax, 0
	mov ebp, edi
2192:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2192b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
2193:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2193b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2194:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2194b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2195:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2195b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2196:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2196b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2197:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2197b
	mov eax, 0
	mov ebp, edi
2198:
	mov DWORD PTR [ebp+4256], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
	jne 2198b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2199:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2199b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2200:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2200b
	mov eax, 0
	mov ebp, edi
2201:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2201b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
2202:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2202b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2203:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2203b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2161f
2160:
	mov eax, 0
2161:
211:
	jmp 27f
26:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2204:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2204b
	mov eax, 0
	mov ebp, edi
2205:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2205b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2206:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2206b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2207:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2207b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2208:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2208b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2209:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2209b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2210:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2210b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2211:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2211b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov ebp, edi
2212:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2212b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2213:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2213b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2214:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2214b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2215:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2215b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2216:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2216b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2217:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2217b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2218:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2218b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2219:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2219b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2220:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2220b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2221:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2221b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2222f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2224b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2225:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2225b
	mov ecx, 0
	mov ebp, edi
2226:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2226b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2227:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2227b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2228:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2228b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2229:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2229b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2230:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2230b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2231:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2231b
	mov ecx, 0
	mov ebp, edi
2232:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2232b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2233:
	or ecx, DWORD PTR [ebp+2664]
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2233b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2234:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2234b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2235:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2235b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2236:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2236b
	mov eax, 0
	mov ebp, edi
2237:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2237b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov ebp, edi
2238:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+3704]
	mov DWORD PTR [ebp+3184], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2238b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2239:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2239b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2240:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2240b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2241:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2241b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2242:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2242b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
2243:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2243b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2244:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2244b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov ebp, edi
2245:
	mov DWORD PTR [ebp+568], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2245b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov ebp, edi
2246:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+568]
	mov DWORD PTR [ebp+496], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2246b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2247:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2247b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2248:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2248b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2249:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2249b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2250:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2250b
	mov eax, 0
	mov ebp, edi
2251:
	mov DWORD PTR [ebp+4252], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 2251b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_7}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2252:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2252b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2253:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2253b
	mov eax, 0
	mov ebp, edi
2254:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2254b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
2255:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2255b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2256:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2256b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2257:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2257b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2258:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2258b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2259:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2259b
	mov eax, 0
	mov ebp, edi
2260:
	mov DWORD PTR [ebp+4252], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 2260b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_7}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2261:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2261b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2262:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2262b
	mov eax, 0
	mov ebp, edi
2263:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2263b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov ebp, edi
2264:
	mov eax, DWORD PTR [ebp+2664]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2264b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2265:
	mov eax, DWORD PTR [ebp+4224]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2664]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2265b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2223f
2222:
	mov eax, 0
2223:
27:
	jmp 23f
22:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2266:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2266b
	mov eax, 0
	mov ebp, edi
2267:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2267b
	mov eax, -2147483648
	mov DWORD PTR [edi+2300], eax
	mov ecx, 0
	mov ebp, edi
2268:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2268b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+32], edx
	mov edx, 0
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2269:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2269b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
2270:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2270b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
2271:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2271b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2272:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2272b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
2273:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2273b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2274f
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2276:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2276b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2277:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2277b
	mov ecx, 0
	mov ebp, edi
2278:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2278b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2279:
	or ecx, DWORD PTR [ebp+1384]
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2279b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2280:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2280b
	mov eax, 2
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2281:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2281b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2282:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2282b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2283:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2283b
	mov ecx, 0
	mov ebp, edi
2284:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2284b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2285:
	or ecx, DWORD PTR [ebp+1384]
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2285b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, 0
	mov ebp, edi
2286:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2286b
	mov eax, 2
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2287:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2287b
	mov eax, ecx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2288:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2288b
	mov eax, 0
	mov ebp, edi
2289:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2289b
	mov eax, 1
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov ebp, edi
2290:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1912]
	mov DWORD PTR [ebp+1648], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2290b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2291:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2291b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2292:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2292b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 128
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2293:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2293b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2294:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2294b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2295:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2295b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	xor edx, -1
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2296:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2296b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
2297:
	mov DWORD PTR [ebp+456], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2297b
	mov eax, 2
	mov DWORD PTR [edi+456], eax
	mov ecx, 0
	mov ebp, edi
2298:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+456]
	mov DWORD PTR [ebp+400], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2298b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2299:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2299b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2300:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2300b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2301:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2301b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2302:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2302b
	mov eax, 0
	mov ebp, edi
2303:
	mov DWORD PTR [ebp+2196], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
	jne 2303b
	mov eax, 305
	push eax
	push edi
	call {vg_dsa_pow_16_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2304:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2304b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2305:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2305b
	mov eax, 0
	mov ebp, edi
2306:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2306b
	mov eax, 1
	mov DWORD PTR [edi+2176], eax
	mov ecx, 0
	mov ebp, edi
2307:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2307b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2308:
	mov eax, DWORD PTR [ebp+2176]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1384]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2308b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2309:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2309b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2310:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2310b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2311:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2311b
	mov eax, 0
	mov ebp, edi
2312:
	mov DWORD PTR [ebp+2196], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
	jne 2312b
	mov eax, 305
	push eax
	push edi
	call {vg_dsa_pow_16_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2313:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2313b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2314:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2314b
	mov eax, 0
	mov ebp, edi
2315:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2315b
	mov eax, 1
	mov DWORD PTR [edi+2176], eax
	mov ecx, 0
	mov ebp, edi
2316:
	mov eax, DWORD PTR [ebp+1384]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2316b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2317:
	mov eax, DWORD PTR [ebp+2176]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1384]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2317b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2275f
2274:
	mov eax, 0
2275:
23:
	mov ebx, DWORD PTR [edi+8256]
	mov ebp, DWORD PTR [edi+8260]
	mov esi, DWORD PTR [edi+8264]
	mov edi, DWORD PTR [edi+8268]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-108]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	mov DWORD PTR [esp+96], ecx
	mov DWORD PTR [esp+100], ecx
	mov DWORD PTR [esp+104], ecx
	lea esp, [esp+108]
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

vg_dsa_verify_prevalidated:
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+8256], ebx
	mov DWORD PTR [eax+8260], ebp
	mov DWORD PTR [eax+8264], esi
	mov DWORD PTR [eax+8268], edi
	mov edi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [edi+8192], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+8228], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+8232], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [edi+8212], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [edi+8220], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [edi+8236], eax
	mov eax, DWORD PTR [edi+8192]
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8196], eax
	add eax, DWORD PTR [edi+8232]
	mov DWORD PTR [edi+8200], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8204], eax
	add eax, DWORD PTR [edi+8228]
	mov DWORD PTR [edi+8208], eax
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 128
	je 20f
	mov eax, 0
	cmp eax, 1
	jmp 21f
20:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
21:
	je 22f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 24f
	mov eax, 0
	cmp eax, 1
	jmp 25f
24:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 28
25:
	je 26f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 28f
	mov eax, 0
	cmp eax, 1
	jmp 29f
28:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
29:
	je 210f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 384
	je 212f
	mov eax, 0
	cmp eax, 1
	jmp 213f
212:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 32
213:
	je 214f
	mov eax, DWORD PTR [edi+8228]
	cmp eax, 256
	je 216f
	mov eax, 0
	cmp eax, 1
	jmp 217f
216:
	mov eax, DWORD PTR [edi+8232]
	cmp eax, 20
217:
	je 218f
	mov eax, 0
	jmp 219f
218:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
220:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 220b
	mov eax, 0
	mov ebp, edi
221:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 221b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
222:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 222b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
223:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 223b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
224:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 224b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
225:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 225b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
226:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 226b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
228:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 228b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
229:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 229b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
230:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 230b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
231:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 231b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 232f
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
234:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 234b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
235:
	mov DWORD PTR [ebp+456], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 235b
	mov eax, 2
	mov DWORD PTR [edi+456], eax
	mov ecx, 0
	mov ebp, edi
236:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+456]
	mov DWORD PTR [ebp+400], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 236b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
237:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 237b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
238:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 238b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
239:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 239b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
240:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 240b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
241:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 241b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
242:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 242b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
243:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 243b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
244:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 244b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
245:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 245b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
246:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 246b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
247:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 247b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
248:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 248b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov eax, 71
	push eax
	push edi
	call {vg_dsa_pow_3_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14784
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
249:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 249b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
250:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 250b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8220]
	mov ebx, DWORD PTR [edi+8240]
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14880
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
251:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 251b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
252:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 252b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14880
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
253:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 253b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
254:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 254b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov eax, 71
	push eax
	push edi
	call {vg_dsa_mulmod_3}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
255:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 255b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
256:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 256b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
257:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 257b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
258:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 258b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov eax, 71
	push eax
	push edi
	call {vg_dsa_mulmod_3}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14848
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
259:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 259b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
260:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 260b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
261:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 261b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
262:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 262b
	mov eax, 0
	mov ebp, edi
263:
	mov DWORD PTR [ebp+4244], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
	jne 263b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
264:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3704], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 264b
	mov esi, edi
	add esi, 14848
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
265:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4480], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 265b
	mov eax, 0
	mov ebp, edi
266:
	mov DWORD PTR [ebp+4500], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
	jne 266b
	mov ebx, DWORD PTR [edi+64]
	mov ecx, ebx
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi], eax
	mov eax, 0
	mov ebp, edi
267:
	mov DWORD PTR [ebp+1624], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 267b
	mov eax, 1
	mov DWORD PTR [edi+1624], eax
	mov eax, DWORD PTR [edi+316]
	shr eax, 31
	cmp eax, 1
	je 268f
	mov eax, 0
	mov ebp, edi
270:
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 270b
	mov eax, 1
	mov DWORD PTR [edi+2144], eax
	mov esi, 2080
271:
	mov ecx, 0
	mov ebp, edi
272:
	mov eax, DWORD PTR [ebp+2144]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+2144]
	mov DWORD PTR [ebp+1104], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 272b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+1360], eax
	mov ecx, 0
	mov ebp, edi
273:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+584], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 273b
	mov eax, DWORD PTR [edi+1360]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
274:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, DWORD PTR [ebp+584]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 274b
	sub esi, 1
	cmp esi, 0
	jne 271b
	jmp 269f
268:
	mov eax, 0
	mov ebp, edi
275:
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 275b
	mov eax, -2147483648
	mov DWORD PTR [edi+2396], eax
	mov esi, 33
276:
	mov ecx, 0
	mov ebp, edi
277:
	mov eax, DWORD PTR [ebp+2144]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+2144]
	mov DWORD PTR [ebp+1104], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 277b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+1360], eax
	mov ecx, 0
	mov ebp, edi
278:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+584], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 278b
	mov eax, DWORD PTR [edi+1360]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
279:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, DWORD PTR [ebp+584]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 279b
	sub esi, 1
	cmp esi, 0
	jne 276b
269:
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2664
	mov DWORD PTR [esp+24], eax
	mov eax, 2664
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3704
	mov DWORD PTR [esp+24], eax
	mov eax, 3704
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 0
	mov ebp, edi
280:
	mov DWORD PTR [ebp+3184], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 280b
	mov eax, 1
	mov DWORD PTR [edi+3184], eax
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 3184
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
281:
	mov eax, DWORD PTR [ebp+3184]
	mov edx, DWORD PTR [ebp+3184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1624], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 281b
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2664
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
282:
	mov eax, DWORD PTR [ebp+2144]
	mov edx, DWORD PTR [ebp+2144]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1880], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 282b
	mov ecx, 0
	mov ebp, edi
283:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+3704]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 283b
	mov esi, 160
284:
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3184
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, DWORD PTR [edi+4496]
	shr eax, 31
	add eax, eax
	mov ecx, DWORD PTR [edi+4240]
	shr ecx, 31
	add eax, ecx
	mov DWORD PTR [edi+4], eax
	mov ecx, 0
	mov ebp, edi
285:
	mov eax, DWORD PTR [ebp+1624]
	mov edx, DWORD PTR [ebp+1624]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 285b
	mov eax, DWORD PTR [edi+4]
	xor eax, 1
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
286:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+2664]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 286b
	mov eax, DWORD PTR [edi+4]
	xor eax, 2
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
287:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+2144]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 287b
	mov eax, DWORD PTR [edi+4]
	xor eax, 3
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
288:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+1880]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 288b
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
289:
	mov eax, DWORD PTR [ebp+4224]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+4224], eax
	mov ecx, ebx
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 289b
	mov ecx, 0
	mov ebp, edi
290:
	mov eax, DWORD PTR [ebp+4480]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+4480], eax
	mov ecx, ebx
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 290b
	sub esi, 1
	cmp esi, 0
	jne 284b
	mov eax, 0
	mov ebp, edi
291:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 291b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
292:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 292b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
293:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 293b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
294:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 294b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
295:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 295b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
296:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 296b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
297:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 297b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
298:
	mov eax, DWORD PTR [ebp+512]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+344]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 298b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 233f
232:
	mov eax, 0
233:
219:
	jmp 215f
214:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
299:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 299b
	mov eax, 0
	mov ebp, edi
2100:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2100b
	mov eax, -2147483648
	mov DWORD PTR [edi+6396], eax
	mov ecx, 0
	mov ebp, edi
2101:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2101b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2102:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2102b
	mov eax, 1
	mov DWORD PTR [edi+6400], eax
	mov ecx, 0
	mov ebp, edi
2103:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2103b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2104:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2104b
	mov eax, -2147483648
	mov DWORD PTR [edi+6524], eax
	mov ecx, 0
	mov ebp, edi
2105:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2105b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2106:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2106b
	mov eax, 1
	mov DWORD PTR [edi+6528], eax
	mov ecx, 0
	mov ebp, edi
2107:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2107b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+36], edx
	mov eax, 0
	mov ebp, edi
2108:
	mov DWORD PTR [ebp+6272], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2108b
	mov eax, -2147483648
	mov DWORD PTR [edi+6652], eax
	mov ecx, 0
	mov ebp, edi
2109:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+6272]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2109b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2110:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2110b
	mov eax, 0
	mov ebp, edi
2111:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2111b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2112:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2112b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2113:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2113b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2114:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2114b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2115:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2115b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2116:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2116b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2117:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2117b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2118:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2118b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2119:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2119b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2120:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2120b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2121f
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2123:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2123b
	mov eax, 0
	mov ebp, edi
2124:
	mov DWORD PTR [ebp+568], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2124b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov ebp, edi
2125:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+568]
	mov DWORD PTR [ebp+496], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2125b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2126:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2126b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2127:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2127b
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2128:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2128b
	mov ecx, 0
	mov ebp, edi
2129:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2129b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2130:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2130b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2131:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2131b
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2132:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2132b
	mov ecx, 0
	mov ebp, edi
2133:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2133b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2134:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2134b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2135:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2135b
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2136:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2136b
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2137:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2137b
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_pow_4_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14784
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2138:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2138b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2139:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2139b
	mov esi, DWORD PTR [edi+8220]
	mov ebx, DWORD PTR [edi+8240]
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14880
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2140:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2140b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2141:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2141b
	mov esi, edi
	add esi, 14880
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2142:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2142b
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2143:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2143b
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_mulmod_4}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2144:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2144b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2145:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2145b
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2146:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2146b
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2147:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2147b
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_mulmod_4}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14848
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2148:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2148b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2149:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2149b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2150:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2150b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2151:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2151b
	mov eax, 0
	mov ebp, edi
2152:
	mov DWORD PTR [ebp+6304], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
	jne 2152b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2153:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+5496], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2153b
	mov esi, edi
	add esi, 14848
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2154:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6656], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2154b
	mov eax, 0
	mov ebp, edi
2155:
	mov DWORD PTR [ebp+6688], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
	jne 2155b
	mov ebx, DWORD PTR [edi+64]
	mov ecx, ebx
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi], eax
	mov eax, 0
	mov ebp, edi
2156:
	mov DWORD PTR [ebp+2392], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2156b
	mov eax, 1
	mov DWORD PTR [edi+2392], eax
	mov eax, DWORD PTR [edi+444]
	shr eax, 31
	cmp eax, 1
	je 2157f
	mov eax, 0
	mov ebp, edi
2159:
	mov DWORD PTR [ebp+3168], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2159b
	mov eax, 1
	mov DWORD PTR [edi+3168], eax
	mov esi, 3120
2160:
	mov ecx, 0
	mov ebp, edi
2161:
	mov eax, DWORD PTR [ebp+3168]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+3168]
	mov DWORD PTR [ebp+1616], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2161b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+2000], eax
	mov ecx, 0
	mov ebp, edi
2162:
	mov eax, DWORD PTR [ebp+1616]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+840], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2162b
	mov eax, DWORD PTR [edi+2000]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
2163:
	mov eax, DWORD PTR [ebp+1616]
	mov edx, DWORD PTR [ebp+840]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3168], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2163b
	sub esi, 1
	cmp esi, 0
	jne 2160b
	jmp 2158f
2157:
	mov eax, 0
	mov ebp, edi
2164:
	mov DWORD PTR [ebp+3168], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2164b
	mov eax, -2147483648
	mov DWORD PTR [edi+3548], eax
	mov esi, 49
2165:
	mov ecx, 0
	mov ebp, edi
2166:
	mov eax, DWORD PTR [ebp+3168]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+3168]
	mov DWORD PTR [ebp+1616], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2166b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+2000], eax
	mov ecx, 0
	mov ebp, edi
2167:
	mov eax, DWORD PTR [ebp+1616]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+840], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2167b
	mov eax, DWORD PTR [edi+2000]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
2168:
	mov eax, DWORD PTR [ebp+1616]
	mov edx, DWORD PTR [ebp+840]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3168], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2168b
	sub esi, 1
	cmp esi, 0
	jne 2165b
2158:
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3168
	mov DWORD PTR [esp+24], eax
	mov eax, 3168
	mov DWORD PTR [esp+28], eax
	mov eax, 3168
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3168
	mov DWORD PTR [esp+24], eax
	mov eax, 3168
	mov DWORD PTR [esp+28], eax
	mov eax, 3168
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3168
	mov DWORD PTR [esp+24], eax
	mov eax, 3168
	mov DWORD PTR [esp+28], eax
	mov eax, 3168
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3168
	mov DWORD PTR [esp+24], eax
	mov eax, 3168
	mov DWORD PTR [esp+28], eax
	mov eax, 3168
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3168
	mov DWORD PTR [esp+24], eax
	mov eax, 3168
	mov DWORD PTR [esp+28], eax
	mov eax, 3168
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3168
	mov DWORD PTR [esp+24], eax
	mov eax, 3168
	mov DWORD PTR [esp+28], eax
	mov eax, 3168
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3944
	mov DWORD PTR [esp+24], eax
	mov eax, 3944
	mov DWORD PTR [esp+28], eax
	mov eax, 3168
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 5496
	mov DWORD PTR [esp+24], eax
	mov eax, 5496
	mov DWORD PTR [esp+28], eax
	mov eax, 3168
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 0
	mov ebp, edi
2169:
	mov DWORD PTR [ebp+4720], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2169b
	mov eax, 1
	mov DWORD PTR [edi+4720], eax
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 4720
	mov DWORD PTR [esp+24], eax
	mov eax, 3168
	mov DWORD PTR [esp+28], eax
	mov eax, 4720
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2170:
	mov eax, DWORD PTR [ebp+4720]
	mov edx, DWORD PTR [ebp+4720]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2392], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2170b
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3168
	mov DWORD PTR [esp+24], eax
	mov eax, 3944
	mov DWORD PTR [esp+28], eax
	mov eax, 5496
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2171:
	mov eax, DWORD PTR [ebp+3168]
	mov edx, DWORD PTR [ebp+3168]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2776], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2171b
	mov ecx, 0
	mov ebp, edi
2172:
	mov eax, DWORD PTR [ebp+5496]
	mov edx, DWORD PTR [ebp+5496]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3168], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2172b
	mov esi, 256
2173:
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 4720
	mov DWORD PTR [esp+24], eax
	mov eax, 4720
	mov DWORD PTR [esp+28], eax
	mov eax, 4720
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, DWORD PTR [edi+6684]
	shr eax, 31
	add eax, eax
	mov ecx, DWORD PTR [edi+6300]
	shr ecx, 31
	add eax, ecx
	mov DWORD PTR [edi+4], eax
	mov ecx, 0
	mov ebp, edi
2174:
	mov eax, DWORD PTR [ebp+2392]
	mov edx, DWORD PTR [ebp+2392]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2174b
	mov eax, DWORD PTR [edi+4]
	xor eax, 1
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2175:
	mov eax, DWORD PTR [ebp+5496]
	mov edx, DWORD PTR [ebp+3944]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2175b
	mov eax, DWORD PTR [edi+4]
	xor eax, 2
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2176:
	mov eax, DWORD PTR [ebp+5496]
	mov edx, DWORD PTR [ebp+3168]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2176b
	mov eax, DWORD PTR [edi+4]
	xor eax, 3
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2177:
	mov eax, DWORD PTR [ebp+5496]
	mov edx, DWORD PTR [ebp+2776]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2177b
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 4720
	mov DWORD PTR [esp+24], eax
	mov eax, 4720
	mov DWORD PTR [esp+28], eax
	mov eax, 5496
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2178:
	mov eax, DWORD PTR [ebp+6272]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+6272], eax
	mov ecx, ebx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2178b
	mov ecx, 0
	mov ebp, edi
2179:
	mov eax, DWORD PTR [ebp+6656]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+6656], eax
	mov ecx, ebx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2179b
	sub esi, 1
	cmp esi, 0
	jne 2173b
	mov eax, 0
	mov ebp, edi
2180:
	mov DWORD PTR [ebp+5496], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2180b
	mov eax, 1
	mov DWORD PTR [edi+5496], eax
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 4720
	mov DWORD PTR [esp+24], eax
	mov eax, 4720
	mov DWORD PTR [esp+28], eax
	mov eax, 5496
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
2181:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 2181b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2182:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2182b
	mov esi, edi
	add esi, 14944
	mov ebx, 384
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2183:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2183b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2184:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2184b
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2185:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2185b
	mov ecx, 0
	mov ebp, edi
2186:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2186b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2187:
	mov eax, DWORD PTR [ebp+640]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+424]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2187b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2122f
2121:
	mov eax, 0
2122:
215:
	jmp 211f
210:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2188:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2188b
	mov eax, 0
	mov ebp, edi
2189:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2189b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2190:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2190b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2191:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2191b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2192:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2192b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2193:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2193b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2194:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2194b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2195:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2195b
	mov eax, 0
	mov ebp, edi
2196:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2196b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2197:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2197b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2198:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2198b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2199:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2199b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2200:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2200b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2201:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2201b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2202:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2202b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2203:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2203b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2204:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2204b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2205:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2205b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2206f
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2208:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2208b
	mov eax, 0
	mov ebp, edi
2209:
	mov DWORD PTR [ebp+568], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2209b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov ebp, edi
2210:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+568]
	mov DWORD PTR [ebp+496], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2210b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2211:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2211b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2212:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2212b
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2213:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2213b
	mov ecx, 0
	mov ebp, edi
2214:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2214b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2215:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2215b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2216:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2216b
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2217:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2217b
	mov ecx, 0
	mov ebp, edi
2218:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2218b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2219:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2219b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2220:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2220b
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2221:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2221b
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2222:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2222b
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_pow_4_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14784
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2223:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2223b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2224b
	mov esi, DWORD PTR [edi+8220]
	mov ebx, DWORD PTR [edi+8240]
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14880
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2225:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2225b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2226:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2226b
	mov esi, edi
	add esi, 14880
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2227b
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2228:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2228b
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_mulmod_4}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2229:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2229b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2230:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2230b
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2231:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2231b
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2232:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2232b
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_mulmod_4}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14848
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2233:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2233b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2234:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2234b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2235:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2235b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2236:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2236b
	mov eax, 0
	mov ebp, edi
2237:
	mov DWORD PTR [ebp+4256], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
	jne 2237b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2238:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3704], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2238b
	mov esi, edi
	add esi, 14848
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2239:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4480], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2239b
	mov eax, 0
	mov ebp, edi
2240:
	mov DWORD PTR [ebp+4512], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
	jne 2240b
	mov ebx, DWORD PTR [edi+64]
	mov ecx, ebx
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi], eax
	mov eax, 0
	mov ebp, edi
2241:
	mov DWORD PTR [ebp+1624], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2241b
	mov eax, 1
	mov DWORD PTR [edi+1624], eax
	mov eax, DWORD PTR [edi+316]
	shr eax, 31
	cmp eax, 1
	je 2242f
	mov eax, 0
	mov ebp, edi
2244:
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2244b
	mov eax, 1
	mov DWORD PTR [edi+2144], eax
	mov esi, 2080
2245:
	mov ecx, 0
	mov ebp, edi
2246:
	mov eax, DWORD PTR [ebp+2144]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+2144]
	mov DWORD PTR [ebp+1104], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2246b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+1360], eax
	mov ecx, 0
	mov ebp, edi
2247:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+584], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2247b
	mov eax, DWORD PTR [edi+1360]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
2248:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, DWORD PTR [ebp+584]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2248b
	sub esi, 1
	cmp esi, 0
	jne 2245b
	jmp 2243f
2242:
	mov eax, 0
	mov ebp, edi
2249:
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2249b
	mov eax, -2147483648
	mov DWORD PTR [edi+2396], eax
	mov esi, 33
2250:
	mov ecx, 0
	mov ebp, edi
2251:
	mov eax, DWORD PTR [ebp+2144]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+2144]
	mov DWORD PTR [ebp+1104], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2251b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+1360], eax
	mov ecx, 0
	mov ebp, edi
2252:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+584], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2252b
	mov eax, DWORD PTR [edi+1360]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
2253:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, DWORD PTR [ebp+584]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2253b
	sub esi, 1
	cmp esi, 0
	jne 2250b
2243:
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2664
	mov DWORD PTR [esp+24], eax
	mov eax, 2664
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3704
	mov DWORD PTR [esp+24], eax
	mov eax, 3704
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 0
	mov ebp, edi
2254:
	mov DWORD PTR [ebp+3184], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2254b
	mov eax, 1
	mov DWORD PTR [edi+3184], eax
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 3184
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2255:
	mov eax, DWORD PTR [ebp+3184]
	mov edx, DWORD PTR [ebp+3184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1624], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2255b
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2664
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2256:
	mov eax, DWORD PTR [ebp+2144]
	mov edx, DWORD PTR [ebp+2144]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1880], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2256b
	mov ecx, 0
	mov ebp, edi
2257:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+3704]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2257b
	mov esi, 256
2258:
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3184
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, DWORD PTR [edi+4508]
	shr eax, 31
	add eax, eax
	mov ecx, DWORD PTR [edi+4252]
	shr ecx, 31
	add eax, ecx
	mov DWORD PTR [edi+4], eax
	mov ecx, 0
	mov ebp, edi
2259:
	mov eax, DWORD PTR [ebp+1624]
	mov edx, DWORD PTR [ebp+1624]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2259b
	mov eax, DWORD PTR [edi+4]
	xor eax, 1
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2260:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+2664]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2260b
	mov eax, DWORD PTR [edi+4]
	xor eax, 2
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2261:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+2144]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2261b
	mov eax, DWORD PTR [edi+4]
	xor eax, 3
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2262:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+1880]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2262b
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2263:
	mov eax, DWORD PTR [ebp+4224]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+4224], eax
	mov ecx, ebx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2263b
	mov ecx, 0
	mov ebp, edi
2264:
	mov eax, DWORD PTR [ebp+4480]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+4480], eax
	mov ecx, ebx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2264b
	sub esi, 1
	cmp esi, 0
	jne 2258b
	mov eax, 0
	mov ebp, edi
2265:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2265b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2266:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2266b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2267:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2267b
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2268:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2268b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2269:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2269b
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
2270:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2270b
	mov ecx, 0
	mov ebp, edi
2271:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2271b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2272:
	mov eax, DWORD PTR [ebp+640]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+424]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2272b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2207f
2206:
	mov eax, 0
2207:
211:
	jmp 27f
26:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2273:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2273b
	mov eax, 0
	mov ebp, edi
2274:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2274b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov ebp, edi
2275:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2275b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2276:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2276b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov ebp, edi
2277:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2277b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov ebp, edi
2278:
	mov DWORD PTR [ebp+4224], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2278b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov ebp, edi
2279:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+4224]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2279b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2280:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2280b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov ebp, edi
2281:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2281b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov ebp, edi
2282:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2282b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2283:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2283b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov ebp, edi
2284:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2284b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov ebp, edi
2285:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2285b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov ebp, edi
2286:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2286b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2287:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2287b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2288:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2288b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov ebp, edi
2289:
	mov DWORD PTR [ebp+640], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2289b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2290:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2290b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2291f
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2293:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2293b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov ebp, edi
2294:
	mov DWORD PTR [ebp+568], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2294b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov ebp, edi
2295:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+568]
	mov DWORD PTR [ebp+496], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2295b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2296:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2296b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2297:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2297b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2298:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2298b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
2299:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2299b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2300:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2300b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2301:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2301b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2302:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2302b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
2303:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2303b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2304:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2304b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2305:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2305b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2306:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2306b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2307:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2307b
	mov eax, 0
	mov DWORD PTR [edi+668], eax
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_pow_4_7}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14784
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2308:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2308b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2309:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2309b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8220]
	mov ebx, DWORD PTR [edi+8240]
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14880
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2310:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2310b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2311:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2311b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, edi
	add esi, 14880
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2312:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2312b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2313:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2313b
	mov eax, 0
	mov DWORD PTR [edi+668], eax
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_mulmod_4}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2314:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2314b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2315:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2315b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2316:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2316b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2317:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2317b
	mov eax, 0
	mov DWORD PTR [edi+668], eax
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_mulmod_4}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14848
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2318:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2318b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2319:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2319b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2320:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2320b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2321:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2321b
	mov eax, 0
	mov ebp, edi
2322:
	mov DWORD PTR [ebp+4252], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 2322b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2323:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3704], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2323b
	mov esi, edi
	add esi, 14848
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2324:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4480], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2324b
	mov eax, 0
	mov ebp, edi
2325:
	mov DWORD PTR [ebp+4508], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
	jne 2325b
	mov ebx, DWORD PTR [edi+64]
	mov ecx, ebx
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi], eax
	mov eax, 0
	mov ebp, edi
2326:
	mov DWORD PTR [ebp+1624], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2326b
	mov eax, 1
	mov DWORD PTR [edi+1624], eax
	mov eax, DWORD PTR [edi+316]
	shr eax, 31
	cmp eax, 1
	je 2327f
	mov eax, 0
	mov ebp, edi
2329:
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2329b
	mov eax, 1
	mov DWORD PTR [edi+2144], eax
	mov esi, 2080
2330:
	mov ecx, 0
	mov ebp, edi
2331:
	mov eax, DWORD PTR [ebp+2144]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+2144]
	mov DWORD PTR [ebp+1104], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2331b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+1360], eax
	mov ecx, 0
	mov ebp, edi
2332:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+584], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2332b
	mov eax, DWORD PTR [edi+1360]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
2333:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, DWORD PTR [ebp+584]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2333b
	sub esi, 1
	cmp esi, 0
	jne 2330b
	jmp 2328f
2327:
	mov eax, 0
	mov ebp, edi
2334:
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2334b
	mov eax, -2147483648
	mov DWORD PTR [edi+2396], eax
	mov esi, 33
2335:
	mov ecx, 0
	mov ebp, edi
2336:
	mov eax, DWORD PTR [ebp+2144]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+2144]
	mov DWORD PTR [ebp+1104], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2336b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+1360], eax
	mov ecx, 0
	mov ebp, edi
2337:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+584], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2337b
	mov eax, DWORD PTR [edi+1360]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
2338:
	mov eax, DWORD PTR [ebp+1104]
	mov edx, DWORD PTR [ebp+584]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2338b
	sub esi, 1
	cmp esi, 0
	jne 2335b
2328:
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2664
	mov DWORD PTR [esp+24], eax
	mov eax, 2664
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3704
	mov DWORD PTR [esp+24], eax
	mov eax, 3704
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 0
	mov ebp, edi
2339:
	mov DWORD PTR [ebp+3184], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2339b
	mov eax, 1
	mov DWORD PTR [edi+3184], eax
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 3184
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2340:
	mov eax, DWORD PTR [ebp+3184]
	mov edx, DWORD PTR [ebp+3184]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1624], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2340b
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2664
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2341:
	mov eax, DWORD PTR [ebp+2144]
	mov edx, DWORD PTR [ebp+2144]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1880], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2341b
	mov ecx, 0
	mov ebp, edi
2342:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+3704]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2144], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2342b
	mov esi, 224
2343:
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3184
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, DWORD PTR [edi+4504]
	shr eax, 31
	add eax, eax
	mov ecx, DWORD PTR [edi+4248]
	shr ecx, 31
	add eax, ecx
	mov DWORD PTR [edi+4], eax
	mov ecx, 0
	mov ebp, edi
2344:
	mov eax, DWORD PTR [ebp+1624]
	mov edx, DWORD PTR [ebp+1624]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2344b
	mov eax, DWORD PTR [edi+4]
	xor eax, 1
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2345:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+2664]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2345b
	mov eax, DWORD PTR [edi+4]
	xor eax, 2
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2346:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+2144]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2346b
	mov eax, DWORD PTR [edi+4]
	xor eax, 3
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2347:
	mov eax, DWORD PTR [ebp+3704]
	mov edx, DWORD PTR [ebp+1880]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2347b
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2348:
	mov eax, DWORD PTR [ebp+4224]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+4224], eax
	mov ecx, ebx
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2348b
	mov ecx, 0
	mov ebp, edi
2349:
	mov eax, DWORD PTR [ebp+4480]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+4480], eax
	mov ecx, ebx
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2349b
	sub esi, 1
	cmp esi, 0
	jne 2343b
	mov eax, 0
	mov ebp, edi
2350:
	mov DWORD PTR [ebp+3704], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2350b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
2351:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2351b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2352:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2352b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 256
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2353:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2353b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2354:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2354b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
2355:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+640], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 2355b
	mov eax, 0
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov ebp, edi
2356:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+640]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2356b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2357:
	mov eax, DWORD PTR [ebp+640]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+424]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 2357b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2292f
2291:
	mov eax, 0
2292:
27:
	jmp 23f
22:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2358:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2358b
	mov eax, 0
	mov ebp, edi
2359:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2359b
	mov eax, -2147483648
	mov DWORD PTR [edi+2300], eax
	mov ecx, 0
	mov ebp, edi
2360:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2360b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+32], edx
	mov edx, 0
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2361:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2361b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
2362:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2362b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
2363:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2363b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
2364:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2364b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
2365:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2365b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	je 2366f
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2368:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2368b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
2369:
	mov DWORD PTR [ebp+456], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2369b
	mov eax, 2
	mov DWORD PTR [edi+456], eax
	mov ecx, 0
	mov ebp, edi
2370:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+456]
	mov DWORD PTR [ebp+400], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2370b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2371:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2371b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2372:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2372b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2373:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2373b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2374:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2374b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2375:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2375b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2376:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2376b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2377:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2377b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
2378:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2378b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2379:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2379b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2380:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2380b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2381:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2381b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2382:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2382b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov eax, 71
	push eax
	push edi
	call {vg_dsa_pow_3_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14784
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2383:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2383b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2384:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2384b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8220]
	mov ebx, DWORD PTR [edi+8240]
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14880
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2385:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2385b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2386:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2386b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14880
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2387:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2387b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2388:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2388b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov eax, 71
	push eax
	push edi
	call {vg_dsa_mulmod_3}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2389:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2389b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2390:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2390b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2391:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2391b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2392:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2392b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov eax, 71
	push eax
	push edi
	call {vg_dsa_mulmod_3}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14848
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2393:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2393b
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2394:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2394b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2395:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2395b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2396:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2396b
	mov eax, 0
	mov ebp, edi
2397:
	mov DWORD PTR [ebp+2196], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
	jne 2397b
	mov esi, DWORD PTR [edi+8204]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2398:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1912], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2398b
	mov esi, edi
	add esi, 14848
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2399:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2304], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2399b
	mov eax, 0
	mov ebp, edi
2400:
	mov DWORD PTR [ebp+2324], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
	jne 2400b
	mov ebx, DWORD PTR [edi+64]
	mov ecx, ebx
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi], eax
	mov eax, 0
	mov ebp, edi
2401:
	mov DWORD PTR [ebp+856], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2401b
	mov eax, 1
	mov DWORD PTR [edi+856], eax
	mov eax, DWORD PTR [edi+188]
	shr eax, 31
	cmp eax, 1
	je 2402f
	mov eax, 0
	mov ebp, edi
2404:
	mov DWORD PTR [ebp+1120], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2404b
	mov eax, 1
	mov DWORD PTR [edi+1120], eax
	mov esi, 1040
2405:
	mov ecx, 0
	mov ebp, edi
2406:
	mov eax, DWORD PTR [ebp+1120]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+1120]
	mov DWORD PTR [ebp+592], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2406b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+720], eax
	mov ecx, 0
	mov ebp, edi
2407:
	mov eax, DWORD PTR [ebp+592]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+328], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2407b
	mov eax, DWORD PTR [edi+720]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
2408:
	mov eax, DWORD PTR [ebp+592]
	mov edx, DWORD PTR [ebp+328]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1120], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2408b
	sub esi, 1
	cmp esi, 0
	jne 2405b
	jmp 2403f
2402:
	mov eax, 0
	mov ebp, edi
2409:
	mov DWORD PTR [ebp+1120], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2409b
	mov eax, -2147483648
	mov DWORD PTR [edi+1244], eax
	mov esi, 17
2410:
	mov ecx, 0
	mov ebp, edi
2411:
	mov eax, DWORD PTR [ebp+1120]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+1120]
	mov DWORD PTR [ebp+592], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2411b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+720], eax
	mov ecx, 0
	mov ebp, edi
2412:
	mov eax, DWORD PTR [ebp+592]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+328], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2412b
	mov eax, DWORD PTR [edi+720]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
2413:
	mov eax, DWORD PTR [ebp+592]
	mov edx, DWORD PTR [ebp+328]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1120], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2413b
	sub esi, 1
	cmp esi, 0
	jne 2410b
2403:
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1120
	mov DWORD PTR [esp+24], eax
	mov eax, 1120
	mov DWORD PTR [esp+28], eax
	mov eax, 1120
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1120
	mov DWORD PTR [esp+24], eax
	mov eax, 1120
	mov DWORD PTR [esp+28], eax
	mov eax, 1120
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1120
	mov DWORD PTR [esp+24], eax
	mov eax, 1120
	mov DWORD PTR [esp+28], eax
	mov eax, 1120
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1120
	mov DWORD PTR [esp+24], eax
	mov eax, 1120
	mov DWORD PTR [esp+28], eax
	mov eax, 1120
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1120
	mov DWORD PTR [esp+24], eax
	mov eax, 1120
	mov DWORD PTR [esp+28], eax
	mov eax, 1120
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1120
	mov DWORD PTR [esp+24], eax
	mov eax, 1120
	mov DWORD PTR [esp+28], eax
	mov eax, 1120
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1384
	mov DWORD PTR [esp+24], eax
	mov eax, 1384
	mov DWORD PTR [esp+28], eax
	mov eax, 1120
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1912
	mov DWORD PTR [esp+24], eax
	mov eax, 1912
	mov DWORD PTR [esp+28], eax
	mov eax, 1120
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 0
	mov ebp, edi
2414:
	mov DWORD PTR [ebp+1648], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2414b
	mov eax, 1
	mov DWORD PTR [edi+1648], eax
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1648
	mov DWORD PTR [esp+24], eax
	mov eax, 1120
	mov DWORD PTR [esp+28], eax
	mov eax, 1648
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2415:
	mov eax, DWORD PTR [ebp+1648]
	mov edx, DWORD PTR [ebp+1648]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+856], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2415b
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1120
	mov DWORD PTR [esp+24], eax
	mov eax, 1384
	mov DWORD PTR [esp+28], eax
	mov eax, 1912
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2416:
	mov eax, DWORD PTR [ebp+1120]
	mov edx, DWORD PTR [ebp+1120]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+984], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2416b
	mov ecx, 0
	mov ebp, edi
2417:
	mov eax, DWORD PTR [ebp+1912]
	mov edx, DWORD PTR [ebp+1912]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1120], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2417b
	mov esi, 160
2418:
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1648
	mov DWORD PTR [esp+24], eax
	mov eax, 1648
	mov DWORD PTR [esp+28], eax
	mov eax, 1648
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, DWORD PTR [edi+2320]
	shr eax, 31
	add eax, eax
	mov ecx, DWORD PTR [edi+2192]
	shr ecx, 31
	add eax, ecx
	mov DWORD PTR [edi+4], eax
	mov ecx, 0
	mov ebp, edi
2419:
	mov eax, DWORD PTR [ebp+856]
	mov edx, DWORD PTR [ebp+856]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2419b
	mov eax, DWORD PTR [edi+4]
	xor eax, 1
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2420:
	mov eax, DWORD PTR [ebp+1912]
	mov edx, DWORD PTR [ebp+1384]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2420b
	mov eax, DWORD PTR [edi+4]
	xor eax, 2
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2421:
	mov eax, DWORD PTR [ebp+1912]
	mov edx, DWORD PTR [ebp+1120]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2421b
	mov eax, DWORD PTR [edi+4]
	xor eax, 3
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov ebp, edi
2422:
	mov eax, DWORD PTR [ebp+1912]
	mov edx, DWORD PTR [ebp+984]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2422b
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1648
	mov DWORD PTR [esp+24], eax
	mov eax, 1648
	mov DWORD PTR [esp+28], eax
	mov eax, 1912
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
2423:
	mov eax, DWORD PTR [ebp+2176]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+2176], eax
	mov ecx, ebx
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2423b
	mov ecx, 0
	mov ebp, edi
2424:
	mov eax, DWORD PTR [ebp+2304]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+2304], eax
	mov ecx, ebx
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2424b
	sub esi, 1
	cmp esi, 0
	jne 2418b
	mov eax, 0
	mov ebp, edi
2425:
	mov DWORD PTR [ebp+1912], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2425b
	mov eax, 1
	mov DWORD PTR [edi+1912], eax
	lea esp, [esp-36]
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1648
	mov DWORD PTR [esp+24], eax
	mov eax, 1648
	mov DWORD PTR [esp+28], eax
	mov eax, 1912
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
2426:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2426b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2427:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2427b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14944
	mov ebx, 128
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2428:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2428b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2429:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2429b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
2430:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 2430b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
2431:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2431b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
2432:
	mov eax, DWORD PTR [ebp+512]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+344]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 2432b
	mov eax, ecx
	or eax, ebx
	xor eax, -1
	mov edx, eax
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 2367f
2366:
	mov eax, 0
2367:
23:
	mov ebx, DWORD PTR [edi+8256]
	mov ebp, DWORD PTR [edi+8260]
	mov esi, DWORD PTR [edi+8264]
	mov edi, DWORD PTR [edi+8268]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-108]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	mov DWORD PTR [esp+96], ecx
	mov DWORD PTR [esp+100], ecx
	mov DWORD PTR [esp+104], ecx
	lea esp, [esp+108]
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

vg_dsa_parameter_search_init:
	mov edx, DWORD PTR [esp+8]
	cmp edx, 128
	je 20f
	cmp edx, 256
	je 22f
	cmp edx, 384
	je 24f
	mov ecx, DWORD PTR [esp+4]
	mov eax, 0
	mov DWORD PTR [ecx], eax
	mov DWORD PTR [ecx+4], eax
	mov DWORD PTR [ecx+8], eax
	mov DWORD PTR [ecx+12], eax
	mov DWORD PTR [ecx+16], eax
	mov DWORD PTR [ecx+20], eax
	mov DWORD PTR [ecx+24], eax
	mov DWORD PTR [ecx+28], eax
	jmp 25f
24:
	mov ecx, DWORD PTR [esp+4]
	mov eax, 4096
	mov DWORD PTR [ecx], eax
	mov eax, 384
	mov DWORD PTR [ecx+8], eax
	mov eax, 12583296
	mov DWORD PTR [ecx+16], eax
	mov eax, 196608
	mov DWORD PTR [ecx+24], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov DWORD PTR [ecx+12], eax
	mov DWORD PTR [ecx+20], eax
	mov DWORD PTR [ecx+28], eax
	mov eax, 1
25:
	jmp 23f
22:
	mov ecx, DWORD PTR [esp+4]
	mov eax, 4096
	mov DWORD PTR [ecx], eax
	mov eax, 256
	mov DWORD PTR [ecx+8], eax
	mov eax, 8388864
	mov DWORD PTR [ecx+16], eax
	mov eax, 131072
	mov DWORD PTR [ecx+24], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov DWORD PTR [ecx+12], eax
	mov DWORD PTR [ecx+20], eax
	mov DWORD PTR [ecx+28], eax
	mov eax, 1
23:
	jmp 21f
20:
	mov ecx, DWORD PTR [esp+4]
	mov eax, 4096
	mov DWORD PTR [ecx], eax
	mov eax, 128
	mov DWORD PTR [ecx+8], eax
	mov eax, 4194432
	mov DWORD PTR [ecx+16], eax
	mov eax, 65536
	mov DWORD PTR [ecx+24], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov DWORD PTR [ecx+12], eax
	mov DWORD PTR [ecx+20], eax
	mov DWORD PTR [ecx+28], eax
	mov eax, 1
21:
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

vg_dsa_parameter_search_sha1_shani_sha256_shani:
	push ebx
	push ebp
	push esi
	push edi
	mov edi, DWORD PTR [esp+40]
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [edi+7168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [edi+7180], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [edi+7188], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [edi+7192], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [edi+7184], eax
	mov eax, 0
	mov DWORD PTR [edi+7244], eax
	mov eax, 0
	mov DWORD PTR [edi+7236], eax
	mov ebx, DWORD PTR [esp+48]
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+7176], eax
	mov eax, DWORD PTR [ebx+8]
	cmp eax, 128
	je 20f
	cmp eax, 256
	je 22f
24:
	mov eax, DWORD PTR [edi+7176]
	cmp eax, 0
	je 25f
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 32
	jb 27f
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
29:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 29b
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
	add eax, 8832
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
	movzx eax, BYTE PTR [edi+8832]
	or eax, 128
	mov BYTE PTR [edi+8832], al
	movzx eax, BYTE PTR [edi+8863]
	or eax, 1
	mov BYTE PTR [edi+8863], al
	mov esi, edi
	add esi, 8832
	mov ebx, edi
	add ebx, 16448
	mov ecx, 32
210:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 210b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 211f
	jmp 212f
211:
	mov edx, DWORD PTR [edi+7188]
212:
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
	je 213f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
213:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 214f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 216f
	jmp 217f
216:
	mov eax, 0
	mov DWORD PTR [edi+7212], eax
	mov eax, 1
	mov DWORD PTR [edi+7216], eax
	mov eax, 4
	mov DWORD PTR [edi+7220], eax
218:
	mov eax, edi
	add eax, 8384
	mov DWORD PTR [edi+7988], eax
	mov eax, 0
	mov DWORD PTR [edi+7984], eax
219:
	mov esi, DWORD PTR [edi+7172]
	mov ebx, edi
	add ebx, 7328
	mov ecx, 32
220:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 220b
	mov edx, edi
	add edx, 7359
	mov ecx, DWORD PTR [edi+7216]
	add ecx, DWORD PTR [edi+7984]
	mov esi, 32
221:
	movzx eax, BYTE PTR [edx]
	add eax, ecx
	mov BYTE PTR [edx], al
	shr eax, 8
	mov ecx, eax
	sub edx, 1
	sub esi, 1
	cmp esi, 0
	jne 221b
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
	cmp eax, 12
	jne 219b
	movzx eax, BYTE PTR [edi+8032]
	or eax, 128
	mov BYTE PTR [edi+8032], al
	movzx eax, BYTE PTR [edi+8415]
	or eax, 1
	mov BYTE PTR [edi+8415], al
	mov esi, edi
	add esi, 8032
	mov ecx, 384
	mov eax, 0
	mov ebp, edi
222:
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 222b
	mov ebx, edi
	add ebx, 9728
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
	mov esi, edi
	add esi, 8032
	mov ecx, 384
	mov eax, 0
	mov ebp, edi
224:
	mov DWORD PTR [ebp+11328], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 224b
	mov ebx, edi
	add ebx, 11328
	add esi, ecx
	sub esi, 1
225:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 225b
	mov esi, edi
	add esi, 8832
	mov ecx, 32
	mov eax, 0
	mov ebp, edi
226:
	mov DWORD PTR [ebp+12928], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 226b
	mov ebx, edi
	add ebx, 12928
	add esi, ecx
	sub esi, 1
227:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+13312], eax
	mov ecx, 0
	mov ebp, edi
228:
	mov eax, DWORD PTR [ebp+12928]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12928]
	mov DWORD PTR [ebp+10528], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 228b
	mov eax, 0
	mov ebp, edi
229:
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 229b
	mov esi, 3072
230:
	mov ecx, 0
	mov ebp, edi
231:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 231b
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	mov ebp, edi
232:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 232b
	mov ecx, 0
	mov ebp, edi
233:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 233b
	mov ecx, 0
	mov ebp, edi
234:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 234b
	mov eax, DWORD PTR [edi+10128]
	add eax, ebx
	mov DWORD PTR [edi+10128], eax
	mov ecx, 0
	mov ebp, edi
235:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10528]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 235b
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov ebp, edi
236:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 236b
	mov eax, DWORD PTR [edi+9728]
	add eax, ebx
	mov DWORD PTR [edi+9728], eax
	sub esi, 1
	cmp esi, 0
	jne 230b
	mov ecx, 0
	mov ebp, edi
237:
	mov eax, DWORD PTR [ebp+11328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+11728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 237b
	mov ecx, 0
	mov ebp, edi
238:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+12128], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 238b
	mov eax, 0
	mov ebp, edi
239:
	mov DWORD PTR [ebp+12528], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 239b
	mov eax, 1
	mov DWORD PTR [edi+12528], eax
	mov ecx, 0
	mov ebp, edi
240:
	mov eax, DWORD PTR [ebp+11728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12528]
	mov DWORD PTR [ebp+13728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 240b
	mov ebx, edi
	add ebx, 8448
	mov ecx, 384
	mov esi, edi
	add esi, 13728
	add esi, ecx
	sub esi, 1
241:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 241b
	movzx eax, BYTE PTR [edi+8448]
	and eax, 128
	cmp eax, 0
	je 242f
	mov esi, edi
	add esi, 8448
	mov ebx, edi
	add ebx, 26304
	mov ecx, 384
243:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 243b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 244f
	jmp 245f
244:
	mov edx, DWORD PTR [edi+7188]
245:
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
	call {vg_dsa_probable_prime_3072}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	mov DWORD PTR [edi+7208], eax
	cmp eax, 0
	je 246f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
246:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 247f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 249f
	jmp 250f
249:
	mov eax, 1
	mov DWORD PTR [edi+7220], eax
250:
	jmp 248f
247:
	mov eax, 0
	mov DWORD PTR [edi+7220], eax
248:
242:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 251f
	jmp 252f
251:
	mov eax, DWORD PTR [edi+7212]
	add eax, 1
	mov DWORD PTR [edi+7212], eax
	mov ecx, DWORD PTR [edi+7216]
	add ecx, 12
	mov DWORD PTR [edi+7216], ecx
	cmp eax, 12288
	je 253f
	jmp 254f
253:
	mov eax, 2
	mov DWORD PTR [edi+7220], eax
254:
252:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 218b
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 0
	je 255f
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 1
	je 257f
	jmp 258f
257:
	mov ecx, DWORD PTR [edi+7196]
	mov eax, DWORD PTR [edi+7188]
	add eax, ecx
	mov DWORD PTR [edi+7248], eax
	mov eax, DWORD PTR [edi+7192]
	sub eax, ecx
	mov DWORD PTR [edi+7252], eax
	cmp eax, 49152
	jb 259f
	mov eax, 49152
	mov DWORD PTR [edi+7252], eax
259:
	mov eax, DWORD PTR [edi+7248]
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7252]
	mov DWORD PTR [edi+7228], eax
	mov eax, 4
	mov DWORD PTR [edi+7232], eax
260:
	mov eax, DWORD PTR [edi+7228]
	cmp eax, 384
	jb 261f
	mov esi, DWORD PTR [edi+7224]
	mov ecx, 384
	mov eax, 0
	mov ebp, edi
263:
	mov DWORD PTR [ebp+13328], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 263b
	mov ebx, edi
	add ebx, 13328
	add esi, ecx
	sub esi, 1
264:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 264b
	mov ecx, 0
	mov ebp, edi
265:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+13328]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 265b
	mov DWORD PTR [edi+7240], ecx
	mov ecx, 0
	mov ebp, edi
266:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+11728]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 266b
	and ecx, DWORD PTR [edi+7240]
	cmp ecx, 0
	je 267f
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
	mov eax, 881
	push eax
	push edi
	call {vg_dsa_pow_48_89}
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
267:
	mov eax, DWORD PTR [edi+7224]
	add eax, 384
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7228]
	sub eax, 384
	mov DWORD PTR [edi+7228], eax
	jmp 262f
261:
	mov eax, 2
	mov DWORD PTR [edi+7232], eax
262:
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 4
	je 260b
	mov eax, DWORD PTR [edi+7224]
	mov ecx, DWORD PTR [edi+7188]
	sub eax, ecx
	mov DWORD PTR [edi+7196], eax
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 1
	je 274f
	mov eax, DWORD PTR [edi+7252]
	cmp eax, 49152
	jb 276f
	jmp 277f
276:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
277:
	jmp 275f
274:
	mov eax, edi
	add eax, 8448
	mov ecx, 800
	mov edx, 384
	mov ebx, 32
	mov esi, edi
	add esi, 26880
	mov ebp, 6144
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
	je 278f
	jmp 279f
278:
	mov eax, 1
	mov DWORD PTR [edi+7236], eax
279:
275:
258:
	jmp 256f
255:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
256:
217:
	jmp 215f
214:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
215:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 280f
	jmp 281f
280:
	mov eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7244], eax
	mov eax, DWORD PTR [edi+7176]
	sub eax, 1
	mov DWORD PTR [edi+7176], eax
281:
	jmp 28f
27:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
28:
	jmp 26f
25:
	mov eax, 3
	mov DWORD PTR [edi+7236], eax
26:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 24b
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 282f
	mov esi, DWORD PTR [edi+7168]
	mov ecx, 800
	mov eax, 0
284:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 284b
	jmp 283f
282:
	mov ebx, DWORD PTR [edi+7168]
	mov esi, edi
	add esi, 8448
	mov ecx, 800
285:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 285b
283:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 286f
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 2
	je 288f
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
	jmp 289f
288:
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 12583296
	jb 290f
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
	jmp 291f
290:
	cmp eax, 98304
	jb 292f
	jmp 293f
292:
	mov eax, 98304
293:
	add eax, eax
	cmp eax, 12583296
	jb 294f
	mov eax, 12583296
294:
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
291:
289:
	jmp 287f
286:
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
287:
	jmp 23f
22:
295:
	mov eax, DWORD PTR [edi+7176]
	cmp eax, 0
	je 296f
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 32
	jb 298f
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
2100:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2100b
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
	add eax, 8704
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
	movzx eax, BYTE PTR [edi+8704]
	or eax, 128
	mov BYTE PTR [edi+8704], al
	movzx eax, BYTE PTR [edi+8735]
	or eax, 1
	mov BYTE PTR [edi+8735], al
	mov esi, edi
	add esi, 8704
	mov ebx, edi
	add ebx, 16448
	mov ecx, 32
2101:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2101b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 2102f
	jmp 2103f
2102:
	mov edx, DWORD PTR [edi+7188]
2103:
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
	je 2104f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
2104:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 2105f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 2107f
	jmp 2108f
2107:
	mov eax, 0
	mov DWORD PTR [edi+7212], eax
	mov eax, 1
	mov DWORD PTR [edi+7216], eax
	mov eax, 4
	mov DWORD PTR [edi+7220], eax
2109:
	mov eax, edi
	add eax, 8256
	mov DWORD PTR [edi+7988], eax
	mov eax, 0
	mov DWORD PTR [edi+7984], eax
2110:
	mov esi, DWORD PTR [edi+7172]
	mov ebx, edi
	add ebx, 7328
	mov ecx, 32
2111:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2111b
	mov edx, edi
	add edx, 7359
	mov ecx, DWORD PTR [edi+7216]
	add ecx, DWORD PTR [edi+7984]
	mov esi, 32
2112:
	movzx eax, BYTE PTR [edx]
	add eax, ecx
	mov BYTE PTR [edx], al
	shr eax, 8
	mov ecx, eax
	sub edx, 1
	sub esi, 1
	cmp esi, 0
	jne 2112b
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
	cmp eax, 8
	jne 2110b
	movzx eax, BYTE PTR [edi+8032]
	or eax, 128
	mov BYTE PTR [edi+8032], al
	movzx eax, BYTE PTR [edi+8287]
	or eax, 1
	mov BYTE PTR [edi+8287], al
	mov esi, edi
	add esi, 8032
	mov ecx, 256
	mov eax, 0
	mov ebp, edi
2113:
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2113b
	mov ebx, edi
	add ebx, 9728
	add esi, ecx
	sub esi, 1
2114:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2114b
	mov esi, edi
	add esi, 8032
	mov ecx, 256
	mov eax, 0
	mov ebp, edi
2115:
	mov DWORD PTR [ebp+11328], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2115b
	mov ebx, edi
	add ebx, 11328
	add esi, ecx
	sub esi, 1
2116:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2116b
	mov esi, edi
	add esi, 8704
	mov ecx, 32
	mov eax, 0
	mov ebp, edi
2117:
	mov DWORD PTR [ebp+12928], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2117b
	mov ebx, edi
	add ebx, 12928
	add esi, ecx
	sub esi, 1
2118:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2118b
	mov eax, 0
	mov DWORD PTR [edi+13184], eax
	mov ecx, 0
	mov ebp, edi
2119:
	mov eax, DWORD PTR [ebp+12928]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12928]
	mov DWORD PTR [ebp+10528], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2119b
	mov eax, 0
	mov ebp, edi
2120:
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2120b
	mov esi, 2048
2121:
	mov ecx, 0
	mov ebp, edi
2122:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2122b
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	mov ebp, edi
2123:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2123b
	mov ecx, 0
	mov ebp, edi
2124:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2124b
	mov ecx, 0
	mov ebp, edi
2125:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2125b
	mov eax, DWORD PTR [edi+10128]
	add eax, ebx
	mov DWORD PTR [edi+10128], eax
	mov ecx, 0
	mov ebp, edi
2126:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10528]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2126b
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov ebp, edi
2127:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2127b
	mov eax, DWORD PTR [edi+9728]
	add eax, ebx
	mov DWORD PTR [edi+9728], eax
	sub esi, 1
	cmp esi, 0
	jne 2121b
	mov ecx, 0
	mov ebp, edi
2128:
	mov eax, DWORD PTR [ebp+11328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+11728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2128b
	mov ecx, 0
	mov ebp, edi
2129:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+12128], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2129b
	mov eax, 0
	mov ebp, edi
2130:
	mov DWORD PTR [ebp+12528], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2130b
	mov eax, 1
	mov DWORD PTR [edi+12528], eax
	mov ecx, 0
	mov ebp, edi
2131:
	mov eax, DWORD PTR [ebp+11728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12528]
	mov DWORD PTR [ebp+13728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2131b
	mov ebx, edi
	add ebx, 8448
	mov ecx, 256
	mov esi, edi
	add esi, 13728
	add esi, ecx
	sub esi, 1
2132:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2132b
	movzx eax, BYTE PTR [edi+8448]
	and eax, 128
	cmp eax, 0
	je 2133f
	mov esi, edi
	add esi, 8448
	mov ebx, edi
	add ebx, 22720
	mov ecx, 256
2134:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2134b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 2135f
	jmp 2136f
2135:
	mov edx, DWORD PTR [edi+7188]
2136:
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
	call {vg_dsa_probable_prime_2048}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	mov DWORD PTR [edi+7208], eax
	cmp eax, 0
	je 2137f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
2137:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 2138f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 2140f
	jmp 2141f
2140:
	mov eax, 1
	mov DWORD PTR [edi+7220], eax
2141:
	jmp 2139f
2138:
	mov eax, 0
	mov DWORD PTR [edi+7220], eax
2139:
2133:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 2142f
	jmp 2143f
2142:
	mov eax, DWORD PTR [edi+7212]
	add eax, 1
	mov DWORD PTR [edi+7212], eax
	mov ecx, DWORD PTR [edi+7216]
	add ecx, 8
	mov DWORD PTR [edi+7216], ecx
	cmp eax, 8192
	je 2144f
	jmp 2145f
2144:
	mov eax, 2
	mov DWORD PTR [edi+7220], eax
2145:
2143:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 2109b
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 0
	je 2146f
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 1
	je 2148f
	jmp 2149f
2148:
	mov ecx, DWORD PTR [edi+7196]
	mov eax, DWORD PTR [edi+7188]
	add eax, ecx
	mov DWORD PTR [edi+7248], eax
	mov eax, DWORD PTR [edi+7192]
	sub eax, ecx
	mov DWORD PTR [edi+7252], eax
	cmp eax, 32768
	jb 2150f
	mov eax, 32768
	mov DWORD PTR [edi+7252], eax
2150:
	mov eax, DWORD PTR [edi+7248]
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7252]
	mov DWORD PTR [edi+7228], eax
	mov eax, 4
	mov DWORD PTR [edi+7232], eax
2151:
	mov eax, DWORD PTR [edi+7228]
	cmp eax, 256
	jb 2152f
	mov esi, DWORD PTR [edi+7224]
	mov ecx, 256
	mov eax, 0
	mov ebp, edi
2154:
	mov DWORD PTR [ebp+13328], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2154b
	mov ebx, edi
	add ebx, 13328
	add esi, ecx
	sub esi, 1
2155:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2155b
	mov ecx, 0
	mov ebp, edi
2156:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+13328]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2156b
	mov DWORD PTR [edi+7240], ecx
	mov ecx, 0
	mov ebp, edi
2157:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+11728]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2157b
	and ecx, DWORD PTR [edi+7240]
	cmp ecx, 0
	je 2158f
	mov ecx, 0
	mov ebp, edi
2159:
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
	jne 2159b
	mov ecx, 0
	mov ebp, edi
2160:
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
	jne 2160b
	mov ecx, 0
	mov ebp, edi
2161:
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
	jne 2161b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_57}
	pop eax
	pop eax
	mov ecx, 0
	mov ebp, edi
2162:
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
	jne 2162b
	cmp ecx, 0
	je 2163f
	mov ebx, edi
	add ebx, 8736
	mov ecx, 256
	mov esi, edi
	add esi, 3184
	add esi, ecx
	sub esi, 1
2164:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2164b
	mov eax, 1
	mov DWORD PTR [edi+7232], eax
2163:
2158:
	mov eax, DWORD PTR [edi+7224]
	add eax, 256
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7228]
	sub eax, 256
	mov DWORD PTR [edi+7228], eax
	jmp 2153f
2152:
	mov eax, 2
	mov DWORD PTR [edi+7232], eax
2153:
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 4
	je 2151b
	mov eax, DWORD PTR [edi+7224]
	mov ecx, DWORD PTR [edi+7188]
	sub eax, ecx
	mov DWORD PTR [edi+7196], eax
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 1
	je 2165f
	mov eax, DWORD PTR [edi+7252]
	cmp eax, 32768
	jb 2167f
	jmp 2168f
2167:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2168:
	jmp 2166f
2165:
	mov eax, edi
	add eax, 8448
	mov ecx, 544
	mov edx, 256
	mov ebx, 32
	mov esi, edi
	add esi, 26880
	mov ebp, 4096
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
	je 2169f
	jmp 2170f
2169:
	mov eax, 1
	mov DWORD PTR [edi+7236], eax
2170:
2166:
2149:
	jmp 2147f
2146:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2147:
2108:
	jmp 2106f
2105:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2106:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 2171f
	jmp 2172f
2171:
	mov eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7244], eax
	mov eax, DWORD PTR [edi+7176]
	sub eax, 1
	mov DWORD PTR [edi+7176], eax
2172:
	jmp 299f
298:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
299:
	jmp 297f
296:
	mov eax, 3
	mov DWORD PTR [edi+7236], eax
297:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 295b
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 2173f
	mov esi, DWORD PTR [edi+7168]
	mov ecx, 544
	mov eax, 0
2175:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2175b
	jmp 2174f
2173:
	mov ebx, DWORD PTR [edi+7168]
	mov esi, edi
	add esi, 8448
	mov ecx, 544
2176:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2176b
2174:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 2177f
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 2
	je 2179f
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
	jmp 2180f
2179:
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 8388864
	jb 2181f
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
	jmp 2182f
2181:
	cmp eax, 65536
	jb 2183f
	jmp 2184f
2183:
	mov eax, 65536
2184:
	add eax, eax
	cmp eax, 8388864
	jb 2185f
	mov eax, 8388864
2185:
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
2182:
2180:
	jmp 2178f
2177:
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
2178:
23:
	jmp 21f
20:
2186:
	mov eax, DWORD PTR [edi+7176]
	cmp eax, 0
	je 2187f
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 20
	jb 2189f
	mov ecx, DWORD PTR [edi+7244]
	mov eax, DWORD PTR [edi+7188]
	add eax, ecx
	mov DWORD PTR [edi+7172], eax
	add ecx, 20
	mov DWORD PTR [edi+7196], ecx
	mov esi, DWORD PTR [edi+7172]
	mov ebx, edi
	add ebx, 7316
	mov ecx, 20
2191:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2191b
	mov ebx, edi
	add ebx, 7296
	mov ecx, 1732584193
	mov DWORD PTR [ebx], ecx
	mov ecx, -271733879
	mov DWORD PTR [ebx+4], ecx
	mov ecx, -1732584194
	mov DWORD PTR [ebx+8], ecx
	mov ecx, 271733878
	mov DWORD PTR [ebx+12], ecx
	mov ecx, -1009589776
	mov DWORD PTR [ebx+16], ecx
	mov ecx, 128
	mov DWORD PTR [ebx+40], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+44], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+48], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+52], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+56], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+60], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+64], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+68], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+72], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+76], ecx
	mov ecx, -1610612736
	mov DWORD PTR [ebx+80], ecx
	mov eax, ebx
	add eax, 20
	mov ebp, edi
	add ebp, 7424
	mov ecx, 1
	push ebp
	push ecx
	push eax
	push ebx
	call {vg_sha1_compress_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, edi
	add ebx, 7296
	mov eax, edi
	add eax, 8576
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
	movzx eax, BYTE PTR [edi+8576]
	or eax, 128
	mov BYTE PTR [edi+8576], al
	movzx eax, BYTE PTR [edi+8595]
	or eax, 1
	mov BYTE PTR [edi+8595], al
	mov esi, edi
	add esi, 8576
	mov ebx, edi
	add ebx, 16448
	mov ecx, 20
2192:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2192b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 2193f
	jmp 2194f
2193:
	mov edx, DWORD PTR [edi+7188]
2194:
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
	call {vg_dsa_probable_prime_160}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	mov DWORD PTR [edi+7208], eax
	cmp eax, 0
	je 2195f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
2195:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 2196f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 2198f
	jmp 2199f
2198:
	mov eax, 0
	mov DWORD PTR [edi+7212], eax
	mov eax, 1
	mov DWORD PTR [edi+7216], eax
	mov eax, 4
	mov DWORD PTR [edi+7220], eax
2200:
	mov eax, edi
	add eax, 8140
	mov DWORD PTR [edi+7988], eax
	mov eax, 0
	mov DWORD PTR [edi+7984], eax
2201:
	mov esi, DWORD PTR [edi+7172]
	mov ebx, edi
	add ebx, 7316
	mov ecx, 20
2202:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2202b
	mov edx, edi
	add edx, 7335
	mov ecx, DWORD PTR [edi+7216]
	add ecx, DWORD PTR [edi+7984]
	mov esi, 20
2203:
	movzx eax, BYTE PTR [edx]
	add eax, ecx
	mov BYTE PTR [edx], al
	shr eax, 8
	mov ecx, eax
	sub edx, 1
	sub esi, 1
	cmp esi, 0
	jne 2203b
	mov esi, DWORD PTR [edi+7988]
	mov ebx, edi
	add ebx, 7296
	mov ecx, 1732584193
	mov DWORD PTR [ebx], ecx
	mov ecx, -271733879
	mov DWORD PTR [ebx+4], ecx
	mov ecx, -1732584194
	mov DWORD PTR [ebx+8], ecx
	mov ecx, 271733878
	mov DWORD PTR [ebx+12], ecx
	mov ecx, -1009589776
	mov DWORD PTR [ebx+16], ecx
	mov ecx, 128
	mov DWORD PTR [ebx+40], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+44], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+48], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+52], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+56], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+60], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+64], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+68], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+72], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+76], ecx
	mov ecx, -1610612736
	mov DWORD PTR [ebx+80], ecx
	mov eax, ebx
	add eax, 20
	mov ebp, edi
	add ebp, 7424
	mov ecx, 1
	push ebp
	push ecx
	push eax
	push ebx
	call {vg_sha1_compress_shani}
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
	mov eax, DWORD PTR [edi+7988]
	sub eax, 20
	mov DWORD PTR [edi+7988], eax
	mov eax, DWORD PTR [edi+7984]
	add eax, 1
	mov DWORD PTR [edi+7984], eax
	cmp eax, 7
	jne 2201b
	movzx eax, BYTE PTR [edi+8032]
	or eax, 128
	mov BYTE PTR [edi+8032], al
	movzx eax, BYTE PTR [edi+8159]
	or eax, 1
	mov BYTE PTR [edi+8159], al
	mov esi, edi
	add esi, 8032
	mov ecx, 128
	mov eax, 0
	mov ebp, edi
2204:
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2204b
	mov ebx, edi
	add ebx, 9728
	add esi, ecx
	sub esi, 1
2205:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2205b
	mov esi, edi
	add esi, 8032
	mov ecx, 128
	mov eax, 0
	mov ebp, edi
2206:
	mov DWORD PTR [ebp+11328], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2206b
	mov ebx, edi
	add ebx, 11328
	add esi, ecx
	sub esi, 1
2207:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2207b
	mov esi, edi
	add esi, 8576
	mov ecx, 20
	mov eax, 0
	mov ebp, edi
2208:
	mov DWORD PTR [ebp+12928], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2208b
	mov ebx, edi
	add ebx, 12928
	add esi, ecx
	sub esi, 1
2209:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2209b
	mov eax, 0
	mov DWORD PTR [edi+13056], eax
	mov ecx, 0
	mov ebp, edi
2210:
	mov eax, DWORD PTR [ebp+12928]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12928]
	mov DWORD PTR [ebp+10528], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2210b
	mov eax, 0
	mov ebp, edi
2211:
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2211b
	mov esi, 1024
2212:
	mov ecx, 0
	mov ebp, edi
2213:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2213b
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	mov ebp, edi
2214:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2214b
	mov ecx, 0
	mov ebp, edi
2215:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2215b
	mov ecx, 0
	mov ebp, edi
2216:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2216b
	mov eax, DWORD PTR [edi+10128]
	add eax, ebx
	mov DWORD PTR [edi+10128], eax
	mov ecx, 0
	mov ebp, edi
2217:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10528]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2217b
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov ebp, edi
2218:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2218b
	mov eax, DWORD PTR [edi+9728]
	add eax, ebx
	mov DWORD PTR [edi+9728], eax
	sub esi, 1
	cmp esi, 0
	jne 2212b
	mov ecx, 0
	mov ebp, edi
2219:
	mov eax, DWORD PTR [ebp+11328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+11728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2219b
	mov ecx, 0
	mov ebp, edi
2220:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+12128], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2220b
	mov eax, 0
	mov ebp, edi
2221:
	mov DWORD PTR [ebp+12528], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2221b
	mov eax, 1
	mov DWORD PTR [edi+12528], eax
	mov ecx, 0
	mov ebp, edi
2222:
	mov eax, DWORD PTR [ebp+11728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12528]
	mov DWORD PTR [ebp+13728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2222b
	mov ebx, edi
	add ebx, 8448
	mov ecx, 128
	mov esi, edi
	add esi, 13728
	add esi, ecx
	sub esi, 1
2223:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2223b
	movzx eax, BYTE PTR [edi+8448]
	and eax, 128
	cmp eax, 0
	je 2224f
	mov esi, edi
	add esi, 8448
	mov ebx, edi
	add ebx, 19136
	mov ecx, 128
2225:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2225b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 2226f
	jmp 2227f
2226:
	mov edx, DWORD PTR [edi+7188]
2227:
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
	call {vg_dsa_probable_prime_1024}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	mov DWORD PTR [edi+7208], eax
	cmp eax, 0
	je 2228f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
2228:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 2229f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 2231f
	jmp 2232f
2231:
	mov eax, 1
	mov DWORD PTR [edi+7220], eax
2232:
	jmp 2230f
2229:
	mov eax, 0
	mov DWORD PTR [edi+7220], eax
2230:
2224:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 2233f
	jmp 2234f
2233:
	mov eax, DWORD PTR [edi+7212]
	add eax, 1
	mov DWORD PTR [edi+7212], eax
	mov ecx, DWORD PTR [edi+7216]
	add ecx, 7
	mov DWORD PTR [edi+7216], ecx
	cmp eax, 4096
	je 2235f
	jmp 2236f
2235:
	mov eax, 2
	mov DWORD PTR [edi+7220], eax
2236:
2234:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 2200b
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 0
	je 2237f
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 1
	je 2239f
	jmp 2240f
2239:
	mov ecx, DWORD PTR [edi+7196]
	mov eax, DWORD PTR [edi+7188]
	add eax, ecx
	mov DWORD PTR [edi+7248], eax
	mov eax, DWORD PTR [edi+7192]
	sub eax, ecx
	mov DWORD PTR [edi+7252], eax
	cmp eax, 16384
	jb 2241f
	mov eax, 16384
	mov DWORD PTR [edi+7252], eax
2241:
	mov eax, DWORD PTR [edi+7248]
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7252]
	mov DWORD PTR [edi+7228], eax
	mov eax, 4
	mov DWORD PTR [edi+7232], eax
2242:
	mov eax, DWORD PTR [edi+7228]
	cmp eax, 128
	jb 2243f
	mov esi, DWORD PTR [edi+7224]
	mov ecx, 128
	mov eax, 0
	mov ebp, edi
2245:
	mov DWORD PTR [ebp+13328], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2245b
	mov ebx, edi
	add ebx, 13328
	add esi, ecx
	sub esi, 1
2246:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2246b
	mov ecx, 0
	mov ebp, edi
2247:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+13328]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2247b
	mov DWORD PTR [edi+7240], ecx
	mov ecx, 0
	mov ebp, edi
2248:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+11728]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2248b
	and ecx, DWORD PTR [edi+7240]
	cmp ecx, 0
	je 2249f
	mov ecx, 0
	mov ebp, edi
2250:
	mov eax, DWORD PTR [ebp+13728]
	mov edx, DWORD PTR [ebp+13728]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+64], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2250b
	mov ecx, 0
	mov ebp, edi
2251:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, DWORD PTR [ebp+13328]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1384], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2251b
	mov ecx, 0
	mov ebp, edi
2252:
	mov eax, DWORD PTR [ebp+12128]
	mov edx, DWORD PTR [ebp+12128]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 112
	cmp ebp, edx
	jne 2252b
	mov eax, 305
	push eax
	push edi
	call {vg_dsa_pow_16_28}
	pop eax
	pop eax
	mov ecx, 0
	mov ebp, edi
2253:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1648]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2253b
	cmp ecx, 0
	je 2254f
	mov ebx, edi
	add ebx, 8596
	mov ecx, 128
	mov esi, edi
	add esi, 1648
	add esi, ecx
	sub esi, 1
2255:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2255b
	mov eax, 1
	mov DWORD PTR [edi+7232], eax
2254:
2249:
	mov eax, DWORD PTR [edi+7224]
	add eax, 128
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7228]
	sub eax, 128
	mov DWORD PTR [edi+7228], eax
	jmp 2244f
2243:
	mov eax, 2
	mov DWORD PTR [edi+7232], eax
2244:
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 4
	je 2242b
	mov eax, DWORD PTR [edi+7224]
	mov ecx, DWORD PTR [edi+7188]
	sub eax, ecx
	mov DWORD PTR [edi+7196], eax
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 1
	je 2256f
	mov eax, DWORD PTR [edi+7252]
	cmp eax, 16384
	jb 2258f
	jmp 2259f
2258:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2259:
	jmp 2257f
2256:
	mov eax, edi
	add eax, 8448
	mov ecx, 276
	mov edx, 128
	mov ebx, 20
	mov esi, edi
	add esi, 26880
	mov ebp, 2048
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
	je 2260f
	jmp 2261f
2260:
	mov eax, 1
	mov DWORD PTR [edi+7236], eax
2261:
2257:
2240:
	jmp 2238f
2237:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2238:
2199:
	jmp 2197f
2196:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2197:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 2262f
	jmp 2263f
2262:
	mov eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7244], eax
	mov eax, DWORD PTR [edi+7176]
	sub eax, 1
	mov DWORD PTR [edi+7176], eax
2263:
	jmp 2190f
2189:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2190:
	jmp 2188f
2187:
	mov eax, 3
	mov DWORD PTR [edi+7236], eax
2188:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 2186b
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 2264f
	mov esi, DWORD PTR [edi+7168]
	mov ecx, 276
	mov eax, 0
2266:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2266b
	jmp 2265f
2264:
	mov ebx, DWORD PTR [edi+7168]
	mov esi, edi
	add esi, 8448
	mov ecx, 276
2267:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2267b
2265:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 2268f
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 2
	je 2270f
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
	jmp 2271f
2270:
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 4194432
	jb 2272f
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
	jmp 2273f
2272:
	cmp eax, 32768
	jb 2274f
	jmp 2275f
2274:
	mov eax, 32768
2275:
	add eax, eax
	cmp eax, 4194432
	jb 2276f
	mov eax, 4194432
2276:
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
2273:
2271:
	jmp 2269f
2268:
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
2269:
21:
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp+8]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-216]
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
	mov DWORD PTR [esp+208], ecx
	mov DWORD PTR [esp+212], ecx
	lea esp, [esp+216]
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

vg_dsa_parameter_search:
	push ebx
	push ebp
	push esi
	push edi
	mov edi, DWORD PTR [esp+40]
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [edi+7168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [edi+7180], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [edi+7188], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [edi+7192], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [edi+7184], eax
	mov eax, 0
	mov DWORD PTR [edi+7244], eax
	mov eax, 0
	mov DWORD PTR [edi+7236], eax
	mov ebx, DWORD PTR [esp+48]
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [edi+7176], eax
	mov eax, DWORD PTR [ebx+8]
	cmp eax, 128
	je 20f
	cmp eax, 256
	je 22f
24:
	mov eax, DWORD PTR [edi+7176]
	cmp eax, 0
	je 25f
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 32
	jb 27f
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
29:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 29b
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
	call {vg_sha256_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, edi
	add ebx, 7296
	mov eax, edi
	add eax, 8832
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
	movzx eax, BYTE PTR [edi+8832]
	or eax, 128
	mov BYTE PTR [edi+8832], al
	movzx eax, BYTE PTR [edi+8863]
	or eax, 1
	mov BYTE PTR [edi+8863], al
	mov esi, edi
	add esi, 8832
	mov ebx, edi
	add ebx, 16448
	mov ecx, 32
210:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 210b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 211f
	jmp 212f
211:
	mov edx, DWORD PTR [edi+7188]
212:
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
	je 213f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
213:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 214f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 216f
	jmp 217f
216:
	mov eax, 0
	mov DWORD PTR [edi+7212], eax
	mov eax, 1
	mov DWORD PTR [edi+7216], eax
	mov eax, 4
	mov DWORD PTR [edi+7220], eax
218:
	mov eax, edi
	add eax, 8384
	mov DWORD PTR [edi+7988], eax
	mov eax, 0
	mov DWORD PTR [edi+7984], eax
219:
	mov esi, DWORD PTR [edi+7172]
	mov ebx, edi
	add ebx, 7328
	mov ecx, 32
220:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 220b
	mov edx, edi
	add edx, 7359
	mov ecx, DWORD PTR [edi+7216]
	add ecx, DWORD PTR [edi+7984]
	mov esi, 32
221:
	movzx eax, BYTE PTR [edx]
	add eax, ecx
	mov BYTE PTR [edx], al
	shr eax, 8
	mov ecx, eax
	sub edx, 1
	sub esi, 1
	cmp esi, 0
	jne 221b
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
	call {vg_sha256_compress}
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
	cmp eax, 12
	jne 219b
	movzx eax, BYTE PTR [edi+8032]
	or eax, 128
	mov BYTE PTR [edi+8032], al
	movzx eax, BYTE PTR [edi+8415]
	or eax, 1
	mov BYTE PTR [edi+8415], al
	mov esi, edi
	add esi, 8032
	mov ecx, 384
	mov eax, 0
	mov ebp, edi
222:
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 222b
	mov ebx, edi
	add ebx, 9728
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
	mov esi, edi
	add esi, 8032
	mov ecx, 384
	mov eax, 0
	mov ebp, edi
224:
	mov DWORD PTR [ebp+11328], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 224b
	mov ebx, edi
	add ebx, 11328
	add esi, ecx
	sub esi, 1
225:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 225b
	mov esi, edi
	add esi, 8832
	mov ecx, 32
	mov eax, 0
	mov ebp, edi
226:
	mov DWORD PTR [ebp+12928], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 226b
	mov ebx, edi
	add ebx, 12928
	add esi, ecx
	sub esi, 1
227:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+13312], eax
	mov ecx, 0
	mov ebp, edi
228:
	mov eax, DWORD PTR [ebp+12928]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12928]
	mov DWORD PTR [ebp+10528], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 228b
	mov eax, 0
	mov ebp, edi
229:
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 229b
	mov esi, 3072
230:
	mov ecx, 0
	mov ebp, edi
231:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 231b
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	mov ebp, edi
232:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 232b
	mov ecx, 0
	mov ebp, edi
233:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 233b
	mov ecx, 0
	mov ebp, edi
234:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 234b
	mov eax, DWORD PTR [edi+10128]
	add eax, ebx
	mov DWORD PTR [edi+10128], eax
	mov ecx, 0
	mov ebp, edi
235:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10528]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 235b
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov ebp, edi
236:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 388
	cmp ebp, edx
	jne 236b
	mov eax, DWORD PTR [edi+9728]
	add eax, ebx
	mov DWORD PTR [edi+9728], eax
	sub esi, 1
	cmp esi, 0
	jne 230b
	mov ecx, 0
	mov ebp, edi
237:
	mov eax, DWORD PTR [ebp+11328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+11728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 237b
	mov ecx, 0
	mov ebp, edi
238:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+12128], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 238b
	mov eax, 0
	mov ebp, edi
239:
	mov DWORD PTR [ebp+12528], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 239b
	mov eax, 1
	mov DWORD PTR [edi+12528], eax
	mov ecx, 0
	mov ebp, edi
240:
	mov eax, DWORD PTR [ebp+11728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12528]
	mov DWORD PTR [ebp+13728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 240b
	mov ebx, edi
	add ebx, 8448
	mov ecx, 384
	mov esi, edi
	add esi, 13728
	add esi, ecx
	sub esi, 1
241:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 241b
	movzx eax, BYTE PTR [edi+8448]
	and eax, 128
	cmp eax, 0
	je 242f
	mov esi, edi
	add esi, 8448
	mov ebx, edi
	add ebx, 26304
	mov ecx, 384
243:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 243b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 244f
	jmp 245f
244:
	mov edx, DWORD PTR [edi+7188]
245:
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
	call {vg_dsa_probable_prime_3072}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	mov DWORD PTR [edi+7208], eax
	cmp eax, 0
	je 246f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
246:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 247f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 249f
	jmp 250f
249:
	mov eax, 1
	mov DWORD PTR [edi+7220], eax
250:
	jmp 248f
247:
	mov eax, 0
	mov DWORD PTR [edi+7220], eax
248:
242:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 251f
	jmp 252f
251:
	mov eax, DWORD PTR [edi+7212]
	add eax, 1
	mov DWORD PTR [edi+7212], eax
	mov ecx, DWORD PTR [edi+7216]
	add ecx, 12
	mov DWORD PTR [edi+7216], ecx
	cmp eax, 12288
	je 253f
	jmp 254f
253:
	mov eax, 2
	mov DWORD PTR [edi+7220], eax
254:
252:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 218b
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 0
	je 255f
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 1
	je 257f
	jmp 258f
257:
	mov ecx, DWORD PTR [edi+7196]
	mov eax, DWORD PTR [edi+7188]
	add eax, ecx
	mov DWORD PTR [edi+7248], eax
	mov eax, DWORD PTR [edi+7192]
	sub eax, ecx
	mov DWORD PTR [edi+7252], eax
	cmp eax, 49152
	jb 259f
	mov eax, 49152
	mov DWORD PTR [edi+7252], eax
259:
	mov eax, DWORD PTR [edi+7248]
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7252]
	mov DWORD PTR [edi+7228], eax
	mov eax, 4
	mov DWORD PTR [edi+7232], eax
260:
	mov eax, DWORD PTR [edi+7228]
	cmp eax, 384
	jb 261f
	mov esi, DWORD PTR [edi+7224]
	mov ecx, 384
	mov eax, 0
	mov ebp, edi
263:
	mov DWORD PTR [ebp+13328], eax
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 263b
	mov ebx, edi
	add ebx, 13328
	add esi, ecx
	sub esi, 1
264:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 264b
	mov ecx, 0
	mov ebp, edi
265:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+13328]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 265b
	mov DWORD PTR [edi+7240], ecx
	mov ecx, 0
	mov ebp, edi
266:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+11728]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 266b
	and ecx, DWORD PTR [edi+7240]
	cmp ecx, 0
	je 267f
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
	mov eax, 881
	push eax
	push edi
	call {vg_dsa_pow_48_89}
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
267:
	mov eax, DWORD PTR [edi+7224]
	add eax, 384
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7228]
	sub eax, 384
	mov DWORD PTR [edi+7228], eax
	jmp 262f
261:
	mov eax, 2
	mov DWORD PTR [edi+7232], eax
262:
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 4
	je 260b
	mov eax, DWORD PTR [edi+7224]
	mov ecx, DWORD PTR [edi+7188]
	sub eax, ecx
	mov DWORD PTR [edi+7196], eax
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 1
	je 274f
	mov eax, DWORD PTR [edi+7252]
	cmp eax, 49152
	jb 276f
	jmp 277f
276:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
277:
	jmp 275f
274:
	mov eax, edi
	add eax, 8448
	mov ecx, 800
	mov edx, 384
	mov ebx, 32
	mov esi, edi
	add esi, 26880
	mov ebp, 6144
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
	je 278f
	jmp 279f
278:
	mov eax, 1
	mov DWORD PTR [edi+7236], eax
279:
275:
258:
	jmp 256f
255:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
256:
217:
	jmp 215f
214:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
215:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 280f
	jmp 281f
280:
	mov eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7244], eax
	mov eax, DWORD PTR [edi+7176]
	sub eax, 1
	mov DWORD PTR [edi+7176], eax
281:
	jmp 28f
27:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
28:
	jmp 26f
25:
	mov eax, 3
	mov DWORD PTR [edi+7236], eax
26:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 24b
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 282f
	mov esi, DWORD PTR [edi+7168]
	mov ecx, 800
	mov eax, 0
284:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 284b
	jmp 283f
282:
	mov ebx, DWORD PTR [edi+7168]
	mov esi, edi
	add esi, 8448
	mov ecx, 800
285:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 285b
283:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 286f
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 2
	je 288f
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
	jmp 289f
288:
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 12583296
	jb 290f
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
	jmp 291f
290:
	cmp eax, 98304
	jb 292f
	jmp 293f
292:
	mov eax, 98304
293:
	add eax, eax
	cmp eax, 12583296
	jb 294f
	mov eax, 12583296
294:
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
291:
289:
	jmp 287f
286:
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
287:
	jmp 23f
22:
295:
	mov eax, DWORD PTR [edi+7176]
	cmp eax, 0
	je 296f
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 32
	jb 298f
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
2100:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2100b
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
	call {vg_sha256_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, edi
	add ebx, 7296
	mov eax, edi
	add eax, 8704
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
	movzx eax, BYTE PTR [edi+8704]
	or eax, 128
	mov BYTE PTR [edi+8704], al
	movzx eax, BYTE PTR [edi+8735]
	or eax, 1
	mov BYTE PTR [edi+8735], al
	mov esi, edi
	add esi, 8704
	mov ebx, edi
	add ebx, 16448
	mov ecx, 32
2101:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2101b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 2102f
	jmp 2103f
2102:
	mov edx, DWORD PTR [edi+7188]
2103:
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
	je 2104f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
2104:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 2105f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 2107f
	jmp 2108f
2107:
	mov eax, 0
	mov DWORD PTR [edi+7212], eax
	mov eax, 1
	mov DWORD PTR [edi+7216], eax
	mov eax, 4
	mov DWORD PTR [edi+7220], eax
2109:
	mov eax, edi
	add eax, 8256
	mov DWORD PTR [edi+7988], eax
	mov eax, 0
	mov DWORD PTR [edi+7984], eax
2110:
	mov esi, DWORD PTR [edi+7172]
	mov ebx, edi
	add ebx, 7328
	mov ecx, 32
2111:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2111b
	mov edx, edi
	add edx, 7359
	mov ecx, DWORD PTR [edi+7216]
	add ecx, DWORD PTR [edi+7984]
	mov esi, 32
2112:
	movzx eax, BYTE PTR [edx]
	add eax, ecx
	mov BYTE PTR [edx], al
	shr eax, 8
	mov ecx, eax
	sub edx, 1
	sub esi, 1
	cmp esi, 0
	jne 2112b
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
	call {vg_sha256_compress}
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
	cmp eax, 8
	jne 2110b
	movzx eax, BYTE PTR [edi+8032]
	or eax, 128
	mov BYTE PTR [edi+8032], al
	movzx eax, BYTE PTR [edi+8287]
	or eax, 1
	mov BYTE PTR [edi+8287], al
	mov esi, edi
	add esi, 8032
	mov ecx, 256
	mov eax, 0
	mov ebp, edi
2113:
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2113b
	mov ebx, edi
	add ebx, 9728
	add esi, ecx
	sub esi, 1
2114:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2114b
	mov esi, edi
	add esi, 8032
	mov ecx, 256
	mov eax, 0
	mov ebp, edi
2115:
	mov DWORD PTR [ebp+11328], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2115b
	mov ebx, edi
	add ebx, 11328
	add esi, ecx
	sub esi, 1
2116:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2116b
	mov esi, edi
	add esi, 8704
	mov ecx, 32
	mov eax, 0
	mov ebp, edi
2117:
	mov DWORD PTR [ebp+12928], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2117b
	mov ebx, edi
	add ebx, 12928
	add esi, ecx
	sub esi, 1
2118:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2118b
	mov eax, 0
	mov DWORD PTR [edi+13184], eax
	mov ecx, 0
	mov ebp, edi
2119:
	mov eax, DWORD PTR [ebp+12928]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12928]
	mov DWORD PTR [ebp+10528], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2119b
	mov eax, 0
	mov ebp, edi
2120:
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2120b
	mov esi, 2048
2121:
	mov ecx, 0
	mov ebp, edi
2122:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2122b
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	mov ebp, edi
2123:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2123b
	mov ecx, 0
	mov ebp, edi
2124:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2124b
	mov ecx, 0
	mov ebp, edi
2125:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2125b
	mov eax, DWORD PTR [edi+10128]
	add eax, ebx
	mov DWORD PTR [edi+10128], eax
	mov ecx, 0
	mov ebp, edi
2126:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10528]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2126b
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov ebp, edi
2127:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 260
	cmp ebp, edx
	jne 2127b
	mov eax, DWORD PTR [edi+9728]
	add eax, ebx
	mov DWORD PTR [edi+9728], eax
	sub esi, 1
	cmp esi, 0
	jne 2121b
	mov ecx, 0
	mov ebp, edi
2128:
	mov eax, DWORD PTR [ebp+11328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+11728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2128b
	mov ecx, 0
	mov ebp, edi
2129:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+12128], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2129b
	mov eax, 0
	mov ebp, edi
2130:
	mov DWORD PTR [ebp+12528], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2130b
	mov eax, 1
	mov DWORD PTR [edi+12528], eax
	mov ecx, 0
	mov ebp, edi
2131:
	mov eax, DWORD PTR [ebp+11728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12528]
	mov DWORD PTR [ebp+13728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2131b
	mov ebx, edi
	add ebx, 8448
	mov ecx, 256
	mov esi, edi
	add esi, 13728
	add esi, ecx
	sub esi, 1
2132:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2132b
	movzx eax, BYTE PTR [edi+8448]
	and eax, 128
	cmp eax, 0
	je 2133f
	mov esi, edi
	add esi, 8448
	mov ebx, edi
	add ebx, 22720
	mov ecx, 256
2134:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2134b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 2135f
	jmp 2136f
2135:
	mov edx, DWORD PTR [edi+7188]
2136:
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
	call {vg_dsa_probable_prime_2048}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	mov DWORD PTR [edi+7208], eax
	cmp eax, 0
	je 2137f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
2137:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 2138f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 2140f
	jmp 2141f
2140:
	mov eax, 1
	mov DWORD PTR [edi+7220], eax
2141:
	jmp 2139f
2138:
	mov eax, 0
	mov DWORD PTR [edi+7220], eax
2139:
2133:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 2142f
	jmp 2143f
2142:
	mov eax, DWORD PTR [edi+7212]
	add eax, 1
	mov DWORD PTR [edi+7212], eax
	mov ecx, DWORD PTR [edi+7216]
	add ecx, 8
	mov DWORD PTR [edi+7216], ecx
	cmp eax, 8192
	je 2144f
	jmp 2145f
2144:
	mov eax, 2
	mov DWORD PTR [edi+7220], eax
2145:
2143:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 2109b
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 0
	je 2146f
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 1
	je 2148f
	jmp 2149f
2148:
	mov ecx, DWORD PTR [edi+7196]
	mov eax, DWORD PTR [edi+7188]
	add eax, ecx
	mov DWORD PTR [edi+7248], eax
	mov eax, DWORD PTR [edi+7192]
	sub eax, ecx
	mov DWORD PTR [edi+7252], eax
	cmp eax, 32768
	jb 2150f
	mov eax, 32768
	mov DWORD PTR [edi+7252], eax
2150:
	mov eax, DWORD PTR [edi+7248]
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7252]
	mov DWORD PTR [edi+7228], eax
	mov eax, 4
	mov DWORD PTR [edi+7232], eax
2151:
	mov eax, DWORD PTR [edi+7228]
	cmp eax, 256
	jb 2152f
	mov esi, DWORD PTR [edi+7224]
	mov ecx, 256
	mov eax, 0
	mov ebp, edi
2154:
	mov DWORD PTR [ebp+13328], eax
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2154b
	mov ebx, edi
	add ebx, 13328
	add esi, ecx
	sub esi, 1
2155:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2155b
	mov ecx, 0
	mov ebp, edi
2156:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+13328]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2156b
	mov DWORD PTR [edi+7240], ecx
	mov ecx, 0
	mov ebp, edi
2157:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+11728]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 2157b
	and ecx, DWORD PTR [edi+7240]
	cmp ecx, 0
	je 2158f
	mov ecx, 0
	mov ebp, edi
2159:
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
	jne 2159b
	mov ecx, 0
	mov ebp, edi
2160:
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
	jne 2160b
	mov ecx, 0
	mov ebp, edi
2161:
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
	jne 2161b
	mov eax, 593
	push eax
	push edi
	call {vg_dsa_pow_32_57}
	pop eax
	pop eax
	mov ecx, 0
	mov ebp, edi
2162:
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
	jne 2162b
	cmp ecx, 0
	je 2163f
	mov ebx, edi
	add ebx, 8736
	mov ecx, 256
	mov esi, edi
	add esi, 3184
	add esi, ecx
	sub esi, 1
2164:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2164b
	mov eax, 1
	mov DWORD PTR [edi+7232], eax
2163:
2158:
	mov eax, DWORD PTR [edi+7224]
	add eax, 256
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7228]
	sub eax, 256
	mov DWORD PTR [edi+7228], eax
	jmp 2153f
2152:
	mov eax, 2
	mov DWORD PTR [edi+7232], eax
2153:
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 4
	je 2151b
	mov eax, DWORD PTR [edi+7224]
	mov ecx, DWORD PTR [edi+7188]
	sub eax, ecx
	mov DWORD PTR [edi+7196], eax
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 1
	je 2165f
	mov eax, DWORD PTR [edi+7252]
	cmp eax, 32768
	jb 2167f
	jmp 2168f
2167:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2168:
	jmp 2166f
2165:
	mov eax, edi
	add eax, 8448
	mov ecx, 544
	mov edx, 256
	mov ebx, 32
	mov esi, edi
	add esi, 26880
	mov ebp, 4096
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
	je 2169f
	jmp 2170f
2169:
	mov eax, 1
	mov DWORD PTR [edi+7236], eax
2170:
2166:
2149:
	jmp 2147f
2146:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2147:
2108:
	jmp 2106f
2105:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2106:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 2171f
	jmp 2172f
2171:
	mov eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7244], eax
	mov eax, DWORD PTR [edi+7176]
	sub eax, 1
	mov DWORD PTR [edi+7176], eax
2172:
	jmp 299f
298:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
299:
	jmp 297f
296:
	mov eax, 3
	mov DWORD PTR [edi+7236], eax
297:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 295b
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 2173f
	mov esi, DWORD PTR [edi+7168]
	mov ecx, 544
	mov eax, 0
2175:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2175b
	jmp 2174f
2173:
	mov ebx, DWORD PTR [edi+7168]
	mov esi, edi
	add esi, 8448
	mov ecx, 544
2176:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2176b
2174:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 2177f
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 2
	je 2179f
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
	jmp 2180f
2179:
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 8388864
	jb 2181f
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
	jmp 2182f
2181:
	cmp eax, 65536
	jb 2183f
	jmp 2184f
2183:
	mov eax, 65536
2184:
	add eax, eax
	cmp eax, 8388864
	jb 2185f
	mov eax, 8388864
2185:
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
2182:
2180:
	jmp 2178f
2177:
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
2178:
23:
	jmp 21f
20:
2186:
	mov eax, DWORD PTR [edi+7176]
	cmp eax, 0
	je 2187f
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 20
	jb 2189f
	mov ecx, DWORD PTR [edi+7244]
	mov eax, DWORD PTR [edi+7188]
	add eax, ecx
	mov DWORD PTR [edi+7172], eax
	add ecx, 20
	mov DWORD PTR [edi+7196], ecx
	mov esi, DWORD PTR [edi+7172]
	mov ebx, edi
	add ebx, 7316
	mov ecx, 20
2191:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2191b
	mov ebx, edi
	add ebx, 7296
	mov ecx, 1732584193
	mov DWORD PTR [ebx], ecx
	mov ecx, -271733879
	mov DWORD PTR [ebx+4], ecx
	mov ecx, -1732584194
	mov DWORD PTR [ebx+8], ecx
	mov ecx, 271733878
	mov DWORD PTR [ebx+12], ecx
	mov ecx, -1009589776
	mov DWORD PTR [ebx+16], ecx
	mov ecx, 128
	mov DWORD PTR [ebx+40], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+44], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+48], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+52], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+56], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+60], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+64], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+68], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+72], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+76], ecx
	mov ecx, -1610612736
	mov DWORD PTR [ebx+80], ecx
	mov eax, ebx
	add eax, 20
	mov ebp, edi
	add ebp, 7424
	mov ecx, 1
	push ebp
	push ecx
	push eax
	push ebx
	call {vg_sha1_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, edi
	add ebx, 7296
	mov eax, edi
	add eax, 8576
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
	movzx eax, BYTE PTR [edi+8576]
	or eax, 128
	mov BYTE PTR [edi+8576], al
	movzx eax, BYTE PTR [edi+8595]
	or eax, 1
	mov BYTE PTR [edi+8595], al
	mov esi, edi
	add esi, 8576
	mov ebx, edi
	add ebx, 16448
	mov ecx, 20
2192:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2192b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 2193f
	jmp 2194f
2193:
	mov edx, DWORD PTR [edi+7188]
2194:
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
	call {vg_dsa_probable_prime_160}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	mov DWORD PTR [edi+7208], eax
	cmp eax, 0
	je 2195f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
2195:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 2196f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 2198f
	jmp 2199f
2198:
	mov eax, 0
	mov DWORD PTR [edi+7212], eax
	mov eax, 1
	mov DWORD PTR [edi+7216], eax
	mov eax, 4
	mov DWORD PTR [edi+7220], eax
2200:
	mov eax, edi
	add eax, 8140
	mov DWORD PTR [edi+7988], eax
	mov eax, 0
	mov DWORD PTR [edi+7984], eax
2201:
	mov esi, DWORD PTR [edi+7172]
	mov ebx, edi
	add ebx, 7316
	mov ecx, 20
2202:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2202b
	mov edx, edi
	add edx, 7335
	mov ecx, DWORD PTR [edi+7216]
	add ecx, DWORD PTR [edi+7984]
	mov esi, 20
2203:
	movzx eax, BYTE PTR [edx]
	add eax, ecx
	mov BYTE PTR [edx], al
	shr eax, 8
	mov ecx, eax
	sub edx, 1
	sub esi, 1
	cmp esi, 0
	jne 2203b
	mov esi, DWORD PTR [edi+7988]
	mov ebx, edi
	add ebx, 7296
	mov ecx, 1732584193
	mov DWORD PTR [ebx], ecx
	mov ecx, -271733879
	mov DWORD PTR [ebx+4], ecx
	mov ecx, -1732584194
	mov DWORD PTR [ebx+8], ecx
	mov ecx, 271733878
	mov DWORD PTR [ebx+12], ecx
	mov ecx, -1009589776
	mov DWORD PTR [ebx+16], ecx
	mov ecx, 128
	mov DWORD PTR [ebx+40], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+44], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+48], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+52], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+56], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+60], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+64], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+68], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+72], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+76], ecx
	mov ecx, -1610612736
	mov DWORD PTR [ebx+80], ecx
	mov eax, ebx
	add eax, 20
	mov ebp, edi
	add ebp, 7424
	mov ecx, 1
	push ebp
	push ecx
	push eax
	push ebx
	call {vg_sha1_compress}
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
	mov eax, DWORD PTR [edi+7988]
	sub eax, 20
	mov DWORD PTR [edi+7988], eax
	mov eax, DWORD PTR [edi+7984]
	add eax, 1
	mov DWORD PTR [edi+7984], eax
	cmp eax, 7
	jne 2201b
	movzx eax, BYTE PTR [edi+8032]
	or eax, 128
	mov BYTE PTR [edi+8032], al
	movzx eax, BYTE PTR [edi+8159]
	or eax, 1
	mov BYTE PTR [edi+8159], al
	mov esi, edi
	add esi, 8032
	mov ecx, 128
	mov eax, 0
	mov ebp, edi
2204:
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2204b
	mov ebx, edi
	add ebx, 9728
	add esi, ecx
	sub esi, 1
2205:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2205b
	mov esi, edi
	add esi, 8032
	mov ecx, 128
	mov eax, 0
	mov ebp, edi
2206:
	mov DWORD PTR [ebp+11328], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2206b
	mov ebx, edi
	add ebx, 11328
	add esi, ecx
	sub esi, 1
2207:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2207b
	mov esi, edi
	add esi, 8576
	mov ecx, 20
	mov eax, 0
	mov ebp, edi
2208:
	mov DWORD PTR [ebp+12928], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2208b
	mov ebx, edi
	add ebx, 12928
	add esi, ecx
	sub esi, 1
2209:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2209b
	mov eax, 0
	mov DWORD PTR [edi+13056], eax
	mov ecx, 0
	mov ebp, edi
2210:
	mov eax, DWORD PTR [ebp+12928]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12928]
	mov DWORD PTR [ebp+10528], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2210b
	mov eax, 0
	mov ebp, edi
2211:
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2211b
	mov esi, 1024
2212:
	mov ecx, 0
	mov ebp, edi
2213:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2213b
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	mov ebp, edi
2214:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+9728], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2214b
	mov ecx, 0
	mov ebp, edi
2215:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2215b
	mov ecx, 0
	mov ebp, edi
2216:
	mov eax, DWORD PTR [ebp+10928]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2216b
	mov eax, DWORD PTR [edi+10128]
	add eax, ebx
	mov DWORD PTR [edi+10128], eax
	mov ecx, 0
	mov ebp, edi
2217:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10528]
	mov DWORD PTR [ebp+10928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2217b
	mov ebx, ecx
	xor ebx, -1
	and ebx, 1
	xor ecx, -1
	mov ebp, edi
2218:
	mov eax, DWORD PTR [ebp+10128]
	mov edx, DWORD PTR [ebp+10928]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+10128], eax
	add ebp, 4
	mov edx, edi
	add edx, 132
	cmp ebp, edx
	jne 2218b
	mov eax, DWORD PTR [edi+9728]
	add eax, ebx
	mov DWORD PTR [edi+9728], eax
	sub esi, 1
	cmp esi, 0
	jne 2212b
	mov ecx, 0
	mov ebp, edi
2219:
	mov eax, DWORD PTR [ebp+11328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+10128]
	mov DWORD PTR [ebp+11728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2219b
	mov ecx, 0
	mov ebp, edi
2220:
	mov eax, DWORD PTR [ebp+9728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+9728]
	mov DWORD PTR [ebp+12128], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2220b
	mov eax, 0
	mov ebp, edi
2221:
	mov DWORD PTR [ebp+12528], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2221b
	mov eax, 1
	mov DWORD PTR [edi+12528], eax
	mov ecx, 0
	mov ebp, edi
2222:
	mov eax, DWORD PTR [ebp+11728]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+12528]
	mov DWORD PTR [ebp+13728], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2222b
	mov ebx, edi
	add ebx, 8448
	mov ecx, 128
	mov esi, edi
	add esi, 13728
	add esi, ecx
	sub esi, 1
2223:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2223b
	movzx eax, BYTE PTR [edi+8448]
	and eax, 128
	cmp eax, 0
	je 2224f
	mov esi, edi
	add esi, 8448
	mov ebx, edi
	add ebx, 19136
	mov ecx, 128
2225:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2225b
	mov ecx, DWORD PTR [edi+7196]
	mov edx, DWORD PTR [edi+7188]
	add edx, ecx
	mov ebx, DWORD PTR [edi+7192]
	sub ebx, ecx
	je 2226f
	jmp 2227f
2226:
	mov edx, DWORD PTR [edi+7188]
2227:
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
	call {vg_dsa_probable_prime_1024}
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	pop ecx
	mov DWORD PTR [edi+7208], eax
	cmp eax, 0
	je 2228f
	mov eax, DWORD PTR [edi+7200]
	add eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7196], eax
2228:
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 0
	je 2229f
	mov eax, DWORD PTR [edi+7208]
	cmp eax, 1
	je 2231f
	jmp 2232f
2231:
	mov eax, 1
	mov DWORD PTR [edi+7220], eax
2232:
	jmp 2230f
2229:
	mov eax, 0
	mov DWORD PTR [edi+7220], eax
2230:
2224:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 2233f
	jmp 2234f
2233:
	mov eax, DWORD PTR [edi+7212]
	add eax, 1
	mov DWORD PTR [edi+7212], eax
	mov ecx, DWORD PTR [edi+7216]
	add ecx, 7
	mov DWORD PTR [edi+7216], ecx
	cmp eax, 4096
	je 2235f
	jmp 2236f
2235:
	mov eax, 2
	mov DWORD PTR [edi+7220], eax
2236:
2234:
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 4
	je 2200b
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 0
	je 2237f
	mov eax, DWORD PTR [edi+7220]
	cmp eax, 1
	je 2239f
	jmp 2240f
2239:
	mov ecx, DWORD PTR [edi+7196]
	mov eax, DWORD PTR [edi+7188]
	add eax, ecx
	mov DWORD PTR [edi+7248], eax
	mov eax, DWORD PTR [edi+7192]
	sub eax, ecx
	mov DWORD PTR [edi+7252], eax
	cmp eax, 16384
	jb 2241f
	mov eax, 16384
	mov DWORD PTR [edi+7252], eax
2241:
	mov eax, DWORD PTR [edi+7248]
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7252]
	mov DWORD PTR [edi+7228], eax
	mov eax, 4
	mov DWORD PTR [edi+7232], eax
2242:
	mov eax, DWORD PTR [edi+7228]
	cmp eax, 128
	jb 2243f
	mov esi, DWORD PTR [edi+7224]
	mov ecx, 128
	mov eax, 0
	mov ebp, edi
2245:
	mov DWORD PTR [ebp+13328], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2245b
	mov ebx, edi
	add ebx, 13328
	add esi, ecx
	sub esi, 1
2246:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2246b
	mov ecx, 0
	mov ebp, edi
2247:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+13328]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2247b
	mov DWORD PTR [edi+7240], ecx
	mov ecx, 0
	mov ebp, edi
2248:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+11728]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2248b
	and ecx, DWORD PTR [edi+7240]
	cmp ecx, 0
	je 2249f
	mov ecx, 0
	mov ebp, edi
2250:
	mov eax, DWORD PTR [ebp+13728]
	mov edx, DWORD PTR [ebp+13728]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+64], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2250b
	mov ecx, 0
	mov ebp, edi
2251:
	mov eax, DWORD PTR [ebp+13328]
	mov edx, DWORD PTR [ebp+13328]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+1384], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2251b
	mov ecx, 0
	mov ebp, edi
2252:
	mov eax, DWORD PTR [ebp+12128]
	mov edx, DWORD PTR [ebp+12128]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 112
	cmp ebp, edx
	jne 2252b
	mov eax, 305
	push eax
	push edi
	call {vg_dsa_pow_16_28}
	pop eax
	pop eax
	mov ecx, 0
	mov ebp, edi
2253:
	mov eax, DWORD PTR [ebp+12528]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+1648]
	mov DWORD PTR [ebp+12928], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 2253b
	cmp ecx, 0
	je 2254f
	mov ebx, edi
	add ebx, 8596
	mov ecx, 128
	mov esi, edi
	add esi, 1648
	add esi, ecx
	sub esi, 1
2255:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2255b
	mov eax, 1
	mov DWORD PTR [edi+7232], eax
2254:
2249:
	mov eax, DWORD PTR [edi+7224]
	add eax, 128
	mov DWORD PTR [edi+7224], eax
	mov eax, DWORD PTR [edi+7228]
	sub eax, 128
	mov DWORD PTR [edi+7228], eax
	jmp 2244f
2243:
	mov eax, 2
	mov DWORD PTR [edi+7232], eax
2244:
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 4
	je 2242b
	mov eax, DWORD PTR [edi+7224]
	mov ecx, DWORD PTR [edi+7188]
	sub eax, ecx
	mov DWORD PTR [edi+7196], eax
	mov eax, DWORD PTR [edi+7232]
	cmp eax, 1
	je 2256f
	mov eax, DWORD PTR [edi+7252]
	cmp eax, 16384
	jb 2258f
	jmp 2259f
2258:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2259:
	jmp 2257f
2256:
	mov eax, edi
	add eax, 8448
	mov ecx, 276
	mov edx, 128
	mov ebx, 20
	mov esi, edi
	add esi, 26880
	mov ebp, 2048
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
	je 2260f
	jmp 2261f
2260:
	mov eax, 1
	mov DWORD PTR [edi+7236], eax
2261:
2257:
2240:
	jmp 2238f
2237:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2238:
2199:
	jmp 2197f
2196:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2197:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 2262f
	jmp 2263f
2262:
	mov eax, DWORD PTR [edi+7196]
	mov DWORD PTR [edi+7244], eax
	mov eax, DWORD PTR [edi+7176]
	sub eax, 1
	mov DWORD PTR [edi+7176], eax
2263:
	jmp 2190f
2189:
	mov eax, 2
	mov DWORD PTR [edi+7236], eax
2190:
	jmp 2188f
2187:
	mov eax, 3
	mov DWORD PTR [edi+7236], eax
2188:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 0
	je 2186b
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 2264f
	mov esi, DWORD PTR [edi+7168]
	mov ecx, 276
	mov eax, 0
2266:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 2266b
	jmp 2265f
2264:
	mov ebx, DWORD PTR [edi+7168]
	mov esi, edi
	add esi, 8448
	mov ecx, 276
2267:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 2267b
2265:
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 1
	je 2268f
	mov eax, DWORD PTR [edi+7236]
	cmp eax, 2
	je 2270f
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
	jmp 2271f
2270:
	mov eax, DWORD PTR [edi+7192]
	mov ecx, DWORD PTR [edi+7244]
	sub eax, ecx
	cmp eax, 4194432
	jb 2272f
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
	jmp 2273f
2272:
	cmp eax, 32768
	jb 2274f
	jmp 2275f
2274:
	mov eax, 32768
2275:
	add eax, eax
	cmp eax, 4194432
	jb 2276f
	mov eax, 4194432
2276:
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
2273:
2271:
	jmp 2269f
2268:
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
2269:
21:
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp+8]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-216]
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
	mov DWORD PTR [esp+208], ecx
	mov DWORD PTR [esp+212], ecx
	lea esp, [esp+216]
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
