// The functions of `src/internal/vg_dsa_check_parameters.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_check_parameters:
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
	mov edx, edi
	sub edx, 256
220:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 220b
	mov eax, 0
	mov edx, edi
	sub edx, 256
221:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 221b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
222:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 222b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 256
223:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 223b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
224:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 224b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov edx, edi
	sub edx, 256
225:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 225b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
226:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 20
227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov edx, edi
	sub edx, 24
228:
	mov DWORD PTR [edx+536], eax
	add edx, 4
	cmp edx, edi
	jne 228b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
229:
	mov eax, DWORD PTR [edx+88]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+536]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 229b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 24
230:
	mov DWORD PTR [edx+536], eax
	add edx, 4
	cmp edx, edi
	jne 230b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
231:
	mov eax, DWORD PTR [edx+88]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+536]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
234:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 234b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
235:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 235b
	mov ecx, 0
	mov edx, edi
	sub edx, 256
236:
	mov eax, DWORD PTR [edx+2920]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+320]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 236b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
237:
	or ecx, DWORD PTR [edx+2920]
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
238:
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 238b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
239:
	mov eax, DWORD PTR [edx+2920]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+3960]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
240:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 240b
	mov eax, 0
	mov edx, edi
	sub edx, 256
241:
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 241b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
242:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+3960]
	mov DWORD PTR [edx+3440], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 242b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
243:
	mov eax, DWORD PTR [edx+3440]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 243b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
244:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 20
245:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 245b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
246:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 246b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
247:
	or ecx, DWORD PTR [edx+368]
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
248:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 248b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
249:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 249b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
250:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+4244], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 250b
	mov eax, 0
	mov edx, edi
	sub edx, 236
251:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
252:
	mov eax, DWORD PTR [edx+3440]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 252b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
253:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 253b
	mov eax, 0
	mov edx, edi
	sub edx, 256
254:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 254b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
255:
	mov eax, DWORD PTR [edx+2920]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 255b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
256:
	mov eax, DWORD PTR [edx+4480]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+2920]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 384
257:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+448], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 257b
	mov eax, 0
	mov edx, edi
	sub edx, 384
258:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 258b
	mov eax, -2147483648
	mov DWORD PTR [edi+6396], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
259:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 259b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 384
260:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 260b
	mov eax, 1
	mov DWORD PTR [edi+6400], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
261:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 261b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov edx, edi
	sub edx, 384
262:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 262b
	mov eax, -2147483648
	mov DWORD PTR [edi+6524], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
263:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 263b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 384
264:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 264b
	mov eax, 1
	mov DWORD PTR [edi+6528], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
265:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 265b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+36], edx
	mov eax, 0
	mov edx, edi
	sub edx, 384
266:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 266b
	mov eax, -2147483648
	mov DWORD PTR [edi+6652], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
267:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 32
268:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 268b
	mov eax, 0
	mov edx, edi
	sub edx, 32
269:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 269b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
270:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 270b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 32
271:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 271b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
272:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 272b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov edx, edi
	sub edx, 32
273:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 273b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
274:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 274b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 32
275:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 275b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
276:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 276b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov edx, edi
	sub edx, 32
277:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 277b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
278:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 384
281:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+448], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 281b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov edx, edi
	sub edx, 384
282:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+4328], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 282b
	mov ecx, 0
	mov edx, edi
	sub edx, 384
283:
	mov eax, DWORD PTR [edx+4328]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+448]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 283b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
284:
	or ecx, DWORD PTR [edx+4328]
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 384
285:
	mov DWORD PTR [edx+5880], eax
	add edx, 4
	cmp edx, edi
	jne 285b
	mov eax, 2
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
286:
	mov eax, DWORD PTR [edx+4328]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+5880]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 384
287:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+448], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 287b
	mov eax, 0
	mov edx, edi
	sub edx, 384
288:
	mov DWORD PTR [edx+5880], eax
	add edx, 4
	cmp edx, edi
	jne 288b
	mov eax, 1
	mov DWORD PTR [edi+5496], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
289:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+5880]
	mov DWORD PTR [edx+5104], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 289b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov edx, edi
	sub edx, 384
290:
	mov eax, DWORD PTR [edx+5104]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 290b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
291:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 32
292:
	mov eax, DWORD PTR [edx+528]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 292b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
293:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+456], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 293b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
294:
	or ecx, DWORD PTR [edx+456]
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 384
295:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+448], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 295b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov edx, edi
	sub edx, 384
296:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+4328], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 296b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
297:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+6304], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 297b
	mov eax, 0
	mov edx, edi
	sub edx, 352
298:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 384
299:
	mov eax, DWORD PTR [edx+5104]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 299b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 380
	mov edx, edi
	sub edx, 384
2100:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+4328], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2100b
	mov eax, 0
	mov edx, edi
	sub edx, 384
2101:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 2101b
	mov eax, 1
	mov DWORD PTR [edi+6272], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
2102:
	mov eax, DWORD PTR [edx+4328]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2102b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
2103:
	mov eax, DWORD PTR [edx+6656]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4328]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2104:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2104b
	mov eax, 0
	mov edx, edi
	sub edx, 256
2105:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 2105b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2106:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2106b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 256
2107:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 2107b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2108:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2108b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov edx, edi
	sub edx, 256
2109:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 2109b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2110:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 32
2111:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2111b
	mov eax, 0
	mov edx, edi
	sub edx, 32
2112:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 2112b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2113:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2113b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 32
2114:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 2114b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2115:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2115b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov edx, edi
	sub edx, 32
2116:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 2116b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2117:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2117b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 32
2118:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 2118b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2119:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2119b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov edx, edi
	sub edx, 32
2120:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 2120b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2121:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2124:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2124b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
2125:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2125b
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2126:
	mov eax, DWORD PTR [edx+2920]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+320]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2126b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2127:
	or ecx, DWORD PTR [edx+2920]
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2128:
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 2128b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2129:
	mov eax, DWORD PTR [edx+2920]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+3960]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2130:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2130b
	mov eax, 0
	mov edx, edi
	sub edx, 256
2131:
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 2131b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2132:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+3960]
	mov DWORD PTR [edx+3440], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2132b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
2133:
	mov eax, DWORD PTR [edx+3440]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2133b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
2134:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 32
2135:
	mov eax, DWORD PTR [edx+528]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2135b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
2136:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+456], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2136b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2137:
	or ecx, DWORD PTR [edx+456]
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2138:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2138b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
2139:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2139b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
2140:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+4256], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2140b
	mov eax, 0
	mov edx, edi
	sub edx, 224
2141:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2142:
	mov eax, DWORD PTR [edx+3440]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2142b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
2143:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2143b
	mov eax, 0
	mov edx, edi
	sub edx, 256
2144:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 2144b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2145:
	mov eax, DWORD PTR [edx+2920]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2145b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2146:
	mov eax, DWORD PTR [edx+4480]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+2920]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2147:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2147b
	mov eax, 0
	mov edx, edi
	sub edx, 256
2148:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 2148b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2149:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2149b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 256
2150:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 2150b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2151:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2151b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov edx, edi
	sub edx, 256
2152:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 2152b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2153:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 28
2154:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2154b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov edx, edi
	sub edx, 32
2155:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 2155b
	mov eax, -2147483648
	mov DWORD PTR [edi+656], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2156:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2156b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 32
2157:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 2157b
	mov eax, 1
	mov DWORD PTR [edi+660], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2158:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2158b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov eax, 0
	mov edx, edi
	sub edx, 32
2159:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 2159b
	mov eax, -2147483648
	mov DWORD PTR [edi+664], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2160:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2160b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 32
2161:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 2161b
	mov eax, 1
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2162:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2162b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+48], edx
	mov eax, 0
	mov edx, edi
	sub edx, 32
2163:
	mov DWORD PTR [edx+672], eax
	add edx, 4
	cmp edx, edi
	jne 2163b
	mov eax, -2147483648
	mov DWORD PTR [edi+668], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2164:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+672]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2167:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2167b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
2168:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2168b
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2169:
	mov eax, DWORD PTR [edx+2920]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+320]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2169b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2170:
	or ecx, DWORD PTR [edx+2920]
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2171:
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 2171b
	mov eax, 2
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2172:
	mov eax, DWORD PTR [edx+2920]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+3960]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2173:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2173b
	mov eax, 0
	mov edx, edi
	sub edx, 256
2174:
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 2174b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2175:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+3960]
	mov DWORD PTR [edx+3440], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2175b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
2176:
	mov eax, DWORD PTR [edx+3440]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2176b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
2177:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 28
2178:
	mov eax, DWORD PTR [edx+524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2178b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
2179:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2179b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
2180:
	or ecx, DWORD PTR [edx+456]
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2181:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2181b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
2182:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2182b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
2183:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+4252], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2183b
	mov eax, 0
	mov edx, edi
	sub edx, 228
2184:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 256
2185:
	mov eax, DWORD PTR [edx+3440]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2185b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
2186:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2186b
	mov eax, 0
	mov edx, edi
	sub edx, 256
2187:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 2187b
	mov eax, 1
	mov DWORD PTR [edi+4224], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2188:
	mov eax, DWORD PTR [edx+2920]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2188b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
2189:
	mov eax, DWORD PTR [edx+4480]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+2920]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 128
2190:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+192], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2190b
	mov eax, 0
	mov edx, edi
	sub edx, 128
2191:
	mov DWORD PTR [edx+2304], eax
	add edx, 4
	cmp edx, edi
	jne 2191b
	mov eax, -2147483648
	mov DWORD PTR [edi+2300], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 128
2192:
	mov eax, DWORD PTR [edx+192]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+2304]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 20
2193:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2193b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov edx, edi
	sub edx, 24
2194:
	mov DWORD PTR [edx+536], eax
	add edx, 4
	cmp edx, edi
	jne 2194b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
2195:
	mov eax, DWORD PTR [edx+88]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+536]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2195b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 24
2196:
	mov DWORD PTR [edx+536], eax
	add edx, 4
	cmp edx, edi
	jne 2196b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
2197:
	mov eax, DWORD PTR [edx+88]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+536]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 128
2200:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+192], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2200b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov edx, edi
	sub edx, 128
2201:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+1512], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2201b
	mov ecx, 0
	mov edx, edi
	sub edx, 128
2202:
	mov eax, DWORD PTR [edx+1512]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+192]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2202b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 128
2203:
	or ecx, DWORD PTR [edx+1512]
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 128
2204:
	mov DWORD PTR [edx+2040], eax
	add edx, 4
	cmp edx, edi
	jne 2204b
	mov eax, 2
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 128
2205:
	mov eax, DWORD PTR [edx+1512]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+2040]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 128
2206:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+192], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2206b
	mov eax, 0
	mov edx, edi
	sub edx, 128
2207:
	mov DWORD PTR [edx+2040], eax
	add edx, 4
	cmp edx, edi
	jne 2207b
	mov eax, 1
	mov DWORD PTR [edi+1912], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 128
2208:
	mov eax, DWORD PTR [edx+192]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+2040]
	mov DWORD PTR [edx+1776], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2208b
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov edx, edi
	sub edx, 128
2209:
	mov eax, DWORD PTR [edx+1776]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2209b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
2210:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 20
2211:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2211b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
2212:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2212b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
2213:
	or ecx, DWORD PTR [edx+368]
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 128
2214:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+192], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2214b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov edx, edi
	sub edx, 128
2215:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+1512], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2215b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
2216:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2196], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2216b
	mov eax, 0
	mov edx, edi
	sub edx, 108
2217:
	mov DWORD PTR [edx+2304], eax
	add edx, 4
	cmp edx, edi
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
	mov edx, edi
	sub edx, 128
2218:
	mov eax, DWORD PTR [edx+1776]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2218b
	mov esi, edi
	add esi, 14944
	mov ebx, esi
	add ebx, 124
	mov edx, edi
	sub edx, 128
2219:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+1512], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 2219b
	mov eax, 0
	mov edx, edi
	sub edx, 128
2220:
	mov DWORD PTR [edx+2304], eax
	add edx, 4
	cmp edx, edi
	jne 2220b
	mov eax, 1
	mov DWORD PTR [edi+2176], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 128
2221:
	mov eax, DWORD PTR [edx+1512]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+2304]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 2221b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 128
2222:
	mov eax, DWORD PTR [edx+2304]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+1512]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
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
	ret
	.p2align 6
