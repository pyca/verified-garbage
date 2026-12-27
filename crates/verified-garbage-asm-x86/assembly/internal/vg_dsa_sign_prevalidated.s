// The functions of `src/internal/vg_dsa_sign_prevalidated.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_sign_prevalidated:
	mov eax, DWORD PTR [esp+40]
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
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [edi+8216], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [edi+8232], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [edi+8220], eax
	mov eax, DWORD PTR [esp+36]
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
	call {vg_dsa_shape_p_256}
	call {vg_dsa_shape_q_20}
	je 220f
	call {vg_dsa_sign_start_20}
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
222:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 222b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
223:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 223b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+4244], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 224b
	mov eax, 0
	mov edx, edi
	sub edx, 236
225:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 225b
	mov eax, 20
	push eax
	push edi
	call {vg_dsa_pow_32}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
226:
	mov eax, DWORD PTR [edx+3440]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 226b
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
	add esi, 14720
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
228:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 228b
	call {vg_dsa_sign_finish_20}
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 221f
220:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, DWORD PTR [edi+8232]
	add ecx, ecx
	mov eax, 0
229:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 229b
221:
219:
	jmp 215f
214:
	call {vg_dsa_shape_p_384}
	call {vg_dsa_shape_q_32}
	je 230f
	call {vg_dsa_sign_start_32}
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov edx, edi
	sub edx, 384
232:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+448], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 232b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov edx, edi
	sub edx, 384
233:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+4328], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 233b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
234:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+6304], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 234b
	mov eax, 0
	mov edx, edi
	sub edx, 352
235:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 235b
	mov eax, 32
	push eax
	push edi
	call {vg_dsa_pow_48}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 380
	mov edx, edi
	sub edx, 384
236:
	mov eax, DWORD PTR [edx+5104]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 236b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
237:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 237b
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
	add esi, 14720
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
238:
	mov eax, DWORD PTR [edx+528]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 238b
	call {vg_dsa_sign_finish_32}
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 231f
230:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, DWORD PTR [edi+8232]
	add ecx, ecx
	mov eax, 0
239:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 239b
231:
215:
	jmp 211f
210:
	call {vg_dsa_shape_p_256}
	call {vg_dsa_shape_q_32}
	je 240f
	call {vg_dsa_sign_start_32}
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
242:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 242b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
243:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2920], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 243b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
244:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+4256], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 244b
	mov eax, 0
	mov edx, edi
	sub edx, 224
245:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 245b
	mov eax, 32
	push eax
	push edi
	call {vg_dsa_pow_32}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
246:
	mov eax, DWORD PTR [edx+3440]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 246b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
247:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 247b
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
	add esi, 14720
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
248:
	mov eax, DWORD PTR [edx+528]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 248b
	call {vg_dsa_sign_finish_32}
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 241f
240:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, DWORD PTR [edi+8232]
	add ecx, ecx
	mov eax, 0
249:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 249b
241:
211:
	jmp 27f
26:
	call {vg_dsa_shape_p_256}
	call {vg_dsa_shape_q_28}
	je 250f
	call {vg_dsa_sign_start_28}
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
252:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 252b
	mov esi, DWORD PTR [edi+8200]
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
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
254:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+4252], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 254b
	mov eax, 0
	mov edx, edi
	sub edx, 228
255:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 255b
	mov eax, 28
	push eax
	push edi
	call {vg_dsa_pow_32}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
256:
	mov eax, DWORD PTR [edx+3440]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 256b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
257:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 257b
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
	add esi, 14720
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
258:
	mov eax, DWORD PTR [edx+524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 258b
	call {vg_dsa_sign_finish_28}
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 251f
250:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, DWORD PTR [edi+8232]
	add ecx, ecx
	mov eax, 0
259:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 259b
251:
27:
	jmp 23f
22:
	call {vg_dsa_shape_p_128}
	call {vg_dsa_shape_q_20}
	je 260f
	call {vg_dsa_sign_start_20}
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov edx, edi
	sub edx, 128
262:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+192], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 262b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov edx, edi
	sub edx, 128
263:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+1512], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 263b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
264:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+2196], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 264b
	mov eax, 0
	mov edx, edi
	sub edx, 108
265:
	mov DWORD PTR [edx+2304], eax
	add edx, 4
	cmp edx, edi
	jne 265b
	mov eax, 20
	push eax
	push edi
	call {vg_dsa_pow_16}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14944
	mov ecx, -1
	mov ebx, esi
	add ebx, 124
	mov edx, edi
	sub edx, 128
266:
	mov eax, DWORD PTR [edx+1776]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 266b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
267:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 267b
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
	add esi, 14720
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
268:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 268b
	call {vg_dsa_sign_finish_20}
	mov eax, DWORD PTR [edi+8244]
	and eax, 1
	jmp 261f
260:
	mov esi, DWORD PTR [edi+8224]
	mov ecx, DWORD PTR [edi+8232]
	add ecx, ecx
	mov eax, 0
269:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 269b
261:
23:
	mov ebx, DWORD PTR [edi+8256]
	mov ebp, DWORD PTR [edi+8260]
	mov esi, DWORD PTR [edi+8264]
	mov edi, DWORD PTR [edi+8268]
	ret
	.p2align 6
