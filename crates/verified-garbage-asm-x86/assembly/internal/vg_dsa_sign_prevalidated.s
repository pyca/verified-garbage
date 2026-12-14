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
	mov ebp, edi
222:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 222b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
223:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 223b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 224b
	mov eax, 0
	mov ebp, edi
225:
	mov DWORD PTR [ebp+4244], eax
	add ebp, 4
	mov edx, edi
	add edx, 236
	cmp ebp, edx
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
	mov ebp, edi
226:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 226b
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
	mov ebp, edi
228:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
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
	mov ebp, edi
232:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 232b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 380
	mov ebp, edi
233:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+3944], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 233b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
234:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+6272], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 234b
	mov eax, 0
	mov ebp, edi
235:
	mov DWORD PTR [ebp+6304], eax
	add ebp, 4
	mov edx, edi
	add edx, 352
	cmp ebp, edx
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
	mov ebp, edi
236:
	mov eax, DWORD PTR [ebp+4720]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 384
	cmp ebp, edx
	jne 236b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
237:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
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
	mov ebp, edi
238:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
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
	mov ebp, edi
242:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 242b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 252
	mov ebp, edi
243:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2664], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 243b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
244:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 244b
	mov eax, 0
	mov ebp, edi
245:
	mov DWORD PTR [ebp+4256], eax
	add ebp, 4
	mov edx, edi
	add edx, 224
	cmp ebp, edx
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
	mov ebp, edi
246:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 246b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov ebp, edi
247:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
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
	mov ebp, edi
248:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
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
	mov ebp, edi
252:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 252b
	mov esi, DWORD PTR [edi+8200]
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
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
254:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+4224], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 254b
	mov eax, 0
	mov ebp, edi
255:
	mov DWORD PTR [ebp+4252], eax
	add ebp, 4
	mov edx, edi
	add edx, 228
	cmp ebp, edx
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
	mov ebp, edi
256:
	mov eax, DWORD PTR [ebp+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 256
	cmp ebp, edx
	jne 256b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
257:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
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
	mov ebp, edi
258:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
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
	mov ebp, edi
262:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 262b
	mov esi, DWORD PTR [edi+8200]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
263:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+1384], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 263b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
264:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+2176], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 264b
	mov eax, 0
	mov ebp, edi
265:
	mov DWORD PTR [ebp+2196], eax
	add ebp, 4
	mov edx, edi
	add edx, 108
	cmp ebp, edx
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
	mov ebp, edi
266:
	mov eax, DWORD PTR [ebp+1648]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 266b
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
	mov ebp, edi
268:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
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
