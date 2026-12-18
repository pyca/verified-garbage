// The functions of `src/internal/vg_slhdsa_shake_thash4_n32.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash4_n32:
	push ebx
	push esi
	push edi
	push ebp
	mov esi, DWORD PTR [esp+20]
20:
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+8], eax
	mov DWORD PTR [ebx+12], eax
	mov DWORD PTR [ebx+16], eax
	mov DWORD PTR [ebx+20], eax
	mov DWORD PTR [ebx+24], eax
	mov DWORD PTR [ebx+28], eax
	mov DWORD PTR [ebx+32], eax
	mov DWORD PTR [ebx+36], eax
	mov DWORD PTR [ebx+40], eax
	mov DWORD PTR [ebx+44], eax
	mov DWORD PTR [ebx+48], eax
	mov DWORD PTR [ebx+52], eax
	mov DWORD PTR [ebx+56], eax
	mov DWORD PTR [ebx+60], eax
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	mov DWORD PTR [ebx+80], eax
	mov DWORD PTR [ebx+84], eax
	mov DWORD PTR [ebx+88], eax
	mov DWORD PTR [ebx+92], eax
	mov DWORD PTR [ebx+96], eax
	mov DWORD PTR [ebx+100], eax
	mov DWORD PTR [ebx+104], eax
	mov DWORD PTR [ebx+108], eax
	mov DWORD PTR [ebx+112], eax
	mov DWORD PTR [ebx+116], eax
	mov DWORD PTR [ebx+120], eax
	mov DWORD PTR [ebx+124], eax
	mov DWORD PTR [ebx+128], eax
	mov DWORD PTR [ebx+132], eax
	mov DWORD PTR [ebx+136], eax
	mov DWORD PTR [ebx+140], eax
	mov DWORD PTR [ebx+144], eax
	mov DWORD PTR [ebx+148], eax
	mov DWORD PTR [ebx+152], eax
	mov DWORD PTR [ebx+156], eax
	mov DWORD PTR [ebx+160], eax
	mov DWORD PTR [ebx+164], eax
	mov DWORD PTR [ebx+168], eax
	mov DWORD PTR [ebx+172], eax
	mov DWORD PTR [ebx+176], eax
	mov DWORD PTR [ebx+180], eax
	mov DWORD PTR [ebx+184], eax
	mov DWORD PTR [ebx+188], eax
	mov DWORD PTR [ebx+192], eax
	mov DWORD PTR [ebx+196], eax
	mov edi, esi
	mov ebp, DWORD PTR [esp+28]
21:
	cmp ebp, 8
	jae 22f
	jmp 23f
22:
	mov eax, DWORD PTR [edi]
	xor eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [edi+4]
	xor eax, DWORD PTR [ebx+4]
	mov DWORD PTR [ebx+4], eax
23:
	cmp ebp, 16
	jae 24f
	jmp 25f
24:
	mov eax, DWORD PTR [edi+8]
	xor eax, DWORD PTR [ebx+8]
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [edi+12]
	xor eax, DWORD PTR [ebx+12]
	mov DWORD PTR [ebx+12], eax
25:
	cmp ebp, 24
	jae 26f
	jmp 27f
26:
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [ebx+16]
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [edi+20]
	xor eax, DWORD PTR [ebx+20]
	mov DWORD PTR [ebx+20], eax
27:
	cmp ebp, 32
	jae 28f
	jmp 29f
28:
	mov eax, DWORD PTR [edi+24]
	xor eax, DWORD PTR [ebx+24]
	mov DWORD PTR [ebx+24], eax
	mov eax, DWORD PTR [edi+28]
	xor eax, DWORD PTR [ebx+28]
	mov DWORD PTR [ebx+28], eax
29:
	cmp ebp, 40
	jae 210f
	jmp 211f
210:
	mov eax, DWORD PTR [edi+32]
	xor eax, DWORD PTR [ebx+32]
	mov DWORD PTR [ebx+32], eax
	mov eax, DWORD PTR [edi+36]
	xor eax, DWORD PTR [ebx+36]
	mov DWORD PTR [ebx+36], eax
211:
	cmp ebp, 48
	jae 212f
	jmp 213f
212:
	mov eax, DWORD PTR [edi+40]
	xor eax, DWORD PTR [ebx+40]
	mov DWORD PTR [ebx+40], eax
	mov eax, DWORD PTR [edi+44]
	xor eax, DWORD PTR [ebx+44]
	mov DWORD PTR [ebx+44], eax
213:
	cmp ebp, 56
	jae 214f
	jmp 215f
214:
	mov eax, DWORD PTR [edi+48]
	xor eax, DWORD PTR [ebx+48]
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [edi+52]
	xor eax, DWORD PTR [ebx+52]
	mov DWORD PTR [ebx+52], eax
215:
	cmp ebp, 64
	jae 216f
	jmp 217f
216:
	mov eax, DWORD PTR [edi+56]
	xor eax, DWORD PTR [ebx+56]
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [edi+60]
	xor eax, DWORD PTR [ebx+60]
	mov DWORD PTR [ebx+60], eax
217:
	cmp ebp, 72
	jae 218f
	jmp 219f
218:
	mov eax, DWORD PTR [edi+64]
	xor eax, DWORD PTR [ebx+64]
	mov DWORD PTR [ebx+64], eax
	mov eax, DWORD PTR [edi+68]
	xor eax, DWORD PTR [ebx+68]
	mov DWORD PTR [ebx+68], eax
219:
	cmp ebp, 80
	jae 220f
	jmp 221f
220:
	mov eax, DWORD PTR [edi+72]
	xor eax, DWORD PTR [ebx+72]
	mov DWORD PTR [ebx+72], eax
	mov eax, DWORD PTR [edi+76]
	xor eax, DWORD PTR [ebx+76]
	mov DWORD PTR [ebx+76], eax
221:
	cmp ebp, 88
	jae 222f
	jmp 223f
222:
	mov eax, DWORD PTR [edi+80]
	xor eax, DWORD PTR [ebx+80]
	mov DWORD PTR [ebx+80], eax
	mov eax, DWORD PTR [edi+84]
	xor eax, DWORD PTR [ebx+84]
	mov DWORD PTR [ebx+84], eax
223:
	cmp ebp, 96
	jae 224f
	jmp 225f
224:
	mov eax, DWORD PTR [edi+88]
	xor eax, DWORD PTR [ebx+88]
	mov DWORD PTR [ebx+88], eax
	mov eax, DWORD PTR [edi+92]
	xor eax, DWORD PTR [ebx+92]
	mov DWORD PTR [ebx+92], eax
225:
	cmp ebp, 104
	jae 226f
	jmp 227f
226:
	mov eax, DWORD PTR [edi+96]
	xor eax, DWORD PTR [ebx+96]
	mov DWORD PTR [ebx+96], eax
	mov eax, DWORD PTR [edi+100]
	xor eax, DWORD PTR [ebx+100]
	mov DWORD PTR [ebx+100], eax
227:
	cmp ebp, 112
	jae 228f
	jmp 229f
228:
	mov eax, DWORD PTR [edi+104]
	xor eax, DWORD PTR [ebx+104]
	mov DWORD PTR [ebx+104], eax
	mov eax, DWORD PTR [edi+108]
	xor eax, DWORD PTR [ebx+108]
	mov DWORD PTR [ebx+108], eax
229:
	cmp ebp, 120
	jae 230f
	jmp 231f
230:
	mov eax, DWORD PTR [edi+112]
	xor eax, DWORD PTR [ebx+112]
	mov DWORD PTR [ebx+112], eax
	mov eax, DWORD PTR [edi+116]
	xor eax, DWORD PTR [ebx+116]
	mov DWORD PTR [ebx+116], eax
231:
	cmp ebp, 128
	jae 232f
	jmp 233f
232:
	mov eax, DWORD PTR [edi+120]
	xor eax, DWORD PTR [ebx+120]
	mov DWORD PTR [ebx+120], eax
	mov eax, DWORD PTR [edi+124]
	xor eax, DWORD PTR [ebx+124]
	mov DWORD PTR [ebx+124], eax
233:
	cmp ebp, 136
	jae 234f
	jmp 235f
234:
	mov eax, DWORD PTR [edi+128]
	xor eax, DWORD PTR [ebx+128]
	mov DWORD PTR [ebx+128], eax
	mov eax, DWORD PTR [edi+132]
	xor eax, DWORD PTR [ebx+132]
	mov DWORD PTR [ebx+132], eax
235:
	cmp ebp, 136
	jae 236f
	jmp 237f
236:
	mov eax, ebx
	mov ecx, DWORD PTR [esp+32]
	push ecx
	push eax
	call {vg_keccak_f1600}
	pop eax
	pop eax
	sub ebp, 136
	add edi, 136
	cmp ebp, 0
237:
	jae 21b
	cmp ebp, 0
	je 238f
	jmp 239f
238:
	mov eax, DWORD PTR [ebx]
	xor eax, 31
	mov DWORD PTR [ebx], eax
239:
	cmp ebp, 8
	je 240f
	jmp 241f
240:
	mov eax, DWORD PTR [ebx+8]
	xor eax, 31
	mov DWORD PTR [ebx+8], eax
241:
	cmp ebp, 16
	je 242f
	jmp 243f
242:
	mov eax, DWORD PTR [ebx+16]
	xor eax, 31
	mov DWORD PTR [ebx+16], eax
243:
	cmp ebp, 24
	je 244f
	jmp 245f
244:
	mov eax, DWORD PTR [ebx+24]
	xor eax, 31
	mov DWORD PTR [ebx+24], eax
245:
	cmp ebp, 32
	je 246f
	jmp 247f
246:
	mov eax, DWORD PTR [ebx+32]
	xor eax, 31
	mov DWORD PTR [ebx+32], eax
247:
	cmp ebp, 40
	je 248f
	jmp 249f
248:
	mov eax, DWORD PTR [ebx+40]
	xor eax, 31
	mov DWORD PTR [ebx+40], eax
249:
	cmp ebp, 48
	je 250f
	jmp 251f
250:
	mov eax, DWORD PTR [ebx+48]
	xor eax, 31
	mov DWORD PTR [ebx+48], eax
251:
	cmp ebp, 56
	je 252f
	jmp 253f
252:
	mov eax, DWORD PTR [ebx+56]
	xor eax, 31
	mov DWORD PTR [ebx+56], eax
253:
	cmp ebp, 64
	je 254f
	jmp 255f
254:
	mov eax, DWORD PTR [ebx+64]
	xor eax, 31
	mov DWORD PTR [ebx+64], eax
255:
	cmp ebp, 72
	je 256f
	jmp 257f
256:
	mov eax, DWORD PTR [ebx+72]
	xor eax, 31
	mov DWORD PTR [ebx+72], eax
257:
	cmp ebp, 80
	je 258f
	jmp 259f
258:
	mov eax, DWORD PTR [ebx+80]
	xor eax, 31
	mov DWORD PTR [ebx+80], eax
259:
	cmp ebp, 88
	je 260f
	jmp 261f
260:
	mov eax, DWORD PTR [ebx+88]
	xor eax, 31
	mov DWORD PTR [ebx+88], eax
261:
	cmp ebp, 96
	je 262f
	jmp 263f
262:
	mov eax, DWORD PTR [ebx+96]
	xor eax, 31
	mov DWORD PTR [ebx+96], eax
263:
	cmp ebp, 104
	je 264f
	jmp 265f
264:
	mov eax, DWORD PTR [ebx+104]
	xor eax, 31
	mov DWORD PTR [ebx+104], eax
265:
	cmp ebp, 112
	je 266f
	jmp 267f
266:
	mov eax, DWORD PTR [ebx+112]
	xor eax, 31
	mov DWORD PTR [ebx+112], eax
267:
	cmp ebp, 120
	je 268f
	jmp 269f
268:
	mov eax, DWORD PTR [ebx+120]
	xor eax, 31
	mov DWORD PTR [ebx+120], eax
269:
	cmp ebp, 128
	je 270f
	jmp 271f
270:
	mov eax, DWORD PTR [ebx+128]
	xor eax, 31
	mov DWORD PTR [ebx+128], eax
271:
	mov eax, DWORD PTR [ebx+132]
	xor eax, -2147483648
	mov DWORD PTR [ebx+132], eax
	mov eax, ebx
	mov ecx, DWORD PTR [esp+32]
	push ecx
	push eax
	call {vg_keccak_f1600}
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [ebx+12]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [ebx+16]
	mov DWORD PTR [esi+80], eax
	mov eax, DWORD PTR [ebx+20]
	mov DWORD PTR [esi+84], eax
	mov eax, DWORD PTR [ebx+24]
	mov DWORD PTR [esi+88], eax
	mov eax, DWORD PTR [ebx+28]
	mov DWORD PTR [esi+92], eax
	add esi, DWORD PTR [esp+24]
	mov eax, DWORD PTR [esp+24]
	imul eax, eax, 4
	add eax, DWORD PTR [esp+20]
	cmp esi, eax
	jne 20b
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
