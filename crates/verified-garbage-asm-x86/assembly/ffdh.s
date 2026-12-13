// The functions of `src/ffdh.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_check_domain:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+32], ebx
	mov DWORD PTR [eax+36], ebp
	mov DWORD PTR [eax+40], esi
	mov DWORD PTR [eax+44], edi
	mov edi, eax
	mov ebx, edi
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_FFDH_VETTED_GROUPS_X86}
	pop ecx
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [esp+12]
	cmp eax, 256
	je 20f
	mov ebp, 1
	jmp 21f
20:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 8
	mov ebp, 0
22:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 22b
21:
	test ebp, ebp
	je 23f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 256
	je 25f
	mov ebp, 1
	jmp 26f
25:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 784
	mov ebp, 0
27:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 27b
26:
	test ebp, ebp
	je 28f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 384
	je 210f
	mov ebp, 1
	jmp 211f
210:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 1560
	mov ebp, 0
212:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 212b
211:
	test ebp, ebp
	je 213f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 384
	je 215f
	mov ebp, 1
	jmp 216f
215:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 2720
	mov ebp, 0
217:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 217b
216:
	test ebp, ebp
	je 218f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 512
	je 220f
	mov ebp, 1
	jmp 221f
220:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 3880
	mov ebp, 0
222:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 222b
221:
	test ebp, ebp
	je 223f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 512
	je 225f
	mov ebp, 1
	jmp 226f
225:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 5424
	mov ebp, 0
227:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 227b
226:
	test ebp, ebp
	je 228f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 768
	je 230f
	mov ebp, 1
	jmp 231f
230:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 6968
	mov ebp, 0
232:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 232b
231:
	test ebp, ebp
	je 233f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 768
	je 235f
	mov ebp, 1
	jmp 236f
235:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 9280
	mov ebp, 0
237:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 237b
236:
	test ebp, ebp
	je 238f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 1024
	je 240f
	mov ebp, 1
	jmp 241f
240:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 11592
	mov ebp, 0
242:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 242b
241:
	test ebp, ebp
	je 243f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 1024
	je 245f
	mov ebp, 1
	jmp 246f
245:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 14672
	mov ebp, 0
247:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 247b
246:
	test ebp, ebp
	je 248f
	mov eax, 0
	jmp 249f
248:
	mov eax, 400
249:
	jmp 244f
243:
	mov eax, 400
244:
	jmp 239f
238:
	mov eax, 375
239:
	jmp 234f
233:
	mov eax, 375
234:
	jmp 229f
228:
	mov eax, 325
229:
	jmp 224f
223:
	mov eax, 325
224:
	jmp 219f
218:
	mov eax, 275
219:
	jmp 214f
213:
	mov eax, 275
214:
	jmp 29f
28:
	mov eax, 225
29:
	jmp 24f
23:
	mov eax, 225
24:
	mov ebp, DWORD PTR [ebx+36]
	mov esi, DWORD PTR [ebx+40]
	mov edi, DWORD PTR [ebx+44]
	mov ebx, DWORD PTR [ebx+32]
	test eax, eax
	jne 250f
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+32], ebx
	mov DWORD PTR [eax+36], ebp
	mov DWORD PTR [eax+40], esi
	mov DWORD PTR [eax+44], edi
	mov edi, eax
	lea esp, [esp-76]
	mov eax, 0
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+88]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+88]
	add eax, ecx
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+88]
	add eax, ecx
	add eax, ecx
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+32], eax
	mov eax, 0
	mov DWORD PTR [esp+36], eax
	mov eax, 0
	mov DWORD PTR [esp+40], eax
	mov eax, 0
	mov DWORD PTR [esp+44], eax
	mov eax, 0
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+52], eax
	mov eax, 0
	mov DWORD PTR [esp+56], eax
	mov eax, 0
	mov DWORD PTR [esp+60], eax
	mov eax, 0
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+72], eax
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	movzx eax, BYTE PTR [esi]
	mov ebx, esi
	add ebx, ecx
	sub ebx, 1
	movzx edx, BYTE PTR [ebx]
	mov ebx, eax
	sub ebx, 1
	shr ebx, 31
	mov ebp, ecx
	sub ebp, 64
	ror ebp, 24
	add ebp, eax
	sub ebp, 128
	shr ebp, 31
	and edx, 1
	xor edx, 1
	or ebx, edx
	or ebx, ebp
	cmp ebx, 0
	je 252f
	mov eax, 0
	jmp 253f
252:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
254:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 254b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	add esi, ecx
	sub esi, 1
255:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 255b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
256:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 256b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 14
	add eax, edi
	add eax, 3336
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 15
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
257:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 257b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	add esi, ecx
	sub esi, 1
258:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 258b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 14
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
259:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 259b
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 10
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
260:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 260b
	and ecx, DWORD PTR [edi+12]
	test ecx, ecx
	je 261f
	mov eax, DWORD PTR [esp+52]
	sub eax, DWORD PTR [esp+16]
	sub eax, DWORD PTR [esp+16]
	je 263f
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
265:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 265b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
	add esi, ecx
	sub esi, 1
266:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 266b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
267:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 267b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 16
	add eax, edi
	add eax, 3336
	mov ecx, 2
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 16
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
268:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 268b
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 11
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
269:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 269b
	and ecx, DWORD PTR [edi+12]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 11
	add eax, edi
	add eax, 3336
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov edx, 0
	sub edx, eax
	and ecx, edx
	test ecx, ecx
	je 270f
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
272:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 272b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_prepare_wide}
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
273:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 273b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 6
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 3
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
274:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 274b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 6
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
275:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 275b
	mov ebx, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 17
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
276:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 276b
	or ecx, ebx
	xor ecx, -1
	test ecx, ecx
	je 277f
	mov esi, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
279:
	movzx eax, BYTE PTR [esi]
	add eax, -1
	sbb eax, eax
	xor eax, -1
	mov edx, ecx
	add edx, -2
	sbb edx, edx
	and eax, edx
	and eax, 1
	add esi, eax
	sub ecx, eax
	test eax, eax
	jne 279b
	mov DWORD PTR [edi+16], esi
	mov DWORD PTR [edi+20], ecx
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
280:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 280b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_prepare_public_wide}
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
281:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 281b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_window_q_wide}
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 6
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
282:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 282b
	mov ebx, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 3
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
283:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 283b
	or ecx, ebx
	xor ecx, -1
	mov eax, ecx
	and eax, 1
	jmp 278f
277:
	mov eax, 0
278:
	jmp 271f
270:
	mov eax, 0
271:
	jmp 264f
263:
	mov eax, 1
264:
	jmp 262f
261:
	mov eax, 0
262:
253:
	lea esp, [esp+76]
	mov ebx, DWORD PTR [edi+32]
	mov ebp, DWORD PTR [edi+36]
	mov esi, DWORD PTR [edi+40]
	mov edi, DWORD PTR [edi+44]
	jmp 251f
250:
	mov eax, 1
251:
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-252]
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
	mov DWORD PTR [esp+240], ecx
	mov DWORD PTR [esp+244], ecx
	mov DWORD PTR [esp+248], ecx
	lea esp, [esp+252]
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

vg_ffdh_check_public:
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+32], ebx
	mov DWORD PTR [eax+36], ebp
	mov DWORD PTR [eax+40], esi
	mov DWORD PTR [eax+44], edi
	mov edi, eax
	lea esp, [esp-76]
	mov eax, 0
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+88]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+88]
	add eax, ecx
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+88]
	add eax, ecx
	add eax, ecx
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	mov eax, 0
	mov DWORD PTR [esp+44], eax
	mov eax, 0
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+52], eax
	mov eax, 0
	mov DWORD PTR [esp+56], eax
	mov eax, 0
	mov DWORD PTR [esp+60], eax
	mov eax, 0
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+72], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
20:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 20b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	add esi, ecx
	sub esi, 1
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 21b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
22:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 22b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 14
	add eax, edi
	add eax, 3336
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 15
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
23:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 23b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+36]
	mov ecx, DWORD PTR [esp+40]
	add esi, ecx
	sub esi, 1
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 24b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 14
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
25:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 25b
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 12
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
26:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 26b
	and ecx, DWORD PTR [edi+12]
	test ecx, ecx
	je 27f
	mov eax, DWORD PTR [esp+52]
	sub eax, DWORD PTR [esp+16]
	sub eax, DWORD PTR [esp+16]
	je 29f
	mov esi, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
211:
	movzx eax, BYTE PTR [esi]
	add eax, -1
	sbb eax, eax
	xor eax, -1
	mov edx, ecx
	add edx, -2
	sbb edx, edx
	and eax, edx
	and eax, 1
	add esi, eax
	sub ecx, eax
	test eax, eax
	jne 211b
	mov DWORD PTR [edi+16], esi
	mov DWORD PTR [edi+20], ecx
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
212:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 212b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_prepare_public_wide}
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
213:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 213b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_window_q_wide}
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 6
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
214:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 214b
	mov ebx, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 3
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
215:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 215b
	or ecx, ebx
	xor ecx, -1
	mov eax, ecx
	and eax, 1
	jmp 210f
29:
	mov eax, 1
210:
	jmp 28f
27:
	mov eax, 0
28:
	lea esp, [esp+76]
	mov ebx, DWORD PTR [edi+32]
	mov ebp, DWORD PTR [edi+36]
	mov esi, DWORD PTR [edi+40]
	mov edi, DWORD PTR [edi+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-252]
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
	mov DWORD PTR [esp+240], ecx
	mov DWORD PTR [esp+244], ecx
	mov DWORD PTR [esp+248], ecx
	lea esp, [esp+252]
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

vg_ffdh_check_private:
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+32], ebx
	mov DWORD PTR [eax+36], ebp
	mov DWORD PTR [eax+40], esi
	mov DWORD PTR [eax+44], edi
	mov edi, eax
	lea esp, [esp-76]
	mov eax, 0
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+88]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+88]
	add eax, ecx
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+88]
	add eax, ecx
	add eax, ecx
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+52], eax
	mov eax, 0
	mov DWORD PTR [esp+56], eax
	mov eax, 0
	mov DWORD PTR [esp+60], eax
	mov eax, 0
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+72], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
20:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 20b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	add esi, ecx
	sub esi, 1
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 21b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
22:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 22b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 14
	add eax, edi
	add eax, 3336
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 15
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
23:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 23b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	add esi, ecx
	sub esi, 1
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 24b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
25:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 25b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+36]
	mov ecx, DWORD PTR [esp+40]
	add esi, ecx
	sub esi, 1
26:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 26b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
27:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 27b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+48]
	add esi, ecx
	sub esi, 1
28:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 28b
	mov eax, DWORD PTR [esp+52]
	sub eax, DWORD PTR [esp+16]
	sub eax, DWORD PTR [esp+16]
	je 29f
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
211:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 211b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
	add esi, ecx
	sub esi, 1
212:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 212b
	mov ecx, -1
	mov DWORD PTR [edi+8], ecx
	jmp 210f
29:
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
213:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 213b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 13
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
214:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 214b
	mov DWORD PTR [edi+8], ecx
210:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
215:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 215b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 17
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
216:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 216b
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 13
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
217:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 217b
	and ecx, DWORD PTR [edi+12]
	and ecx, DWORD PTR [edi+8]
	test ecx, ecx
	je 218f
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 14
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
220:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 220b
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 12
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
221:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 221b
	and ecx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+8], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
222:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 222b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 17
	add eax, edi
	add eax, 3336
	mov ecx, 2
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 10
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
223:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 223b
	mov ebx, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 17
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
224:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 224b
	or ecx, ebx
	xor ecx, -1
	test ecx, ecx
	je 225f
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
227:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 227b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_prepare_public_wide}
	call {vg_ffdh_ladder_two_wide}
	jmp 226f
225:
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
228:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 228b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_prepare_public_wide}
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
229:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 229b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
230:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 230b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add ebx, edx
	mov ecx, DWORD PTR [esp+48]
	sub ebx, ecx
	mov esi, DWORD PTR [esp+44]
	add esi, ecx
	sub esi, 1
231:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 231b
	call {vg_ffdh_window_top_wide}
226:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 6
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 12
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
232:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 232b
	mov ebx, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 12
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
233:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 233b
	or ecx, ebx
	xor ecx, -1
	and ecx, DWORD PTR [edi+8]
	mov eax, ecx
	and eax, 1
	jmp 219f
218:
	mov eax, 2
219:
	lea esp, [esp+76]
	mov ebx, DWORD PTR [edi+32]
	mov ebp, DWORD PTR [edi+36]
	mov esi, DWORD PTR [edi+40]
	mov edi, DWORD PTR [edi+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-252]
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
	mov DWORD PTR [esp+240], ecx
	mov DWORD PTR [esp+244], ecx
	mov DWORD PTR [esp+248], ecx
	lea esp, [esp+252]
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

vg_ffdh_exchange:
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [eax+32], ebx
	mov DWORD PTR [eax+36], ebp
	mov DWORD PTR [eax+40], esi
	mov DWORD PTR [eax+44], edi
	mov edi, eax
	lea esp, [esp-76]
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+88]
	mov ecx, DWORD PTR [esp+96]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+88]
	mov ecx, DWORD PTR [esp+96]
	add eax, ecx
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+88]
	mov ecx, DWORD PTR [esp+96]
	add eax, ecx
	add eax, ecx
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+52], eax
	mov eax, 0
	mov DWORD PTR [esp+56], eax
	mov eax, 0
	mov DWORD PTR [esp+60], eax
	mov eax, 0
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+72], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
20:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 20b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	add esi, ecx
	sub esi, 1
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 21b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
22:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 22b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 14
	add eax, edi
	add eax, 3336
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 15
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
23:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 23b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_prepare_wide}
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
24:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 24b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+36]
	mov ecx, DWORD PTR [esp+40]
	add esi, ecx
	sub esi, 1
25:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 25b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
26:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 26b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add ebx, edx
	mov ecx, DWORD PTR [esp+48]
	sub ebx, ecx
	mov esi, DWORD PTR [esp+44]
	add esi, ecx
	sub esi, 1
27:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 27b
	call {vg_ffdh_window_top_wide}
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 14
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
28:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 28b
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 6
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
29:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 29b
	and ecx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+8], ecx
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
210:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 210b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
211:
	mov eax, DWORD PTR [ebp]
	and eax, ecx
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub edx, 4
	jne 211b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
212:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 212b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	lea esp, [esp+76]
	mov ebx, DWORD PTR [edi+32]
	mov ebp, DWORD PTR [edi+36]
	mov esi, DWORD PTR [edi+40]
	mov edi, DWORD PTR [edi+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-252]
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
	mov DWORD PTR [esp+240], ecx
	mov DWORD PTR [esp+244], ecx
	mov DWORD PTR [esp+248], ecx
	lea esp, [esp+252]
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

vg_ffdh_derive_public:
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+32], ebx
	mov DWORD PTR [eax+36], ebp
	mov DWORD PTR [eax+40], esi
	mov DWORD PTR [eax+44], edi
	mov edi, eax
	lea esp, [esp-76]
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+88]
	mov ecx, DWORD PTR [esp+96]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+88]
	mov ecx, DWORD PTR [esp+96]
	add eax, ecx
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+88]
	mov ecx, DWORD PTR [esp+96]
	add eax, ecx
	add eax, ecx
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+32], eax
	mov eax, 0
	mov DWORD PTR [esp+36], eax
	mov eax, 0
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+52], eax
	mov eax, 0
	mov DWORD PTR [esp+56], eax
	mov eax, 0
	mov DWORD PTR [esp+60], eax
	mov eax, 0
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+72], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
20:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 20b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	add esi, ecx
	sub esi, 1
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 21b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
22:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 22b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 14
	add eax, edi
	add eax, 3336
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 15
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
23:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 23b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	add esi, ecx
	sub esi, 1
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 24b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
25:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 25b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+44]
	mov ecx, DWORD PTR [esp+48]
	add esi, ecx
	sub esi, 1
26:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 26b
	mov eax, DWORD PTR [esp+52]
	sub eax, DWORD PTR [esp+16]
	sub eax, DWORD PTR [esp+16]
	je 27f
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
29:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 29b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+28]
	mov ecx, DWORD PTR [esp+32]
	add esi, ecx
	sub esi, 1
210:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 210b
	mov ecx, -1
	mov DWORD PTR [edi+8], ecx
	jmp 28f
27:
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 16
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
211:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 211b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 13
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
212:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 212b
	mov DWORD PTR [edi+8], ecx
28:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
213:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 213b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 17
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
214:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 214b
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 13
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 16
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
215:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 215b
	and ecx, DWORD PTR [edi+12]
	and ecx, DWORD PTR [edi+8]
	test ecx, ecx
	je 216f
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
218:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 218b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 17
	add eax, edi
	add eax, 3336
	mov ecx, 2
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 10
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 17
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
219:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 219b
	mov ebx, ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 17
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
220:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 220b
	or ecx, ebx
	xor ecx, -1
	test ecx, ecx
	je 221f
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
223:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 223b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_prepare_public_wide}
	call {vg_ffdh_ladder_two_wide}
	jmp 222f
221:
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
224:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 224b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_prepare_public_wide}
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
225:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 225b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
226:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 226b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 8
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add ebx, edx
	mov ecx, DWORD PTR [esp+48]
	sub ebx, ecx
	mov esi, DWORD PTR [esp+44]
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
	call {vg_ffdh_window_top_wide}
222:
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 14
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
228:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 228b
	mov DWORD PTR [edi+12], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 6
	add esi, edi
	add esi, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 15
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, 0
229:
	mov eax, DWORD PTR [esi]
	add ecx, ecx
	sbb eax, DWORD PTR [ebp]
	sbb ecx, ecx
	add esi, 4
	add ebp, 4
	sub edx, 4
	jne 229b
	and ecx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+8], ecx
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 19
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
230:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 230b
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
231:
	mov eax, DWORD PTR [ebp]
	and eax, ecx
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub edx, 4
	jne 231b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
232:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 232b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	add eax, eax
	mov ecx, 3
	sub ecx, eax
	mov eax, ecx
	jmp 217f
216:
	mov ecx, 0
	mov DWORD PTR [edi+8], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 19
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov ecx, DWORD PTR [edi+8]
233:
	mov eax, DWORD PTR [ebp]
	and eax, ecx
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub edx, 4
	jne 233b
	mov ebx, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul esi, edx, 19
	add esi, edi
	add esi, 3336
	add esi, ecx
	sub esi, 1
234:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 234b
	mov eax, DWORD PTR [edi+8]
	and eax, 1
	mov eax, 2
217:
	lea esp, [esp+76]
	mov ebx, DWORD PTR [edi+32]
	mov ebp, DWORD PTR [edi+36]
	mov esi, DWORD PTR [edi+40]
	mov edi, DWORD PTR [edi+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-252]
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
	mov DWORD PTR [esp+240], ecx
	mov DWORD PTR [esp+244], ecx
	mov DWORD PTR [esp+248], ecx
	lea esp, [esp+252]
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

vg_ffdh_key_generation_init:
	mov ecx, DWORD PTR [esp+4]
	mov eax, DWORD PTR [esp+8]
	mov edx, 0
	cmp eax, 64
	sbb edx, edx
	xor edx, -1
	cmp eax, 1025
	sbb eax, eax
	and edx, eax
	and edx, 1
	test edx, edx
	je 20f
	mov edx, DWORD PTR [esp+8]
	mov eax, 128
	mov DWORD PTR [ecx], eax
	mov eax, 128
	mov DWORD PTR [ecx+8], eax
	mov eax, edx
	mov DWORD PTR [ecx+16], eax
	mov eax, edx
	mov DWORD PTR [ecx+24], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov DWORD PTR [ecx+12], eax
	mov DWORD PTR [ecx+20], eax
	mov DWORD PTR [ecx+28], eax
	mov eax, 1
	jmp 21f
20:
	mov eax, 0
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+8], eax
	mov eax, 0
	mov DWORD PTR [ecx+16], eax
	mov eax, 0
	mov DWORD PTR [ecx+24], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov DWORD PTR [ecx+12], eax
	mov DWORD PTR [ecx+20], eax
	mov DWORD PTR [ecx+28], eax
	mov eax, 0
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

vg_ffdh_generate_key_precompute:
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+32], ebx
	mov DWORD PTR [eax+36], ebp
	mov DWORD PTR [eax+40], esi
	mov DWORD PTR [eax+44], edi
	mov edi, eax
	lea esp, [esp-76]
	mov eax, 0
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+88]
	mov ecx, DWORD PTR [esp+96]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+88]
	mov ecx, DWORD PTR [esp+96]
	add eax, ecx
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+88]
	mov ecx, DWORD PTR [esp+96]
	add eax, ecx
	add eax, ecx
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+32], eax
	mov eax, 0
	mov DWORD PTR [esp+36], eax
	mov eax, 0
	mov DWORD PTR [esp+40], eax
	mov eax, 0
	mov DWORD PTR [esp+44], eax
	mov eax, 0
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+56], eax
	mov eax, 0
	mov DWORD PTR [esp+60], eax
	mov eax, 0
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+72], eax
	mov ebx, edi
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_FFDH_VETTED_GROUPS_X86}
	pop ecx
	mov DWORD PTR [ebx+16], eax
	lea esp, [esp-16]
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+12]
	cmp eax, 256
	je 20f
	mov ebp, 1
	jmp 21f
20:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 8
	mov ebp, 0
22:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 22b
21:
	test ebp, ebp
	je 23f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 256
	je 25f
	mov ebp, 1
	jmp 26f
25:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 784
	mov ebp, 0
27:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 27b
26:
	test ebp, ebp
	je 28f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 384
	je 210f
	mov ebp, 1
	jmp 211f
210:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 1560
	mov ebp, 0
212:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 212b
211:
	test ebp, ebp
	je 213f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 384
	je 215f
	mov ebp, 1
	jmp 216f
215:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 2720
	mov ebp, 0
217:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 217b
216:
	test ebp, ebp
	je 218f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 512
	je 220f
	mov ebp, 1
	jmp 221f
220:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 3880
	mov ebp, 0
222:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 222b
221:
	test ebp, ebp
	je 223f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 512
	je 225f
	mov ebp, 1
	jmp 226f
225:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 5424
	mov ebp, 0
227:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 227b
226:
	test ebp, ebp
	je 228f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 768
	je 230f
	mov ebp, 1
	jmp 231f
230:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 6968
	mov ebp, 0
232:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 232b
231:
	test ebp, ebp
	je 233f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 768
	je 235f
	mov ebp, 1
	jmp 236f
235:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 9280
	mov ebp, 0
237:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 237b
236:
	test ebp, ebp
	je 238f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 1024
	je 240f
	mov ebp, 1
	jmp 241f
240:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 11592
	mov ebp, 0
242:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 242b
241:
	test ebp, ebp
	je 243f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 1024
	je 245f
	mov ebp, 1
	jmp 246f
245:
	mov esi, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edi, DWORD PTR [ebx+16]
	add edi, 14672
	mov ebp, 0
247:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebp, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 247b
246:
	test ebp, ebp
	je 248f
	mov eax, 0
	jmp 249f
248:
	mov eax, 400
249:
	jmp 244f
243:
	mov eax, 400
244:
	jmp 239f
238:
	mov eax, 375
239:
	jmp 234f
233:
	mov eax, 375
234:
	jmp 229f
228:
	mov eax, 325
229:
	jmp 224f
223:
	mov eax, 325
224:
	jmp 219f
218:
	mov eax, 275
219:
	jmp 214f
213:
	mov eax, 275
214:
	jmp 29f
28:
	mov eax, 225
29:
	jmp 24f
23:
	mov eax, 225
24:
	lea esp, [esp+16]
	mov edi, ebx
	mov DWORD PTR [edi+48], eax
	mov eax, DWORD PTR [esp+52]
	mov ecx, DWORD PTR [esp+16]
	sub eax, ecx
	sub eax, ecx
	mov esi, DWORD PTR [esp+12]
	add esi, eax
	add esi, eax
	mov ebx, DWORD PTR [esp+16]
	sub ebx, 1
	mov ecx, 0
	mov eax, 0
	mov DWORD PTR [edi+16], eax
	mov DWORD PTR [edi+20], eax
250:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	add edx, -1
	sbb edx, edx
	mov ebp, DWORD PTR [edi+20]
	xor ebp, -1
	and ebp, edx
	or edx, DWORD PTR [edi+20]
	mov DWORD PTR [edi+20], edx
	mov edx, ebx
	xor edx, ecx
	and edx, ebp
	xor ebx, edx
	mov edx, DWORD PTR [edi+16]
	xor eax, edx
	and eax, ebp
	xor edx, eax
	mov DWORD PTR [edi+16], edx
	add esi, 1
	add ecx, 1
	mov edx, DWORD PTR [esp+16]
	cmp ecx, edx
	jne 250b
	mov DWORD PTR [edi+24], ebx
	mov eax, DWORD PTR [edi+16]
	mov edx, eax
	shr edx, 1
	or eax, edx
	mov edx, eax
	shr edx, 2
	or eax, edx
	mov edx, eax
	shr edx, 4
	or eax, edx
	mov DWORD PTR [edi+28], eax
	mov eax, 0
	mov ecx, DWORD PTR [edi+28]
251:
	add eax, 1
	shr ecx, 1
	test ecx, ecx
	jne 251b
	mov ecx, DWORD PTR [esp+16]
	sub ecx, 1
	sub ecx, DWORD PTR [edi+24]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add eax, ecx
	mov edx, DWORD PTR [edi+48]
	test edx, edx
	je 252f
	cmp edx, eax
	jb 253f
	jmp 254f
253:
	mov eax, edx
254:
252:
	mov DWORD PTR [edi+52], eax
	mov ecx, DWORD PTR [esp+56]
	mov DWORD PTR [ecx], eax
	mov edx, eax
	add edx, 7
	shr edx, 3
	mov DWORD PTR [ecx+8], edx
	add eax, 4
	mov edx, 52429
	mul edx
	shr eax, 18
	mov DWORD PTR [edi+56], eax
	mov ecx, DWORD PTR [esp+56]
	mov DWORD PTR [ecx+16], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov DWORD PTR [ecx+12], eax
	mov DWORD PTR [ecx+20], eax
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
255:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 255b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	add esi, ecx
	sub esi, 1
256:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 256b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 14
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
257:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 257b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 14
	add eax, edi
	add eax, 3336
	mov ecx, 1
	mov DWORD PTR [eax], ecx
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 14
	add ebx, edi
	add ebx, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul eax, edx, 15
	add eax, edi
	add eax, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mov edi, eax
	mov ecx, 0
	call {vg_rsa_chain_sbb}
	mov edi, DWORD PTR [esp+68]
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov ecx, DWORD PTR [esp+8]
	add ecx, 7
	and ecx, -8
	mov eax, 0
258:
	mov DWORD PTR [ebp], eax
	add ebp, 4
	sub ecx, 4
	jne 258b
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 10
	add ebx, edi
	add ebx, 3336
	mov esi, DWORD PTR [esp+20]
	mov ecx, DWORD PTR [esp+24]
	add esi, ecx
	sub esi, 1
259:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	sub esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 259b
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	mov ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
260:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 260b
	mov edi, DWORD PTR [esp+68]
	call {vg_ffdh_prepare_wide}
	mov eax, 0
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 9
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
261:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 261b
	mov edi, DWORD PTR [esp+68]
	mov eax, 1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 4
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
262:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 262b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 6
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 3
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 2
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
263:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 263b
	mov edi, DWORD PTR [esp+68]
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 3336
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
264:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 264b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 4
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 3
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
265:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 265b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+68], eax
266:
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, DWORD PTR [edi+68]
	sub eax, 1
	mov DWORD PTR [edi+68], eax
	jne 266b
	mov eax, 4
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
267:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 267b
	mov edi, DWORD PTR [esp+68]
	mov eax, 3
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
268:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 268b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 5
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
269:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 269b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+68], eax
270:
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, DWORD PTR [edi+68]
	sub eax, 1
	mov DWORD PTR [edi+68], eax
	jne 270b
	mov eax, 6
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
271:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 271b
	mov edi, DWORD PTR [esp+68]
	mov eax, 3
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
272:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 272b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 7
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
273:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 273b
	mov edi, DWORD PTR [esp+68]
	mov eax, 4
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
274:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 274b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 8
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
275:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 275b
	mov edi, DWORD PTR [esp+68]
	mov eax, 5
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
276:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 276b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 9
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
277:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 277b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+68], eax
278:
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, DWORD PTR [edi+68]
	sub eax, 1
	mov DWORD PTR [edi+68], eax
	jne 278b
	mov eax, 10
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
279:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 279b
	mov edi, DWORD PTR [esp+68]
	mov eax, 3
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
280:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 280b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 11
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
281:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 281b
	mov edi, DWORD PTR [esp+68]
	mov eax, 4
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
282:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 282b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 12
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
283:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 283b
	mov edi, DWORD PTR [esp+68]
	mov eax, 5
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
284:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 284b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 13
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
285:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 285b
	mov edi, DWORD PTR [esp+68]
	mov eax, 6
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
286:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 286b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 14
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
287:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 287b
	mov edi, DWORD PTR [esp+68]
	mov eax, 7
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
288:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 288b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 15
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
289:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 289b
	mov edi, DWORD PTR [esp+68]
	mov eax, 8
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
290:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 290b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 16
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
291:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 291b
	mov edi, DWORD PTR [esp+68]
	mov eax, 9
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
292:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 292b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 17
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
293:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 293b
	mov edi, DWORD PTR [esp+68]
	mov eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+68], eax
294:
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, DWORD PTR [edi+68]
	sub eax, 1
	mov DWORD PTR [edi+68], eax
	jne 294b
	mov eax, 18
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
295:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 295b
	mov edi, DWORD PTR [esp+68]
	mov eax, 3
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
296:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 296b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 19
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
297:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 297b
	mov edi, DWORD PTR [esp+68]
	mov eax, 4
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
298:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 298b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 20
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
299:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 299b
	mov edi, DWORD PTR [esp+68]
	mov eax, 5
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2100:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2100b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 21
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2101:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2101b
	mov edi, DWORD PTR [esp+68]
	mov eax, 6
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2102:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2102b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 22
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2103:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2103b
	mov edi, DWORD PTR [esp+68]
	mov eax, 7
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2104:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2104b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 23
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2105:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2105b
	mov edi, DWORD PTR [esp+68]
	mov eax, 8
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2106:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2106b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 24
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2107:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2107b
	mov edi, DWORD PTR [esp+68]
	mov eax, 9
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2108:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2108b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 25
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2109:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2109b
	mov edi, DWORD PTR [esp+68]
	mov eax, 10
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2110:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2110b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 26
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2111:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2111b
	mov edi, DWORD PTR [esp+68]
	mov eax, 11
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2112:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2112b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 27
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2113:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2113b
	mov edi, DWORD PTR [esp+68]
	mov eax, 12
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2114:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2114b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 28
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2115:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2115b
	mov edi, DWORD PTR [esp+68]
	mov eax, 13
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2116:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2116b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 29
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2117:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2117b
	mov edi, DWORD PTR [esp+68]
	mov eax, 14
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2118:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2118b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 30
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2119:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2119b
	mov edi, DWORD PTR [esp+68]
	mov eax, 15
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2120:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2120b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 31
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2121:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2121b
	mov edi, DWORD PTR [esp+68]
	mov eax, 16
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2122:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2122b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 32
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2123:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2123b
	mov edi, DWORD PTR [esp+68]
	mov eax, 17
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebp, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2124:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2124b
	mov edi, DWORD PTR [esp+68]
	lea esp, [esp-36]
	mov edx, DWORD PTR [esp+44]
	add edx, 7
	and edx, -8
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+4], eax
	mov DWORD PTR [esp], edi
	mov eax, edx
	shr eax, 3
	mov DWORD PTR [esp+8], eax
	add edx, edx
	add edx, 32
	mov eax, 3336
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 3336
	add eax, edx
	mov DWORD PTR [esp+20], eax
	imul eax, edx, 8
	add eax, 3336
	mov DWORD PTR [esp+24], eax
	imul eax, edx, 5
	add eax, 3336
	mov DWORD PTR [esp+28], eax
	imul eax, edx, 7
	add eax, 3336
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 33
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	mul edx
	mov ecx, DWORD PTR [esp+56]
	add eax, ecx
	add eax, 24
	mov ebx, eax
	mov ecx, -1
	mov edx, DWORD PTR [esp+8]
	add edx, 7
	and edx, -8
	add edx, edx
	add edx, 32
	imul ebp, edx, 8
	add ebp, edi
	add ebp, 3336
	mov edi, DWORD PTR [esp+8]
	add edi, 7
	and edi, -8
2125:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebp]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebx], eax
	add ebp, 4
	add ebx, 4
	sub edi, 4
	jne 2125b
	mov edi, DWORD PTR [esp+68]
	mov eax, 1
	lea esp, [esp+76]
	mov ebx, DWORD PTR [edi+32]
	mov ebp, DWORD PTR [edi+36]
	mov esi, DWORD PTR [edi+40]
	mov edi, DWORD PTR [edi+44]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-252]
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
	mov DWORD PTR [esp+240], ecx
	mov DWORD PTR [esp+244], ecx
	mov DWORD PTR [esp+248], ecx
	lea esp, [esp+252]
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

vg_ffdh_generate_key_search_cached:
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [eax+32], esi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esi+80], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esi+84], eax
	mov eax, 0
	mov DWORD PTR [esi+60], eax
	mov DWORD PTR [esi+28], eax
20:
	mov eax, DWORD PTR [esi]
	test eax, eax
	je 21f
	mov eax, DWORD PTR [esi+8]
	test eax, eax
	je 23f
	mov eax, DWORD PTR [esi+56]
	mov ecx, DWORD PTR [esi+16]
	cmp eax, ecx
	jb 25f
	lea esp, [esp-52]
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esi+64]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esi+68]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esp+48], eax
	call {vg_ffdh_generate_key_cached}
	lea esp, [esp+52]
	mov edx, eax
	mov ecx, DWORD PTR [esi+16]
	mov eax, DWORD PTR [esi+52]
	add eax, ecx
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	sub eax, ecx
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+60]
	add eax, ecx
	mov DWORD PTR [esi+60], eax
	cmp edx, 1
	je 27f
	cmp edx, 2
	je 29f
	cmp edx, 3
	je 211f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+24], eax
	mov eax, 3
	mov DWORD PTR [esi+72], eax
	mov edx, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+16]
	mov eax, 0
213:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 213b
	mov edx, DWORD PTR [esi+40]
	mov ecx, DWORD PTR [esi+16]
	mov eax, 0
214:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 214b
	jmp 212f
211:
	mov eax, DWORD PTR [esi]
	sub eax, 1
	mov DWORD PTR [esi], eax
	mov eax, 128
	mov DWORD PTR [esi+8], eax
	mov eax, 4
	mov DWORD PTR [esi+72], eax
212:
	jmp 210f
29:
	mov eax, DWORD PTR [esi+8]
	sub eax, 1
	mov DWORD PTR [esi+8], eax
	mov eax, 4
	mov DWORD PTR [esi+72], eax
210:
	jmp 28f
27:
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+24], eax
	mov eax, 1
	mov DWORD PTR [esi+72], eax
28:
	jmp 26f
25:
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+24], eax
	mov eax, 0
	mov DWORD PTR [esi+72], eax
	mov edx, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+16]
	mov eax, 0
215:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 215b
	mov edx, DWORD PTR [esi+40]
	mov ecx, DWORD PTR [esi+16]
	mov eax, 0
216:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 216b
26:
	jmp 24f
23:
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+24], eax
	mov eax, 3
	mov DWORD PTR [esi+72], eax
	mov edx, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+16]
	mov eax, 0
217:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 217b
	mov edx, DWORD PTR [esi+40]
	mov ecx, DWORD PTR [esi+16]
	mov eax, 0
218:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 218b
24:
	jmp 22f
21:
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+24], eax
	mov eax, 3
	mov DWORD PTR [esi+72], eax
	mov edx, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+16]
	mov eax, 0
219:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 219b
	mov edx, DWORD PTR [esi+40]
	mov ecx, DWORD PTR [esi+16]
	mov eax, 0
220:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 220b
22:
	mov eax, DWORD PTR [esi+72]
	cmp eax, 4
	je 20b
	mov ecx, DWORD PTR [esi+76]
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov eax, DWORD PTR [esi+72]
	mov esi, DWORD PTR [esi+32]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-308]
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
	mov DWORD PTR [esp+304], ecx
	lea esp, [esp+308]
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

vg_ffdh_parameter_generation_init:
	mov edx, DWORD PTR [esp+8]
	cmp edx, 512
	jb 20f
	cmp edx, 8193
	jae 22f
	mov eax, DWORD PTR [esp+12]
	cmp eax, 2
	je 24f
	cmp eax, 5
	je 26f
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
	jmp 27f
26:
	mov eax, DWORD PTR [esp+8]
	mul eax
	mov edx, 64
	mul edx
	mov ecx, DWORD PTR [esp+4]
	mov DWORD PTR [ecx], eax
	mov DWORD PTR [ecx+4], edx
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	shr eax, 3
	mov DWORD PTR [ecx+8], eax
	mov edx, 32769
	mul edx
	mov DWORD PTR [ecx+16], eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	shr eax, 3
	mov edx, 512
	mul edx
	mov DWORD PTR [ecx+24], eax
	mov eax, 0
	mov DWORD PTR [ecx+12], eax
	mov DWORD PTR [ecx+20], eax
	mov DWORD PTR [ecx+28], eax
	mov eax, 1
27:
	jmp 25f
24:
	mov eax, DWORD PTR [esp+8]
	mul eax
	mov edx, 64
	mul edx
	mov ecx, DWORD PTR [esp+4]
	mov DWORD PTR [ecx], eax
	mov DWORD PTR [ecx+4], edx
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	shr eax, 3
	mov DWORD PTR [ecx+8], eax
	mov edx, 32769
	mul edx
	mov DWORD PTR [ecx+16], eax
	mov eax, DWORD PTR [esp+8]
	add eax, 7
	shr eax, 3
	mov edx, 512
	mul edx
	mov DWORD PTR [ecx+24], eax
	mov eax, 0
	mov DWORD PTR [ecx+12], eax
	mov DWORD PTR [ecx+20], eax
	mov DWORD PTR [ecx+28], eax
	mov eax, 1
25:
	jmp 23f
22:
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
23:
	jmp 21f
20:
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

vg_ffdh_generate_parameters:
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [eax+32], esi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+60], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+72], eax
	mov DWORD PTR [esi+12], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+28], eax
20:
	mov eax, DWORD PTR [esi]
	or eax, DWORD PTR [esi+4]
	test eax, eax
	je 21f
	mov eax, DWORD PTR [esi+56]
	mov ecx, DWORD PTR [esi+8]
	cmp eax, ecx
	jb 23f
	lea esp, [esp-36]
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esp+4], eax
	mov eax, esi
	add eax, 80
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esi+64]
	mov DWORD PTR [esp+32], eax
	call {vg_ffdh_parameter_candidate_sieved}
	lea esp, [esp+36]
	mov edx, eax
	mov ecx, DWORD PTR [esi+80]
	mov eax, DWORD PTR [esi+52]
	add eax, ecx
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	sub eax, ecx
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+72]
	add eax, ecx
	mov DWORD PTR [esi+72], eax
	cmp edx, 1
	je 25f
	cmp edx, 2
	je 27f
	mov eax, DWORD PTR [esi+56]
	mov ecx, DWORD PTR [esi+16]
	cmp eax, ecx
	jb 29f
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+24], eax
	mov eax, 3
	mov DWORD PTR [esi+68], eax
	mov edx, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+8]
	mov eax, 0
211:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 211b
	jmp 210f
29:
	mov eax, DWORD PTR [esi+56]
	mov ecx, DWORD PTR [esi+8]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	cmp eax, ecx
	sbb edx, edx
	xor ecx, eax
	and ecx, edx
	xor eax, ecx
	add eax, eax
	mov ecx, DWORD PTR [esi+16]
	cmp ecx, eax
	sbb edx, edx
	xor ecx, eax
	and ecx, edx
	xor eax, ecx
	mov DWORD PTR [esi+24], eax
	mov eax, 0
	mov DWORD PTR [esi+68], eax
	mov edx, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+8]
	mov eax, 0
212:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 212b
210:
	jmp 28f
27:
	mov eax, DWORD PTR [esi]
	sub eax, 1
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	sbb eax, 0
	mov DWORD PTR [esi+4], eax
	mov eax, 4
	mov DWORD PTR [esi+68], eax
28:
	jmp 26f
25:
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+24], eax
	mov eax, 1
	mov DWORD PTR [esi+68], eax
26:
	jmp 24f
23:
	mov eax, DWORD PTR [esi+56]
	mov ecx, DWORD PTR [esi+8]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	cmp eax, ecx
	sbb edx, edx
	xor ecx, eax
	and ecx, edx
	xor eax, ecx
	add eax, eax
	mov ecx, DWORD PTR [esi+16]
	cmp ecx, eax
	sbb edx, edx
	xor ecx, eax
	and ecx, edx
	xor eax, ecx
	mov DWORD PTR [esi+24], eax
	mov eax, 0
	mov DWORD PTR [esi+68], eax
	mov edx, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+8]
	mov eax, 0
213:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 213b
24:
	jmp 22f
21:
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+24], eax
	mov eax, 3
	mov DWORD PTR [esi+68], eax
	mov edx, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+8]
	mov eax, 0
214:
	mov BYTE PTR [edx], al
	add edx, 1
	sub ecx, 1
	jne 214b
22:
	mov eax, DWORD PTR [esi+68]
	cmp eax, 4
	je 20b
	mov ecx, DWORD PTR [esi+40]
	mov eax, DWORD PTR [esi+72]
	mov DWORD PTR [ecx], eax
	mov eax, 0
	mov DWORD PTR [ecx+4], eax
	mov eax, DWORD PTR [esi+68]
	mov esi, DWORD PTR [esi+32]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-292]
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
	mov DWORD PTR [esp+288], ecx
	lea esp, [esp+292]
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
