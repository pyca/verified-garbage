// The functions of `src/internal/vg_ffdh_generate_key_precompute_body_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_key_precompute_body_adx:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r9], rbx
	mov QWORD PTR [r9+8], rbp
	mov QWORD PTR [r9+16], r12
	mov QWORD PTR [r9+24], r13
	mov QWORD PTR [r9+32], r14
	mov QWORD PTR [r9+40], r15
	mov QWORD PTR [r9+208], rdi
	mov QWORD PTR [r9+128], rcx
	mov QWORD PTR [r9+136], r8
	mov rdi, rdx
	mov rax, QWORD PTR [r9+136]
	cmp rax, 256
	mov edx, 1
	je 20f
	jmp 21f
20:
	lea rsi, {VG_FFDH_VETTED_GROUPS_X64}
	add rsi, 8
	mov rcx, QWORD PTR [r9+128]
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 22f
24:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 24b
	jmp 23f
22:
25:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 25b
23:
21:
	test rdx, rdx
	je 26f
	mov rax, QWORD PTR [r9+136]
	cmp rax, 256
	mov edx, 1
	je 28f
	jmp 29f
28:
	lea rsi, {VG_FFDH_VETTED_GROUPS_X64}
	add rsi, 784
	mov rcx, QWORD PTR [r9+128]
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 210f
212:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 212b
	jmp 211f
210:
213:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 213b
211:
29:
	test rdx, rdx
	je 214f
	mov rax, QWORD PTR [r9+136]
	cmp rax, 384
	mov edx, 1
	je 216f
	jmp 217f
216:
	lea rsi, {VG_FFDH_VETTED_GROUPS_X64}
	add rsi, 1560
	mov rcx, QWORD PTR [r9+128]
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 218f
220:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 220b
	jmp 219f
218:
221:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 221b
219:
217:
	test rdx, rdx
	je 222f
	mov rax, QWORD PTR [r9+136]
	cmp rax, 384
	mov edx, 1
	je 224f
	jmp 225f
224:
	lea rsi, {VG_FFDH_VETTED_GROUPS_X64}
	add rsi, 2720
	mov rcx, QWORD PTR [r9+128]
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 226f
228:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 228b
	jmp 227f
226:
229:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 229b
227:
225:
	test rdx, rdx
	je 230f
	mov rax, QWORD PTR [r9+136]
	cmp rax, 512
	mov edx, 1
	je 232f
	jmp 233f
232:
	lea rsi, {VG_FFDH_VETTED_GROUPS_X64}
	add rsi, 3880
	mov rcx, QWORD PTR [r9+128]
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 234f
236:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 236b
	jmp 235f
234:
237:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 237b
235:
233:
	test rdx, rdx
	je 238f
	mov rax, QWORD PTR [r9+136]
	cmp rax, 512
	mov edx, 1
	je 240f
	jmp 241f
240:
	lea rsi, {VG_FFDH_VETTED_GROUPS_X64}
	add rsi, 5424
	mov rcx, QWORD PTR [r9+128]
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 242f
244:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 244b
	jmp 243f
242:
245:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 245b
243:
241:
	test rdx, rdx
	je 246f
	mov rax, QWORD PTR [r9+136]
	cmp rax, 768
	mov edx, 1
	je 248f
	jmp 249f
248:
	lea rsi, {VG_FFDH_VETTED_GROUPS_X64}
	add rsi, 6968
	mov rcx, QWORD PTR [r9+128]
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 250f
252:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 252b
	jmp 251f
250:
253:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 253b
251:
249:
	test rdx, rdx
	je 254f
	mov rax, QWORD PTR [r9+136]
	cmp rax, 768
	mov edx, 1
	je 256f
	jmp 257f
256:
	lea rsi, {VG_FFDH_VETTED_GROUPS_X64}
	add rsi, 9280
	mov rcx, QWORD PTR [r9+128]
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 258f
260:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 260b
	jmp 259f
258:
261:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 261b
259:
257:
	test rdx, rdx
	je 262f
	mov rax, QWORD PTR [r9+136]
	cmp rax, 1024
	mov edx, 1
	je 264f
	jmp 265f
264:
	lea rsi, {VG_FFDH_VETTED_GROUPS_X64}
	add rsi, 11592
	mov rcx, QWORD PTR [r9+128]
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 266f
268:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 268b
	jmp 267f
266:
269:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 269b
267:
265:
	test rdx, rdx
	je 270f
	mov rax, QWORD PTR [r9+136]
	cmp rax, 1024
	mov edx, 1
	je 272f
	jmp 273f
272:
	lea rsi, {VG_FFDH_VETTED_GROUPS_X64}
	add rsi, 14672
	mov rcx, QWORD PTR [r9+128]
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 274f
276:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 276b
	jmp 275f
274:
277:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 277b
275:
273:
	test rdx, rdx
	je 278f
	xor eax, eax
	jmp 279f
278:
	mov eax, 400
279:
	jmp 271f
270:
	mov eax, 400
271:
	jmp 263f
262:
	mov eax, 375
263:
	jmp 255f
254:
	mov eax, 375
255:
	jmp 247f
246:
	mov eax, 325
247:
	jmp 239f
238:
	mov eax, 325
239:
	jmp 231f
230:
	mov eax, 275
231:
	jmp 223f
222:
	mov eax, 275
223:
	jmp 215f
214:
	mov eax, 225
215:
	jmp 27f
26:
	mov eax, 225
27:
	mov QWORD PTR [r9+152], rax
	mov rcx, QWORD PTR [r9+128]
	mov QWORD PTR [r9+128], rdi
	mov QWORD PTR [r9+136], rcx
	mov QWORD PTR [r9+144], r8
	mov rdi, r9
	mov rdx, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov rax, rdx
	add rax, rcx
	mov QWORD PTR [rdi+216], rax
	add rax, rcx
	mov QWORD PTR [rdi+224], rax
	movzx eax, BYTE PTR [rdx]
	cmp rax, 1
	sbb r8, r8
	movzx eax, BYTE PTR [rdx+rcx*1-1]
	and rax, 1
	cmp rax, 1
	sbb rsi, rsi
	or r8, rsi
	mov rsi, rcx
	sub rsi, 64
	ror rsi, 56
	movzx eax, BYTE PTR [rdx]
	add rsi, rax
	cmp rsi, 128
	sbb rsi, rsi
	or r8, rsi
	test r8, r8
	jne 280f
	mov rax, QWORD PTR [rdi+136]
	sub rax, QWORD PTR [rdi+144]
	sub rax, QWORD PTR [rdi+144]
	je 282f
	mov rsi, QWORD PTR [rdi+224]
	mov rcx, QWORD PTR [rdi+144]
284:
	movzx eax, BYTE PTR [rsi]
	cmp rax, 1
	sbb r8, r8
	mov rdx, rcx
	cmp rdx, 2
	sbb rdx, rdx
	xor rdx, -1
	and r8, rdx
	and r8, 1
	add rsi, r8
	sub rcx, r8
	test r8, r8
	jne 284b
	mov QWORD PTR [rdi+184], rsi
	mov QWORD PTR [rdi+192], rcx
	movzx eax, BYTE PTR [rsi]
	jmp 283f
282:
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
285:
	movzx eax, BYTE PTR [rsi]
	cmp rax, 1
	sbb r8, r8
	mov rdx, rcx
	cmp rdx, 2
	sbb rdx, rdx
	xor rdx, -1
	and r8, rdx
	and r8, 1
	add rsi, r8
	sub rcx, r8
	test r8, r8
	jne 285b
	mov QWORD PTR [rdi+184], rsi
	mov QWORD PTR [rdi+192], rcx
	movzx eax, BYTE PTR [rsi]
283:
	xor ecx, ecx
286:
	shr rax, 1
	add rcx, 1
	test rax, rax
	jne 286b
	mov rsi, QWORD PTR [rdi+208]
	mov rax, QWORD PTR [rdi+192]
	shl rax, 3
	sub rax, 8
	add rax, rcx
	mov rdx, QWORD PTR [rdi+152]
	test rdx, rdx
	cmove rdx, rax
	cmp rdx, rax
	cmovb rax, rdx
	mov QWORD PTR [rdi+168], rax
	mov rcx, rax
	add rcx, 7
	shr rcx, 3
	mov rdx, rax
	add rdx, 4
	imul rdx, rdx, 52429
	shr rdx, 18
	mov QWORD PTR [rdi+176], rdx
	mov QWORD PTR [rsi], rax
	mov QWORD PTR [rsi+8], rcx
	mov QWORD PTR [rsi+16], rdx
	mov rcx, QWORD PTR [rdi+144]
	mov r12, rcx
	add r12, 7
	shr r12, 3
	mov QWORD PTR [rdi+48], r12
	mov rax, r12
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rdx, rdi
	add rdx, 256
	mov QWORD PTR [rdi+64], rdx
	add rdx, rax
	mov QWORD PTR [rdi+72], rdx
	add rdx, rax
	mov QWORD PTR [rdi+80], rdx
	add rdx, rax
	mov QWORD PTR [rdi+88], rdx
	add rdx, rax
	mov QWORD PTR [rdi+96], rdx
	add rdx, rax
	mov QWORD PTR [rdi+104], rdx
	add rdx, rax
	mov QWORD PTR [rdi+112], rdx
	add rdx, rax
	mov QWORD PTR [rdi+120], rdx
	add rdx, rax
	mov rsi, QWORD PTR [rdi+136]
	mov rbx, QWORD PTR [rdi+64]
	mov rdx, rdi
	mov rax, QWORD PTR [rdx+120]
	mov rdx, QWORD PTR [rdx+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+232], rax
	mov r12, QWORD PTR [rdi+144]
	add r12, 7
	shr r12, 3
	cmp r12, 2
	jb 287f
	jmp 288f
287:
	mov r12d, 2
288:
	mov rsi, rdi
	mov rdi, rax
	mov QWORD PTR [rdi+128], rsi
	mov QWORD PTR [rdi+48], r12
	mov rax, r12
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rdx, rdi
	add rdx, 256
	mov QWORD PTR [rdi+64], rdx
	add rdx, rax
	mov QWORD PTR [rdi+72], rdx
	add rdx, rax
	mov QWORD PTR [rdi+80], rdx
	add rdx, rax
	mov QWORD PTR [rdi+88], rdx
	add rdx, rax
	mov QWORD PTR [rdi+96], rdx
	add rdx, rax
	mov QWORD PTR [rdi+104], rdx
	add rdx, rax
	mov QWORD PTR [rdi+112], rdx
	add rdx, rax
	mov QWORD PTR [rdi+120], rdx
	add rdx, rax
	mov rdi, rsi
	mov rdi, QWORD PTR [rdi+232]
	mov r8, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
289:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 289b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+128]
	mov rcx, QWORD PTR [rax+144]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
290:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 291f
	jmp 292f
291:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
292:
	test rdx, rdx
	jne 290b
	mov rbx, QWORD PTR [rdi+64]
	mov rbx, QWORD PTR [rbx]
	mov rcx, rbx
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	xor r15d, r15d
	sub r15, rcx
	mov QWORD PTR [rdi+56], r15
	mov r12, QWORD PTR [rdi+48]
	mov edx, 1
	xor ecx, ecx
	mov r8, QWORD PTR [rdi+120]
	xor eax, eax
	xor r14d, r14d
293:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 293b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov r12, QWORD PTR [rdi+48]
	mov r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 294f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 296f
297:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 297b
296:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
298:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 298b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
299:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 299b
	jmp 295f
294:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor r15d, r15d
	xor r14d, r14d
2100:
	xor eax, eax
	add r15, r15
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2100b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
2101:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 2101b
295:
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+208]
	mov QWORD PTR [rdi+136], rdx
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+176]
	mov QWORD PTR [rdi+144], rdx
	mov eax, 0
	mov r12, QWORD PTR [rdi+48]
	mov rbx, rax
	imul rbx, r12
	shl rbx, 3
	add rbx, QWORD PTR [rdi+136]
	add rbx, 24
	mov rsi, QWORD PTR [rdi+64]
	xor r14d, r14d
2102:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2102b
	mov eax, 1
	mov r12, QWORD PTR [rdi+48]
	mov rbx, rax
	imul rbx, r12
	shl rbx, 3
	add rbx, QWORD PTR [rdi+136]
	add rbx, 24
	mov rsi, QWORD PTR [rdi+96]
	xor r14d, r14d
2103:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2103b
	mov edx, 6
	mov ecx, 4
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov eax, 2
	mov r12, QWORD PTR [rdi+48]
	mov rbx, rax
	imul rbx, r12
	shl rbx, 3
	add rbx, QWORD PTR [rdi+136]
	add rbx, 24
	mov rsi, QWORD PTR [rdi+112]
	xor r14d, r14d
2104:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2104b
	mov r8, QWORD PTR [rdi+72]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
2105:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2105b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+216]
	mov rcx, QWORD PTR [rax+144]
	mov rbx, QWORD PTR [rdi+72]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
2106:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 2107f
	jmp 2108f
2107:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
2108:
	test rdx, rdx
	jne 2106b
	mov edx, 5
	mov ecx, 1
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov eax, 3
	mov r12, QWORD PTR [rdi+48]
	mov rbx, rax
	imul rbx, r12
	shl rbx, 3
	add rbx, QWORD PTR [rdi+136]
	add rbx, 24
	mov rsi, QWORD PTR [rdi+104]
	xor r14d, r14d
2109:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2109b
	mov eax, 3
	mov r12, QWORD PTR [rdi+48]
	mov rbx, rax
	imul rbx, r12
	shl rbx, 3
	add rbx, QWORD PTR [rdi+136]
	add rbx, 24
	mov rsi, rbx
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
2110:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2110b
	mov eax, 2
	mov QWORD PTR [rdi+152], rax
2111:
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [rdi+168], rax
2112:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+168]
	sub rax, 1
	mov QWORD PTR [rdi+168], rax
	jne 2112b
	mov rax, QWORD PTR [rdi+152]
	add rax, 2
	mov r12, QWORD PTR [rdi+48]
	mov rbx, rax
	imul rbx, r12
	shl rbx, 3
	add rbx, QWORD PTR [rdi+136]
	add rbx, 24
	mov rsi, QWORD PTR [rdi+112]
	xor r14d, r14d
2113:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2113b
	mov eax, 1
	mov QWORD PTR [rdi+160], rax
2114:
	mov rax, QWORD PTR [rdi+160]
	add rax, 2
	mov r12, QWORD PTR [rdi+48]
	mov rbx, rax
	imul rbx, r12
	shl rbx, 3
	add rbx, QWORD PTR [rdi+136]
	add rbx, 24
	mov rsi, rbx
	mov rbx, QWORD PTR [rdi+72]
	xor r14d, r14d
2115:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2115b
	mov edx, 1
	mov ecx, 1
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+160]
	add rax, QWORD PTR [rdi+152]
	add rax, 2
	mov r12, QWORD PTR [rdi+48]
	mov rbx, rax
	imul rbx, r12
	shl rbx, 3
	add rbx, QWORD PTR [rdi+136]
	add rbx, 24
	mov rsi, QWORD PTR [rdi+72]
	xor r14d, r14d
2116:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2116b
	mov rax, QWORD PTR [rdi+160]
	add rax, 1
	mov QWORD PTR [rdi+160], rax
	cmp rax, QWORD PTR [rdi+152]
	jne 2114b
	mov rax, QWORD PTR [rdi+152]
	add rax, rax
	mov QWORD PTR [rdi+152], rax
	cmp rax, 32
	jne 2111b
	mov rdi, QWORD PTR [rdi+128]
	mov eax, 1
	jmp 281f
280:
	mov eax, 0
281:
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.cfi_endproc
	.p2align 6
