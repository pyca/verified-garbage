// The functions of `src/internal/vg_aes_gcm_stream_encrypt_prepared_body_vaes_vpclmul_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_stream_encrypt_prepared_body_vaes_vpclmul_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rdi+1024]
	cmp rax, 48
	jae 20f
	sub rsp, 2584
	.cfi_def_cfa_offset 2592
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+2592]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rax+128], rbx
	mov QWORD PTR [rax+144], r12
	mov QWORD PTR [rax+152], r13
	mov QWORD PTR [rax+160], r14
	mov QWORD PTR [rax+168], r15
	mov r15, rax
	mov r14, rdx
	mov r13, rdi
	mov QWORD PTR [r15+176], rsi
	mov QWORD PTR [r15+184], rcx
	mov QWORD PTR [r15+192], r8
	mov QWORD PTR [r15+200], r9
	mov rbx, QWORD PTR [rsp+8]
	mov QWORD PTR [r15+208], rbx
	mov r12, r9
	and r8, 15
	test rbx, rbx
	je 22f
	mov rax, QWORD PTR [r15+192]
	test rax, rax
	je 23f
	jmp 24f
23:
	mov r8, QWORD PTR [r15+184]
	and r8, 15
	test r8, r8
	je 25f
	xor eax, eax
	mov QWORD PTR [r15+96], rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r15
	add rdi, 96
	mov rsi, r14
	add rsi, 32
	mov rcx, r8
	xor r10d, r10d
26:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 26b
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r15
	add rdx, 96
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_vpclmul}
25:
24:
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
	mov ecx, 256
	cmp rbx, rcx
	jb 27f
	mov QWORD PTR [r15+216], rbx
	test r8, r8
	je 28f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 210f
	jmp 211f
210:
	mov rcx, rbx
211:
	jmp 29f
28:
	xor ecx, ecx
29:
	mov QWORD PTR [r15+208], rcx
	mov rbx, rcx
	test r8, r8
	je 212f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 213f
	jmp 214f
213:
	mov rcx, rbx
214:
	mov rdi, r12
	mov rsi, r14
	add rsi, r8
	add rsi, 64
	xor r10d, r10d
215:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
	add r12, rcx
	sub rbx, rcx
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 216f
	jmp 217f
216:
	mov rcx, rbx
217:
	mov rdi, r14
	add rdi, r8
	add rdi, 32
	mov rsi, r12
	xor r10d, r10d
218:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 218b
	add r12, rcx
	sub rbx, rcx
	add r8, rcx
	cmp r8, 16
	je 219f
	jmp 220f
219:
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r14
	add rdx, 32
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_vpclmul}
220:
212:
	mov rax, QWORD PTR [r15+208]
	mov rcx, QWORD PTR [r15+200]
	add rcx, rax
	mov QWORD PTR [r15+200], rcx
	mov rcx, QWORD PTR [r15+192]
	add rcx, rax
	mov QWORD PTR [r15+192], rcx
	mov rcx, QWORD PTR [r15+216]
	sub rcx, rax
	mov QWORD PTR [r15+208], rcx
	mov rax, QWORD PTR [r15+208]
	shr rax, 4
	test rax, rax
	je 221f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov rcx, r14
	add rcx, 16
	mov r8, QWORD PTR [r15+200]
	mov r9, rax
	mov rax, r15
	add rax, 448
	push rax
	.cfi_def_cfa_offset 2600
	call {vg_aes_gcm_encrypt_blocks_vaes_vpclmul_avx512}
	pop rax
	.cfi_def_cfa_offset 2592
	mov rax, QWORD PTR [r15+208]
	mov rcx, rax
	and rcx, 15
	mov QWORD PTR [r15+208], rcx
	sub rax, rcx
	mov rcx, QWORD PTR [r15+200]
	add rcx, rax
	mov QWORD PTR [r15+200], rcx
	mov rcx, QWORD PTR [r15+192]
	add rcx, rax
	mov QWORD PTR [r15+192], rcx
221:
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
27:
	test rbx, rbx
	je 222f
	test r8, r8
	je 223f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 224f
	jmp 225f
224:
	mov rcx, rbx
225:
	mov rdi, r12
	mov rsi, r14
	add rsi, r8
	add rsi, 64
	xor r10d, r10d
226:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 226b
	add r12, rcx
	sub rbx, rcx
223:
	mov rcx, r12
	mov r8, rbx
	shr r8, 4
	mov rax, rbx
	and rbx, 15
	sub rax, rbx
	add r12, rax
	test r8, r8
	je 227f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov r9, r15
	add r9, 512
	call {vg_aes_ctr32_vaes}
227:
	test rbx, rbx
	je 228f
	xor eax, eax
	mov QWORD PTR [r14+64], rax
	mov QWORD PTR [r14+72], rax
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov rcx, r14
	add rcx, 64
	mov r8d, 1
	mov r9, r15
	add r9, 512
	call {vg_aes_ctr32_vaes}
	mov rdi, r12
	mov rsi, r14
	add rsi, 64
	mov rcx, rbx
	xor r10d, r10d
229:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 229b
228:
222:
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
	test rbx, rbx
	je 230f
	test r8, r8
	je 231f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 232f
	jmp 233f
232:
	mov rcx, rbx
233:
	mov rdi, r14
	add rdi, r8
	add rdi, 32
	mov rsi, r12
	xor r10d, r10d
234:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 234b
	add r12, rcx
	sub rbx, rcx
	add r8, rcx
	cmp r8, 16
	je 235f
	jmp 236f
235:
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r14
	add rdx, 32
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_vpclmul}
236:
231:
	mov rdx, r12
	mov rcx, rbx
	shr rcx, 4
	mov rax, rbx
	and rbx, 15
	sub rax, rbx
	add r12, rax
	test rcx, rcx
	je 237f
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov r8, r15
	add r8, 512
	call {vg_ghash_vpclmul}
237:
	mov rcx, rbx
	test rcx, rcx
	je 238f
	mov rdi, r14
	add rdi, 32
	mov rsi, r12
	xor r10d, r10d
239:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 239b
238:
230:
22:
	mov rbx, QWORD PTR [r15+128]
	mov r12, QWORD PTR [r15+144]
	mov r13, QWORD PTR [r15+152]
	mov r14, QWORD PTR [r15+160]
	mov r15, QWORD PTR [r15+168]
	add rsp, 2584
	.cfi_def_cfa_offset 8
21:
	ret
20:
	sub rsp, 2584
	.cfi_def_cfa_offset 2592
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+2592]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rax+128], rbx
	mov QWORD PTR [rax+144], r12
	mov QWORD PTR [rax+152], r13
	mov QWORD PTR [rax+160], r14
	mov QWORD PTR [rax+168], r15
	mov r15, rax
	mov r14, rdx
	mov r13, rdi
	mov QWORD PTR [r15+176], rsi
	mov QWORD PTR [r15+184], rcx
	mov QWORD PTR [r15+192], r8
	mov QWORD PTR [r15+200], r9
	mov rbx, QWORD PTR [rsp+8]
	mov QWORD PTR [r15+208], rbx
	mov r12, r9
	and r8, 15
	test rbx, rbx
	je 240f
	mov rax, QWORD PTR [r15+192]
	test rax, rax
	je 241f
	jmp 242f
241:
	mov r8, QWORD PTR [r15+184]
	and r8, 15
	test r8, r8
	je 243f
	xor eax, eax
	mov QWORD PTR [r15+96], rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r15
	add rdi, 96
	mov rsi, r14
	add rsi, 32
	mov rcx, r8
	xor r10d, r10d
244:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 244b
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r15
	add rdx, 96
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_vpclmul}
243:
242:
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
	mov ecx, 256
	cmp rbx, rcx
	jb 245f
	mov QWORD PTR [r15+216], rbx
	test r8, r8
	je 246f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 248f
	jmp 249f
248:
	mov rcx, rbx
249:
	jmp 247f
246:
	xor ecx, ecx
247:
	mov QWORD PTR [r15+208], rcx
	mov rbx, rcx
	test r8, r8
	je 250f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 251f
	jmp 252f
251:
	mov rcx, rbx
252:
	mov rdi, r12
	mov rsi, r14
	add rsi, r8
	add rsi, 64
	xor r10d, r10d
253:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 253b
	add r12, rcx
	sub rbx, rcx
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 254f
	jmp 255f
254:
	mov rcx, rbx
255:
	mov rdi, r14
	add rdi, r8
	add rdi, 32
	mov rsi, r12
	xor r10d, r10d
256:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 256b
	add r12, rcx
	sub rbx, rcx
	add r8, rcx
	cmp r8, 16
	je 257f
	jmp 258f
257:
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r14
	add rdx, 32
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_vpclmul}
258:
250:
	mov rax, QWORD PTR [r15+208]
	mov rcx, QWORD PTR [r15+200]
	add rcx, rax
	mov QWORD PTR [r15+200], rcx
	mov rcx, QWORD PTR [r15+192]
	add rcx, rax
	mov QWORD PTR [r15+192], rcx
	mov rcx, QWORD PTR [r15+216]
	sub rcx, rax
	mov QWORD PTR [r15+208], rcx
	mov rax, QWORD PTR [r15+208]
	shr rax, 4
	test rax, rax
	je 259f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov rcx, r14
	add rcx, 16
	mov r8, QWORD PTR [r15+200]
	mov r9, rax
	mov rax, r15
	add rax, 448
	mov r10, r8
	push rax
	.cfi_def_cfa_offset 2600
	call {vg_aes_gcm_seal_blocks_prepared_vaes_vpclmul_avx512}
	pop rax
	.cfi_def_cfa_offset 2592
	mov rax, QWORD PTR [r15+208]
	mov rcx, rax
	and rcx, 15
	mov QWORD PTR [r15+208], rcx
	sub rax, rcx
	mov rcx, QWORD PTR [r15+200]
	add rcx, rax
	mov QWORD PTR [r15+200], rcx
	mov rcx, QWORD PTR [r15+192]
	add rcx, rax
	mov QWORD PTR [r15+192], rcx
259:
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
245:
	test rbx, rbx
	je 260f
	test r8, r8
	je 261f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 262f
	jmp 263f
262:
	mov rcx, rbx
263:
	mov rdi, r12
	mov rsi, r14
	add rsi, r8
	add rsi, 64
	xor r10d, r10d
264:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 264b
	add r12, rcx
	sub rbx, rcx
261:
	mov rcx, r12
	mov r8, rbx
	shr r8, 4
	mov rax, rbx
	and rbx, 15
	sub rax, rbx
	add r12, rax
	test r8, r8
	je 265f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov r9, r15
	add r9, 512
	call {vg_aes_ctr32_vaes}
265:
	test rbx, rbx
	je 266f
	xor eax, eax
	mov QWORD PTR [r14+64], rax
	mov QWORD PTR [r14+72], rax
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov rcx, r14
	add rcx, 64
	mov r8d, 1
	mov r9, r15
	add r9, 512
	call {vg_aes_ctr32_vaes}
	mov rdi, r12
	mov rsi, r14
	add rsi, 64
	mov rcx, rbx
	xor r10d, r10d
267:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 267b
266:
260:
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [r15+192]
	and r8, 15
	test rbx, rbx
	je 268f
	test r8, r8
	je 269f
	mov ecx, 16
	sub rcx, r8
	cmp rbx, rcx
	jb 270f
	jmp 271f
270:
	mov rcx, rbx
271:
	mov rdi, r14
	add rdi, r8
	add rdi, 32
	mov rsi, r12
	xor r10d, r10d
272:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 272b
	add r12, rcx
	sub rbx, rcx
	add r8, rcx
	cmp r8, 16
	je 273f
	jmp 274f
273:
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r14
	add rdx, 32
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_vpclmul}
274:
269:
	mov rdx, r12
	mov rcx, rbx
	shr rcx, 4
	mov rax, rbx
	and rbx, 15
	sub rax, rbx
	add r12, rax
	test rcx, rcx
	je 275f
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov r8, r15
	add r8, 512
	call {vg_ghash_vpclmul}
275:
	mov rcx, rbx
	test rcx, rcx
	je 276f
	mov rdi, r14
	add rdi, 32
	mov rsi, r12
	xor r10d, r10d
277:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 277b
276:
268:
240:
	mov rbx, QWORD PTR [r15+128]
	mov r12, QWORD PTR [r15+144]
	mov r13, QWORD PTR [r15+152]
	mov r14, QWORD PTR [r15+160]
	mov r15, QWORD PTR [r15+168]
	add rsp, 2584
	.cfi_def_cfa_offset 8
	jmp 21b
	.cfi_endproc
	.p2align 6
