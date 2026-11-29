// The functions of `src/internal/vg_chacha20_poly1305_seal_split_avx512vl.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_seal_split_avx512vl:
	lea rsp, [rsp-1736]
	mov rax, QWORD PTR [rsp+1744]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rax], rdi
	mov QWORD PTR [rax+8], rsi
	mov QWORD PTR [rax+16], rcx
	mov QWORD PTR [rax+24], r8
	mov r10, QWORD PTR [rsp+16]
	mov rcx, r10
	and rcx, 1023
	add rcx, 63
	and rcx, -64
	mov edi, 0
	cmp rcx, 961
	cmovae rcx, rdi
	cmp r10, 961
	cmovb rcx, r10
	cmp r9, rcx
	cmovb rcx, r9
	mov rsi, r8
	mov rdi, QWORD PTR [rsp+8]
	cmp rcx, 128
	jb 20f
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 ZMMWORD PTR [rdi], zmm0
	mov r10d, 0
	sub r10, rdi
	and r10, 63
	mov r8, rcx
	sub r8, 128
	cmp r8, r10
	jb 22f
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+r10*1]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+r10*1+64]
	vmovdqu32 ZMMWORD PTR [rdi+r10*1], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+r10*1+64], zmm1
	add r10, 128
	cmp r8, r10
	jae 23b
22:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rcx*1-128]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1-64]
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-128], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-64], zmm1
	jmp 21f
20:
	cmp rcx, 64
	jb 24f
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1-64]
	vmovdqu32 ZMMWORD PTR [rdi], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-64], zmm1
	jmp 25f
24:
	cmp rcx, 32
	jb 26f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 27f
26:
	cmp rcx, 16
	jb 28f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 29f
28:
	cmp rcx, 8
	jb 210f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 211f
210:
	cmp rcx, 4
	jb 212f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 213f
212:
	mov r10d, 0
	cmp r10, rcx
	je 214f
215:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
214:
213:
211:
29:
27:
25:
21:
	vzeroupper
	mov rax, QWORD PTR [rsp+32]
	mov rdi, QWORD PTR [rax]
	mov rsi, QWORD PTR [rax+8]
	mov rcx, QWORD PTR [rax+16]
	mov r8, QWORD PTR [rax+24]
	mov r10, QWORD PTR [rsp+32]
	mov r11, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+8]
	push r9
	push r8
	push r10
	push r11
	push rax
	mov r8, rax
	mov r9, QWORD PTR [rsp+56]
	mov rax, QWORD PTR [rsp+16]
	mov r11, QWORD PTR [rsp+8]
	mov QWORD PTR [rax], rbx
	mov QWORD PTR [rax+8], rbp
	mov QWORD PTR [rax+16], r13
	mov QWORD PTR [rax+24], r14
	mov QWORD PTR [rax+32], r15
	mov QWORD PTR [rax+40], r12
	mov r15, rax
	mov r12, r11
	mov rbx, rdx
	mov rbp, rcx
	mov r14, r8
	mov r13, r9
	movabs rax, 3684054920433006693
	mov QWORD PTR [r15+64], rax
	movabs rax, 7719281312240119090
	mov QWORD PTR [r15+72], rax
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r15+80], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r15+88], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r15+96], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r15+104], rax
	mov eax, DWORD PTR [rsi]
	shl rax, 32
	mov QWORD PTR [r15+112], rax
	mov rax, QWORD PTR [rsi+4]
	mov QWORD PTR [r15+120], rax
	movabs rax, 3684054920433006693
	mov QWORD PTR [r15+608], rax
	movabs rax, 7719281312240119090
	mov QWORD PTR [r15+616], rax
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r15+624], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r15+632], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r15+640], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r15+648], rax
	mov eax, DWORD PTR [rsi]
	shl rax, 32
	mov QWORD PTR [r15+656], rax
	mov rax, QWORD PTR [rsi+4]
	mov QWORD PTR [r15+664], rax
	mov edx, 0
	cmp r13, 961
	jb 216f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 218f
	mov edx, 0
218:
	jmp 217f
216:
	mov rdx, r13
217:
	add rdx, 64
	vpxord zmm0, zmm0, zmm0
	mov ecx, 0
219:
	vmovdqu32 ZMMWORD PTR [r15+rcx*1+672], zmm0
	add rcx, 64
	cmp rcx, rdx
	jb 219b
	vzeroupper
	mov rdi, r15
	add rdi, 608
	mov rsi, r15
	add rsi, 672
	mov rcx, r15
	add rcx, 128
	mov r8, rsi
	call {vg_chacha20_xor_avx512vl}
	mov r15, rsi
	sub r15, 128
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 672
	call {vg_poly1305_init_core}
	mov r15, rdi
	sub r15, 448
	mov rdi, r15
	add rdi, 448
	mov rsi, rbx
	mov rdx, rbp
	shr rdx, 4
	je 220f
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
220:
	mov rdx, rbp
	and rdx, 15
	jne 221f
	je 223f
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	add rax, 1
	add rax, 1
223:
222:
	mov QWORD PTR [r15+592], rbp
	mov QWORD PTR [r15+600], r13
	cmp r13, 961
	jb 230f
	mov edx, 0
	cmp r13, 961
	jb 232f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 234f
	mov edx, 0
234:
	jmp 233f
232:
	mov rdx, r13
233:
	test rdx, rdx
	je 235f
	mov rsi, r15
	add rsi, 736
	mov ecx, 0
	mov rax, rdx
	shr rax, 6
	je 236f
237:
	vmovdqu32 zmm0, ZMMWORD PTR [r14+rcx*1]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1]
	vpxord zmm0, zmm0, zmm1
	vmovdqu32 ZMMWORD PTR [r14+rcx*1], zmm0
	add rcx, 64
	sub rax, 1
	jne 237b
236:
	mov rdi, r14
	add rdi, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 238f
239:
	mov r8, QWORD PTR [rdi+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 239b
238:
	cmp rcx, rdx
	je 240f
241:
	movzx eax, BYTE PTR [rdi+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 241b
240:
235:
	mov edx, 0
	cmp r13, 961
	jb 242f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 244f
	mov edx, 0
244:
	jmp 243f
242:
	mov rdx, r13
243:
	mov rax, rdx
	shr rax, 6
	add rax, 1
	mov DWORD PTR [r15+112], eax
	mov rsi, r14
	add rsi, rdx
	mov rax, r13
	sub rax, rdx
	mov rdx, rax
	mov rdi, r15
	add rdi, 64
	mov rcx, r15
	add rcx, 128
	mov r8, rdx
	mov r9, rcx
	mov rcx, rsi
	mov rax, rsi
	sub rax, r14
	mov rdx, QWORD PTR [rsp+32]
	cmp rdx, rax
	cmovb rax, rdx
	mov rsi, QWORD PTR [rsp+24]
	add rsi, rax
	sub rdx, rax
	call {vg_chacha20_xor_split_avx512}
	mov rsi, r15
	add rsi, 128
	jmp 231f
230:
	mov rsi, r15
	add rsi, 736
	mov rdx, r13
	mov ecx, 0
	mov rax, rdx
	shr rax, 6
	je 245f
246:
	vmovdqu32 zmm0, ZMMWORD PTR [r14+rcx*1]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1]
	vpxord zmm0, zmm0, zmm1
	vmovdqu32 ZMMWORD PTR [r14+rcx*1], zmm0
	add rcx, 64
	sub rax, 1
	jne 246b
245:
	mov rdi, r14
	add rdi, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 247f
248:
	mov r8, QWORD PTR [rdi+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 248b
247:
	cmp rcx, rdx
	je 249f
250:
	movzx eax, BYTE PTR [rdi+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 250b
249:
	mov rsi, r15
	add rsi, 128
231:
	mov r15, rsi
	sub r15, 128
	mov edx, 0
	cmp r13, 961
	jb 251f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 253f
	mov edx, 0
253:
	jmp 252f
251:
	mov rdx, r13
252:
	add rdx, 64
	vpxord zmm0, zmm0, zmm0
	mov ecx, 0
254:
	vmovdqu32 ZMMWORD PTR [r15+rcx*1+672], zmm0
	add rcx, 64
	cmp rcx, rdx
	jb 254b
	vzeroupper
	mov rdi, r15
	add rdi, 448
	mov rsi, r14
	mov rdx, r13
	shr rdx, 4
	je 255f
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
255:
	mov rdx, r13
	and rdx, 15
	jne 256f
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 592
	mov edx, 1
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
257:
	mov rdi, r15
	add rdi, 448
	mov esi, 0
	mov rdx, r12
	call {vg_poly1305_finalize_scratch}
	mov r15, rdi
	sub r15, 448
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r13, QWORD PTR [r15+16]
	mov r14, QWORD PTR [r15+24]
	mov r12, QWORD PTR [r15+40]
	mov r15, QWORD PTR [r15+32]
	pop rax
	pop rax
	pop rax
	pop rax
	pop rax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	lea rsp, [rsp+1736]
	ret
221:
	jne 224f
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov eax, 0
	add rax, 1
224:
	mov rsi, rbp
	sub rsi, rdx
	add rsi, rbx
	xor r9d, r9d
	cmp rdx, 8
	jb 225f
	mov rax, QWORD PTR [rsi]
	add rsi, 8
	sub rdx, 8
	je 227f
228:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 228b
227:
	jmp 226f
225:
229:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 229b
	mov rax, r9
	xor r9d, r9d
226:
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 576
	mov QWORD PTR [rsi], rax
	mov QWORD PTR [rsi+8], r9
	mov edx, 1
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
	jmp 222b
256:
	mov rsi, r13
	sub rsi, rdx
	add rsi, r14
	xor r9d, r9d
	cmp rdx, 8
	jb 258f
	mov rax, QWORD PTR [rsi]
	add rsi, 8
	sub rdx, 8
	je 260f
261:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 261b
260:
	jmp 259f
258:
262:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 262b
	mov rax, r9
	xor r9d, r9d
259:
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 576
	mov QWORD PTR [rsi], rax
	mov QWORD PTR [rsi+8], r9
	mov edx, 2
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
	jmp 257b
	.p2align 6
