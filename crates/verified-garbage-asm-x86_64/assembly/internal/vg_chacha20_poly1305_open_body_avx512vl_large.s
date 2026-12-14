// The functions of `src/internal/vg_chacha20_poly1305_open_body_avx512vl_large.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_open_body_avx512vl_large:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov rax, QWORD PTR [rsp+16]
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
	jb 20f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 22f
	mov edx, 0
22:
	jmp 21f
20:
	mov rdx, r13
21:
	add rdx, 64
	vpxord zmm0, zmm0, zmm0
	mov ecx, 0
23:
	vmovdqu32 ZMMWORD PTR [r15+rcx*1+672], zmm0
	add rcx, 64
	cmp rcx, rdx
	jb 23b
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
	je 24f
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
24:
	mov rdx, rbp
	and rdx, 15
	jne 25f
	je 27f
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
27:
26:
	mov QWORD PTR [r15+592], rbp
	mov QWORD PTR [r15+600], r13
	mov rdi, r15
	add rdi, 448
	mov rsi, r12
	mov rdx, r13
	shr rdx, 4
	je 214f
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
214:
	mov rdx, r13
	and rdx, 15
	jne 215f
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 592
	mov edx, 1
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
216:
	cmp r13, 961
	jb 222f
	mov edx, 0
	cmp r13, 961
	jb 224f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 226f
	mov edx, 0
226:
	jmp 225f
224:
	mov rdx, r13
225:
	test rdx, rdx
	je 227f
	mov rsi, r15
	add rsi, 736
	mov r10, r12
	mov ecx, 0
	mov rax, rdx
	shr rax, 6
	je 228f
229:
	vmovdqu32 zmm0, ZMMWORD PTR [r10+rcx*1]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1]
	vpxord zmm0, zmm0, zmm1
	vmovdqu32 ZMMWORD PTR [r14+rcx*1], zmm0
	add rcx, 64
	sub rax, 1
	jne 229b
228:
	mov rdi, r14
	add rdi, rcx
	add r10, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 230f
231:
	mov r8, QWORD PTR [r10+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 231b
230:
	cmp rcx, rdx
	je 232f
233:
	movzx eax, BYTE PTR [r10+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 233b
232:
227:
	mov edx, 0
	cmp r13, 961
	jb 234f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 236f
	mov edx, 0
236:
	jmp 235f
234:
	mov rdx, r13
235:
	mov rax, rdx
	shr rax, 6
	add rax, 1
	mov DWORD PTR [r15+112], eax
	mov rsi, r12
	add rsi, rdx
	mov rax, r13
	sub rax, rdx
	mov rdx, rax
	mov rdi, r15
	add rdi, 64
	mov rcx, r15
	add rcx, 128
	mov r11, r14
	sub r11, r12
	mov r8, r11
	add r8, rsi
	call {vg_chacha20_xor_avx512vl}
	jmp 223f
222:
	mov rsi, r15
	add rsi, 736
	mov rdx, r13
	mov r10, r12
	mov ecx, 0
	mov rax, rdx
	shr rax, 6
	je 237f
238:
	vmovdqu32 zmm0, ZMMWORD PTR [r10+rcx*1]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1]
	vpxord zmm0, zmm0, zmm1
	vmovdqu32 ZMMWORD PTR [r14+rcx*1], zmm0
	add rcx, 64
	sub rax, 1
	jne 238b
237:
	mov rdi, r14
	add rdi, rcx
	add r10, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 239f
240:
	mov r8, QWORD PTR [r10+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 240b
239:
	cmp rcx, rdx
	je 241f
242:
	movzx eax, BYTE PTR [r10+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 242b
241:
	mov rsi, r15
	add rsi, 128
223:
	mov r15, rsi
	sub r15, 128
	mov edx, 0
	cmp r13, 961
	jb 243f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 245f
	mov edx, 0
245:
	jmp 244f
243:
	mov rdx, r13
244:
	add rdx, 64
	vpxord zmm0, zmm0, zmm0
	mov ecx, 0
246:
	vmovdqu32 ZMMWORD PTR [r15+rcx*1+672], zmm0
	add rcx, 64
	cmp rcx, rdx
	jb 246b
	vzeroupper
	mov rdi, r15
	add rdi, 448
	mov esi, 0
	mov rdx, r15
	add rdx, 48
	call {vg_poly1305_finalize_scratch}
	mov r12, QWORD PTR [rsp+8]
	mov rax, QWORD PTR [rcx]
	xor rax, QWORD PTR [r12]
	mov rdx, QWORD PTR [rcx+8]
	xor rdx, QWORD PTR [r12+8]
	or rax, rdx
	cmp rax, 1
	mov eax, 0
	adc eax, 0
	cmp eax, 0
	je 247f
	jmp 248f
247:
	mov rdx, r14
	mov rcx, r13
	cmp rcx, 0
	je 249f
250:
	mov BYTE PTR [rdx], al
	add rdx, 1
	sub rcx, 1
	jne 250b
249:
248:
	mov r15, rdi
	sub r15, 448
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r13, QWORD PTR [r15+16]
	mov r14, QWORD PTR [r15+24]
	mov r12, QWORD PTR [r15+40]
	mov r15, QWORD PTR [r15+32]
	ret
25:
	.cfi_def_cfa_offset 8
	jne 28f
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov eax, 0
	add rax, 1
28:
	mov rsi, rbp
	sub rsi, rdx
	add rsi, rbx
	xor r9d, r9d
	cmp rdx, 8
	jb 29f
	mov rax, QWORD PTR [rsi]
	add rsi, 8
	sub rdx, 8
	je 211f
212:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 212b
211:
	jmp 210f
29:
213:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 213b
	mov rax, r9
	xor r9d, r9d
210:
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
	jmp 26b
215:
	.cfi_def_cfa_offset 8
	mov rsi, r13
	sub rsi, rdx
	add rsi, r12
	xor r9d, r9d
	cmp rdx, 8
	jb 217f
	mov rax, QWORD PTR [rsi]
	add rsi, 8
	sub rdx, 8
	je 219f
220:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 220b
219:
	jmp 218f
217:
221:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 221b
	mov rax, r9
	xor r9d, r9d
218:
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
	jmp 216b
	.cfi_endproc
	.p2align 6
