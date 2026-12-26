// The functions of `src/internal/vg_chacha20_xor_split_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_xor_split_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, r8
	shr rax, 10
	shl rax, 10
	mov r10, rdx
	shr r10, 6
	shl r10, 6
	mov r11, r8
	sub r11, rax
	cmp r11, 513
	jb 20f
	jmp 21f
20:
	cmp r10, rax
	cmovae r10, rax
21:
	mov QWORD PTR [r9], rbx
	mov rbx, r8
	mov r11, rdi
	mov rdi, rcx
	add rdi, r10
	add rsi, r10
	mov rcx, rdx
	sub rcx, r10
	mov rdx, r10
	cmp rcx, 128
	jb 22f
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 ZMMWORD PTR [rdi], zmm0
	mov r10d, 0
	sub r10, rdi
	and r10, 63
	mov r8, rcx
	sub r8, 128
	cmp r8, r10
	jb 24f
25:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+r10*1]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+r10*1+64]
	vmovdqu32 ZMMWORD PTR [rdi+r10*1], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+r10*1+64], zmm1
	add r10, 128
	cmp r8, r10
	jae 25b
24:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rcx*1-128]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1-64]
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-128], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-64], zmm1
	jmp 23f
22:
	cmp rcx, 64
	jb 26f
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1-64]
	vmovdqu32 ZMMWORD PTR [rdi], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-64], zmm1
	jmp 27f
26:
	cmp rcx, 32
	jb 28f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 29f
28:
	cmp rcx, 16
	jb 210f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 211f
210:
	cmp rcx, 8
	jb 212f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 213f
212:
	cmp rcx, 4
	jb 214f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 215f
214:
	mov r10d, 0
	cmp r10, rcx
	je 216f
217:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 217b
216:
215:
213:
211:
29:
27:
23:
	vzeroupper
	mov rax, QWORD PTR [r9]
	mov r8, rsi
	sub r8, rdx
	mov rsi, rdi
	sub rsi, rdx
	mov r10, rdx
	mov rdx, rbx
	mov rbx, rax
	mov rdi, r11
	mov rcx, r9
	mov rax, 0
	mov QWORD PTR [rcx+256], rax
	mov rax, 0
	mov QWORD PTR [rcx+264], rax
	mov rax, 1
	mov QWORD PTR [rcx+272], rax
	mov rax, 0
	mov QWORD PTR [rcx+280], rax
	mov rax, 2
	mov QWORD PTR [rcx+288], rax
	mov rax, 0
	mov QWORD PTR [rcx+296], rax
	mov rax, 3
	mov QWORD PTR [rcx+304], rax
	mov rax, 0
	mov QWORD PTR [rcx+312], rax
	mov rax, 4
	mov QWORD PTR [rcx+192], rax
	mov rax, 0
	mov QWORD PTR [rcx+200], rax
	mov rax, 5
	mov QWORD PTR [rcx+208], rax
	mov rax, 0
	mov QWORD PTR [rcx+216], rax
	mov rax, 6
	mov QWORD PTR [rcx+224], rax
	mov rax, 0
	mov QWORD PTR [rcx+232], rax
	mov rax, 7
	mov QWORD PTR [rcx+240], rax
	mov rax, 0
	mov QWORD PTR [rcx+248], rax
	movabs rax, 4294967296
	mov QWORD PTR [rcx+128], rax
	movabs rax, 12884901890
	mov QWORD PTR [rcx+136], rax
	movabs rax, 21474836484
	mov QWORD PTR [rcx+144], rax
	movabs rax, 30064771078
	mov QWORD PTR [rcx+152], rax
	movabs rax, 38654705672
	mov QWORD PTR [rcx+160], rax
	movabs rax, 47244640266
	mov QWORD PTR [rcx+168], rax
	movabs rax, 55834574860
	mov QWORD PTR [rcx+176], rax
	movabs rax, 64424509454
	mov QWORD PTR [rcx+184], rax
	cmp rdx, 1024
	jb 218f
219:
	vpbroadcastd zmm12, DWORD PTR [rdi+48]
	vpbroadcastd zmm13, DWORD PTR [rdi+52]
	vpbroadcastd zmm14, DWORD PTR [rdi+56]
	vpbroadcastd zmm15, DWORD PTR [rdi+60]
	vmovdqu32 zmm0, ZMMWORD PTR [rcx+128]
	vpaddd zmm12, zmm12, zmm0
	vpbroadcastd zmm0, DWORD PTR [rdi]
	vpbroadcastd zmm1, DWORD PTR [rdi+4]
	vpbroadcastd zmm2, DWORD PTR [rdi+8]
	vpbroadcastd zmm3, DWORD PTR [rdi+12]
	vpbroadcastd zmm4, DWORD PTR [rdi+16]
	vpbroadcastd zmm5, DWORD PTR [rdi+20]
	vpbroadcastd zmm6, DWORD PTR [rdi+24]
	vpbroadcastd zmm7, DWORD PTR [rdi+28]
	vpbroadcastd zmm8, DWORD PTR [rdi+32]
	vpbroadcastd zmm9, DWORD PTR [rdi+36]
	vpbroadcastd zmm10, DWORD PTR [rdi+40]
	vpbroadcastd zmm11, DWORD PTR [rdi+44]
	mov eax, 10
220:
	vpaddd zmm0, zmm0, zmm4
	vpxord zmm12, zmm12, zmm0
	vprold zmm12, zmm12, 16
	vpaddd zmm8, zmm8, zmm12
	vpxord zmm4, zmm4, zmm8
	vprold zmm4, zmm4, 12
	vpaddd zmm1, zmm1, zmm5
	vpxord zmm13, zmm13, zmm1
	vprold zmm13, zmm13, 16
	vpaddd zmm9, zmm9, zmm13
	vpxord zmm5, zmm5, zmm9
	vprold zmm5, zmm5, 12
	vpaddd zmm2, zmm2, zmm6
	vpxord zmm14, zmm14, zmm2
	vprold zmm14, zmm14, 16
	vpaddd zmm10, zmm10, zmm14
	vpxord zmm6, zmm6, zmm10
	vprold zmm6, zmm6, 12
	vpaddd zmm3, zmm3, zmm7
	vpxord zmm15, zmm15, zmm3
	vprold zmm15, zmm15, 16
	vpaddd zmm11, zmm11, zmm15
	vpxord zmm7, zmm7, zmm11
	vprold zmm7, zmm7, 12
	vpaddd zmm0, zmm0, zmm4
	vpxord zmm12, zmm12, zmm0
	vprold zmm12, zmm12, 8
	vpaddd zmm8, zmm8, zmm12
	vpxord zmm4, zmm4, zmm8
	vprold zmm4, zmm4, 7
	vpaddd zmm1, zmm1, zmm5
	vpxord zmm13, zmm13, zmm1
	vprold zmm13, zmm13, 8
	vpaddd zmm9, zmm9, zmm13
	vpxord zmm5, zmm5, zmm9
	vprold zmm5, zmm5, 7
	vpaddd zmm2, zmm2, zmm6
	vpxord zmm14, zmm14, zmm2
	vprold zmm14, zmm14, 8
	vpaddd zmm10, zmm10, zmm14
	vpxord zmm6, zmm6, zmm10
	vprold zmm6, zmm6, 7
	vpaddd zmm3, zmm3, zmm7
	vpxord zmm15, zmm15, zmm3
	vprold zmm15, zmm15, 8
	vpaddd zmm11, zmm11, zmm15
	vpxord zmm7, zmm7, zmm11
	vprold zmm7, zmm7, 7
	vpaddd zmm0, zmm0, zmm5
	vpxord zmm15, zmm15, zmm0
	vprold zmm15, zmm15, 16
	vpaddd zmm10, zmm10, zmm15
	vpxord zmm5, zmm5, zmm10
	vprold zmm5, zmm5, 12
	vpaddd zmm1, zmm1, zmm6
	vpxord zmm12, zmm12, zmm1
	vprold zmm12, zmm12, 16
	vpaddd zmm11, zmm11, zmm12
	vpxord zmm6, zmm6, zmm11
	vprold zmm6, zmm6, 12
	vpaddd zmm2, zmm2, zmm7
	vpxord zmm13, zmm13, zmm2
	vprold zmm13, zmm13, 16
	vpaddd zmm8, zmm8, zmm13
	vpxord zmm7, zmm7, zmm8
	vprold zmm7, zmm7, 12
	vpaddd zmm3, zmm3, zmm4
	vpxord zmm14, zmm14, zmm3
	vprold zmm14, zmm14, 16
	vpaddd zmm9, zmm9, zmm14
	vpxord zmm4, zmm4, zmm9
	vprold zmm4, zmm4, 12
	vpaddd zmm0, zmm0, zmm5
	vpxord zmm15, zmm15, zmm0
	vprold zmm15, zmm15, 8
	vpaddd zmm10, zmm10, zmm15
	vpxord zmm5, zmm5, zmm10
	vprold zmm5, zmm5, 7
	vpaddd zmm1, zmm1, zmm6
	vpxord zmm12, zmm12, zmm1
	vprold zmm12, zmm12, 8
	vpaddd zmm11, zmm11, zmm12
	vpxord zmm6, zmm6, zmm11
	vprold zmm6, zmm6, 7
	vpaddd zmm2, zmm2, zmm7
	vpxord zmm13, zmm13, zmm2
	vprold zmm13, zmm13, 8
	vpaddd zmm8, zmm8, zmm13
	vpxord zmm7, zmm7, zmm8
	vprold zmm7, zmm7, 7
	vpaddd zmm3, zmm3, zmm4
	vpxord zmm14, zmm14, zmm3
	vprold zmm14, zmm14, 8
	vpaddd zmm9, zmm9, zmm14
	vpxord zmm4, zmm4, zmm9
	vprold zmm4, zmm4, 7
	sub eax, 1
	jne 220b
	vmovdqu32 ZMMWORD PTR [rcx], zmm14
	vmovdqu32 ZMMWORD PTR [rcx+64], zmm15
	vpaddd zmm0, zmm0, DWORD PTR [rdi]{1to16}
	vpaddd zmm1, zmm1, DWORD PTR [rdi+4]{1to16}
	vpaddd zmm2, zmm2, DWORD PTR [rdi+8]{1to16}
	vpaddd zmm3, zmm3, DWORD PTR [rdi+12]{1to16}
	vpunpckldq zmm14, zmm0, zmm1
	vpunpckhdq zmm1, zmm0, zmm1
	vpunpckldq zmm15, zmm2, zmm3
	vpunpckhdq zmm3, zmm2, zmm3
	vpunpcklqdq zmm0, zmm14, zmm15
	vpunpckhqdq zmm14, zmm14, zmm15
	vpunpcklqdq zmm2, zmm1, zmm3
	vpunpckhqdq zmm3, zmm1, zmm3
	vpaddd zmm4, zmm4, DWORD PTR [rdi+16]{1to16}
	vpaddd zmm5, zmm5, DWORD PTR [rdi+20]{1to16}
	vpaddd zmm6, zmm6, DWORD PTR [rdi+24]{1to16}
	vpaddd zmm7, zmm7, DWORD PTR [rdi+28]{1to16}
	vpunpckldq zmm1, zmm4, zmm5
	vpunpckhdq zmm5, zmm4, zmm5
	vpunpckldq zmm15, zmm6, zmm7
	vpunpckhdq zmm7, zmm6, zmm7
	vpunpcklqdq zmm4, zmm1, zmm15
	vpunpckhqdq zmm1, zmm1, zmm15
	vpunpcklqdq zmm6, zmm5, zmm7
	vpunpckhqdq zmm7, zmm5, zmm7
	vpaddd zmm8, zmm8, DWORD PTR [rdi+32]{1to16}
	vpaddd zmm9, zmm9, DWORD PTR [rdi+36]{1to16}
	vpaddd zmm10, zmm10, DWORD PTR [rdi+40]{1to16}
	vpaddd zmm11, zmm11, DWORD PTR [rdi+44]{1to16}
	vpunpckldq zmm5, zmm8, zmm9
	vpunpckhdq zmm9, zmm8, zmm9
	vpunpckldq zmm15, zmm10, zmm11
	vpunpckhdq zmm11, zmm10, zmm11
	vpunpcklqdq zmm8, zmm5, zmm15
	vpunpckhqdq zmm5, zmm5, zmm15
	vpunpcklqdq zmm10, zmm9, zmm11
	vpunpckhqdq zmm11, zmm9, zmm11
	vmovdqu32 zmm9, ZMMWORD PTR [rcx]
	vmovdqu32 zmm15, ZMMWORD PTR [rcx+64]
	vmovdqu32 ZMMWORD PTR [rcx], zmm2
	vmovdqu32 ZMMWORD PTR [rcx+64], zmm3
	vpaddd zmm12, zmm12, DWORD PTR [rdi+48]{1to16}
	vpaddd zmm13, zmm13, DWORD PTR [rdi+52]{1to16}
	vpaddd zmm9, zmm9, DWORD PTR [rdi+56]{1to16}
	vpaddd zmm15, zmm15, DWORD PTR [rdi+60]{1to16}
	vmovdqu32 zmm3, ZMMWORD PTR [rcx+128]
	vpaddd zmm12, zmm12, zmm3
	vpunpckldq zmm2, zmm12, zmm13
	vpunpckhdq zmm13, zmm12, zmm13
	vpunpckldq zmm3, zmm9, zmm15
	vpunpckhdq zmm15, zmm9, zmm15
	vpunpcklqdq zmm12, zmm2, zmm3
	vpunpckhqdq zmm2, zmm2, zmm3
	vpunpcklqdq zmm9, zmm13, zmm15
	vpunpckhqdq zmm15, zmm13, zmm15
	vshufi32x4 zmm13, zmm0, zmm4, 68
	vshufi32x4 zmm0, zmm0, zmm4, 238
	vshufi32x4 zmm3, zmm8, zmm12, 68
	vshufi32x4 zmm8, zmm8, zmm12, 238
	vshufi32x4 zmm4, zmm13, zmm3, 136
	vshufi32x4 zmm12, zmm13, zmm3, 221
	vshufi32x4 zmm13, zmm0, zmm8, 136
	vshufi32x4 zmm3, zmm0, zmm8, 221
	cmp r10, 64
	jb 221f
	vmovdqu32 zmm0, ZMMWORD PTR [r8]
	vpxord zmm0, zmm0, zmm4
	vmovdqu32 ZMMWORD PTR [rsi], zmm0
	jmp 222f
221:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpxord zmm0, zmm0, zmm4
	vmovdqu32 ZMMWORD PTR [rsi], zmm0
222:
	cmp r10, 320
	jb 223f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+256]
	vpxord zmm0, zmm0, zmm12
	vmovdqu32 ZMMWORD PTR [rsi+256], zmm0
	jmp 224f
223:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+256]
	vpxord zmm0, zmm0, zmm12
	vmovdqu32 ZMMWORD PTR [rsi+256], zmm0
224:
	cmp r10, 576
	jb 225f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+512]
	vpxord zmm0, zmm0, zmm13
	vmovdqu32 ZMMWORD PTR [rsi+512], zmm0
	jmp 226f
225:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+512]
	vpxord zmm0, zmm0, zmm13
	vmovdqu32 ZMMWORD PTR [rsi+512], zmm0
226:
	cmp r10, 832
	jb 227f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+768]
	vpxord zmm0, zmm0, zmm3
	vmovdqu32 ZMMWORD PTR [rsi+768], zmm0
	jmp 228f
227:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+768]
	vpxord zmm0, zmm0, zmm3
	vmovdqu32 ZMMWORD PTR [rsi+768], zmm0
228:
	vshufi32x4 zmm13, zmm14, zmm1, 68
	vshufi32x4 zmm14, zmm14, zmm1, 238
	vshufi32x4 zmm3, zmm5, zmm2, 68
	vshufi32x4 zmm5, zmm5, zmm2, 238
	vshufi32x4 zmm1, zmm13, zmm3, 136
	vshufi32x4 zmm2, zmm13, zmm3, 221
	vshufi32x4 zmm13, zmm14, zmm5, 136
	vshufi32x4 zmm3, zmm14, zmm5, 221
	cmp r10, 128
	jb 229f
	vmovdqu32 zmm14, ZMMWORD PTR [r8+64]
	vpxord zmm14, zmm14, zmm1
	vmovdqu32 ZMMWORD PTR [rsi+64], zmm14
	jmp 230f
229:
	vmovdqu32 zmm14, ZMMWORD PTR [rsi+64]
	vpxord zmm14, zmm14, zmm1
	vmovdqu32 ZMMWORD PTR [rsi+64], zmm14
230:
	cmp r10, 384
	jb 231f
	vmovdqu32 zmm14, ZMMWORD PTR [r8+320]
	vpxord zmm14, zmm14, zmm2
	vmovdqu32 ZMMWORD PTR [rsi+320], zmm14
	jmp 232f
231:
	vmovdqu32 zmm14, ZMMWORD PTR [rsi+320]
	vpxord zmm14, zmm14, zmm2
	vmovdqu32 ZMMWORD PTR [rsi+320], zmm14
232:
	cmp r10, 640
	jb 233f
	vmovdqu32 zmm14, ZMMWORD PTR [r8+576]
	vpxord zmm14, zmm14, zmm13
	vmovdqu32 ZMMWORD PTR [rsi+576], zmm14
	jmp 234f
233:
	vmovdqu32 zmm14, ZMMWORD PTR [rsi+576]
	vpxord zmm14, zmm14, zmm13
	vmovdqu32 ZMMWORD PTR [rsi+576], zmm14
234:
	cmp r10, 896
	jb 235f
	vmovdqu32 zmm14, ZMMWORD PTR [r8+832]
	vpxord zmm14, zmm14, zmm3
	vmovdqu32 ZMMWORD PTR [rsi+832], zmm14
	jmp 236f
235:
	vmovdqu32 zmm14, ZMMWORD PTR [rsi+832]
	vpxord zmm14, zmm14, zmm3
	vmovdqu32 ZMMWORD PTR [rsi+832], zmm14
236:
	vmovdqu32 zmm0, ZMMWORD PTR [rcx]
	vshufi32x4 zmm13, zmm0, zmm6, 68
	vshufi32x4 zmm0, zmm0, zmm6, 238
	vshufi32x4 zmm3, zmm10, zmm9, 68
	vshufi32x4 zmm10, zmm10, zmm9, 238
	vshufi32x4 zmm6, zmm13, zmm3, 136
	vshufi32x4 zmm9, zmm13, zmm3, 221
	vshufi32x4 zmm13, zmm0, zmm10, 136
	vshufi32x4 zmm3, zmm0, zmm10, 221
	cmp r10, 192
	jb 237f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+128]
	vpxord zmm0, zmm0, zmm6
	vmovdqu32 ZMMWORD PTR [rsi+128], zmm0
	jmp 238f
237:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+128]
	vpxord zmm0, zmm0, zmm6
	vmovdqu32 ZMMWORD PTR [rsi+128], zmm0
238:
	cmp r10, 448
	jb 239f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+384]
	vpxord zmm0, zmm0, zmm9
	vmovdqu32 ZMMWORD PTR [rsi+384], zmm0
	jmp 240f
239:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+384]
	vpxord zmm0, zmm0, zmm9
	vmovdqu32 ZMMWORD PTR [rsi+384], zmm0
240:
	cmp r10, 704
	jb 241f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+640]
	vpxord zmm0, zmm0, zmm13
	vmovdqu32 ZMMWORD PTR [rsi+640], zmm0
	jmp 242f
241:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+640]
	vpxord zmm0, zmm0, zmm13
	vmovdqu32 ZMMWORD PTR [rsi+640], zmm0
242:
	cmp r10, 960
	jb 243f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+896]
	vpxord zmm0, zmm0, zmm3
	vmovdqu32 ZMMWORD PTR [rsi+896], zmm0
	jmp 244f
243:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+896]
	vpxord zmm0, zmm0, zmm3
	vmovdqu32 ZMMWORD PTR [rsi+896], zmm0
244:
	vmovdqu32 zmm0, ZMMWORD PTR [rcx+64]
	vshufi32x4 zmm13, zmm0, zmm7, 68
	vshufi32x4 zmm0, zmm0, zmm7, 238
	vshufi32x4 zmm3, zmm11, zmm15, 68
	vshufi32x4 zmm11, zmm11, zmm15, 238
	vshufi32x4 zmm7, zmm13, zmm3, 136
	vshufi32x4 zmm15, zmm13, zmm3, 221
	vshufi32x4 zmm13, zmm0, zmm11, 136
	vshufi32x4 zmm3, zmm0, zmm11, 221
	cmp r10, 256
	jb 245f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+192]
	vpxord zmm0, zmm0, zmm7
	vmovdqu32 ZMMWORD PTR [rsi+192], zmm0
	jmp 246f
245:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+192]
	vpxord zmm0, zmm0, zmm7
	vmovdqu32 ZMMWORD PTR [rsi+192], zmm0
246:
	cmp r10, 512
	jb 247f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+448]
	vpxord zmm0, zmm0, zmm15
	vmovdqu32 ZMMWORD PTR [rsi+448], zmm0
	jmp 248f
247:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+448]
	vpxord zmm0, zmm0, zmm15
	vmovdqu32 ZMMWORD PTR [rsi+448], zmm0
248:
	cmp r10, 768
	jb 249f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+704]
	vpxord zmm0, zmm0, zmm13
	vmovdqu32 ZMMWORD PTR [rsi+704], zmm0
	jmp 250f
249:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+704]
	vpxord zmm0, zmm0, zmm13
	vmovdqu32 ZMMWORD PTR [rsi+704], zmm0
250:
	cmp r10, 1024
	jb 251f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+960]
	vpxord zmm0, zmm0, zmm3
	vmovdqu32 ZMMWORD PTR [rsi+960], zmm0
	jmp 252f
251:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+960]
	vpxord zmm0, zmm0, zmm3
	vmovdqu32 ZMMWORD PTR [rsi+960], zmm0
252:
	add r8, 1024
	mov eax, 0
	sub r10, 1024
	cmovb r10, rax
	mov eax, DWORD PTR [rdi+48]
	add eax, 16
	mov DWORD PTR [rdi+48], eax
	add rsi, 1024
	sub rdx, 1024
	cmp rdx, 1024
	jae 219b
218:
	cmp rdx, 513
	jb 253f
	mov r9, rcx
	vpbroadcastd zmm12, DWORD PTR [rdi+48]
	vpbroadcastd zmm13, DWORD PTR [rdi+52]
	vpbroadcastd zmm14, DWORD PTR [rdi+56]
	vpbroadcastd zmm15, DWORD PTR [rdi+60]
	vmovdqu32 zmm0, ZMMWORD PTR [r9+128]
	vpaddd zmm12, zmm12, zmm0
	vpbroadcastd zmm0, DWORD PTR [rdi]
	vpbroadcastd zmm1, DWORD PTR [rdi+4]
	vpbroadcastd zmm2, DWORD PTR [rdi+8]
	vpbroadcastd zmm3, DWORD PTR [rdi+12]
	vpbroadcastd zmm4, DWORD PTR [rdi+16]
	vpbroadcastd zmm5, DWORD PTR [rdi+20]
	vpbroadcastd zmm6, DWORD PTR [rdi+24]
	vpbroadcastd zmm7, DWORD PTR [rdi+28]
	vpbroadcastd zmm8, DWORD PTR [rdi+32]
	vpbroadcastd zmm9, DWORD PTR [rdi+36]
	vpbroadcastd zmm10, DWORD PTR [rdi+40]
	vpbroadcastd zmm11, DWORD PTR [rdi+44]
	mov eax, 10
255:
	vpaddd zmm0, zmm0, zmm4
	vpxord zmm12, zmm12, zmm0
	vprold zmm12, zmm12, 16
	vpaddd zmm8, zmm8, zmm12
	vpxord zmm4, zmm4, zmm8
	vprold zmm4, zmm4, 12
	vpaddd zmm1, zmm1, zmm5
	vpxord zmm13, zmm13, zmm1
	vprold zmm13, zmm13, 16
	vpaddd zmm9, zmm9, zmm13
	vpxord zmm5, zmm5, zmm9
	vprold zmm5, zmm5, 12
	vpaddd zmm2, zmm2, zmm6
	vpxord zmm14, zmm14, zmm2
	vprold zmm14, zmm14, 16
	vpaddd zmm10, zmm10, zmm14
	vpxord zmm6, zmm6, zmm10
	vprold zmm6, zmm6, 12
	vpaddd zmm3, zmm3, zmm7
	vpxord zmm15, zmm15, zmm3
	vprold zmm15, zmm15, 16
	vpaddd zmm11, zmm11, zmm15
	vpxord zmm7, zmm7, zmm11
	vprold zmm7, zmm7, 12
	vpaddd zmm0, zmm0, zmm4
	vpxord zmm12, zmm12, zmm0
	vprold zmm12, zmm12, 8
	vpaddd zmm8, zmm8, zmm12
	vpxord zmm4, zmm4, zmm8
	vprold zmm4, zmm4, 7
	vpaddd zmm1, zmm1, zmm5
	vpxord zmm13, zmm13, zmm1
	vprold zmm13, zmm13, 8
	vpaddd zmm9, zmm9, zmm13
	vpxord zmm5, zmm5, zmm9
	vprold zmm5, zmm5, 7
	vpaddd zmm2, zmm2, zmm6
	vpxord zmm14, zmm14, zmm2
	vprold zmm14, zmm14, 8
	vpaddd zmm10, zmm10, zmm14
	vpxord zmm6, zmm6, zmm10
	vprold zmm6, zmm6, 7
	vpaddd zmm3, zmm3, zmm7
	vpxord zmm15, zmm15, zmm3
	vprold zmm15, zmm15, 8
	vpaddd zmm11, zmm11, zmm15
	vpxord zmm7, zmm7, zmm11
	vprold zmm7, zmm7, 7
	vpaddd zmm0, zmm0, zmm5
	vpxord zmm15, zmm15, zmm0
	vprold zmm15, zmm15, 16
	vpaddd zmm10, zmm10, zmm15
	vpxord zmm5, zmm5, zmm10
	vprold zmm5, zmm5, 12
	vpaddd zmm1, zmm1, zmm6
	vpxord zmm12, zmm12, zmm1
	vprold zmm12, zmm12, 16
	vpaddd zmm11, zmm11, zmm12
	vpxord zmm6, zmm6, zmm11
	vprold zmm6, zmm6, 12
	vpaddd zmm2, zmm2, zmm7
	vpxord zmm13, zmm13, zmm2
	vprold zmm13, zmm13, 16
	vpaddd zmm8, zmm8, zmm13
	vpxord zmm7, zmm7, zmm8
	vprold zmm7, zmm7, 12
	vpaddd zmm3, zmm3, zmm4
	vpxord zmm14, zmm14, zmm3
	vprold zmm14, zmm14, 16
	vpaddd zmm9, zmm9, zmm14
	vpxord zmm4, zmm4, zmm9
	vprold zmm4, zmm4, 12
	vpaddd zmm0, zmm0, zmm5
	vpxord zmm15, zmm15, zmm0
	vprold zmm15, zmm15, 8
	vpaddd zmm10, zmm10, zmm15
	vpxord zmm5, zmm5, zmm10
	vprold zmm5, zmm5, 7
	vpaddd zmm1, zmm1, zmm6
	vpxord zmm12, zmm12, zmm1
	vprold zmm12, zmm12, 8
	vpaddd zmm11, zmm11, zmm12
	vpxord zmm6, zmm6, zmm11
	vprold zmm6, zmm6, 7
	vpaddd zmm2, zmm2, zmm7
	vpxord zmm13, zmm13, zmm2
	vprold zmm13, zmm13, 8
	vpaddd zmm8, zmm8, zmm13
	vpxord zmm7, zmm7, zmm8
	vprold zmm7, zmm7, 7
	vpaddd zmm3, zmm3, zmm4
	vpxord zmm14, zmm14, zmm3
	vprold zmm14, zmm14, 8
	vpaddd zmm9, zmm9, zmm14
	vpxord zmm4, zmm4, zmm9
	vprold zmm4, zmm4, 7
	sub eax, 1
	jne 255b
	vmovdqu32 ZMMWORD PTR [r9], zmm14
	vmovdqu32 ZMMWORD PTR [r9+64], zmm15
	vpaddd zmm0, zmm0, DWORD PTR [rdi]{1to16}
	vpaddd zmm1, zmm1, DWORD PTR [rdi+4]{1to16}
	vpaddd zmm2, zmm2, DWORD PTR [rdi+8]{1to16}
	vpaddd zmm3, zmm3, DWORD PTR [rdi+12]{1to16}
	vpunpckldq zmm14, zmm0, zmm1
	vpunpckhdq zmm1, zmm0, zmm1
	vpunpckldq zmm15, zmm2, zmm3
	vpunpckhdq zmm3, zmm2, zmm3
	vpunpcklqdq zmm0, zmm14, zmm15
	vpunpckhqdq zmm14, zmm14, zmm15
	vpunpcklqdq zmm2, zmm1, zmm3
	vpunpckhqdq zmm3, zmm1, zmm3
	vpaddd zmm4, zmm4, DWORD PTR [rdi+16]{1to16}
	vpaddd zmm5, zmm5, DWORD PTR [rdi+20]{1to16}
	vpaddd zmm6, zmm6, DWORD PTR [rdi+24]{1to16}
	vpaddd zmm7, zmm7, DWORD PTR [rdi+28]{1to16}
	vpunpckldq zmm1, zmm4, zmm5
	vpunpckhdq zmm5, zmm4, zmm5
	vpunpckldq zmm15, zmm6, zmm7
	vpunpckhdq zmm7, zmm6, zmm7
	vpunpcklqdq zmm4, zmm1, zmm15
	vpunpckhqdq zmm1, zmm1, zmm15
	vpunpcklqdq zmm6, zmm5, zmm7
	vpunpckhqdq zmm7, zmm5, zmm7
	vpaddd zmm8, zmm8, DWORD PTR [rdi+32]{1to16}
	vpaddd zmm9, zmm9, DWORD PTR [rdi+36]{1to16}
	vpaddd zmm10, zmm10, DWORD PTR [rdi+40]{1to16}
	vpaddd zmm11, zmm11, DWORD PTR [rdi+44]{1to16}
	vpunpckldq zmm5, zmm8, zmm9
	vpunpckhdq zmm9, zmm8, zmm9
	vpunpckldq zmm15, zmm10, zmm11
	vpunpckhdq zmm11, zmm10, zmm11
	vpunpcklqdq zmm8, zmm5, zmm15
	vpunpckhqdq zmm5, zmm5, zmm15
	vpunpcklqdq zmm10, zmm9, zmm11
	vpunpckhqdq zmm11, zmm9, zmm11
	vmovdqu32 zmm9, ZMMWORD PTR [r9]
	vmovdqu32 zmm15, ZMMWORD PTR [r9+64]
	vmovdqu32 ZMMWORD PTR [r9], zmm2
	vmovdqu32 ZMMWORD PTR [r9+64], zmm3
	vpaddd zmm12, zmm12, DWORD PTR [rdi+48]{1to16}
	vpaddd zmm13, zmm13, DWORD PTR [rdi+52]{1to16}
	vpaddd zmm9, zmm9, DWORD PTR [rdi+56]{1to16}
	vpaddd zmm15, zmm15, DWORD PTR [rdi+60]{1to16}
	vmovdqu32 zmm3, ZMMWORD PTR [r9+128]
	vpaddd zmm12, zmm12, zmm3
	vpunpckldq zmm2, zmm12, zmm13
	vpunpckhdq zmm13, zmm12, zmm13
	vpunpckldq zmm3, zmm9, zmm15
	vpunpckhdq zmm15, zmm9, zmm15
	vpunpcklqdq zmm12, zmm2, zmm3
	vpunpckhqdq zmm2, zmm2, zmm3
	vpunpcklqdq zmm9, zmm13, zmm15
	vpunpckhqdq zmm15, zmm13, zmm15
	vshufi32x4 zmm13, zmm0, zmm4, 68
	vshufi32x4 zmm0, zmm0, zmm4, 238
	vshufi32x4 zmm3, zmm8, zmm12, 68
	vshufi32x4 zmm8, zmm8, zmm12, 238
	vshufi32x4 zmm4, zmm13, zmm3, 136
	vshufi32x4 zmm12, zmm13, zmm3, 221
	vshufi32x4 zmm13, zmm0, zmm8, 136
	vshufi32x4 zmm3, zmm0, zmm8, 221
	cmp r10, 64
	jb 256f
	vmovdqu32 zmm0, ZMMWORD PTR [r8]
	vpxord zmm0, zmm0, zmm4
	vmovdqu32 ZMMWORD PTR [rsi], zmm0
	jmp 257f
256:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpxord zmm0, zmm0, zmm4
	vmovdqu32 ZMMWORD PTR [rsi], zmm0
257:
	cmp r10, 320
	jb 258f
	vmovdqu32 zmm0, ZMMWORD PTR [r8+256]
	vpxord zmm0, zmm0, zmm12
	vmovdqu32 ZMMWORD PTR [rsi+256], zmm0
	jmp 259f
258:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+256]
	vpxord zmm0, zmm0, zmm12
	vmovdqu32 ZMMWORD PTR [rsi+256], zmm0
259:
	vshufi32x4 zmm0, zmm14, zmm1, 68
	vshufi32x4 zmm14, zmm14, zmm1, 238
	vshufi32x4 zmm8, zmm5, zmm2, 68
	vshufi32x4 zmm5, zmm5, zmm2, 238
	vshufi32x4 zmm1, zmm0, zmm8, 136
	vshufi32x4 zmm2, zmm0, zmm8, 221
	vshufi32x4 zmm0, zmm14, zmm5, 136
	vshufi32x4 zmm8, zmm14, zmm5, 221
	cmp r10, 128
	jb 260f
	vmovdqu32 zmm14, ZMMWORD PTR [r8+64]
	vpxord zmm14, zmm14, zmm1
	vmovdqu32 ZMMWORD PTR [rsi+64], zmm14
	jmp 261f
260:
	vmovdqu32 zmm14, ZMMWORD PTR [rsi+64]
	vpxord zmm14, zmm14, zmm1
	vmovdqu32 ZMMWORD PTR [rsi+64], zmm14
261:
	cmp r10, 384
	jb 262f
	vmovdqu32 zmm14, ZMMWORD PTR [r8+320]
	vpxord zmm14, zmm14, zmm2
	vmovdqu32 ZMMWORD PTR [rsi+320], zmm14
	jmp 263f
262:
	vmovdqu32 zmm14, ZMMWORD PTR [rsi+320]
	vpxord zmm14, zmm14, zmm2
	vmovdqu32 ZMMWORD PTR [rsi+320], zmm14
263:
	vmovdqu32 zmm4, ZMMWORD PTR [r9]
	vshufi32x4 zmm12, zmm4, zmm6, 68
	vshufi32x4 zmm4, zmm4, zmm6, 238
	vshufi32x4 zmm14, zmm10, zmm9, 68
	vshufi32x4 zmm10, zmm10, zmm9, 238
	vshufi32x4 zmm6, zmm12, zmm14, 136
	vshufi32x4 zmm9, zmm12, zmm14, 221
	vshufi32x4 zmm12, zmm4, zmm10, 136
	vshufi32x4 zmm14, zmm4, zmm10, 221
	cmp r10, 192
	jb 264f
	vmovdqu32 zmm4, ZMMWORD PTR [r8+128]
	vpxord zmm4, zmm4, zmm6
	vmovdqu32 ZMMWORD PTR [rsi+128], zmm4
	jmp 265f
264:
	vmovdqu32 zmm4, ZMMWORD PTR [rsi+128]
	vpxord zmm4, zmm4, zmm6
	vmovdqu32 ZMMWORD PTR [rsi+128], zmm4
265:
	cmp r10, 448
	jb 266f
	vmovdqu32 zmm4, ZMMWORD PTR [r8+384]
	vpxord zmm4, zmm4, zmm9
	vmovdqu32 ZMMWORD PTR [rsi+384], zmm4
	jmp 267f
266:
	vmovdqu32 zmm4, ZMMWORD PTR [rsi+384]
	vpxord zmm4, zmm4, zmm9
	vmovdqu32 ZMMWORD PTR [rsi+384], zmm4
267:
	vmovdqu32 zmm4, ZMMWORD PTR [r9+64]
	vshufi32x4 zmm5, zmm4, zmm7, 68
	vshufi32x4 zmm4, zmm4, zmm7, 238
	vshufi32x4 zmm1, zmm11, zmm15, 68
	vshufi32x4 zmm11, zmm11, zmm15, 238
	vshufi32x4 zmm7, zmm5, zmm1, 136
	vshufi32x4 zmm15, zmm5, zmm1, 221
	vshufi32x4 zmm5, zmm4, zmm11, 136
	vshufi32x4 zmm1, zmm4, zmm11, 221
	cmp r10, 256
	jb 268f
	vmovdqu32 zmm4, ZMMWORD PTR [r8+192]
	vpxord zmm4, zmm4, zmm7
	vmovdqu32 ZMMWORD PTR [rsi+192], zmm4
	jmp 269f
268:
	vmovdqu32 zmm4, ZMMWORD PTR [rsi+192]
	vpxord zmm4, zmm4, zmm7
	vmovdqu32 ZMMWORD PTR [rsi+192], zmm4
269:
	cmp r10, 512
	jb 270f
	vmovdqu32 zmm4, ZMMWORD PTR [r8+448]
	vpxord zmm4, zmm4, zmm15
	vmovdqu32 ZMMWORD PTR [rsi+448], zmm4
	jmp 271f
270:
	vmovdqu32 zmm4, ZMMWORD PTR [rsi+448]
	vpxord zmm4, zmm4, zmm15
	vmovdqu32 ZMMWORD PTR [rsi+448], zmm4
271:
	add rsi, 512
	sub rdx, 512
	add r8, 512
	mov eax, 0
	sub r10, 512
	cmovb r10, rax
	cmp rdx, 512
	jb 272f
	cmp r10, 512
	jb 274f
	vmovdqu32 zmm2, ZMMWORD PTR [r8+448]
	vpxord zmm2, zmm2, zmm1
	vmovdqu32 ZMMWORD PTR [rsi+448], zmm2
	jmp 275f
274:
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+448]
	vpxord zmm2, zmm2, zmm1
	vmovdqu32 ZMMWORD PTR [rsi+448], zmm2
275:
	jmp 273f
272:
	vmovdqu32 ZMMWORD PTR [r9], zmm1
273:
	cmp rdx, 448
	jb 276f
	cmp r10, 448
	jb 278f
	vmovdqu32 zmm2, ZMMWORD PTR [r8+384]
	vpxord zmm2, zmm2, zmm14
	vmovdqu32 ZMMWORD PTR [rsi+384], zmm2
	jmp 279f
278:
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+384]
	vpxord zmm2, zmm2, zmm14
	vmovdqu32 ZMMWORD PTR [rsi+384], zmm2
279:
	jmp 277f
276:
	vmovdqu32 ZMMWORD PTR [r9], zmm14
277:
	cmp rdx, 384
	jb 280f
	cmp r10, 384
	jb 282f
	vmovdqu32 zmm2, ZMMWORD PTR [r8+320]
	vpxord zmm2, zmm2, zmm8
	vmovdqu32 ZMMWORD PTR [rsi+320], zmm2
	jmp 283f
282:
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+320]
	vpxord zmm2, zmm2, zmm8
	vmovdqu32 ZMMWORD PTR [rsi+320], zmm2
283:
	jmp 281f
280:
	vmovdqu32 ZMMWORD PTR [r9], zmm8
281:
	cmp rdx, 320
	jb 284f
	cmp r10, 320
	jb 286f
	vmovdqu32 zmm2, ZMMWORD PTR [r8+256]
	vpxord zmm2, zmm2, zmm3
	vmovdqu32 ZMMWORD PTR [rsi+256], zmm2
	jmp 287f
286:
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+256]
	vpxord zmm2, zmm2, zmm3
	vmovdqu32 ZMMWORD PTR [rsi+256], zmm2
287:
	jmp 285f
284:
	vmovdqu32 ZMMWORD PTR [r9], zmm3
285:
	cmp rdx, 256
	jb 288f
	cmp r10, 256
	jb 290f
	vmovdqu32 zmm2, ZMMWORD PTR [r8+192]
	vpxord zmm2, zmm2, zmm5
	vmovdqu32 ZMMWORD PTR [rsi+192], zmm2
	jmp 291f
290:
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+192]
	vpxord zmm2, zmm2, zmm5
	vmovdqu32 ZMMWORD PTR [rsi+192], zmm2
291:
	jmp 289f
288:
	vmovdqu32 ZMMWORD PTR [r9], zmm5
289:
	cmp rdx, 192
	jb 292f
	cmp r10, 192
	jb 294f
	vmovdqu32 zmm2, ZMMWORD PTR [r8+128]
	vpxord zmm2, zmm2, zmm12
	vmovdqu32 ZMMWORD PTR [rsi+128], zmm2
	jmp 295f
294:
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+128]
	vpxord zmm2, zmm2, zmm12
	vmovdqu32 ZMMWORD PTR [rsi+128], zmm2
295:
	jmp 293f
292:
	vmovdqu32 ZMMWORD PTR [r9], zmm12
293:
	cmp rdx, 128
	jb 296f
	cmp r10, 128
	jb 298f
	vmovdqu32 zmm2, ZMMWORD PTR [r8+64]
	vpxord zmm2, zmm2, zmm0
	vmovdqu32 ZMMWORD PTR [rsi+64], zmm2
	jmp 299f
298:
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+64]
	vpxord zmm2, zmm2, zmm0
	vmovdqu32 ZMMWORD PTR [rsi+64], zmm2
299:
	jmp 297f
296:
	vmovdqu32 ZMMWORD PTR [r9], zmm0
297:
	cmp rdx, 64
	jb 2100f
	cmp r10, 64
	jb 2102f
	vmovdqu32 zmm2, ZMMWORD PTR [r8]
	vpxord zmm2, zmm2, zmm13
	vmovdqu32 ZMMWORD PTR [rsi], zmm2
	jmp 2103f
2102:
	vmovdqu32 zmm2, ZMMWORD PTR [rsi]
	vpxord zmm2, zmm2, zmm13
	vmovdqu32 ZMMWORD PTR [rsi], zmm2
2103:
	jmp 2101f
2100:
	vmovdqu32 ZMMWORD PTR [r9], zmm13
2101:
	mov rax, rdx
	shr rax, 6
	shl rax, 6
	add rsi, rax
	sub rdx, rax
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 2104f
2105:
	mov r8, QWORD PTR [rsi+rcx*1]
	xor r8, QWORD PTR [r9+rcx*1]
	mov QWORD PTR [rsi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 2105b
2104:
	cmp rcx, rdx
	je 2106f
2107:
	movzx eax, BYTE PTR [rsi+rcx*1]
	movzx r8d, BYTE PTR [r9+rcx*1]
	xor rax, r8
	mov BYTE PTR [rsi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 2107b
2106:
	vzeroupper
	mov rsi, r9
	jmp 254f
253:
	mov r8, rsi
	call {vg_chacha20_xor_avx512}
254:
	ret
	.cfi_endproc
	.p2align 6
