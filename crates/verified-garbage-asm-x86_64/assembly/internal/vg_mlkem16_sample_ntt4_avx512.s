// The functions of `src/internal/vg_mlkem16_sample_ntt4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_sample_ntt4_avx512:
	mov QWORD PTR [rdx+4384], rbx
	mov QWORD PTR [rdx+4392], rbp
	mov QWORD PTR [rdx+4400], r12
	mov QWORD PTR [rdx+4408], r13
	mov QWORD PTR [rdx+4416], r14
	mov rbx, rdx
	mov r12, rdi
	mov r13, rsi
	mov r14d, 1
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1600], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1632], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1664], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1696], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1728], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1760], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1792], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1824], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1856], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1888], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1920], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1952], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+1984], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2016], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2048], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2080], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2112], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2144], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2176], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2208], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2240], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2272], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2304], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+2336], ymm0
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx], ymm0
	vmovdqu YMMWORD PTR [rbx+32], ymm0
	vmovdqu YMMWORD PTR [rbx+64], ymm0
	vmovdqu YMMWORD PTR [rbx+96], ymm0
	vmovdqu YMMWORD PTR [rbx+128], ymm0
	vmovdqu YMMWORD PTR [rbx+160], ymm0
	vmovdqu YMMWORD PTR [rbx+192], ymm0
	vmovdqu YMMWORD PTR [rbx+224], ymm0
	vmovdqu YMMWORD PTR [rbx+256], ymm0
	vmovdqu YMMWORD PTR [rbx+288], ymm0
	vmovdqu YMMWORD PTR [rbx+320], ymm0
	vmovdqu YMMWORD PTR [rbx+352], ymm0
	vmovdqu YMMWORD PTR [rbx+384], ymm0
	vmovdqu YMMWORD PTR [rbx+416], ymm0
	vmovdqu YMMWORD PTR [rbx+448], ymm0
	vmovdqu YMMWORD PTR [rbx+480], ymm0
	vmovdqu YMMWORD PTR [rbx+512], ymm0
	vmovdqu YMMWORD PTR [rbx+544], ymm0
	vmovdqu YMMWORD PTR [rbx+576], ymm0
	vmovdqu YMMWORD PTR [rbx+608], ymm0
	vmovdqu YMMWORD PTR [rbx+640], ymm0
	vmovdqu YMMWORD PTR [rbx+672], ymm0
	vmovdqu YMMWORD PTR [rbx+704], ymm0
	vmovdqu YMMWORD PTR [rbx+736], ymm0
	vmovdqu YMMWORD PTR [rbx+768], ymm0
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [rbx], rax
	mov rax, QWORD PTR [r12+8]
	mov QWORD PTR [rbx+32], rax
	mov rax, QWORD PTR [r12+16]
	mov QWORD PTR [rbx+64], rax
	mov rax, QWORD PTR [r12+24]
	mov QWORD PTR [rbx+96], rax
	movzx eax, BYTE PTR [r12+32]
	mov BYTE PTR [rbx+128], al
	movzx eax, BYTE PTR [r12+33]
	mov BYTE PTR [rbx+129], al
	mov rax, QWORD PTR [r12+34]
	mov QWORD PTR [rbx+8], rax
	mov rax, QWORD PTR [r12+42]
	mov QWORD PTR [rbx+40], rax
	mov rax, QWORD PTR [r12+50]
	mov QWORD PTR [rbx+72], rax
	mov rax, QWORD PTR [r12+58]
	mov QWORD PTR [rbx+104], rax
	movzx eax, BYTE PTR [r12+66]
	mov BYTE PTR [rbx+136], al
	movzx eax, BYTE PTR [r12+67]
	mov BYTE PTR [rbx+137], al
	mov rax, QWORD PTR [r12+68]
	mov QWORD PTR [rbx+16], rax
	mov rax, QWORD PTR [r12+76]
	mov QWORD PTR [rbx+48], rax
	mov rax, QWORD PTR [r12+84]
	mov QWORD PTR [rbx+80], rax
	mov rax, QWORD PTR [r12+92]
	mov QWORD PTR [rbx+112], rax
	movzx eax, BYTE PTR [r12+100]
	mov BYTE PTR [rbx+144], al
	movzx eax, BYTE PTR [r12+101]
	mov BYTE PTR [rbx+145], al
	mov rax, QWORD PTR [r12+102]
	mov QWORD PTR [rbx+24], rax
	mov rax, QWORD PTR [r12+110]
	mov QWORD PTR [rbx+56], rax
	mov rax, QWORD PTR [r12+118]
	mov QWORD PTR [rbx+88], rax
	mov rax, QWORD PTR [r12+126]
	mov QWORD PTR [rbx+120], rax
	movzx eax, BYTE PTR [r12+134]
	mov BYTE PTR [rbx+152], al
	movzx eax, BYTE PTR [r12+135]
	mov BYTE PTR [rbx+153], al
	mov eax, 31
	mov BYTE PTR [rbx+130], al
	mov BYTE PTR [rbx+138], al
	mov BYTE PTR [rbx+146], al
	mov BYTE PTR [rbx+154], al
	mov eax, 128
	mov BYTE PTR [rbx+647], al
	mov BYTE PTR [rbx+655], al
	mov BYTE PTR [rbx+663], al
	mov BYTE PTR [rbx+671], al
	mov rbp, rbx
	add rbp, 2368
	mov r10d, 3
20:
	call {vg_mlkem16_squeeze4_avx512}
	add rbp, 168
	sub r10, 1
	jne 20b
	lea r11, {VG_MLKEM_SAMPLE_TBL}
	mov rsi, rbx
	add rsi, 2368
	xor edi, edi
	mov rbp, r13
	add rbp, 0
	mov r10d, 10
	vmovdqu ymm8, YMMWORD PTR [r11+4096]
	vmovdqu ymm9, YMMWORD PTR [r11+4128]
	vmovdqu ymm10, YMMWORD PTR [r11+4160]
	vmovdqu ymm12, YMMWORD PTR [r11+6240]
	vmovdqu ymm13, YMMWORD PTR [r11+6272]
	vshufi32x4 zmm12, zmm12, zmm13, 68
	vmovdqu ymm13, YMMWORD PTR [r11+6304]
	vshufi32x4 zmm13, zmm13, zmm13, 0
	vshufi32x4 zmm11, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
21:
	cmp rdi, 225
	jb 22f
	cmp rdi, 241
	jb 24f
	cmp rdi, 256
	jb 26f
	add rsi, 24
	jmp 27f
26:
	mov ecx, 8
28:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 29f
	jmp 210f
29:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 211f
	jmp 212f
211:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
212:
210:
	add rsi, 3
	sub rcx, 1
	jne 28b
27:
	jmp 25f
24:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
25:
	cmp rdi, 241
	jb 213f
	cmp rdi, 256
	jb 215f
	add rsi, 24
	jmp 216f
215:
	mov ecx, 8
217:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 218f
	jmp 219f
218:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 220f
	jmp 221f
220:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
221:
219:
	add rsi, 3
	sub rcx, 1
	jne 217b
216:
	jmp 214f
213:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
214:
	jmp 23f
22:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	mov edx, eax
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vpshufb xmm1, xmm0, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 8
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 1
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 16
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 2
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 24
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 3
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	add rsi, 48
23:
	sub r10, 1
	jne 21b
	cmp rdi, 241
	jb 222f
	cmp rdi, 256
	jb 224f
	add rsi, 24
	jmp 225f
224:
	mov ecx, 8
226:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 227f
	jmp 228f
227:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 229f
	jmp 230f
229:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
230:
228:
	add rsi, 3
	sub rcx, 1
	jne 226b
225:
	jmp 223f
222:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
223:
	mov QWORD PTR [rbx+4424], rdi
	mov rsi, rbx
	add rsi, 2872
	xor edi, edi
	mov rbp, r13
	add rbp, 512
	mov r10d, 10
	vmovdqu ymm8, YMMWORD PTR [r11+4096]
	vmovdqu ymm9, YMMWORD PTR [r11+4128]
	vmovdqu ymm10, YMMWORD PTR [r11+4160]
	vmovdqu ymm12, YMMWORD PTR [r11+6240]
	vmovdqu ymm13, YMMWORD PTR [r11+6272]
	vshufi32x4 zmm12, zmm12, zmm13, 68
	vmovdqu ymm13, YMMWORD PTR [r11+6304]
	vshufi32x4 zmm13, zmm13, zmm13, 0
	vshufi32x4 zmm11, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
231:
	cmp rdi, 225
	jb 232f
	cmp rdi, 241
	jb 234f
	cmp rdi, 256
	jb 236f
	add rsi, 24
	jmp 237f
236:
	mov ecx, 8
238:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 239f
	jmp 240f
239:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 241f
	jmp 242f
241:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
242:
240:
	add rsi, 3
	sub rcx, 1
	jne 238b
237:
	jmp 235f
234:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
235:
	cmp rdi, 241
	jb 243f
	cmp rdi, 256
	jb 245f
	add rsi, 24
	jmp 246f
245:
	mov ecx, 8
247:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 248f
	jmp 249f
248:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 250f
	jmp 251f
250:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
251:
249:
	add rsi, 3
	sub rcx, 1
	jne 247b
246:
	jmp 244f
243:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
244:
	jmp 233f
232:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	mov edx, eax
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vpshufb xmm1, xmm0, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 8
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 1
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 16
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 2
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 24
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 3
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	add rsi, 48
233:
	sub r10, 1
	jne 231b
	cmp rdi, 241
	jb 252f
	cmp rdi, 256
	jb 254f
	add rsi, 24
	jmp 255f
254:
	mov ecx, 8
256:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 257f
	jmp 258f
257:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 259f
	jmp 260f
259:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
260:
258:
	add rsi, 3
	sub rcx, 1
	jne 256b
255:
	jmp 253f
252:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
253:
	mov QWORD PTR [rbx+4432], rdi
	mov rsi, rbx
	add rsi, 3376
	xor edi, edi
	mov rbp, r13
	add rbp, 1024
	mov r10d, 10
	vmovdqu ymm8, YMMWORD PTR [r11+4096]
	vmovdqu ymm9, YMMWORD PTR [r11+4128]
	vmovdqu ymm10, YMMWORD PTR [r11+4160]
	vmovdqu ymm12, YMMWORD PTR [r11+6240]
	vmovdqu ymm13, YMMWORD PTR [r11+6272]
	vshufi32x4 zmm12, zmm12, zmm13, 68
	vmovdqu ymm13, YMMWORD PTR [r11+6304]
	vshufi32x4 zmm13, zmm13, zmm13, 0
	vshufi32x4 zmm11, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
261:
	cmp rdi, 225
	jb 262f
	cmp rdi, 241
	jb 264f
	cmp rdi, 256
	jb 266f
	add rsi, 24
	jmp 267f
266:
	mov ecx, 8
268:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 269f
	jmp 270f
269:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 271f
	jmp 272f
271:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
272:
270:
	add rsi, 3
	sub rcx, 1
	jne 268b
267:
	jmp 265f
264:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
265:
	cmp rdi, 241
	jb 273f
	cmp rdi, 256
	jb 275f
	add rsi, 24
	jmp 276f
275:
	mov ecx, 8
277:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 278f
	jmp 279f
278:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 280f
	jmp 281f
280:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
281:
279:
	add rsi, 3
	sub rcx, 1
	jne 277b
276:
	jmp 274f
273:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
274:
	jmp 263f
262:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	mov edx, eax
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vpshufb xmm1, xmm0, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 8
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 1
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 16
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 2
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 24
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 3
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	add rsi, 48
263:
	sub r10, 1
	jne 261b
	cmp rdi, 241
	jb 282f
	cmp rdi, 256
	jb 284f
	add rsi, 24
	jmp 285f
284:
	mov ecx, 8
286:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 287f
	jmp 288f
287:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 289f
	jmp 290f
289:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
290:
288:
	add rsi, 3
	sub rcx, 1
	jne 286b
285:
	jmp 283f
282:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
283:
	mov QWORD PTR [rbx+4440], rdi
	mov rsi, rbx
	add rsi, 3880
	xor edi, edi
	mov rbp, r13
	add rbp, 1536
	mov r10d, 10
	vmovdqu ymm8, YMMWORD PTR [r11+4096]
	vmovdqu ymm9, YMMWORD PTR [r11+4128]
	vmovdqu ymm10, YMMWORD PTR [r11+4160]
	vmovdqu ymm12, YMMWORD PTR [r11+6240]
	vmovdqu ymm13, YMMWORD PTR [r11+6272]
	vshufi32x4 zmm12, zmm12, zmm13, 68
	vmovdqu ymm13, YMMWORD PTR [r11+6304]
	vshufi32x4 zmm13, zmm13, zmm13, 0
	vshufi32x4 zmm11, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
291:
	cmp rdi, 225
	jb 292f
	cmp rdi, 241
	jb 294f
	cmp rdi, 256
	jb 296f
	add rsi, 24
	jmp 297f
296:
	mov ecx, 8
298:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 299f
	jmp 2100f
299:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2101f
	jmp 2102f
2101:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2102:
2100:
	add rsi, 3
	sub rcx, 1
	jne 298b
297:
	jmp 295f
294:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
295:
	cmp rdi, 241
	jb 2103f
	cmp rdi, 256
	jb 2105f
	add rsi, 24
	jmp 2106f
2105:
	mov ecx, 8
2107:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 2108f
	jmp 2109f
2108:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2110f
	jmp 2111f
2110:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2111:
2109:
	add rsi, 3
	sub rcx, 1
	jne 2107b
2106:
	jmp 2104f
2103:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
2104:
	jmp 293f
292:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	mov edx, eax
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vpshufb xmm1, xmm0, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 8
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 1
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 16
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 2
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 24
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 3
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	add rsi, 48
293:
	sub r10, 1
	jne 291b
	cmp rdi, 241
	jb 2112f
	cmp rdi, 256
	jb 2114f
	add rsi, 24
	jmp 2115f
2114:
	mov ecx, 8
2116:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 2117f
	jmp 2118f
2117:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2119f
	jmp 2120f
2119:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2120:
2118:
	add rsi, 3
	sub rcx, 1
	jne 2116b
2115:
	jmp 2113f
2112:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
2113:
	mov QWORD PTR [rbx+4448], rdi
	mov r14d, 1
	mov rax, QWORD PTR [rbx+4424]
	shr rax, 8
	and r14d, eax
	mov rax, QWORD PTR [rbx+4432]
	shr rax, 8
	and r14d, eax
	mov rax, QWORD PTR [rbx+4440]
	shr rax, 8
	and r14d, eax
	mov rax, QWORD PTR [rbx+4448]
	shr rax, 8
	and r14d, eax
	cmp r14d, 0
	je 2121f
	jmp 2122f
2121:
	mov r14d, 1
	mov rbp, rbx
	add rbp, 2368
	mov r10d, 2
2123:
	call {vg_mlkem16_squeeze4_avx512}
	add rbp, 168
	sub r10, 1
	jne 2123b
	lea r11, {VG_MLKEM_SAMPLE_TBL}
	mov rsi, rbx
	add rsi, 2368
	mov rdi, QWORD PTR [rbx+4424]
	mov rbp, r13
	add rbp, 0
	mov r10d, 7
	vmovdqu ymm8, YMMWORD PTR [r11+4096]
	vmovdqu ymm9, YMMWORD PTR [r11+4128]
	vmovdqu ymm10, YMMWORD PTR [r11+4160]
	vmovdqu ymm12, YMMWORD PTR [r11+6240]
	vmovdqu ymm13, YMMWORD PTR [r11+6272]
	vshufi32x4 zmm12, zmm12, zmm13, 68
	vmovdqu ymm13, YMMWORD PTR [r11+6304]
	vshufi32x4 zmm13, zmm13, zmm13, 0
	vshufi32x4 zmm11, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
2124:
	cmp rdi, 225
	jb 2125f
	cmp rdi, 241
	jb 2127f
	cmp rdi, 256
	jb 2129f
	add rsi, 24
	jmp 2130f
2129:
	mov ecx, 8
2131:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 2132f
	jmp 2133f
2132:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2134f
	jmp 2135f
2134:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2135:
2133:
	add rsi, 3
	sub rcx, 1
	jne 2131b
2130:
	jmp 2128f
2127:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
2128:
	cmp rdi, 241
	jb 2136f
	cmp rdi, 256
	jb 2138f
	add rsi, 24
	jmp 2139f
2138:
	mov ecx, 8
2140:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 2141f
	jmp 2142f
2141:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2143f
	jmp 2144f
2143:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2144:
2142:
	add rsi, 3
	sub rcx, 1
	jne 2140b
2139:
	jmp 2137f
2136:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
2137:
	jmp 2126f
2125:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	mov edx, eax
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vpshufb xmm1, xmm0, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 8
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 1
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 16
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 2
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 24
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 3
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	add rsi, 48
2126:
	sub r10, 1
	jne 2124b
	mov QWORD PTR [rbx+4424], rdi
	mov rsi, rbx
	add rsi, 2872
	mov rdi, QWORD PTR [rbx+4432]
	mov rbp, r13
	add rbp, 512
	mov r10d, 7
	vmovdqu ymm8, YMMWORD PTR [r11+4096]
	vmovdqu ymm9, YMMWORD PTR [r11+4128]
	vmovdqu ymm10, YMMWORD PTR [r11+4160]
	vmovdqu ymm12, YMMWORD PTR [r11+6240]
	vmovdqu ymm13, YMMWORD PTR [r11+6272]
	vshufi32x4 zmm12, zmm12, zmm13, 68
	vmovdqu ymm13, YMMWORD PTR [r11+6304]
	vshufi32x4 zmm13, zmm13, zmm13, 0
	vshufi32x4 zmm11, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
2145:
	cmp rdi, 225
	jb 2146f
	cmp rdi, 241
	jb 2148f
	cmp rdi, 256
	jb 2150f
	add rsi, 24
	jmp 2151f
2150:
	mov ecx, 8
2152:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 2153f
	jmp 2154f
2153:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2155f
	jmp 2156f
2155:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2156:
2154:
	add rsi, 3
	sub rcx, 1
	jne 2152b
2151:
	jmp 2149f
2148:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
2149:
	cmp rdi, 241
	jb 2157f
	cmp rdi, 256
	jb 2159f
	add rsi, 24
	jmp 2160f
2159:
	mov ecx, 8
2161:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 2162f
	jmp 2163f
2162:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2164f
	jmp 2165f
2164:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2165:
2163:
	add rsi, 3
	sub rcx, 1
	jne 2161b
2160:
	jmp 2158f
2157:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
2158:
	jmp 2147f
2146:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	mov edx, eax
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vpshufb xmm1, xmm0, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 8
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 1
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 16
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 2
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 24
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 3
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	add rsi, 48
2147:
	sub r10, 1
	jne 2145b
	mov QWORD PTR [rbx+4432], rdi
	mov rsi, rbx
	add rsi, 3376
	mov rdi, QWORD PTR [rbx+4440]
	mov rbp, r13
	add rbp, 1024
	mov r10d, 7
	vmovdqu ymm8, YMMWORD PTR [r11+4096]
	vmovdqu ymm9, YMMWORD PTR [r11+4128]
	vmovdqu ymm10, YMMWORD PTR [r11+4160]
	vmovdqu ymm12, YMMWORD PTR [r11+6240]
	vmovdqu ymm13, YMMWORD PTR [r11+6272]
	vshufi32x4 zmm12, zmm12, zmm13, 68
	vmovdqu ymm13, YMMWORD PTR [r11+6304]
	vshufi32x4 zmm13, zmm13, zmm13, 0
	vshufi32x4 zmm11, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
2166:
	cmp rdi, 225
	jb 2167f
	cmp rdi, 241
	jb 2169f
	cmp rdi, 256
	jb 2171f
	add rsi, 24
	jmp 2172f
2171:
	mov ecx, 8
2173:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 2174f
	jmp 2175f
2174:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2176f
	jmp 2177f
2176:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2177:
2175:
	add rsi, 3
	sub rcx, 1
	jne 2173b
2172:
	jmp 2170f
2169:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
2170:
	cmp rdi, 241
	jb 2178f
	cmp rdi, 256
	jb 2180f
	add rsi, 24
	jmp 2181f
2180:
	mov ecx, 8
2182:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 2183f
	jmp 2184f
2183:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2185f
	jmp 2186f
2185:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2186:
2184:
	add rsi, 3
	sub rcx, 1
	jne 2182b
2181:
	jmp 2179f
2178:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
2179:
	jmp 2168f
2167:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	mov edx, eax
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vpshufb xmm1, xmm0, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 8
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 1
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 16
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 2
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 24
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 3
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	add rsi, 48
2168:
	sub r10, 1
	jne 2166b
	mov QWORD PTR [rbx+4440], rdi
	mov rsi, rbx
	add rsi, 3880
	mov rdi, QWORD PTR [rbx+4448]
	mov rbp, r13
	add rbp, 1536
	mov r10d, 7
	vmovdqu ymm8, YMMWORD PTR [r11+4096]
	vmovdqu ymm9, YMMWORD PTR [r11+4128]
	vmovdqu ymm10, YMMWORD PTR [r11+4160]
	vmovdqu ymm12, YMMWORD PTR [r11+6240]
	vmovdqu ymm13, YMMWORD PTR [r11+6272]
	vshufi32x4 zmm12, zmm12, zmm13, 68
	vmovdqu ymm13, YMMWORD PTR [r11+6304]
	vshufi32x4 zmm13, zmm13, zmm13, 0
	vshufi32x4 zmm11, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
2187:
	cmp rdi, 225
	jb 2188f
	cmp rdi, 241
	jb 2190f
	cmp rdi, 256
	jb 2192f
	add rsi, 24
	jmp 2193f
2192:
	mov ecx, 8
2194:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 2195f
	jmp 2196f
2195:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2197f
	jmp 2198f
2197:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2198:
2196:
	add rsi, 3
	sub rcx, 1
	jne 2194b
2193:
	jmp 2191f
2190:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
2191:
	cmp rdi, 241
	jb 2199f
	cmp rdi, 256
	jb 2201f
	add rsi, 24
	jmp 2202f
2201:
	mov ecx, 8
2203:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	mov r9d, edx
	and r9d, 15
	ror r9d, 24
	add r9d, eax
	shr edx, 4
	ror r8d, 28
	add r8d, edx
	cmp rdi, 256
	jb 2204f
	jmp 2205f
2204:
	mov WORD PTR [rbp+rdi*2], r9w
	cmp r9d, 3329
	adc rdi, 0
	cmp rdi, 256
	jb 2206f
	jmp 2207f
2206:
	mov WORD PTR [rbp+rdi*2], r8w
	cmp r8d, 3329
	adc rdi, 0
2207:
2205:
	add rsi, 3
	sub rcx, 1
	jne 2203b
2202:
	jmp 2200f
2199:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 24
2200:
	jmp 2189f
2188:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	mov edx, eax
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vpshufb xmm1, xmm0, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 8
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 1
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 16
	and edx, 255
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 2
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	mov edx, eax
	shr edx, 24
	add edx, edx
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vextracti32x4 xmm1, zmm0, 3
	vpshufb xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rbp+rdi*2], xmm1
	add rdi, QWORD PTR [r11+rdx*4+4192]
	add rsi, 48
2189:
	sub r10, 1
	jne 2187b
	mov QWORD PTR [rbx+4448], rdi
	mov r14d, 1
	mov rax, QWORD PTR [rbx+4424]
	shr rax, 8
	and r14d, eax
	mov rax, QWORD PTR [rbx+4432]
	shr rax, 8
	and r14d, eax
	mov rax, QWORD PTR [rbx+4440]
	shr rax, 8
	and r14d, eax
	mov rax, QWORD PTR [rbx+4448]
	shr rax, 8
	and r14d, eax
2122:
	vzeroupper
	mov eax, r14d
	mov r14, QWORD PTR [rbx+4416]
	mov r13, QWORD PTR [rbx+4408]
	mov r12, QWORD PTR [rbx+4400]
	mov rbp, QWORD PTR [rbx+4392]
	mov rbx, QWORD PTR [rbx+4384]
	ret
	.p2align 6
