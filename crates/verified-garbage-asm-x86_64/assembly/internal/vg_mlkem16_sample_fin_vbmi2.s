// The functions of `src/internal/vg_mlkem16_sample_fin_vbmi2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_sample_fin_vbmi2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	lea r11, {VG_MLKEM_SAMPLE_TBL}
	mov rsi, rbx
	add rsi, 2368
	xor edi, edi
	mov r15, r13
	add r15, 0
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
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 21f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 22f
21:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
22:
	add rsi, 48
	sub r10, 1
	jne 20b
	sub rsi, 24
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	and eax, -65536
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 23f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 24f
23:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
24:
	add rsi, 48
	mov QWORD PTR [rbx+4424], rdi
	mov rsi, rbx
	add rsi, 2872
	xor edi, edi
	mov r15, r13
	add r15, 512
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
25:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 26f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 27f
26:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
27:
	add rsi, 48
	sub r10, 1
	jne 25b
	sub rsi, 24
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	and eax, -65536
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 28f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 29f
28:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
29:
	add rsi, 48
	mov QWORD PTR [rbx+4432], rdi
	mov rsi, rbx
	add rsi, 3376
	xor edi, edi
	mov r15, r13
	add r15, 1024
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
210:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 211f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 212f
211:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
212:
	add rsi, 48
	sub r10, 1
	jne 210b
	sub rsi, 24
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	and eax, -65536
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 213f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 214f
213:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
214:
	add rsi, 48
	mov QWORD PTR [rbx+4440], rdi
	mov rsi, rbx
	add rsi, 3880
	xor edi, edi
	mov r15, r13
	add r15, 1536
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
215:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 216f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 217f
216:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
217:
	add rsi, 48
	sub r10, 1
	jne 215b
	sub rsi, 24
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	and eax, -65536
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 218f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 219f
218:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
219:
	add rsi, 48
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
	je 220f
	jmp 221f
220:
	mov r14d, 1
	mov r15, rbx
	add r15, 2368
	mov r10d, 2
222:
	call {vg_mlkem16_squeeze4_avx512}
	add r15, 168
	sub r10, 1
	jne 222b
	lea r11, {VG_MLKEM_SAMPLE_TBL}
	mov rsi, rbx
	add rsi, 2368
	mov rdi, QWORD PTR [rbx+4424]
	mov r15, r13
	add r15, 0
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
223:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 224f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 225f
224:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
225:
	add rsi, 48
	sub r10, 1
	jne 223b
	mov QWORD PTR [rbx+4424], rdi
	mov rsi, rbx
	add rsi, 2872
	mov rdi, QWORD PTR [rbx+4432]
	mov r15, r13
	add r15, 512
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
226:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 227f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 228f
227:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
228:
	add rsi, 48
	sub r10, 1
	jne 226b
	mov QWORD PTR [rbx+4432], rdi
	mov rsi, rbx
	add rsi, 3376
	mov rdi, QWORD PTR [rbx+4440]
	mov r15, r13
	add r15, 1024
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
229:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 230f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 231f
230:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
231:
	add rsi, 48
	sub r10, 1
	jne 229b
	mov QWORD PTR [rbx+4440], rdi
	mov rsi, rbx
	add rsi, 3880
	mov rdi, QWORD PTR [rbx+4448]
	mov r15, r13
	add r15, 1536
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
232:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm12, zmm0
	vpshufb zmm0, zmm0, zmm11
	vpsrlvw zmm0, zmm0, zmm13
	vpandq zmm0, zmm0, zmm9
	vpcmpuw k1, zmm0, zmm10, 1
	kmovd eax, k1
	kmovd k1, eax
	vpcompressw zmm0 {k1}{z}, zmm0
	popcnt rax, rax
	cmp rdi, 225
	jb 233f
	mov ecx, 512
	sub rcx, rdi
	sub rcx, rdi
	mov edx, 1
	shl rdx, cl
	sub rdx, 1
	kmovq k1, rdx
	vmovdqu8 ZMMWORD PTR [r15+rdi*2] {k1}, zmm0
	add rdi, rax
	mov ecx, 256
	cmp rdi, rcx
	cmovae rdi, rcx
	jmp 234f
233:
	vmovdqu32 ZMMWORD PTR [r15+rdi*2], zmm0
	add rdi, rax
234:
	add rsi, 48
	sub r10, 1
	jne 232b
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
221:
	vzeroupper
	mov eax, r14d
	mov r14, QWORD PTR [rbx+4416]
	mov r13, QWORD PTR [rbx+4408]
	mov r12, QWORD PTR [rbx+4400]
	mov r15, QWORD PTR [rbx+4392]
	mov rbx, QWORD PTR [rbx+4384]
	ret
	.cfi_endproc
	.p2align 6
