// The functions of `src/internal/vg_mlkem768_kpke_decrypt.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_kpke_decrypt:
	mov QWORD PTR [rcx+14336], rbx
	mov QWORD PTR [rcx+14344], rbp
	mov QWORD PTR [rcx+14352], r12
	mov QWORD PTR [rcx+14360], r13
	mov QWORD PTR [rcx+14368], r14
	mov QWORD PTR [rcx+14376], r15
	mov rbx, rcx
	mov rbp, rsi
	mov r15, rdi
	mov r13, rdx
	mov rdi, r13
	add rdi, 0
	mov esi, 320
	mov edx, 10
	mov rcx, rbx
	add rcx, 4096
	mov edx, edx
	mov rsi, rcx
	cmp edx, 1
	je 20f
	cmp edx, 4
	je 22f
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+832]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+864]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+896]
	mov eax, 1023
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 512
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
24:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpslld ymm1, ymm0, 8
	vpaddd ymm1, ymm1, ymm0
	vpslld ymm2, ymm0, 12
	vpslld ymm3, ymm0, 10
	vpsubd ymm2, ymm2, ymm3
	vpaddd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm11
	vpsrld ymm1, ymm1, 10
	vmovdqu YMMWORD PTR [rsi], ymm1
	add rdi, 10
	add rsi, 32
	sub rcx, 1
	jne 24b
	sub rdi, 6
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpslld ymm1, ymm0, 8
	vpaddd ymm1, ymm1, ymm0
	vpslld ymm2, ymm0, 12
	vpslld ymm3, ymm0, 10
	vpsubd ymm2, ymm2, ymm3
	vpaddd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm11
	vpsrld ymm1, ymm1, 10
	vmovdqu YMMWORD PTR [rsi], ymm1
	vzeroupper
	jmp 23f
22:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+928]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+960]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+992]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+1024]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+640]
	mov eax, 15
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	mov eax, 8
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov ecx, 8
25:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+96], ymm2
	add rdi, 16
	add rsi, 128
	sub rcx, 1
	jne 25b
	vzeroupper
23:
	jmp 21f
20:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1056]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+1088]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+1120]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+1152]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+704]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm13, YMMWORD PTR [rax+736]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+768]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm15, YMMWORD PTR [rax+800]
	mov eax, 1
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 2
26:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+96], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+128], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+160], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+192], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+224], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+256], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+288], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+320], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+352], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+384], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+416], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+448], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+480], ymm2
	add rdi, 16
	add rsi, 512
	sub rcx, 1
	jne 26b
	vzeroupper
21:
	mov rdi, r13
	add rdi, 320
	mov esi, 320
	mov edx, 10
	mov rcx, rbx
	add rcx, 5120
	mov edx, edx
	mov rsi, rcx
	cmp edx, 1
	je 27f
	cmp edx, 4
	je 29f
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+832]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+864]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+896]
	mov eax, 1023
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 512
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
211:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpslld ymm1, ymm0, 8
	vpaddd ymm1, ymm1, ymm0
	vpslld ymm2, ymm0, 12
	vpslld ymm3, ymm0, 10
	vpsubd ymm2, ymm2, ymm3
	vpaddd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm11
	vpsrld ymm1, ymm1, 10
	vmovdqu YMMWORD PTR [rsi], ymm1
	add rdi, 10
	add rsi, 32
	sub rcx, 1
	jne 211b
	sub rdi, 6
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpslld ymm1, ymm0, 8
	vpaddd ymm1, ymm1, ymm0
	vpslld ymm2, ymm0, 12
	vpslld ymm3, ymm0, 10
	vpsubd ymm2, ymm2, ymm3
	vpaddd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm11
	vpsrld ymm1, ymm1, 10
	vmovdqu YMMWORD PTR [rsi], ymm1
	vzeroupper
	jmp 210f
29:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+928]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+960]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+992]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+1024]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+640]
	mov eax, 15
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	mov eax, 8
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov ecx, 8
212:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+96], ymm2
	add rdi, 16
	add rsi, 128
	sub rcx, 1
	jne 212b
	vzeroupper
210:
	jmp 28f
27:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1056]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+1088]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+1120]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+1152]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+704]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm13, YMMWORD PTR [rax+736]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+768]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm15, YMMWORD PTR [rax+800]
	mov eax, 1
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 2
213:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+96], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+128], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+160], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+192], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+224], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+256], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+288], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+320], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+352], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+384], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+416], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+448], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+480], ymm2
	add rdi, 16
	add rsi, 512
	sub rcx, 1
	jne 213b
	vzeroupper
28:
	mov rdi, r13
	add rdi, 640
	mov esi, 320
	mov edx, 10
	mov rcx, rbx
	add rcx, 6144
	mov edx, edx
	mov rsi, rcx
	cmp edx, 1
	je 214f
	cmp edx, 4
	je 216f
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+832]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+864]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+896]
	mov eax, 1023
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 512
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
218:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpslld ymm1, ymm0, 8
	vpaddd ymm1, ymm1, ymm0
	vpslld ymm2, ymm0, 12
	vpslld ymm3, ymm0, 10
	vpsubd ymm2, ymm2, ymm3
	vpaddd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm11
	vpsrld ymm1, ymm1, 10
	vmovdqu YMMWORD PTR [rsi], ymm1
	add rdi, 10
	add rsi, 32
	sub rcx, 1
	jne 218b
	sub rdi, 6
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpslld ymm1, ymm0, 8
	vpaddd ymm1, ymm1, ymm0
	vpslld ymm2, ymm0, 12
	vpslld ymm3, ymm0, 10
	vpsubd ymm2, ymm2, ymm3
	vpaddd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm11
	vpsrld ymm1, ymm1, 10
	vmovdqu YMMWORD PTR [rsi], ymm1
	vzeroupper
	jmp 217f
216:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+928]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+960]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+992]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+1024]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+640]
	mov eax, 15
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	mov eax, 8
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov ecx, 8
219:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+96], ymm2
	add rdi, 16
	add rsi, 128
	sub rcx, 1
	jne 219b
	vzeroupper
217:
	jmp 215f
214:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1056]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+1088]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+1120]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+1152]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+704]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm13, YMMWORD PTR [rax+736]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+768]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm15, YMMWORD PTR [rax+800]
	mov eax, 1
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 2
220:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+96], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+128], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+160], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+192], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+224], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+256], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+288], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+320], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+352], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+384], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+416], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+448], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+480], ymm2
	add rdi, 16
	add rsi, 512
	sub rcx, 1
	jne 220b
	vzeroupper
215:
	mov rdi, rbp
	add rdi, 0
	mov rsi, rbx
	add rsi, 7168
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1184]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+1216]
	movabs rax, 17179869184
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	mov eax, 4095
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 3329
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
221:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 12
	add rsi, 32
	sub rcx, 1
	jne 221b
	sub rdi, 4
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	vzeroupper
	mov rdi, rbp
	add rdi, 384
	mov rsi, rbx
	add rsi, 8192
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1184]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+1216]
	movabs rax, 17179869184
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	mov eax, 4095
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 3329
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
222:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 12
	add rsi, 32
	sub rcx, 1
	jne 222b
	sub rdi, 4
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	vzeroupper
	mov rdi, rbp
	add rdi, 768
	mov rsi, rbx
	add rsi, 9216
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1184]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+1216]
	movabs rax, 17179869184
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	mov eax, 4095
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 3329
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
223:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 12
	add rsi, 32
	sub rcx, 1
	jne 223b
	sub rdi, 4
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	vzeroupper
	mov rdi, r13
	add rdi, 960
	mov esi, 128
	mov edx, 4
	mov rcx, rbx
	add rcx, 11264
	mov edx, edx
	mov rsi, rcx
	cmp edx, 1
	je 224f
	cmp edx, 4
	je 226f
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+832]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+864]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+896]
	mov eax, 1023
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 512
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
228:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpslld ymm1, ymm0, 8
	vpaddd ymm1, ymm1, ymm0
	vpslld ymm2, ymm0, 12
	vpslld ymm3, ymm0, 10
	vpsubd ymm2, ymm2, ymm3
	vpaddd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm11
	vpsrld ymm1, ymm1, 10
	vmovdqu YMMWORD PTR [rsi], ymm1
	add rdi, 10
	add rsi, 32
	sub rcx, 1
	jne 228b
	sub rdi, 6
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpslld ymm1, ymm0, 8
	vpaddd ymm1, ymm1, ymm0
	vpslld ymm2, ymm0, 12
	vpslld ymm3, ymm0, 10
	vpsubd ymm2, ymm2, ymm3
	vpaddd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm11
	vpsrld ymm1, ymm1, 10
	vmovdqu YMMWORD PTR [rsi], ymm1
	vzeroupper
	jmp 227f
226:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+928]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+960]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+992]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+1024]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+640]
	mov eax, 15
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	mov eax, 8
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov ecx, 8
229:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+96], ymm2
	add rdi, 16
	add rsi, 128
	sub rcx, 1
	jne 229b
	vzeroupper
227:
	jmp 225f
224:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1056]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+1088]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+1120]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+1152]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+704]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm13, YMMWORD PTR [rax+736]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+768]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm15, YMMWORD PTR [rax+800]
	mov eax, 1
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 2
230:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+96], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+128], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+160], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+192], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+224], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+256], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+288], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+320], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+352], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+384], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+416], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+448], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+480], ymm2
	add rdi, 16
	add rsi, 512
	sub rcx, 1
	jne 230b
	vzeroupper
225:
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 7168
	mov rdx, rbx
	add rdx, 4096
	mov rcx, rbx
	add rcx, 0
	mov QWORD PTR [rcx+3072], rbp
	mov QWORD PTR [rcx+3080], r12
	mov QWORD PTR [rcx+3088], r13
	mov QWORD PTR [rcx+3096], r14
	mov QWORD PTR [rcx+3104], r15
	mov QWORD PTR [rcx+3112], rbx
	mov rbx, rcx
	mov rbp, rdi
	mov r12, rsi
	mov r13, rdx
	mov r14d, 3
	mov rcx, rbx
	mov r10, rcx
	add r10, 3328
	movabs r9, 780813969174497458
	mov QWORD PTR [r10], r9
	movabs r9, 500750640849553438
	mov QWORD PTR [r10+8], r9
	movabs r9, 699750412950110638
	mov QWORD PTR [r10+16], r9
	movabs r9, 907475776047809383
	mov QWORD PTR [r10+24], r9
	movabs r9, 887209886991712678
	mov QWORD PTR [r10+32], r9
	movabs r9, 493995344424799198
	mov QWORD PTR [r10+40], r9
	movabs r9, 66159908335518283
	mov QWORD PTR [r10+48], r9
	movabs r9, 471759160578149173
	mov QWORD PTR [r10+56], r9
	movabs r9, 610805677345344523
	mov QWORD PTR [r10+64], r9
	movabs r9, 169459648406555128
	mov QWORD PTR [r10+72], r9
	movabs r9, 41390488329585418
	mov QWORD PTR [r10+80], r9
	movabs r9, 622064504719934923
	mov QWORD PTR [r10+88], r9
	movabs r9, 245456732530542283
	mov QWORD PTR [r10+96], r9
	movabs r9, 43923724488868258
	mov QWORD PTR [r10+104], r9
	movabs r9, 838796929717305988
	mov QWORD PTR [r10+112], r9
	movabs r9, 21124599273488713
	mov QWORD PTR [r10+120], r9
	movabs r9, 767303376543154993
	mov QWORD PTR [r10+128], r9
	movabs r9, 412368846831682858
	mov QWORD PTR [r10+136], r9
	movabs r9, 765333081752601673
	mov QWORD PTR [r10+144], r9
	movabs r9, 828945455764539388
	mov QWORD PTR [r10+152], r9
	movabs r9, 594198907185989698
	mov QWORD PTR [r10+160], r9
	movabs r9, 334119997232777623
	mov QWORD PTR [r10+168], r9
	movabs r9, 375777658082430073
	mov QWORD PTR [r10+176], r9
	movabs r9, 466974159162114268
	mov QWORD PTR [r10+184], r9
	movabs r9, 359733829291804768
	mov QWORD PTR [r10+192], r9
	movabs r9, 244893791161812763
	mov QWORD PTR [r10+200], r9
	movabs r9, 713542476265817863
	mov QWORD PTR [r10+208], r9
	movabs r9, 802487211652417963
	mov QWORD PTR [r10+216], r9
	movabs r9, 656685398460468373
	mov QWORD PTR [r10+224], r9
	movabs r9, 508631820011766718
	mov QWORD PTR [r10+232], r9
	movabs r9, 658092751882292173
	mov QWORD PTR [r10+240], r9
	movabs r9, 478795927687268173
	mov QWORD PTR [r10+248], r9
	mov r9, rbx
	add r9, 1024
	call {vg_mlkem16_ntt_acc_avx2}
	mov rdi, rbp
	mov rsi, r12
	mov rdx, rbx
	add rdx, 1024
	mov rcx, rbx
	mov eax, 218172673
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov eax, -217976063
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov r8, rcx
	add r8, 3328
	mov ecx, 8
231:
	vmovdqu ymm13, YMMWORD PTR [r8]
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+32]
	vmovdqu ymm8, YMMWORD PTR [rsi+64]
	vmovdqu ymm9, YMMWORD PTR [rsi+96]
	vpackssdw ymm0, ymm0, ymm1
	vpackssdw ymm1, ymm8, ymm9
	vmovdqu ymm6, YMMWORD PTR [rdx]
	vmovdqu ymm10, YMMWORD PTR [rdx+32]
	vmovdqa ymm4, ymm10
	vpmullw ymm5, ymm4, ymm13
	vpmullw ymm5, ymm5, ymm14
	vpmulhw ymm4, ymm4, ymm13
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm4, ymm4, ymm5
	vpunpcklwd ymm11, ymm6, ymm4
	vpmaddwd ymm11, ymm11, ymm0
	vpunpckhwd ymm2, ymm6, ymm4
	vpmaddwd ymm2, ymm2, ymm1
	vpunpcklwd ymm12, ymm10, ymm6
	vpmaddwd ymm12, ymm12, ymm0
	vpunpckhwd ymm3, ymm10, ymm6
	vpmaddwd ymm3, ymm3, ymm1
	vmovdqu ymm0, YMMWORD PTR [rsi+1024]
	vmovdqu ymm1, YMMWORD PTR [rsi+1056]
	vmovdqu ymm8, YMMWORD PTR [rsi+1088]
	vmovdqu ymm9, YMMWORD PTR [rsi+1120]
	vpackssdw ymm0, ymm0, ymm1
	vpackssdw ymm1, ymm8, ymm9
	vmovdqu ymm6, YMMWORD PTR [rdx+512]
	vmovdqu ymm10, YMMWORD PTR [rdx+544]
	vmovdqa ymm4, ymm10
	vpmullw ymm5, ymm4, ymm13
	vpmullw ymm5, ymm5, ymm14
	vpmulhw ymm4, ymm4, ymm13
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm4, ymm4, ymm5
	vpunpcklwd ymm5, ymm6, ymm4
	vpmaddwd ymm5, ymm5, ymm0
	vpunpckhwd ymm7, ymm6, ymm4
	vpmaddwd ymm7, ymm7, ymm1
	vpunpcklwd ymm8, ymm10, ymm6
	vpmaddwd ymm8, ymm8, ymm0
	vpunpckhwd ymm9, ymm10, ymm6
	vpmaddwd ymm9, ymm9, ymm1
	vpaddd ymm11, ymm11, ymm5
	vpaddd ymm2, ymm2, ymm7
	vpaddd ymm12, ymm12, ymm8
	vpaddd ymm3, ymm3, ymm9
	vmovdqu ymm0, YMMWORD PTR [rsi+2048]
	vmovdqu ymm1, YMMWORD PTR [rsi+2080]
	vmovdqu ymm8, YMMWORD PTR [rsi+2112]
	vmovdqu ymm9, YMMWORD PTR [rsi+2144]
	vpackssdw ymm0, ymm0, ymm1
	vpackssdw ymm1, ymm8, ymm9
	vmovdqu ymm6, YMMWORD PTR [rdx+1024]
	vmovdqu ymm10, YMMWORD PTR [rdx+1056]
	vmovdqa ymm4, ymm10
	vpmullw ymm5, ymm4, ymm13
	vpmullw ymm5, ymm5, ymm14
	vpmulhw ymm4, ymm4, ymm13
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm4, ymm4, ymm5
	vpunpcklwd ymm5, ymm6, ymm4
	vpmaddwd ymm5, ymm5, ymm0
	vpunpckhwd ymm7, ymm6, ymm4
	vpmaddwd ymm7, ymm7, ymm1
	vpunpcklwd ymm8, ymm10, ymm6
	vpmaddwd ymm8, ymm8, ymm0
	vpunpckhwd ymm9, ymm10, ymm6
	vpmaddwd ymm9, ymm9, ymm1
	vpaddd ymm11, ymm11, ymm5
	vpaddd ymm2, ymm2, ymm7
	vpaddd ymm12, ymm12, ymm8
	vpaddd ymm3, ymm3, ymm9
	vpsrld ymm7, ymm15, 16
	vpmullw ymm5, ymm11, ymm14
	vpmaddwd ymm5, ymm5, ymm7
	vpsubd ymm11, ymm11, ymm5
	vpsrad ymm11, ymm11, 16
	vpmullw ymm5, ymm2, ymm14
	vpmaddwd ymm5, ymm5, ymm7
	vpsubd ymm2, ymm2, ymm5
	vpsrad ymm2, ymm2, 16
	vpmullw ymm5, ymm12, ymm14
	vpmaddwd ymm5, ymm5, ymm7
	vpsubd ymm12, ymm12, ymm5
	vpsrad ymm12, ymm12, 16
	vpmullw ymm5, ymm3, ymm14
	vpmaddwd ymm5, ymm5, ymm7
	vpsubd ymm3, ymm3, ymm5
	vpsrad ymm3, ymm3, 16
	vpackssdw ymm11, ymm11, ymm2
	vpackssdw ymm12, ymm12, ymm3
	mov eax, 88671561
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	vpmullw ymm3, ymm11, ymm13
	vpmullw ymm3, ymm3, ymm14
	vpmulhw ymm11, ymm11, ymm13
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm11, ymm11, ymm3
	vpsraw ymm3, ymm11, 15
	vpand ymm3, ymm3, ymm15
	vpaddw ymm11, ymm11, ymm3
	vpmullw ymm3, ymm12, ymm13
	vpmullw ymm3, ymm3, ymm14
	vpmulhw ymm12, ymm12, ymm13
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm12, ymm12, ymm3
	vpsraw ymm3, ymm12, 15
	vpand ymm3, ymm3, ymm15
	vpaddw ymm12, ymm12, ymm3
	vmovdqu YMMWORD PTR [rdi], ymm11
	vmovdqu YMMWORD PTR [rdi+32], ymm12
	add rsi, 128
	add rdx, 64
	add rdi, 64
	add r8, 32
	sub rcx, 1
	jne 231b
	mov rdi, rbp
	mov rsi, rbx
	call {vg_mlkem16_inv_acc_avx2}
	mov rdi, rbx
	add rdi, 11264
	mov rsi, rbx
	add rsi, 10240
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov ecx, 32
232:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rsi]
	vpsubd ymm0, ymm0, ymm1
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 232b
	vzeroupper
	mov rdi, rbx
	add rdi, 11264
	mov esi, 1
	mov rdx, r15
	add rdx, 0
	mov ecx, 32
	mov esi, esi
	mov r8, rdx
	cmp esi, 1
	je 233f
	cmp esi, 4
	je 235f
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+512]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+544]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+576]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+608]
	mov eax, 262080
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 1023
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	mov ecx, 31
237:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpslld ymm1, ymm0, 17
	vpslld ymm2, ymm0, 15
	vpaddd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 11
	vpslld ymm3, ymm0, 9
	vpaddd ymm2, ymm2, ymm3
	vpsubd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 3
	vpaddd ymm2, ymm2, ymm0
	vpsubd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 19
	vpand ymm1, ymm1, ymm13
	vpsllvd ymm1, ymm1, ymm8
	vpsrlq ymm2, ymm1, 32
	vpaddd ymm1, ymm1, ymm2
	vpand ymm1, ymm1, ymm9
	vpsllvq ymm1, ymm1, ymm10
	vpsrldq ymm2, ymm1, 8
	vpaddq ymm1, ymm1, ymm2
	vpshufb ymm1, ymm1, ymm11
	vextracti128 xmm2, ymm1, 1
	vpor xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [r8], xmm1
	add rdi, 32
	add r8, 10
	sub rcx, 1
	jne 237b
	vpsrldq xmm4, xmm1, 4
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpslld ymm1, ymm0, 17
	vpslld ymm2, ymm0, 15
	vpaddd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 11
	vpslld ymm3, ymm0, 9
	vpaddd ymm2, ymm2, ymm3
	vpsubd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 3
	vpaddd ymm2, ymm2, ymm0
	vpsubd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 19
	vpand ymm1, ymm1, ymm13
	vpsllvd ymm1, ymm1, ymm8
	vpsrlq ymm2, ymm1, 32
	vpaddd ymm1, ymm1, ymm2
	vpand ymm1, ymm1, ymm9
	vpsllvq ymm1, ymm1, ymm10
	vpsrldq ymm2, ymm1, 8
	vpaddq ymm1, ymm1, ymm2
	vpshufb ymm1, ymm1, ymm11
	vextracti128 xmm2, ymm1, 1
	vpor xmm1, xmm1, xmm2
	vpslldq xmm1, xmm1, 6
	vpor xmm1, xmm1, xmm4
	sub r8, 6
	vmovdqu XMMWORD PTR [r8], xmm1
	vzeroupper
	jmp 236f
235:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+640]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+672]
	mov eax, 262080
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 15
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	mov ecx, 8
238:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpslld ymm1, ymm0, 11
	vpslld ymm2, ymm0, 9
	vpaddd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 5
	vpslld ymm3, ymm0, 3
	vpaddd ymm2, ymm2, ymm3
	vpsubd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 19
	vpand ymm1, ymm1, ymm13
	vpsllvd ymm1, ymm1, ymm8
	vpsrlq ymm2, ymm1, 32
	vpaddd ymm1, ymm1, ymm2
	vpshufb ymm1, ymm1, ymm11
	vextracti128 xmm2, ymm1, 1
	vpor xmm1, xmm1, xmm2
	vmovdqa xmm4, xmm1
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpslld ymm1, ymm0, 11
	vpslld ymm2, ymm0, 9
	vpaddd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 5
	vpslld ymm3, ymm0, 3
	vpaddd ymm2, ymm2, ymm3
	vpsubd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 19
	vpand ymm1, ymm1, ymm13
	vpsllvd ymm1, ymm1, ymm8
	vpsrlq ymm2, ymm1, 32
	vpaddd ymm1, ymm1, ymm2
	vpshufb ymm1, ymm1, ymm11
	vextracti128 xmm2, ymm1, 1
	vpor xmm1, xmm1, xmm2
	vmovdqa xmm5, xmm1
	vmovdqu ymm0, YMMWORD PTR [rdi+64]
	vpslld ymm1, ymm0, 11
	vpslld ymm2, ymm0, 9
	vpaddd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 5
	vpslld ymm3, ymm0, 3
	vpaddd ymm2, ymm2, ymm3
	vpsubd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 19
	vpand ymm1, ymm1, ymm13
	vpsllvd ymm1, ymm1, ymm8
	vpsrlq ymm2, ymm1, 32
	vpaddd ymm1, ymm1, ymm2
	vpshufb ymm1, ymm1, ymm11
	vextracti128 xmm2, ymm1, 1
	vpor xmm1, xmm1, xmm2
	vmovdqa xmm6, xmm1
	vmovdqu ymm0, YMMWORD PTR [rdi+96]
	vpslld ymm1, ymm0, 11
	vpslld ymm2, ymm0, 9
	vpaddd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 5
	vpslld ymm3, ymm0, 3
	vpaddd ymm2, ymm2, ymm3
	vpsubd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 19
	vpand ymm1, ymm1, ymm13
	vpsllvd ymm1, ymm1, ymm8
	vpsrlq ymm2, ymm1, 32
	vpaddd ymm1, ymm1, ymm2
	vpshufb ymm1, ymm1, ymm11
	vextracti128 xmm2, ymm1, 1
	vpor xmm1, xmm1, xmm2
	vpunpckldq xmm4, xmm4, xmm5
	vpunpckldq xmm6, xmm6, xmm1
	vpunpcklqdq xmm4, xmm4, xmm6
	vmovdqu XMMWORD PTR [r8], xmm4
	add rdi, 128
	add r8, 16
	sub rcx, 1
	jne 238b
	vzeroupper
236:
	jmp 234f
233:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+704]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+736]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+768]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+800]
	mov eax, 262080
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 1
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	mov ecx, 8
239:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpslld ymm1, ymm0, 8
	vpslld ymm2, ymm0, 6
	vpaddd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 2
	vpaddd ymm2, ymm2, ymm0
	vpsubd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 19
	vpand ymm1, ymm1, ymm13
	vpsllvd ymm4, ymm1, ymm8
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpslld ymm1, ymm0, 8
	vpslld ymm2, ymm0, 6
	vpaddd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 2
	vpaddd ymm2, ymm2, ymm0
	vpsubd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 19
	vpand ymm1, ymm1, ymm13
	vpsllvd ymm1, ymm1, ymm9
	vpaddd ymm4, ymm4, ymm1
	vmovdqu ymm0, YMMWORD PTR [rdi+64]
	vpslld ymm1, ymm0, 8
	vpslld ymm2, ymm0, 6
	vpaddd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 2
	vpaddd ymm2, ymm2, ymm0
	vpsubd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 19
	vpand ymm1, ymm1, ymm13
	vpsllvd ymm1, ymm1, ymm10
	vpaddd ymm4, ymm4, ymm1
	vmovdqu ymm0, YMMWORD PTR [rdi+96]
	vpslld ymm1, ymm0, 8
	vpslld ymm2, ymm0, 6
	vpaddd ymm1, ymm1, ymm2
	vpslld ymm2, ymm0, 2
	vpaddd ymm2, ymm2, ymm0
	vpsubd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 19
	vpand ymm1, ymm1, ymm13
	vpsllvd ymm1, ymm1, ymm11
	vpaddd ymm4, ymm4, ymm1
	vpsrlq ymm1, ymm4, 32
	vpaddd ymm4, ymm4, ymm1
	vpsrldq ymm1, ymm4, 8
	vpaddd ymm4, ymm4, ymm1
	vextracti128 xmm1, ymm4, 1
	vpaddd xmm4, xmm4, xmm1
	movq rax, xmm4
	mov DWORD PTR [r8], eax
	add rdi, 128
	add r8, 4
	sub rcx, 1
	jne 239b
	vzeroupper
234:
	mov r15, QWORD PTR [rbx+14376]
	mov r14, QWORD PTR [rbx+14368]
	mov r13, QWORD PTR [rbx+14360]
	mov r12, QWORD PTR [rbx+14352]
	mov rbp, QWORD PTR [rbx+14344]
	mov rbx, QWORD PTR [rbx+14336]
	ret
	.p2align 6
