// The functions of `src/internal/vg_chacha20_poly1305_open_body_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_open_body_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov eax, eax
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
	cmp r13, 449
	jb 20f
	jmp 21f
20:
	mov rdx, r13
21:
	add rdx, 64
	vpxor ymm0, ymm0, ymm0
	mov ecx, 0
22:
	vmovdqu YMMWORD PTR [r15+rcx*1+672], ymm0
	add rcx, 32
	cmp rcx, rdx
	jb 22b
	vzeroupper
	mov rdi, r15
	add rdi, 608
	mov rsi, r15
	add rsi, 672
	mov rcx, r15
	add rcx, 128
	mov rax, r13
	sub rax, 1
	and rax, 511
	cmp r13, 449
	jb 23f
	sub rax, 64
	cmp rax, 128
	jb 25f
	mov rcx, r15
	add rcx, 672
	mov rax, 0
	mov QWORD PTR [rcx+224], rax
	mov rax, 0
	mov QWORD PTR [rcx+232], rax
	mov rax, 0
	mov QWORD PTR [rcx+240], rax
	mov rax, 0
	mov QWORD PTR [rcx+248], rax
	mov rax, r13
	shr rax, 9
	shl rax, 3
	add rax, 1
	mov DWORD PTR [rcx+240], eax
	movabs rax, 361421592464458498
	mov QWORD PTR [rcx+128], rax
	movabs rax, 940142975169071882
	mov QWORD PTR [rcx+136], rax
	movabs rax, 361421592464458498
	mov QWORD PTR [rcx+144], rax
	movabs rax, 940142975169071882
	mov QWORD PTR [rcx+152], rax
	movabs rax, 433757367256023043
	mov QWORD PTR [rcx+160], rax
	movabs rax, 1012478749960636427
	mov QWORD PTR [rcx+168], rax
	movabs rax, 433757367256023043
	mov QWORD PTR [rcx+176], rax
	movabs rax, 1012478749960636427
	mov QWORD PTR [rcx+184], rax
	movabs rax, 4294967296
	mov QWORD PTR [rcx+192], rax
	movabs rax, 12884901890
	mov QWORD PTR [rcx+200], rax
	movabs rax, 21474836484
	mov QWORD PTR [rcx+208], rax
	movabs rax, 30064771078
	mov QWORD PTR [rcx+216], rax
	mov r9, rcx
	vmovdqu ymm8, YMMWORD PTR [r9+128]
	vmovdqu ymm9, YMMWORD PTR [r9+160]
	vmovdqu ymm12, YMMWORD PTR [r9+224]
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vbroadcasti128 ymm1, XMMWORD PTR [rdi+16]
	vbroadcasti128 ymm2, XMMWORD PTR [rdi+32]
	vbroadcasti128 ymm3, XMMWORD PTR [rdi+48]
	vpaddd ymm3, ymm3, ymm12
	mov eax, 10
27:
	vpaddd ymm0, ymm0, ymm1
	vpxor ymm3, ymm3, ymm0
	vpshufb ymm3, ymm3, ymm8
	vpaddd ymm2, ymm2, ymm3
	vpxor ymm1, ymm1, ymm2
	vpslld ymm10, ymm1, 12
	vpsrld ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vpaddd ymm0, ymm0, ymm1
	vpxor ymm3, ymm3, ymm0
	vpshufb ymm3, ymm3, ymm9
	vpaddd ymm2, ymm2, ymm3
	vpxor ymm1, ymm1, ymm2
	vpslld ymm10, ymm1, 7
	vpsrld ymm1, ymm1, 25
	vpor ymm1, ymm1, ymm10
	vpshufd ymm1, ymm1, 57
	vpshufd ymm2, ymm2, 78
	vpshufd ymm3, ymm3, 147
	vpaddd ymm0, ymm0, ymm1
	vpxor ymm3, ymm3, ymm0
	vpshufb ymm3, ymm3, ymm8
	vpaddd ymm2, ymm2, ymm3
	vpxor ymm1, ymm1, ymm2
	vpslld ymm10, ymm1, 12
	vpsrld ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vpaddd ymm0, ymm0, ymm1
	vpxor ymm3, ymm3, ymm0
	vpshufb ymm3, ymm3, ymm9
	vpaddd ymm2, ymm2, ymm3
	vpxor ymm1, ymm1, ymm2
	vpslld ymm10, ymm1, 7
	vpsrld ymm1, ymm1, 25
	vpor ymm1, ymm1, ymm10
	vpshufd ymm1, ymm1, 147
	vpshufd ymm2, ymm2, 78
	vpshufd ymm3, ymm3, 57
	sub eax, 1
	jne 27b
	vmovdqu ymm12, YMMWORD PTR [r9+224]
	vbroadcasti128 ymm10, XMMWORD PTR [rdi]
	vpaddd ymm0, ymm0, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+16]
	vpaddd ymm1, ymm1, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+32]
	vpaddd ymm2, ymm2, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+48]
	vpaddd ymm11, ymm10, ymm12
	vpaddd ymm3, ymm3, ymm11
	vperm2i128 ymm10, ymm0, ymm1, 32
	vmovdqu YMMWORD PTR [r9], ymm10
	vperm2i128 ymm10, ymm2, ymm3, 32
	vmovdqu YMMWORD PTR [r9+32], ymm10
	vperm2i128 ymm10, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r9+64], ymm10
	vperm2i128 ymm10, ymm2, ymm3, 49
	vmovdqu YMMWORD PTR [r9+96], ymm10
	vzeroupper
	mov rsi, r15
	add rsi, 128
	mov eax, 0
	mov eax, eax
	mov eax, eax
	jmp 26f
25:
	mov rcx, r15
	add rcx, 672
	mov rax, 0
	mov QWORD PTR [rcx+224], rax
	mov rax, 0
	mov QWORD PTR [rcx+232], rax
	mov rax, 0
	mov QWORD PTR [rcx+240], rax
	mov rax, 0
	mov QWORD PTR [rcx+248], rax
	mov rax, 0
	mov QWORD PTR [rcx+256], rax
	mov rax, 0
	mov QWORD PTR [rcx+264], rax
	mov rax, 0
	mov QWORD PTR [rcx+272], rax
	mov rax, 0
	mov QWORD PTR [rcx+280], rax
	mov rax, r13
	shr rax, 9
	shl rax, 3
	add rax, 1
	mov DWORD PTR [rcx+240], eax
	add rax, 1
	mov DWORD PTR [rcx+256], eax
	add rax, 1
	mov DWORD PTR [rcx+272], eax
	movabs rax, 361421592464458498
	mov QWORD PTR [rcx+128], rax
	movabs rax, 940142975169071882
	mov QWORD PTR [rcx+136], rax
	movabs rax, 361421592464458498
	mov QWORD PTR [rcx+144], rax
	movabs rax, 940142975169071882
	mov QWORD PTR [rcx+152], rax
	movabs rax, 433757367256023043
	mov QWORD PTR [rcx+160], rax
	movabs rax, 1012478749960636427
	mov QWORD PTR [rcx+168], rax
	movabs rax, 433757367256023043
	mov QWORD PTR [rcx+176], rax
	movabs rax, 1012478749960636427
	mov QWORD PTR [rcx+184], rax
	movabs rax, 4294967296
	mov QWORD PTR [rcx+192], rax
	movabs rax, 12884901890
	mov QWORD PTR [rcx+200], rax
	movabs rax, 21474836484
	mov QWORD PTR [rcx+208], rax
	movabs rax, 30064771078
	mov QWORD PTR [rcx+216], rax
	mov r9, rcx
	vmovdqu ymm8, YMMWORD PTR [r9+128]
	vmovdqu ymm9, YMMWORD PTR [r9+160]
	vmovdqu ymm12, YMMWORD PTR [r9+224]
	vmovdqu ymm13, YMMWORD PTR [r9+256]
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vbroadcasti128 ymm1, XMMWORD PTR [rdi+16]
	vbroadcasti128 ymm2, XMMWORD PTR [rdi+32]
	vbroadcasti128 ymm3, XMMWORD PTR [rdi+48]
	vpor ymm4, ymm0, ymm0
	vpor ymm5, ymm1, ymm1
	vpor ymm6, ymm2, ymm2
	vpaddd ymm7, ymm3, ymm13
	vpaddd ymm3, ymm3, ymm12
	mov eax, 10
28:
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm4, ymm4, ymm5
	vpxor ymm3, ymm3, ymm0
	vpxor ymm7, ymm7, ymm4
	vpshufb ymm3, ymm3, ymm8
	vpshufb ymm7, ymm7, ymm8
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm6, ymm6, ymm7
	vpxor ymm1, ymm1, ymm2
	vpxor ymm5, ymm5, ymm6
	vpslld ymm10, ymm1, 12
	vpsrld ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vpslld ymm11, ymm5, 12
	vpsrld ymm5, ymm5, 20
	vpor ymm5, ymm5, ymm11
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm4, ymm4, ymm5
	vpxor ymm3, ymm3, ymm0
	vpxor ymm7, ymm7, ymm4
	vpshufb ymm3, ymm3, ymm9
	vpshufb ymm7, ymm7, ymm9
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm6, ymm6, ymm7
	vpxor ymm1, ymm1, ymm2
	vpxor ymm5, ymm5, ymm6
	vpslld ymm10, ymm1, 7
	vpsrld ymm1, ymm1, 25
	vpor ymm1, ymm1, ymm10
	vpslld ymm11, ymm5, 7
	vpsrld ymm5, ymm5, 25
	vpor ymm5, ymm5, ymm11
	vpshufd ymm1, ymm1, 57
	vpshufd ymm2, ymm2, 78
	vpshufd ymm3, ymm3, 147
	vpshufd ymm5, ymm5, 57
	vpshufd ymm6, ymm6, 78
	vpshufd ymm7, ymm7, 147
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm4, ymm4, ymm5
	vpxor ymm3, ymm3, ymm0
	vpxor ymm7, ymm7, ymm4
	vpshufb ymm3, ymm3, ymm8
	vpshufb ymm7, ymm7, ymm8
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm6, ymm6, ymm7
	vpxor ymm1, ymm1, ymm2
	vpxor ymm5, ymm5, ymm6
	vpslld ymm10, ymm1, 12
	vpsrld ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vpslld ymm11, ymm5, 12
	vpsrld ymm5, ymm5, 20
	vpor ymm5, ymm5, ymm11
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm4, ymm4, ymm5
	vpxor ymm3, ymm3, ymm0
	vpxor ymm7, ymm7, ymm4
	vpshufb ymm3, ymm3, ymm9
	vpshufb ymm7, ymm7, ymm9
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm6, ymm6, ymm7
	vpxor ymm1, ymm1, ymm2
	vpxor ymm5, ymm5, ymm6
	vpslld ymm10, ymm1, 7
	vpsrld ymm1, ymm1, 25
	vpor ymm1, ymm1, ymm10
	vpslld ymm11, ymm5, 7
	vpsrld ymm5, ymm5, 25
	vpor ymm5, ymm5, ymm11
	vpshufd ymm1, ymm1, 147
	vpshufd ymm2, ymm2, 78
	vpshufd ymm3, ymm3, 57
	vpshufd ymm5, ymm5, 147
	vpshufd ymm6, ymm6, 78
	vpshufd ymm7, ymm7, 57
	sub eax, 1
	jne 28b
	vmovdqu ymm12, YMMWORD PTR [r9+224]
	vmovdqu ymm13, YMMWORD PTR [r9+256]
	vbroadcasti128 ymm10, XMMWORD PTR [rdi]
	vpaddd ymm0, ymm0, ymm10
	vpaddd ymm4, ymm4, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+16]
	vpaddd ymm1, ymm1, ymm10
	vpaddd ymm5, ymm5, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+32]
	vpaddd ymm2, ymm2, ymm10
	vpaddd ymm6, ymm6, ymm10
	vbroadcasti128 ymm10, XMMWORD PTR [rdi+48]
	vpaddd ymm11, ymm10, ymm12
	vpaddd ymm3, ymm3, ymm11
	vpaddd ymm11, ymm10, ymm13
	vpaddd ymm7, ymm7, ymm11
	vperm2i128 ymm10, ymm0, ymm1, 32
	vmovdqu YMMWORD PTR [r9], ymm10
	vperm2i128 ymm10, ymm2, ymm3, 32
	vmovdqu YMMWORD PTR [r9+32], ymm10
	vperm2i128 ymm10, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r9+64], ymm10
	vperm2i128 ymm10, ymm2, ymm3, 49
	vmovdqu YMMWORD PTR [r9+96], ymm10
	vperm2i128 ymm10, ymm4, ymm5, 32
	vmovdqu YMMWORD PTR [r9+128], ymm10
	vperm2i128 ymm10, ymm6, ymm7, 32
	vmovdqu YMMWORD PTR [r9+160], ymm10
	vperm2i128 ymm10, ymm4, ymm5, 49
	vmovdqu YMMWORD PTR [r9+192], ymm10
	vperm2i128 ymm10, ymm6, ymm7, 49
	vmovdqu YMMWORD PTR [r9+224], ymm10
	vzeroupper
	mov rsi, r15
	add rsi, 128
26:
	jmp 24f
23:
	mov r8, rsi
	call {vg_chacha20_xor_avx2}
24:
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
	je 29f
	call {vg_poly1305_blocks_avx2}
	mov r15, rdi
	sub r15, 448
29:
	mov rdx, rbp
	and rdx, 15
	jne 210f
	je 212f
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
212:
211:
	mov QWORD PTR [r15+592], rbp
	mov QWORD PTR [r15+600], r13
	cmp r13, 449
	jb 219f
	mov eax, 1
	mov DWORD PTR [r15+112], eax
	mov rdi, r15
	add rdi, 64
	mov rsi, r12
	mov rdx, r13
	mov rcx, r15
	add rcx, 128
	cmp rdx, 512
	jb 221f
	call {vg_chacha20_poly1305_enter}
223:
	call {vg_chacha20_poly1305_setup}
	mov edi, 2
	call {vg_chacha20_poly1305_rounds4_avx2}
	mov edi, 8
	call {vg_chacha20_poly1305_rounds3_avx2}
	sub rsi, 512
	mov rdi, rcx
	sub rdi, 64
	mov r12, r11
	mov r11, QWORD PTR [rcx+408]
	sub r11, QWORD PTR [rcx+392]
	call {vg_chacha20_poly1305_finish_open}
	jae 223b
	mov edx, 0
	mov edx, 0
	mov edx, 0
	mov edx, 0
	mov edx, 0
	mov edx, 0
	mov edx, 0
	mov edx, 0
	mov edx, 0
	mov edx, edx
	mov edx, edx
	mov rdx, QWORD PTR [rcx+416]
	sub rdx, 193
	cmp rdx, 319
	jb 224f
	mov rax, r11
	add rax, 5
	mov rdx, rbx
	adc rdx, 0
	mov r12, rbp
	adc r12, 0
	mov r13, r12
	shr r13, 2
	mov r14d, 0
	sub r14, r13
	and r12, 3
	xor rax, r11
	and rax, r14
	xor r11, rax
	xor rdx, rbx
	and rdx, r14
	xor rbx, rdx
	xor r12, rbp
	and r12, r14
	xor rbp, r12
	mov QWORD PTR [rcx+320], r11
	mov QWORD PTR [rcx+328], rbx
	mov QWORD PTR [rcx+336], rbp
	mov rbx, rsi
	mov rbp, QWORD PTR [rcx+416]
	mov rdx, QWORD PTR [rcx+416]
	mov r12, QWORD PTR [rcx+392]
	mov r13, QWORD PTR [rcx+400]
	mov r14, QWORD PTR [rcx+408]
	mov r15, rcx
	sub r15, 128
	jmp 225f
224:
	cmp rdx, 64
	jb 226f
	cmp rdx, 192
	jb 228f
	call {vg_chacha20_poly1305_setup}
	mov edi, 6
	call {vg_chacha20_poly1305_rounds4_avx2}
	sub rsi, 384
	mov edi, 4
	call {vg_chacha20_poly1305_rounds0_avx2}
	mov rdi, rcx
	sub rdi, 64
	call {vg_chacha20_poly1305_finish_store}
	mov rax, r11
	add rax, 5
	mov rdx, rbx
	adc rdx, 0
	mov r12, rbp
	adc r12, 0
	mov r13, r12
	shr r13, 2
	mov r14d, 0
	sub r14, r13
	and r12, 3
	xor rax, r11
	and rax, r14
	xor r11, rax
	xor rdx, rbx
	and rdx, r14
	xor rbx, rdx
	xor r12, rbp
	and r12, r14
	xor rbp, r12
	mov QWORD PTR [rcx+320], r11
	mov QWORD PTR [rcx+328], rbx
	mov QWORD PTR [rcx+336], rbp
	mov rbx, rsi
	add rbx, 384
	mov rbp, QWORD PTR [rcx+416]
	sub rbp, 384
	mov r12, QWORD PTR [rcx+392]
	mov r13, QWORD PTR [rcx+400]
	mov r14, QWORD PTR [rcx+408]
	mov r15, rcx
	sub r15, 128
	vzeroupper
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov eax, eax
	mov eax, eax
	jmp 229f
228:
	call {vg_chacha20_poly1305_setup_three}
	mov edi, 4
	call {vg_chacha20_poly1305_rounds4_three}
	sub rsi, 256
	mov edi, 6
	call {vg_chacha20_poly1305_rounds0_three}
	mov rdi, rcx
	sub rdi, 64
	call {vg_chacha20_poly1305_finish_open_three}
229:
	jmp 227f
226:
	call {vg_chacha20_poly1305_setup_two}
	mov edi, 3
	call {vg_chacha20_poly1305_rounds4_two}
	sub rsi, 192
	mov edi, 7
	call {vg_chacha20_poly1305_rounds0_two}
	mov rdi, rcx
	sub rdi, 64
	call {vg_chacha20_poly1305_finish_open_two}
227:
225:
	jmp 222f
221:
	call {vg_chacha20_poly1305_enter}
	call {vg_chacha20_poly1305_setup}
	mov edi, 1
	call {vg_chacha20_poly1305_rounds4_avx2}
	mov edi, 8
	call {vg_chacha20_poly1305_rounds3_avx2}
	vpaddd ymm0, ymm0, ymm4
	vpxor ymm8, ymm8, ymm0
	vpshufb ymm8, ymm8, ymm15
	vpaddd ymm12, ymm12, ymm8
	vpxor ymm4, ymm4, ymm12
	vpslld ymm14, ymm4, 12
	vpsrld ymm4, ymm4, 20
	vpor ymm4, ymm4, ymm14
	vpaddd ymm0, ymm0, ymm4
	vpxor ymm8, ymm8, ymm0
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm8, ymm8, ymm14
	vpaddd ymm12, ymm12, ymm8
	vpxor ymm4, ymm4, ymm12
	vpslld ymm14, ymm4, 7
	vpsrld ymm4, ymm4, 25
	vpor ymm4, ymm4, ymm14
	vpaddd ymm1, ymm1, ymm5
	vpxor ymm9, ymm9, ymm1
	vpshufb ymm9, ymm9, ymm15
	vpaddd ymm13, ymm13, ymm9
	vpxor ymm5, ymm5, ymm13
	vpslld ymm14, ymm5, 12
	vpsrld ymm5, ymm5, 20
	vpor ymm5, ymm5, ymm14
	vpaddd ymm1, ymm1, ymm5
	vpxor ymm9, ymm9, ymm1
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm9, ymm9, ymm14
	vpaddd ymm13, ymm13, ymm9
	vpxor ymm5, ymm5, ymm13
	vpslld ymm14, ymm5, 7
	vpsrld ymm5, ymm5, 25
	vpor ymm5, ymm5, ymm14
	vmovdqu YMMWORD PTR [rcx], ymm12
	vmovdqu YMMWORD PTR [rcx+32], ymm13
	vmovdqu ymm12, YMMWORD PTR [rcx+64]
	vmovdqu ymm13, YMMWORD PTR [rcx+96]
	vpaddd ymm2, ymm2, ymm6
	vpxor ymm10, ymm10, ymm2
	vpshufb ymm10, ymm10, ymm15
	vpaddd ymm12, ymm12, ymm10
	vpxor ymm6, ymm6, ymm12
	vpslld ymm14, ymm6, 12
	vpsrld ymm6, ymm6, 20
	vpor ymm6, ymm6, ymm14
	vpaddd ymm2, ymm2, ymm6
	vpxor ymm10, ymm10, ymm2
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm10, ymm10, ymm14
	vpaddd ymm12, ymm12, ymm10
	vpxor ymm6, ymm6, ymm12
	vpslld ymm14, ymm6, 7
	vpsrld ymm6, ymm6, 25
	vpor ymm6, ymm6, ymm14
	vpaddd ymm3, ymm3, ymm7
	vpxor ymm11, ymm11, ymm3
	vpshufb ymm11, ymm11, ymm15
	vpaddd ymm13, ymm13, ymm11
	vpxor ymm7, ymm7, ymm13
	vpslld ymm14, ymm7, 12
	vpsrld ymm7, ymm7, 20
	vpor ymm7, ymm7, ymm14
	vpaddd ymm3, ymm3, ymm7
	vpxor ymm11, ymm11, ymm3
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm11, ymm11, ymm14
	vpaddd ymm13, ymm13, ymm11
	vpxor ymm7, ymm7, ymm13
	vpslld ymm14, ymm7, 7
	vpsrld ymm7, ymm7, 25
	vpor ymm7, ymm7, ymm14
	vpaddd ymm0, ymm0, ymm5
	vpxor ymm11, ymm11, ymm0
	vpshufb ymm11, ymm11, ymm15
	vpaddd ymm12, ymm12, ymm11
	vpxor ymm5, ymm5, ymm12
	vpslld ymm14, ymm5, 12
	vpsrld ymm5, ymm5, 20
	vpor ymm5, ymm5, ymm14
	vpaddd ymm0, ymm0, ymm5
	vpxor ymm11, ymm11, ymm0
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm11, ymm11, ymm14
	vpaddd ymm12, ymm12, ymm11
	vpxor ymm5, ymm5, ymm12
	vpslld ymm14, ymm5, 7
	vpsrld ymm5, ymm5, 25
	vpor ymm5, ymm5, ymm14
	vpaddd ymm1, ymm1, ymm6
	vpxor ymm8, ymm8, ymm1
	vpshufb ymm8, ymm8, ymm15
	vpaddd ymm13, ymm13, ymm8
	vpxor ymm6, ymm6, ymm13
	vpslld ymm14, ymm6, 12
	vpsrld ymm6, ymm6, 20
	vpor ymm6, ymm6, ymm14
	vpaddd ymm1, ymm1, ymm6
	vpxor ymm8, ymm8, ymm1
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm8, ymm8, ymm14
	vpaddd ymm13, ymm13, ymm8
	vpxor ymm6, ymm6, ymm13
	vpslld ymm14, ymm6, 7
	vpsrld ymm6, ymm6, 25
	vpor ymm6, ymm6, ymm14
	vmovdqu YMMWORD PTR [rcx+64], ymm12
	vmovdqu YMMWORD PTR [rcx+96], ymm13
	vmovdqu ymm12, YMMWORD PTR [rcx]
	vmovdqu ymm13, YMMWORD PTR [rcx+32]
	vpaddd ymm2, ymm2, ymm7
	vpxor ymm9, ymm9, ymm2
	vpshufb ymm9, ymm9, ymm15
	vpaddd ymm12, ymm12, ymm9
	vpxor ymm7, ymm7, ymm12
	vpslld ymm14, ymm7, 12
	vpsrld ymm7, ymm7, 20
	vpor ymm7, ymm7, ymm14
	vpaddd ymm2, ymm2, ymm7
	vpxor ymm9, ymm9, ymm2
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm9, ymm9, ymm14
	vpaddd ymm12, ymm12, ymm9
	vpxor ymm7, ymm7, ymm12
	vpslld ymm14, ymm7, 7
	vpsrld ymm7, ymm7, 25
	vpor ymm7, ymm7, ymm14
	vpaddd ymm3, ymm3, ymm4
	vpxor ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymm15
	vpaddd ymm13, ymm13, ymm10
	vpxor ymm4, ymm4, ymm13
	vpslld ymm14, ymm4, 12
	vpsrld ymm4, ymm4, 20
	vpor ymm4, ymm4, ymm14
	vpaddd ymm3, ymm3, ymm4
	vpxor ymm10, ymm10, ymm3
	vmovdqu ymm14, YMMWORD PTR [rcx+160]
	vpshufb ymm10, ymm10, ymm14
	vpaddd ymm13, ymm13, ymm10
	vpxor ymm4, ymm4, ymm13
	vpslld ymm14, ymm4, 7
	vpsrld ymm4, ymm4, 25
	vpor ymm4, ymm4, ymm14
	sub rsi, 448
	mov rdi, rcx
	sub rdi, 64
	call {vg_chacha20_poly1305_finish_store}
	mov rax, r11
	add rax, 5
	mov rdx, rbx
	adc rdx, 0
	mov r12, rbp
	adc r12, 0
	mov r13, r12
	shr r13, 2
	mov r14d, 0
	sub r14, r13
	and r12, 3
	xor rax, r11
	and rax, r14
	xor r11, rax
	xor rdx, rbx
	and rdx, r14
	xor rbx, rdx
	xor r12, rbp
	and r12, r14
	xor rbp, r12
	mov QWORD PTR [rcx+320], r11
	mov QWORD PTR [rcx+328], rbx
	mov QWORD PTR [rcx+336], rbp
	mov rbx, rsi
	add rbx, 448
	mov rbp, QWORD PTR [rcx+416]
	sub rbp, 448
	mov r12, QWORD PTR [rcx+392]
	mov r13, QWORD PTR [rcx+400]
	mov r14, QWORD PTR [rcx+408]
	mov r15, rcx
	sub r15, 128
	vzeroupper
222:
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov rax, rax
	mov rdi, r15
	add rdi, 448
	mov rsi, rbx
	mov rdx, rbp
	shr rdx, 4
	je 230f
	call {vg_poly1305_blocks_avx2}
	mov r15, rdi
	sub r15, 448
230:
	mov rdx, rbp
	and rdx, 15
	jne 231f
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 592
	mov edx, 1
	call {vg_poly1305_blocks_avx2}
	mov r15, rdi
	sub r15, 448
232:
	cmp r13, 512
	jb 238f
	mov rax, r13
	and rax, 511
	sub rax, 193
	cmp rax, 64
	jb 240f
	mov rax, r13
	and rax, 511
	sub rax, 1
	cmp rax, 511
	jb 242f
	mov rdi, r15
	add rdi, 64
	mov rsi, rbx
	mov rdx, rbp
	mov rcx, r15
	add rcx, 128
	mov r11, r14
	sub r11, r12
	mov r8, r11
	add r8, rsi
	call {vg_chacha20_xor_avx2}
	jmp 243f
242:
	mov rdx, r13
	and rdx, 511
	mov r10, r14
	add r10, r13
	sub r10, rdx
	mov r11, r12
	add r11, r13
	sub r11, rdx
	mov rsi, r15
	add rsi, 736
	mov ecx, 0
	mov rax, rdx
	shr rax, 5
	je 244f
245:
	vmovdqu ymm0, YMMWORD PTR [r11+rcx*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1]
	vpxor ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [r10+rcx*1], ymm0
	add rcx, 32
	sub rax, 1
	jne 245b
244:
	mov rdi, r10
	add rdi, rcx
	add r11, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 246f
247:
	mov r8, QWORD PTR [r11+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 247b
246:
	cmp rcx, rdx
	je 248f
249:
	movzx eax, BYTE PTR [r11+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 249b
248:
	mov rsi, r15
	add rsi, 128
	mov rax, r13
	and rax, 511
	sub rax, 257
	cmp rax, 255
	jb 250f
	jmp 251f
250:
	mov edx, 576
	vpxor ymm0, ymm0, ymm0
	mov ecx, 0
252:
	vmovdqu YMMWORD PTR [r15+rcx*1+672], ymm0
	add rcx, 32
	cmp rcx, rdx
	jb 252b
	vzeroupper
	mov rax, rax
251:
243:
	jmp 241f
240:
	mov rdx, r13
	and rdx, 511
	mov r10, r14
	add r10, r13
	sub r10, rdx
	mov r11, r12
	add r11, r13
	sub r11, rdx
	mov rsi, r15
	add rsi, 128
	mov ecx, 0
	mov rax, rdx
	shr rax, 5
	je 253f
254:
	vmovdqu ymm0, YMMWORD PTR [r11+rcx*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1]
	vpxor ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [r10+rcx*1], ymm0
	add rcx, 32
	sub rax, 1
	jne 254b
253:
	mov rdi, r10
	add rdi, rcx
	add r11, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 255f
256:
	mov r8, QWORD PTR [r11+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 256b
255:
	cmp rcx, rdx
	je 257f
258:
	movzx eax, BYTE PTR [r11+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 258b
257:
	mov rsi, r15
	add rsi, 128
241:
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov eax, 0
	mov rax, rax
	mov rax, rax
	jmp 239f
238:
	mov rdx, r13
	and rdx, 511
	mov r10, r14
	add r10, r13
	sub r10, rdx
	mov r11, r12
	add r11, r13
	sub r11, rdx
	mov rsi, r15
	add rsi, 736
	mov ecx, 0
	mov rax, rdx
	shr rax, 5
	je 259f
260:
	vmovdqu ymm0, YMMWORD PTR [r11+rcx*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1]
	vpxor ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [r10+rcx*1], ymm0
	add rcx, 32
	sub rax, 1
	jne 260b
259:
	mov rdi, r10
	add rdi, rcx
	add r11, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 261f
262:
	mov r8, QWORD PTR [r11+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 262b
261:
	cmp rcx, rdx
	je 263f
264:
	movzx eax, BYTE PTR [r11+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 264b
263:
	mov rsi, r15
	add rsi, 128
	mov edx, 576
	vpxor ymm0, ymm0, ymm0
	mov ecx, 0
265:
	vmovdqu YMMWORD PTR [r15+rcx*1+672], ymm0
	add rcx, 32
	cmp rcx, rdx
	jb 265b
	vzeroupper
239:
	jmp 220f
219:
	mov rdi, r15
	add rdi, 448
	mov rsi, r12
	mov rdx, r13
	shr rdx, 4
	je 266f
	call {vg_poly1305_blocks_avx2}
	mov r15, rdi
	sub r15, 448
266:
	mov rdx, r13
	and rdx, 15
	jne 267f
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 592
	mov edx, 1
	call {vg_poly1305_blocks_avx2}
	mov r15, rdi
	sub r15, 448
268:
	mov rsi, r15
	add rsi, 736
	mov rdx, r13
	mov r10, r12
	mov ecx, 0
	mov rax, rdx
	shr rax, 5
	je 274f
275:
	vmovdqu ymm0, YMMWORD PTR [r10+rcx*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1]
	vpxor ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [r14+rcx*1], ymm0
	add rcx, 32
	sub rax, 1
	jne 275b
274:
	mov rdi, r14
	add rdi, rcx
	add r10, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 276f
277:
	mov r8, QWORD PTR [r10+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 277b
276:
	cmp rcx, rdx
	je 278f
279:
	movzx eax, BYTE PTR [r10+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 279b
278:
	mov rsi, r15
	add rsi, 128
220:
	mov r15, rsi
	sub r15, 128
	cmp r13, 449
	jb 280f
	mov edx, 512
	jmp 281f
280:
	mov rdx, r13
281:
	add rdx, 64
	vpxor ymm0, ymm0, ymm0
	mov ecx, 0
282:
	vmovdqu YMMWORD PTR [r15+rcx*1+672], ymm0
	add rcx, 32
	cmp rcx, rdx
	jb 282b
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
	je 283f
	jmp 284f
283:
	mov rdx, r14
	mov rcx, r13
	cmp rcx, 0
	je 285f
286:
	mov BYTE PTR [rdx], al
	add rdx, 1
	sub rcx, 1
	jne 286b
285:
284:
	mov r15, rdi
	sub r15, 448
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r13, QWORD PTR [r15+16]
	mov r14, QWORD PTR [r15+24]
	mov r12, QWORD PTR [r15+40]
	mov r15, QWORD PTR [r15+32]
	ret
210:
	.cfi_def_cfa_offset 8
	jne 213f
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov eax, 0
	add rax, 1
213:
	mov rsi, rbp
	sub rsi, rdx
	add rsi, rbx
	xor r9d, r9d
	cmp rdx, 8
	jb 214f
	mov rax, QWORD PTR [rsi]
	add rsi, 8
	sub rdx, 8
	je 216f
217:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 217b
216:
	jmp 215f
214:
218:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 218b
	mov rax, r9
	xor r9d, r9d
215:
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 576
	mov QWORD PTR [rsi], rax
	mov QWORD PTR [rsi+8], r9
	mov edx, 1
	call {vg_poly1305_blocks_avx2}
	mov r15, rdi
	sub r15, 448
	jmp 211b
231:
	.cfi_def_cfa_offset 8
	mov rsi, rbp
	sub rsi, rdx
	add rsi, rbx
	xor r9d, r9d
	cmp rdx, 8
	jb 233f
	mov rax, QWORD PTR [rsi]
	add rsi, 8
	sub rdx, 8
	je 235f
236:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 236b
235:
	jmp 234f
233:
237:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 237b
	mov rax, r9
	xor r9d, r9d
234:
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 576
	mov QWORD PTR [rsi], rax
	mov QWORD PTR [rsi+8], r9
	mov edx, 2
	call {vg_poly1305_blocks_avx2}
	mov r15, rdi
	sub r15, 448
	jmp 232b
267:
	.cfi_def_cfa_offset 8
	mov rsi, r13
	sub rsi, rdx
	add rsi, r12
	xor r9d, r9d
	cmp rdx, 8
	jb 269f
	mov rax, QWORD PTR [rsi]
	add rsi, 8
	sub rdx, 8
	je 271f
272:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 272b
271:
	jmp 270f
269:
273:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 273b
	mov rax, r9
	xor r9d, r9d
270:
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 576
	mov QWORD PTR [rsi], rax
	mov QWORD PTR [rsi+8], r9
	mov edx, 2
	call {vg_poly1305_blocks_avx2}
	mov r15, rdi
	sub r15, 448
	jmp 268b
	.cfi_endproc
	.p2align 6
