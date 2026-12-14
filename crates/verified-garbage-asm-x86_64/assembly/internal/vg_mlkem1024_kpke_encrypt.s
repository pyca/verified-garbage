// The functions of `src/internal/vg_mlkem1024_kpke_encrypt.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_kpke_encrypt:
	mov QWORD PTR [r9+19456], rbx
	mov QWORD PTR [r9+19464], rbp
	mov QWORD PTR [r9+19472], r12
	mov QWORD PTR [r9+19480], r13
	mov QWORD PTR [r9+19488], r14
	mov QWORD PTR [r9+19496], r15
	mov rbx, r9
	mov r15, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov rdi, r12
	add rdi, 0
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
20:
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
	jne 20b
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
	mov rdi, r12
	add rdi, 384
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
21:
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
	jne 21b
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
	mov rdi, r12
	add rdi, 768
	mov rsi, rbx
	add rsi, 10240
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
22:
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
	jne 22b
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
	mov rdi, r12
	add rdi, 1152
	mov rsi, rbx
	add rsi, 11264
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
23:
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
	jne 23b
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
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbp
	add rsi, 0
	mov rdx, rbx
	add rdx, 8192
	mov rcx, r13
	add rcx, 0
	mov r8, rbx
	add r8, 0
	mov QWORD PTR [r8+3072], rbp
	mov QWORD PTR [r8+3080], r12
	mov QWORD PTR [r8+3088], r13
	mov QWORD PTR [r8+3096], r14
	mov QWORD PTR [r8+3104], r15
	mov QWORD PTR [r8+3112], rbx
	mov rbx, r8
	mov rbp, rdi
	mov r12, rsi
	mov r13, rcx
	mov r15, rdx
	mov r14d, 4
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
	call {vg_mlkem16_ntt_acc16_avx2}
	mov r14d, 4
24:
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
25:
	vmovdqu ymm13, YMMWORD PTR [r8]
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+32]
	vpermq ymm0, ymm0, 216
	vpermq ymm1, ymm1, 216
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
	vmovdqu ymm0, YMMWORD PTR [rsi+2048]
	vmovdqu ymm1, YMMWORD PTR [rsi+2080]
	vpermq ymm0, ymm0, 216
	vpermq ymm1, ymm1, 216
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
	vmovdqu ymm0, YMMWORD PTR [rsi+4096]
	vmovdqu ymm1, YMMWORD PTR [rsi+4128]
	vpermq ymm0, ymm0, 216
	vpermq ymm1, ymm1, 216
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
	vmovdqu ymm0, YMMWORD PTR [rsi+6144]
	vmovdqu ymm1, YMMWORD PTR [rsi+6176]
	vpermq ymm0, ymm0, 216
	vpermq ymm1, ymm1, 216
	vmovdqu ymm6, YMMWORD PTR [rdx+1536]
	vmovdqu ymm10, YMMWORD PTR [rdx+1568]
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
	add rsi, 64
	add rdx, 64
	add rdi, 64
	add r8, 32
	sub rcx, 1
	jne 25b
	mov rdi, rbp
	mov rsi, rbx
	call {vg_mlkem16_inv_acc_avx2}
	add rbp, 1024
	add r12, 512
	sub r14, 1
	jne 24b
	mov rdi, rbp
	mov rsi, r15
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
26:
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
	vmovdqu ymm0, YMMWORD PTR [rsi+3072]
	vmovdqu ymm1, YMMWORD PTR [rsi+3104]
	vmovdqu ymm8, YMMWORD PTR [rsi+3136]
	vmovdqu ymm9, YMMWORD PTR [rsi+3168]
	vpackssdw ymm0, ymm0, ymm1
	vpackssdw ymm1, ymm8, ymm9
	vmovdqu ymm6, YMMWORD PTR [rdx+1536]
	vmovdqu ymm10, YMMWORD PTR [rdx+1568]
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
	jne 26b
	mov rdi, rbp
	mov rsi, rbx
	call {vg_mlkem16_inv_acc_avx2}
	mov rbp, QWORD PTR [rbx+3072]
	mov r12, QWORD PTR [rbx+3080]
	mov r13, QWORD PTR [rbx+3088]
	mov r14, QWORD PTR [rbx+3096]
	mov r15, QWORD PTR [rbx+3104]
	mov rbx, QWORD PTR [rbx+3112]
	mov rdi, rbx
	add rdi, 12288
	mov rsi, r13
	add rsi, 2048
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpxor ymm14, ymm14, ymm14
	mov ecx, 16
27:
	vmovdqu ymm2, YMMWORD PTR [rsi]
	vpermq ymm2, ymm2, 216
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpunpcklwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpunpckhwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	add rsi, 32
	sub rcx, 1
	jne 27b
	vzeroupper
	mov rdi, rbx
	add rdi, 12288
	mov esi, 11
	mov rdx, r15
	add rdx, 0
	mov ecx, 352
	mov r8, rdx
	mov eax, 1979217400
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 2359332
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 1321160383
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 536879104
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 134154239
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 134217729
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+1440]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm7, YMMWORD PTR [rax+1472]
	mov ecx, 16
28:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmullw ymm1, ymm0, ymm8
	vpaddw ymm2, ymm0, ymm9
	vpsllw ymm0, ymm0, 3
	vpmulhw ymm0, ymm0, ymm10
	vpsubw ymm3, ymm1, ymm2
	vpandn ymm1, ymm1, ymm3
	vpsrlw ymm1, ymm1, 15
	vpsubw ymm0, ymm0, ymm1
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vpsllvd ymm0, ymm0, ymm14
	vpsrldq ymm1, ymm0, 8
	vpsrlvq ymm0, ymm0, ymm7
	vpsllq ymm1, ymm1, 34
	vpaddq ymm0, ymm0, ymm1
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm2, xmm1, 11
	vpor xmm0, xmm0, xmm2
	vmovdqu XMMWORD PTR [r8], xmm0
	vpsrldq xmm1, xmm1, 5
	movq rax, xmm1
	mov DWORD PTR [r8+16], eax
	shr rax, 32
	mov WORD PTR [r8+20], ax
	add rdi, 64
	add r8, 22
	sub rcx, 1
	jne 28b
	vzeroupper
	mov rdi, rbx
	add rdi, 13312
	mov rsi, r13
	add rsi, 2560
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpxor ymm14, ymm14, ymm14
	mov ecx, 16
29:
	vmovdqu ymm2, YMMWORD PTR [rsi]
	vpermq ymm2, ymm2, 216
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpunpcklwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpunpckhwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	add rsi, 32
	sub rcx, 1
	jne 29b
	vzeroupper
	mov rdi, rbx
	add rdi, 13312
	mov esi, 11
	mov rdx, r15
	add rdx, 352
	mov ecx, 352
	mov r8, rdx
	mov eax, 1979217400
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 2359332
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 1321160383
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 536879104
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 134154239
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 134217729
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+1440]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm7, YMMWORD PTR [rax+1472]
	mov ecx, 16
210:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmullw ymm1, ymm0, ymm8
	vpaddw ymm2, ymm0, ymm9
	vpsllw ymm0, ymm0, 3
	vpmulhw ymm0, ymm0, ymm10
	vpsubw ymm3, ymm1, ymm2
	vpandn ymm1, ymm1, ymm3
	vpsrlw ymm1, ymm1, 15
	vpsubw ymm0, ymm0, ymm1
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vpsllvd ymm0, ymm0, ymm14
	vpsrldq ymm1, ymm0, 8
	vpsrlvq ymm0, ymm0, ymm7
	vpsllq ymm1, ymm1, 34
	vpaddq ymm0, ymm0, ymm1
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm2, xmm1, 11
	vpor xmm0, xmm0, xmm2
	vmovdqu XMMWORD PTR [r8], xmm0
	vpsrldq xmm1, xmm1, 5
	movq rax, xmm1
	mov DWORD PTR [r8+16], eax
	shr rax, 32
	mov WORD PTR [r8+20], ax
	add rdi, 64
	add r8, 22
	sub rcx, 1
	jne 210b
	vzeroupper
	mov rdi, rbx
	add rdi, 14336
	mov rsi, r13
	add rsi, 3072
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpxor ymm14, ymm14, ymm14
	mov ecx, 16
211:
	vmovdqu ymm2, YMMWORD PTR [rsi]
	vpermq ymm2, ymm2, 216
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpunpcklwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpunpckhwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	add rsi, 32
	sub rcx, 1
	jne 211b
	vzeroupper
	mov rdi, rbx
	add rdi, 14336
	mov esi, 11
	mov rdx, r15
	add rdx, 704
	mov ecx, 352
	mov r8, rdx
	mov eax, 1979217400
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 2359332
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 1321160383
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 536879104
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 134154239
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 134217729
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+1440]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm7, YMMWORD PTR [rax+1472]
	mov ecx, 16
212:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmullw ymm1, ymm0, ymm8
	vpaddw ymm2, ymm0, ymm9
	vpsllw ymm0, ymm0, 3
	vpmulhw ymm0, ymm0, ymm10
	vpsubw ymm3, ymm1, ymm2
	vpandn ymm1, ymm1, ymm3
	vpsrlw ymm1, ymm1, 15
	vpsubw ymm0, ymm0, ymm1
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vpsllvd ymm0, ymm0, ymm14
	vpsrldq ymm1, ymm0, 8
	vpsrlvq ymm0, ymm0, ymm7
	vpsllq ymm1, ymm1, 34
	vpaddq ymm0, ymm0, ymm1
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm2, xmm1, 11
	vpor xmm0, xmm0, xmm2
	vmovdqu XMMWORD PTR [r8], xmm0
	vpsrldq xmm1, xmm1, 5
	movq rax, xmm1
	mov DWORD PTR [r8+16], eax
	shr rax, 32
	mov WORD PTR [r8+20], ax
	add rdi, 64
	add r8, 22
	sub rcx, 1
	jne 212b
	vzeroupper
	mov rdi, rbx
	add rdi, 15360
	mov rsi, r13
	add rsi, 3584
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpxor ymm14, ymm14, ymm14
	mov ecx, 16
213:
	vmovdqu ymm2, YMMWORD PTR [rsi]
	vpermq ymm2, ymm2, 216
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpunpcklwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpunpckhwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	add rsi, 32
	sub rcx, 1
	jne 213b
	vzeroupper
	mov rdi, rbx
	add rdi, 15360
	mov esi, 11
	mov rdx, r15
	add rdx, 1056
	mov ecx, 352
	mov r8, rdx
	mov eax, 1979217400
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 2359332
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 1321160383
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 536879104
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 134154239
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 134217729
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+1440]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm7, YMMWORD PTR [rax+1472]
	mov ecx, 16
214:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmullw ymm1, ymm0, ymm8
	vpaddw ymm2, ymm0, ymm9
	vpsllw ymm0, ymm0, 3
	vpmulhw ymm0, ymm0, ymm10
	vpsubw ymm3, ymm1, ymm2
	vpandn ymm1, ymm1, ymm3
	vpsrlw ymm1, ymm1, 15
	vpsubw ymm0, ymm0, ymm1
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vpsllvd ymm0, ymm0, ymm14
	vpsrldq ymm1, ymm0, 8
	vpsrlvq ymm0, ymm0, ymm7
	vpsllq ymm1, ymm1, 34
	vpaddq ymm0, ymm0, ymm1
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm2, xmm1, 11
	vpor xmm0, xmm0, xmm2
	vmovdqu XMMWORD PTR [r8], xmm0
	vpsrldq xmm1, xmm1, 5
	movq rax, xmm1
	mov DWORD PTR [r8+16], eax
	shr rax, 32
	mov WORD PTR [r8+20], ax
	add rdi, 64
	add r8, 22
	sub rcx, 1
	jne 214b
	vzeroupper
	mov rdi, rbx
	add rdi, 16384
	mov rsi, r13
	add rsi, 4096
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpxor ymm14, ymm14, ymm14
	mov ecx, 16
215:
	vmovdqu ymm2, YMMWORD PTR [rsi]
	vpermq ymm2, ymm2, 216
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpunpcklwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpunpckhwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	add rsi, 32
	sub rcx, 1
	jne 215b
	vzeroupper
	mov rdi, r14
	add rdi, 0
	mov esi, 32
	mov edx, 1
	mov rcx, rbx
	add rcx, 17408
	mov edx, edx
	mov rsi, rcx
	cmp edx, 1
	je 216f
	cmp edx, 4
	je 218f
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
220:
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
	jne 220b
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
	jmp 219f
218:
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
221:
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
	jne 221b
	vzeroupper
219:
	jmp 217f
216:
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
222:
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
	jne 222b
	vzeroupper
217:
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 17408
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov ecx, 32
223:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rsi]
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 223b
	vzeroupper
	mov rdi, rbx
	add rdi, 16384
	mov esi, 5
	mov rdx, r15
	add rdx, 1408
	mov ecx, 160
	mov r8, rdx
	mov eax, 1321160383
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 67109888
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 2031647
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 2097153
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	mov eax, 67108865
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+1344]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm7, YMMWORD PTR [rax+1504]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+1536]
	mov ecx, 8
224:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmulhw ymm0, ymm0, ymm10
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vmovdqa ymm4, ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+64]
	vmovdqu ymm1, YMMWORD PTR [rdi+96]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmulhw ymm0, ymm0, ymm10
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vpackssdw ymm0, ymm4, ymm0
	vpmaddwd ymm0, ymm0, ymm8
	vpsllvd ymm0, ymm0, ymm14
	vpsrlq ymm0, ymm0, 12
	vextracti128 xmm1, ymm0, 1
	vpshufb xmm0, xmm0, xmm7
	vpshufb xmm2, xmm1, xmm9
	vpor xmm0, xmm0, xmm2
	vmovdqu XMMWORD PTR [r8], xmm0
	vpsrldq xmm1, xmm1, 9
	movq rax, xmm1
	mov DWORD PTR [r8+16], eax
	add rdi, 128
	add r8, 20
	sub rcx, 1
	jne 224b
	vzeroupper
	mov r15, QWORD PTR [rbx+19496]
	mov r14, QWORD PTR [rbx+19488]
	mov r13, QWORD PTR [rbx+19480]
	mov r12, QWORD PTR [rbx+19472]
	mov rbp, QWORD PTR [rbx+19464]
	mov rbx, QWORD PTR [rbx+19456]
	ret
	.p2align 6
