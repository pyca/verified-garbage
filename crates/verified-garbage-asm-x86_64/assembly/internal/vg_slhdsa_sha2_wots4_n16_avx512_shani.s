// The functions of `src/internal/vg_slhdsa_sha2_wots4_n16_avx512_shani.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_wots4_n16_avx512_shani:
	mov QWORD PTR [rdi+2400], rbx
	mov QWORD PTR [rdi+2408], r12
	mov QWORD PTR [rdi+2416], r13
	mov QWORD PTR [rdi+2424], r14
	mov QWORD PTR [rdi+2432], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, rcx
	mov QWORD PTR [rbx+2448], rdx
	mov r10, r12
	add r10, 0
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3332], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3844], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+3840], eax
	mov eax, 0
	mov DWORD PTR [rbx+3848], eax
	mov eax, 0
	mov DWORD PTR [rbx+3852], eax
	mov r10, r12
	add r10, 1
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3460], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6052], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+6048], eax
	mov eax, 0
	mov DWORD PTR [rbx+6056], eax
	mov eax, 0
	mov DWORD PTR [rbx+6060], eax
	mov r10, r12
	add r10, 2
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3588], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8260], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+8256], eax
	mov eax, 0
	mov DWORD PTR [rbx+8264], eax
	mov eax, 0
	mov DWORD PTR [rbx+8268], eax
	mov r10, r12
	add r10, 3
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3716], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10468], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+10464], eax
	mov eax, 0
	mov DWORD PTR [rbx+10472], eax
	mov eax, 0
	mov DWORD PTR [rbx+10476], eax
	mov r13d, 0
20:
	mov r8, rbx
	add r8, 63
	and r8, -64
	lea r9, {VG_SLHDSA_SHA256_K_AVX512}
	mov rax, QWORD PTR [rbx+3320]
	bswap rax
	movzx ecx, BYTE PTR [rbx+3315]
	shl rcx, 24
	mov rdx, rax
	shr rdx, 40
	or rcx, rdx
	mov DWORD PTR [r8+1472], ecx
	mov rdx, rax
	shr rdx, 8
	mov DWORD PTR [r8+1476], edx
	shl rax, 24
	or rax, 327680
	mov DWORD PTR [r8+1480], eax
	mov r14d, 0
	mov DWORD PTR [r8+1484], r14d
	mov DWORD PTR [r8+1488], r14d
	mov eax, 32768
	mov DWORD PTR [r8+1492], eax
	mov eax, 816
	mov DWORD PTR [r8+1496], eax
	mov eax, -1
	mov DWORD PTR [r8+1500], eax
	mov eax, DWORD PTR [rbx+3168]
	bswap eax
	mov DWORD PTR [r8], eax
	vpbroadcastd zmm8, DWORD PTR [r8]
	vmovdqu32 ZMMWORD PTR [r8], zmm8
	mov eax, DWORD PTR [rbx+3172]
	bswap eax
	mov DWORD PTR [r8+64], eax
	vpbroadcastd zmm8, DWORD PTR [r8+64]
	vmovdqu32 ZMMWORD PTR [r8+64], zmm8
	mov eax, DWORD PTR [rbx+3176]
	bswap eax
	mov DWORD PTR [r8+128], eax
	vpbroadcastd zmm8, DWORD PTR [r8+128]
	vmovdqu32 ZMMWORD PTR [r8+128], zmm8
	mov eax, DWORD PTR [rbx+3180]
	bswap eax
	mov DWORD PTR [r8+192], eax
	vpbroadcastd zmm8, DWORD PTR [r8+192]
	vmovdqu32 ZMMWORD PTR [r8+192], zmm8
	mov rax, r12
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+1280], eax
	mov rax, r13
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+1344], eax
	movzx eax, BYTE PTR [rbx+r13*1+30368]
	mov DWORD PTR [r8+1408], eax
	mov rax, r12
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+1284], eax
	mov rax, r13
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+1348], eax
	movzx eax, BYTE PTR [rbx+r13*1+30368]
	mov DWORD PTR [r8+1412], eax
	mov rax, r12
	add rax, 2
	shl rax, 16
	mov DWORD PTR [r8+1288], eax
	mov rax, r13
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+1352], eax
	movzx eax, BYTE PTR [rbx+r13*1+30368]
	mov DWORD PTR [r8+1416], eax
	mov rax, r12
	add rax, 3
	shl rax, 16
	mov DWORD PTR [r8+1292], eax
	mov rax, r13
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+1356], eax
	movzx eax, BYTE PTR [rbx+r13*1+30368]
	mov DWORD PTR [r8+1420], eax
	mov rax, r12
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+1296], eax
	mov rax, r13
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+1360], eax
	movzx eax, BYTE PTR [rbx+r13*1+30369]
	mov DWORD PTR [r8+1424], eax
	mov rax, r12
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+1300], eax
	mov rax, r13
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+1364], eax
	movzx eax, BYTE PTR [rbx+r13*1+30369]
	mov DWORD PTR [r8+1428], eax
	mov rax, r12
	add rax, 2
	shl rax, 16
	mov DWORD PTR [r8+1304], eax
	mov rax, r13
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+1368], eax
	movzx eax, BYTE PTR [rbx+r13*1+30369]
	mov DWORD PTR [r8+1432], eax
	mov rax, r12
	add rax, 3
	shl rax, 16
	mov DWORD PTR [r8+1308], eax
	mov rax, r13
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+1372], eax
	movzx eax, BYTE PTR [rbx+r13*1+30369]
	mov DWORD PTR [r8+1436], eax
	mov rax, r12
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+1312], eax
	mov rax, r13
	add rax, 2
	shl rax, 16
	mov DWORD PTR [r8+1376], eax
	movzx eax, BYTE PTR [rbx+r13*1+30370]
	mov DWORD PTR [r8+1440], eax
	mov rax, r12
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+1316], eax
	mov rax, r13
	add rax, 2
	shl rax, 16
	mov DWORD PTR [r8+1380], eax
	movzx eax, BYTE PTR [rbx+r13*1+30370]
	mov DWORD PTR [r8+1444], eax
	mov rax, r12
	add rax, 2
	shl rax, 16
	mov DWORD PTR [r8+1320], eax
	mov rax, r13
	add rax, 2
	shl rax, 16
	mov DWORD PTR [r8+1384], eax
	movzx eax, BYTE PTR [rbx+r13*1+30370]
	mov DWORD PTR [r8+1448], eax
	mov rax, r12
	add rax, 3
	shl rax, 16
	mov DWORD PTR [r8+1324], eax
	mov rax, r13
	add rax, 2
	shl rax, 16
	mov DWORD PTR [r8+1388], eax
	movzx eax, BYTE PTR [rbx+r13*1+30370]
	mov DWORD PTR [r8+1452], eax
	mov rax, r12
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+1328], eax
	mov rax, r13
	add rax, 3
	shl rax, 16
	mov DWORD PTR [r8+1392], eax
	movzx eax, BYTE PTR [rbx+r13*1+30371]
	mov DWORD PTR [r8+1456], eax
	mov rax, r12
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+1332], eax
	mov rax, r13
	add rax, 3
	shl rax, 16
	mov DWORD PTR [r8+1396], eax
	movzx eax, BYTE PTR [rbx+r13*1+30371]
	mov DWORD PTR [r8+1460], eax
	mov rax, r12
	add rax, 2
	shl rax, 16
	mov DWORD PTR [r8+1336], eax
	mov rax, r13
	add rax, 3
	shl rax, 16
	mov DWORD PTR [r8+1400], eax
	movzx eax, BYTE PTR [rbx+r13*1+30371]
	mov DWORD PTR [r8+1464], eax
	mov rax, r12
	add rax, 3
	shl rax, 16
	mov DWORD PTR [r8+1340], eax
	mov rax, r13
	add rax, 3
	shl rax, 16
	mov DWORD PTR [r8+1404], eax
	movzx eax, BYTE PTR [rbx+r13*1+30371]
	mov DWORD PTR [r8+1468], eax
21:
	vmovdqu32 zmm0, ZMMWORD PTR [r8]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+64]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+128]
	vmovdqu32 zmm3, ZMMWORD PTR [r8+192]
	vpsrld zmm8, zmm0, 16
	vpbroadcastd zmm9, DWORD PTR [r8+1484]
	vporq zmm8, zmm8, zmm9
	vmovdqu32 ZMMWORD PTR [r8+320], zmm8
	vpslld zmm8, zmm0, 16
	vpsrld zmm9, zmm1, 16
	vporq zmm8, zmm8, zmm9
	vmovdqu32 ZMMWORD PTR [r8+384], zmm8
	vpslld zmm8, zmm1, 16
	vpsrld zmm9, zmm2, 16
	vporq zmm8, zmm8, zmm9
	vmovdqu32 ZMMWORD PTR [r8+448], zmm8
	vpslld zmm8, zmm2, 16
	vpsrld zmm9, zmm3, 16
	vporq zmm8, zmm8, zmm9
	vmovdqu32 ZMMWORD PTR [r8+512], zmm8
	vpslld zmm8, zmm3, 16
	vpbroadcastd zmm9, DWORD PTR [r8+1492]
	vporq zmm8, zmm8, zmm9
	vmovdqu32 ZMMWORD PTR [r8+576], zmm8
	vpbroadcastd zmm8, DWORD PTR [r8+1472]
	vmovdqu32 ZMMWORD PTR [r8], zmm8
	vpbroadcastd zmm8, DWORD PTR [r8+1476]
	vmovdqu32 ZMMWORD PTR [r8+64], zmm8
	vpbroadcastd zmm8, DWORD PTR [r8+1480]
	vmovdqu32 ZMMWORD PTR [r8+128], zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1280]
	vmovdqu32 ZMMWORD PTR [r8+192], zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1344]
	vmovdqu32 ZMMWORD PTR [r8+256], zmm8
	vpxord zmm8, zmm8, zmm8
	vmovdqu32 ZMMWORD PTR [r8+640], zmm8
	vmovdqu32 ZMMWORD PTR [r8+704], zmm8
	vmovdqu32 ZMMWORD PTR [r8+768], zmm8
	vmovdqu32 ZMMWORD PTR [r8+832], zmm8
	vmovdqu32 ZMMWORD PTR [r8+896], zmm8
	vpbroadcastd zmm8, DWORD PTR [r8+1496]
	vmovdqu32 ZMMWORD PTR [r8+960], zmm8
	vpbroadcastd zmm0, DWORD PTR [rbx+1600]
	vpbroadcastd zmm1, DWORD PTR [rbx+1604]
	vpbroadcastd zmm2, DWORD PTR [rbx+1608]
	vpbroadcastd zmm3, DWORD PTR [rbx+1612]
	vpbroadcastd zmm4, DWORD PTR [rbx+1616]
	vpbroadcastd zmm5, DWORD PTR [rbx+1620]
	vpbroadcastd zmm6, DWORD PTR [rbx+1624]
	vpbroadcastd zmm7, DWORD PTR [rbx+1628]
	vmovdqu32 zmm9, ZMMWORD PTR [r8]
	vpaddd zmm7, zmm7, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9]
	vpaddd zmm7, zmm7, zmm8
	vprold zmm11, zmm4, 7
	vprold zmm10, zmm4, 26
	vprold zmm8, zmm4, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 202
	vpaddd zmm7, zmm7, zmm8
	vpaddd zmm3, zmm3, zmm7
	vprold zmm11, zmm0, 10
	vprold zmm10, zmm0, 30
	vprold zmm8, zmm0, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 232
	vpaddd zmm7, zmm7, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+64]
	vpaddd zmm6, zmm6, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+8]
	vpaddd zmm6, zmm6, zmm8
	vprold zmm11, zmm3, 7
	vprold zmm10, zmm3, 26
	vprold zmm8, zmm3, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 202
	vpaddd zmm6, zmm6, zmm8
	vpaddd zmm2, zmm2, zmm6
	vprold zmm11, zmm7, 10
	vprold zmm10, zmm7, 30
	vprold zmm8, zmm7, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 232
	vpaddd zmm6, zmm6, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+128]
	vpaddd zmm5, zmm5, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+16]
	vpaddd zmm5, zmm5, zmm8
	vprold zmm11, zmm2, 7
	vprold zmm10, zmm2, 26
	vprold zmm8, zmm2, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 202
	vpaddd zmm5, zmm5, zmm8
	vpaddd zmm1, zmm1, zmm5
	vprold zmm11, zmm6, 10
	vprold zmm10, zmm6, 30
	vprold zmm8, zmm6, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 232
	vpaddd zmm5, zmm5, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+192]
	vpaddd zmm4, zmm4, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+24]
	vpaddd zmm4, zmm4, zmm8
	vprold zmm11, zmm1, 7
	vprold zmm10, zmm1, 26
	vprold zmm8, zmm1, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 202
	vpaddd zmm4, zmm4, zmm8
	vpaddd zmm0, zmm0, zmm4
	vprold zmm11, zmm5, 10
	vprold zmm10, zmm5, 30
	vprold zmm8, zmm5, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 232
	vpaddd zmm4, zmm4, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+256]
	vpaddd zmm3, zmm3, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+32]
	vpaddd zmm3, zmm3, zmm8
	vprold zmm11, zmm0, 7
	vprold zmm10, zmm0, 26
	vprold zmm8, zmm0, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 202
	vpaddd zmm3, zmm3, zmm8
	vpaddd zmm7, zmm7, zmm3
	vprold zmm11, zmm4, 10
	vprold zmm10, zmm4, 30
	vprold zmm8, zmm4, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 232
	vpaddd zmm3, zmm3, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+320]
	vpaddd zmm2, zmm2, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+40]
	vpaddd zmm2, zmm2, zmm8
	vprold zmm11, zmm7, 7
	vprold zmm10, zmm7, 26
	vprold zmm8, zmm7, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 202
	vpaddd zmm2, zmm2, zmm8
	vpaddd zmm6, zmm6, zmm2
	vprold zmm11, zmm3, 10
	vprold zmm10, zmm3, 30
	vprold zmm8, zmm3, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 232
	vpaddd zmm2, zmm2, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+384]
	vpaddd zmm1, zmm1, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+48]
	vpaddd zmm1, zmm1, zmm8
	vprold zmm11, zmm6, 7
	vprold zmm10, zmm6, 26
	vprold zmm8, zmm6, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 202
	vpaddd zmm1, zmm1, zmm8
	vpaddd zmm5, zmm5, zmm1
	vprold zmm11, zmm2, 10
	vprold zmm10, zmm2, 30
	vprold zmm8, zmm2, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 232
	vpaddd zmm1, zmm1, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+448]
	vpaddd zmm0, zmm0, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+56]
	vpaddd zmm0, zmm0, zmm8
	vprold zmm11, zmm5, 7
	vprold zmm10, zmm5, 26
	vprold zmm8, zmm5, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 202
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm4, zmm4, zmm0
	vprold zmm11, zmm1, 10
	vprold zmm10, zmm1, 30
	vprold zmm8, zmm1, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 232
	vpaddd zmm0, zmm0, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+512]
	vpaddd zmm7, zmm7, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+64]
	vpaddd zmm7, zmm7, zmm8
	vprold zmm11, zmm4, 7
	vprold zmm10, zmm4, 26
	vprold zmm8, zmm4, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 202
	vpaddd zmm7, zmm7, zmm8
	vpaddd zmm3, zmm3, zmm7
	vprold zmm11, zmm0, 10
	vprold zmm10, zmm0, 30
	vprold zmm8, zmm0, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 232
	vpaddd zmm7, zmm7, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+576]
	vpaddd zmm6, zmm6, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+72]
	vpaddd zmm6, zmm6, zmm8
	vprold zmm11, zmm3, 7
	vprold zmm10, zmm3, 26
	vprold zmm8, zmm3, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 202
	vpaddd zmm6, zmm6, zmm8
	vpaddd zmm2, zmm2, zmm6
	vprold zmm11, zmm7, 10
	vprold zmm10, zmm7, 30
	vprold zmm8, zmm7, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 232
	vpaddd zmm6, zmm6, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+640]
	vpaddd zmm5, zmm5, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+80]
	vpaddd zmm5, zmm5, zmm8
	vprold zmm11, zmm2, 7
	vprold zmm10, zmm2, 26
	vprold zmm8, zmm2, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 202
	vpaddd zmm5, zmm5, zmm8
	vpaddd zmm1, zmm1, zmm5
	vprold zmm11, zmm6, 10
	vprold zmm10, zmm6, 30
	vprold zmm8, zmm6, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 232
	vpaddd zmm5, zmm5, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+704]
	vpaddd zmm4, zmm4, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+88]
	vpaddd zmm4, zmm4, zmm8
	vprold zmm11, zmm1, 7
	vprold zmm10, zmm1, 26
	vprold zmm8, zmm1, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 202
	vpaddd zmm4, zmm4, zmm8
	vpaddd zmm0, zmm0, zmm4
	vprold zmm11, zmm5, 10
	vprold zmm10, zmm5, 30
	vprold zmm8, zmm5, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 232
	vpaddd zmm4, zmm4, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+768]
	vpaddd zmm3, zmm3, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+96]
	vpaddd zmm3, zmm3, zmm8
	vprold zmm11, zmm0, 7
	vprold zmm10, zmm0, 26
	vprold zmm8, zmm0, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 202
	vpaddd zmm3, zmm3, zmm8
	vpaddd zmm7, zmm7, zmm3
	vprold zmm11, zmm4, 10
	vprold zmm10, zmm4, 30
	vprold zmm8, zmm4, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 232
	vpaddd zmm3, zmm3, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+832]
	vpaddd zmm2, zmm2, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+104]
	vpaddd zmm2, zmm2, zmm8
	vprold zmm11, zmm7, 7
	vprold zmm10, zmm7, 26
	vprold zmm8, zmm7, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 202
	vpaddd zmm2, zmm2, zmm8
	vpaddd zmm6, zmm6, zmm2
	vprold zmm11, zmm3, 10
	vprold zmm10, zmm3, 30
	vprold zmm8, zmm3, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 232
	vpaddd zmm2, zmm2, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+896]
	vpaddd zmm1, zmm1, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+112]
	vpaddd zmm1, zmm1, zmm8
	vprold zmm11, zmm6, 7
	vprold zmm10, zmm6, 26
	vprold zmm8, zmm6, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 202
	vpaddd zmm1, zmm1, zmm8
	vpaddd zmm5, zmm5, zmm1
	vprold zmm11, zmm2, 10
	vprold zmm10, zmm2, 30
	vprold zmm8, zmm2, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 232
	vpaddd zmm1, zmm1, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+960]
	vpaddd zmm0, zmm0, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+120]
	vpaddd zmm0, zmm0, zmm8
	vprold zmm11, zmm5, 7
	vprold zmm10, zmm5, 26
	vprold zmm8, zmm5, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 202
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm4, zmm4, zmm0
	vprold zmm11, zmm1, 10
	vprold zmm10, zmm1, 30
	vprold zmm8, zmm1, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 232
	vpaddd zmm0, zmm0, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+896]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+576]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+64]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8], zmm9
	vpaddd zmm7, zmm7, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+128]
	vpaddd zmm7, zmm7, zmm8
	vprold zmm11, zmm4, 7
	vprold zmm10, zmm4, 26
	vprold zmm8, zmm4, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 202
	vpaddd zmm7, zmm7, zmm8
	vpaddd zmm3, zmm3, zmm7
	vprold zmm11, zmm0, 10
	vprold zmm10, zmm0, 30
	vprold zmm8, zmm0, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 232
	vpaddd zmm7, zmm7, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+960]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+640]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+128]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+64]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+64], zmm9
	vpaddd zmm6, zmm6, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+136]
	vpaddd zmm6, zmm6, zmm8
	vprold zmm11, zmm3, 7
	vprold zmm10, zmm3, 26
	vprold zmm8, zmm3, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 202
	vpaddd zmm6, zmm6, zmm8
	vpaddd zmm2, zmm2, zmm6
	vprold zmm11, zmm7, 10
	vprold zmm10, zmm7, 30
	vprold zmm8, zmm7, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 232
	vpaddd zmm6, zmm6, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+704]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+192]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+128]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+128], zmm9
	vpaddd zmm5, zmm5, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+144]
	vpaddd zmm5, zmm5, zmm8
	vprold zmm11, zmm2, 7
	vprold zmm10, zmm2, 26
	vprold zmm8, zmm2, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 202
	vpaddd zmm5, zmm5, zmm8
	vpaddd zmm1, zmm1, zmm5
	vprold zmm11, zmm6, 10
	vprold zmm10, zmm6, 30
	vprold zmm8, zmm6, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 232
	vpaddd zmm5, zmm5, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+64]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+768]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+256]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+192]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+192], zmm9
	vpaddd zmm4, zmm4, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+152]
	vpaddd zmm4, zmm4, zmm8
	vprold zmm11, zmm1, 7
	vprold zmm10, zmm1, 26
	vprold zmm8, zmm1, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 202
	vpaddd zmm4, zmm4, zmm8
	vpaddd zmm0, zmm0, zmm4
	vprold zmm11, zmm5, 10
	vprold zmm10, zmm5, 30
	vprold zmm8, zmm5, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 232
	vpaddd zmm4, zmm4, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+128]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+832]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+320]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+256]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+256], zmm9
	vpaddd zmm3, zmm3, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+160]
	vpaddd zmm3, zmm3, zmm8
	vprold zmm11, zmm0, 7
	vprold zmm10, zmm0, 26
	vprold zmm8, zmm0, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 202
	vpaddd zmm3, zmm3, zmm8
	vpaddd zmm7, zmm7, zmm3
	vprold zmm11, zmm4, 10
	vprold zmm10, zmm4, 30
	vprold zmm8, zmm4, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 232
	vpaddd zmm3, zmm3, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+192]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+896]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+384]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+320]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+320], zmm9
	vpaddd zmm2, zmm2, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+168]
	vpaddd zmm2, zmm2, zmm8
	vprold zmm11, zmm7, 7
	vprold zmm10, zmm7, 26
	vprold zmm8, zmm7, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 202
	vpaddd zmm2, zmm2, zmm8
	vpaddd zmm6, zmm6, zmm2
	vprold zmm11, zmm3, 10
	vprold zmm10, zmm3, 30
	vprold zmm8, zmm3, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 232
	vpaddd zmm2, zmm2, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+256]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+960]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+448]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+384]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+384], zmm9
	vpaddd zmm1, zmm1, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+176]
	vpaddd zmm1, zmm1, zmm8
	vprold zmm11, zmm6, 7
	vprold zmm10, zmm6, 26
	vprold zmm8, zmm6, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 202
	vpaddd zmm1, zmm1, zmm8
	vpaddd zmm5, zmm5, zmm1
	vprold zmm11, zmm2, 10
	vprold zmm10, zmm2, 30
	vprold zmm8, zmm2, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 232
	vpaddd zmm1, zmm1, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+320]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+512]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+448]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+448], zmm9
	vpaddd zmm0, zmm0, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+184]
	vpaddd zmm0, zmm0, zmm8
	vprold zmm11, zmm5, 7
	vprold zmm10, zmm5, 26
	vprold zmm8, zmm5, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 202
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm4, zmm4, zmm0
	vprold zmm11, zmm1, 10
	vprold zmm10, zmm1, 30
	vprold zmm8, zmm1, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 232
	vpaddd zmm0, zmm0, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+384]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+64]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+576]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+512]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+512], zmm9
	vpaddd zmm7, zmm7, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+192]
	vpaddd zmm7, zmm7, zmm8
	vprold zmm11, zmm4, 7
	vprold zmm10, zmm4, 26
	vprold zmm8, zmm4, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 202
	vpaddd zmm7, zmm7, zmm8
	vpaddd zmm3, zmm3, zmm7
	vprold zmm11, zmm0, 10
	vprold zmm10, zmm0, 30
	vprold zmm8, zmm0, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 232
	vpaddd zmm7, zmm7, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+448]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+128]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+640]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+576]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+576], zmm9
	vpaddd zmm6, zmm6, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+200]
	vpaddd zmm6, zmm6, zmm8
	vprold zmm11, zmm3, 7
	vprold zmm10, zmm3, 26
	vprold zmm8, zmm3, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 202
	vpaddd zmm6, zmm6, zmm8
	vpaddd zmm2, zmm2, zmm6
	vprold zmm11, zmm7, 10
	vprold zmm10, zmm7, 30
	vprold zmm8, zmm7, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 232
	vpaddd zmm6, zmm6, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+512]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+192]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+704]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+640]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+640], zmm9
	vpaddd zmm5, zmm5, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+208]
	vpaddd zmm5, zmm5, zmm8
	vprold zmm11, zmm2, 7
	vprold zmm10, zmm2, 26
	vprold zmm8, zmm2, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 202
	vpaddd zmm5, zmm5, zmm8
	vpaddd zmm1, zmm1, zmm5
	vprold zmm11, zmm6, 10
	vprold zmm10, zmm6, 30
	vprold zmm8, zmm6, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 232
	vpaddd zmm5, zmm5, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+576]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+256]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+768]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+704]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+704], zmm9
	vpaddd zmm4, zmm4, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+216]
	vpaddd zmm4, zmm4, zmm8
	vprold zmm11, zmm1, 7
	vprold zmm10, zmm1, 26
	vprold zmm8, zmm1, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 202
	vpaddd zmm4, zmm4, zmm8
	vpaddd zmm0, zmm0, zmm4
	vprold zmm11, zmm5, 10
	vprold zmm10, zmm5, 30
	vprold zmm8, zmm5, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 232
	vpaddd zmm4, zmm4, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+640]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+320]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+832]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+768]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+768], zmm9
	vpaddd zmm3, zmm3, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+224]
	vpaddd zmm3, zmm3, zmm8
	vprold zmm11, zmm0, 7
	vprold zmm10, zmm0, 26
	vprold zmm8, zmm0, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 202
	vpaddd zmm3, zmm3, zmm8
	vpaddd zmm7, zmm7, zmm3
	vprold zmm11, zmm4, 10
	vprold zmm10, zmm4, 30
	vprold zmm8, zmm4, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 232
	vpaddd zmm3, zmm3, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+704]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+384]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+896]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+832]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+832], zmm9
	vpaddd zmm2, zmm2, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+232]
	vpaddd zmm2, zmm2, zmm8
	vprold zmm11, zmm7, 7
	vprold zmm10, zmm7, 26
	vprold zmm8, zmm7, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 202
	vpaddd zmm2, zmm2, zmm8
	vpaddd zmm6, zmm6, zmm2
	vprold zmm11, zmm3, 10
	vprold zmm10, zmm3, 30
	vprold zmm8, zmm3, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 232
	vpaddd zmm2, zmm2, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+768]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+448]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+960]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+896]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+896], zmm9
	vpaddd zmm1, zmm1, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+240]
	vpaddd zmm1, zmm1, zmm8
	vprold zmm11, zmm6, 7
	vprold zmm10, zmm6, 26
	vprold zmm8, zmm6, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 202
	vpaddd zmm1, zmm1, zmm8
	vpaddd zmm5, zmm5, zmm1
	vprold zmm11, zmm2, 10
	vprold zmm10, zmm2, 30
	vprold zmm8, zmm2, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 232
	vpaddd zmm1, zmm1, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+832]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+512]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+960]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+960], zmm9
	vpaddd zmm0, zmm0, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+248]
	vpaddd zmm0, zmm0, zmm8
	vprold zmm11, zmm5, 7
	vprold zmm10, zmm5, 26
	vprold zmm8, zmm5, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 202
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm4, zmm4, zmm0
	vprold zmm11, zmm1, 10
	vprold zmm10, zmm1, 30
	vprold zmm8, zmm1, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 232
	vpaddd zmm0, zmm0, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+896]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+576]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+64]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8], zmm9
	vpaddd zmm7, zmm7, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+256]
	vpaddd zmm7, zmm7, zmm8
	vprold zmm11, zmm4, 7
	vprold zmm10, zmm4, 26
	vprold zmm8, zmm4, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 202
	vpaddd zmm7, zmm7, zmm8
	vpaddd zmm3, zmm3, zmm7
	vprold zmm11, zmm0, 10
	vprold zmm10, zmm0, 30
	vprold zmm8, zmm0, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 232
	vpaddd zmm7, zmm7, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+960]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+640]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+128]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+64]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+64], zmm9
	vpaddd zmm6, zmm6, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+264]
	vpaddd zmm6, zmm6, zmm8
	vprold zmm11, zmm3, 7
	vprold zmm10, zmm3, 26
	vprold zmm8, zmm3, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 202
	vpaddd zmm6, zmm6, zmm8
	vpaddd zmm2, zmm2, zmm6
	vprold zmm11, zmm7, 10
	vprold zmm10, zmm7, 30
	vprold zmm8, zmm7, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 232
	vpaddd zmm6, zmm6, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+704]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+192]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+128]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+128], zmm9
	vpaddd zmm5, zmm5, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+272]
	vpaddd zmm5, zmm5, zmm8
	vprold zmm11, zmm2, 7
	vprold zmm10, zmm2, 26
	vprold zmm8, zmm2, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 202
	vpaddd zmm5, zmm5, zmm8
	vpaddd zmm1, zmm1, zmm5
	vprold zmm11, zmm6, 10
	vprold zmm10, zmm6, 30
	vprold zmm8, zmm6, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 232
	vpaddd zmm5, zmm5, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+64]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+768]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+256]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+192]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+192], zmm9
	vpaddd zmm4, zmm4, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+280]
	vpaddd zmm4, zmm4, zmm8
	vprold zmm11, zmm1, 7
	vprold zmm10, zmm1, 26
	vprold zmm8, zmm1, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 202
	vpaddd zmm4, zmm4, zmm8
	vpaddd zmm0, zmm0, zmm4
	vprold zmm11, zmm5, 10
	vprold zmm10, zmm5, 30
	vprold zmm8, zmm5, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 232
	vpaddd zmm4, zmm4, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+128]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+832]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+320]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+256]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+256], zmm9
	vpaddd zmm3, zmm3, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+288]
	vpaddd zmm3, zmm3, zmm8
	vprold zmm11, zmm0, 7
	vprold zmm10, zmm0, 26
	vprold zmm8, zmm0, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 202
	vpaddd zmm3, zmm3, zmm8
	vpaddd zmm7, zmm7, zmm3
	vprold zmm11, zmm4, 10
	vprold zmm10, zmm4, 30
	vprold zmm8, zmm4, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 232
	vpaddd zmm3, zmm3, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+192]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+896]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+384]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+320]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+320], zmm9
	vpaddd zmm2, zmm2, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+296]
	vpaddd zmm2, zmm2, zmm8
	vprold zmm11, zmm7, 7
	vprold zmm10, zmm7, 26
	vprold zmm8, zmm7, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 202
	vpaddd zmm2, zmm2, zmm8
	vpaddd zmm6, zmm6, zmm2
	vprold zmm11, zmm3, 10
	vprold zmm10, zmm3, 30
	vprold zmm8, zmm3, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 232
	vpaddd zmm2, zmm2, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+256]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+960]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+448]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+384]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+384], zmm9
	vpaddd zmm1, zmm1, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+304]
	vpaddd zmm1, zmm1, zmm8
	vprold zmm11, zmm6, 7
	vprold zmm10, zmm6, 26
	vprold zmm8, zmm6, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 202
	vpaddd zmm1, zmm1, zmm8
	vpaddd zmm5, zmm5, zmm1
	vprold zmm11, zmm2, 10
	vprold zmm10, zmm2, 30
	vprold zmm8, zmm2, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 232
	vpaddd zmm1, zmm1, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+320]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+512]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+448]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+448], zmm9
	vpaddd zmm0, zmm0, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+312]
	vpaddd zmm0, zmm0, zmm8
	vprold zmm11, zmm5, 7
	vprold zmm10, zmm5, 26
	vprold zmm8, zmm5, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 202
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm4, zmm4, zmm0
	vprold zmm11, zmm1, 10
	vprold zmm10, zmm1, 30
	vprold zmm8, zmm1, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 232
	vpaddd zmm0, zmm0, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+384]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+64]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+576]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+512]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+512], zmm9
	vpaddd zmm7, zmm7, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+320]
	vpaddd zmm7, zmm7, zmm8
	vprold zmm11, zmm4, 7
	vprold zmm10, zmm4, 26
	vprold zmm8, zmm4, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 202
	vpaddd zmm7, zmm7, zmm8
	vpaddd zmm3, zmm3, zmm7
	vprold zmm11, zmm0, 10
	vprold zmm10, zmm0, 30
	vprold zmm8, zmm0, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 232
	vpaddd zmm7, zmm7, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+448]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+128]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+640]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+576]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+576], zmm9
	vpaddd zmm6, zmm6, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+328]
	vpaddd zmm6, zmm6, zmm8
	vprold zmm11, zmm3, 7
	vprold zmm10, zmm3, 26
	vprold zmm8, zmm3, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 202
	vpaddd zmm6, zmm6, zmm8
	vpaddd zmm2, zmm2, zmm6
	vprold zmm11, zmm7, 10
	vprold zmm10, zmm7, 30
	vprold zmm8, zmm7, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 232
	vpaddd zmm6, zmm6, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+512]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+192]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+704]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+640]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+640], zmm9
	vpaddd zmm5, zmm5, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+336]
	vpaddd zmm5, zmm5, zmm8
	vprold zmm11, zmm2, 7
	vprold zmm10, zmm2, 26
	vprold zmm8, zmm2, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 202
	vpaddd zmm5, zmm5, zmm8
	vpaddd zmm1, zmm1, zmm5
	vprold zmm11, zmm6, 10
	vprold zmm10, zmm6, 30
	vprold zmm8, zmm6, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 232
	vpaddd zmm5, zmm5, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+576]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+256]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+768]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+704]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+704], zmm9
	vpaddd zmm4, zmm4, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+344]
	vpaddd zmm4, zmm4, zmm8
	vprold zmm11, zmm1, 7
	vprold zmm10, zmm1, 26
	vprold zmm8, zmm1, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 202
	vpaddd zmm4, zmm4, zmm8
	vpaddd zmm0, zmm0, zmm4
	vprold zmm11, zmm5, 10
	vprold zmm10, zmm5, 30
	vprold zmm8, zmm5, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 232
	vpaddd zmm4, zmm4, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+640]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+320]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+832]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+768]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+768], zmm9
	vpaddd zmm3, zmm3, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+352]
	vpaddd zmm3, zmm3, zmm8
	vprold zmm11, zmm0, 7
	vprold zmm10, zmm0, 26
	vprold zmm8, zmm0, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 202
	vpaddd zmm3, zmm3, zmm8
	vpaddd zmm7, zmm7, zmm3
	vprold zmm11, zmm4, 10
	vprold zmm10, zmm4, 30
	vprold zmm8, zmm4, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 232
	vpaddd zmm3, zmm3, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+704]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+384]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+896]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+832]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+832], zmm9
	vpaddd zmm2, zmm2, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+360]
	vpaddd zmm2, zmm2, zmm8
	vprold zmm11, zmm7, 7
	vprold zmm10, zmm7, 26
	vprold zmm8, zmm7, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 202
	vpaddd zmm2, zmm2, zmm8
	vpaddd zmm6, zmm6, zmm2
	vprold zmm11, zmm3, 10
	vprold zmm10, zmm3, 30
	vprold zmm8, zmm3, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 232
	vpaddd zmm2, zmm2, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+768]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+448]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+960]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+896]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+896], zmm9
	vpaddd zmm1, zmm1, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+368]
	vpaddd zmm1, zmm1, zmm8
	vprold zmm11, zmm6, 7
	vprold zmm10, zmm6, 26
	vprold zmm8, zmm6, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 202
	vpaddd zmm1, zmm1, zmm8
	vpaddd zmm5, zmm5, zmm1
	vprold zmm11, zmm2, 10
	vprold zmm10, zmm2, 30
	vprold zmm8, zmm2, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 232
	vpaddd zmm1, zmm1, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+832]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+512]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+960]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+960], zmm9
	vpaddd zmm0, zmm0, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+376]
	vpaddd zmm0, zmm0, zmm8
	vprold zmm11, zmm5, 7
	vprold zmm10, zmm5, 26
	vprold zmm8, zmm5, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 202
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm4, zmm4, zmm0
	vprold zmm11, zmm1, 10
	vprold zmm10, zmm1, 30
	vprold zmm8, zmm1, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 232
	vpaddd zmm0, zmm0, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+896]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+576]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+64]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8], zmm9
	vpaddd zmm7, zmm7, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+384]
	vpaddd zmm7, zmm7, zmm8
	vprold zmm11, zmm4, 7
	vprold zmm10, zmm4, 26
	vprold zmm8, zmm4, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 202
	vpaddd zmm7, zmm7, zmm8
	vpaddd zmm3, zmm3, zmm7
	vprold zmm11, zmm0, 10
	vprold zmm10, zmm0, 30
	vprold zmm8, zmm0, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 232
	vpaddd zmm7, zmm7, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+960]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+640]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+128]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+64]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+64], zmm9
	vpaddd zmm6, zmm6, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+392]
	vpaddd zmm6, zmm6, zmm8
	vprold zmm11, zmm3, 7
	vprold zmm10, zmm3, 26
	vprold zmm8, zmm3, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 202
	vpaddd zmm6, zmm6, zmm8
	vpaddd zmm2, zmm2, zmm6
	vprold zmm11, zmm7, 10
	vprold zmm10, zmm7, 30
	vprold zmm8, zmm7, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 232
	vpaddd zmm6, zmm6, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+704]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+192]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+128]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+128], zmm9
	vpaddd zmm5, zmm5, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+400]
	vpaddd zmm5, zmm5, zmm8
	vprold zmm11, zmm2, 7
	vprold zmm10, zmm2, 26
	vprold zmm8, zmm2, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 202
	vpaddd zmm5, zmm5, zmm8
	vpaddd zmm1, zmm1, zmm5
	vprold zmm11, zmm6, 10
	vprold zmm10, zmm6, 30
	vprold zmm8, zmm6, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 232
	vpaddd zmm5, zmm5, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+64]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+768]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+256]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+192]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+192], zmm9
	vpaddd zmm4, zmm4, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+408]
	vpaddd zmm4, zmm4, zmm8
	vprold zmm11, zmm1, 7
	vprold zmm10, zmm1, 26
	vprold zmm8, zmm1, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 202
	vpaddd zmm4, zmm4, zmm8
	vpaddd zmm0, zmm0, zmm4
	vprold zmm11, zmm5, 10
	vprold zmm10, zmm5, 30
	vprold zmm8, zmm5, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 232
	vpaddd zmm4, zmm4, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+128]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+832]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+320]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+256]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+256], zmm9
	vpaddd zmm3, zmm3, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+416]
	vpaddd zmm3, zmm3, zmm8
	vprold zmm11, zmm0, 7
	vprold zmm10, zmm0, 26
	vprold zmm8, zmm0, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 202
	vpaddd zmm3, zmm3, zmm8
	vpaddd zmm7, zmm7, zmm3
	vprold zmm11, zmm4, 10
	vprold zmm10, zmm4, 30
	vprold zmm8, zmm4, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 232
	vpaddd zmm3, zmm3, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+192]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+896]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+384]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+320]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+320], zmm9
	vpaddd zmm2, zmm2, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+424]
	vpaddd zmm2, zmm2, zmm8
	vprold zmm11, zmm7, 7
	vprold zmm10, zmm7, 26
	vprold zmm8, zmm7, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 202
	vpaddd zmm2, zmm2, zmm8
	vpaddd zmm6, zmm6, zmm2
	vprold zmm11, zmm3, 10
	vprold zmm10, zmm3, 30
	vprold zmm8, zmm3, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 232
	vpaddd zmm2, zmm2, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+256]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+960]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+448]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+384]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+384], zmm9
	vpaddd zmm1, zmm1, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+432]
	vpaddd zmm1, zmm1, zmm8
	vprold zmm11, zmm6, 7
	vprold zmm10, zmm6, 26
	vprold zmm8, zmm6, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 202
	vpaddd zmm1, zmm1, zmm8
	vpaddd zmm5, zmm5, zmm1
	vprold zmm11, zmm2, 10
	vprold zmm10, zmm2, 30
	vprold zmm8, zmm2, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 232
	vpaddd zmm1, zmm1, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+320]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+512]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+448]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+448], zmm9
	vpaddd zmm0, zmm0, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+440]
	vpaddd zmm0, zmm0, zmm8
	vprold zmm11, zmm5, 7
	vprold zmm10, zmm5, 26
	vprold zmm8, zmm5, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 202
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm4, zmm4, zmm0
	vprold zmm11, zmm1, 10
	vprold zmm10, zmm1, 30
	vprold zmm8, zmm1, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 232
	vpaddd zmm0, zmm0, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+384]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+64]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+576]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+512]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+512], zmm9
	vpaddd zmm7, zmm7, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+448]
	vpaddd zmm7, zmm7, zmm8
	vprold zmm11, zmm4, 7
	vprold zmm10, zmm4, 26
	vprold zmm8, zmm4, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 202
	vpaddd zmm7, zmm7, zmm8
	vpaddd zmm3, zmm3, zmm7
	vprold zmm11, zmm0, 10
	vprold zmm10, zmm0, 30
	vprold zmm8, zmm0, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 232
	vpaddd zmm7, zmm7, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+448]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+128]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+640]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+576]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+576], zmm9
	vpaddd zmm6, zmm6, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+456]
	vpaddd zmm6, zmm6, zmm8
	vprold zmm11, zmm3, 7
	vprold zmm10, zmm3, 26
	vprold zmm8, zmm3, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 202
	vpaddd zmm6, zmm6, zmm8
	vpaddd zmm2, zmm2, zmm6
	vprold zmm11, zmm7, 10
	vprold zmm10, zmm7, 30
	vprold zmm8, zmm7, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm6, zmm6, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 232
	vpaddd zmm6, zmm6, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+512]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+192]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+704]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+640]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+640], zmm9
	vpaddd zmm5, zmm5, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+464]
	vpaddd zmm5, zmm5, zmm8
	vprold zmm11, zmm2, 7
	vprold zmm10, zmm2, 26
	vprold zmm8, zmm2, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 202
	vpaddd zmm5, zmm5, zmm8
	vpaddd zmm1, zmm1, zmm5
	vprold zmm11, zmm6, 10
	vprold zmm10, zmm6, 30
	vprold zmm8, zmm6, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm5, zmm5, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 232
	vpaddd zmm5, zmm5, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+576]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+256]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+768]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+704]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+704], zmm9
	vpaddd zmm4, zmm4, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+472]
	vpaddd zmm4, zmm4, zmm8
	vprold zmm11, zmm1, 7
	vprold zmm10, zmm1, 26
	vprold zmm8, zmm1, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 202
	vpaddd zmm4, zmm4, zmm8
	vpaddd zmm0, zmm0, zmm4
	vprold zmm11, zmm5, 10
	vprold zmm10, zmm5, 30
	vprold zmm8, zmm5, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm4, zmm4, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 232
	vpaddd zmm4, zmm4, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+640]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+320]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+832]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+768]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+768], zmm9
	vpaddd zmm3, zmm3, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+480]
	vpaddd zmm3, zmm3, zmm8
	vprold zmm11, zmm0, 7
	vprold zmm10, zmm0, 26
	vprold zmm8, zmm0, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm1, zmm2, 202
	vpaddd zmm3, zmm3, zmm8
	vpaddd zmm7, zmm7, zmm3
	vprold zmm11, zmm4, 10
	vprold zmm10, zmm4, 30
	vprold zmm8, zmm4, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm3, zmm3, zmm8
	vmovdqa64 zmm8, zmm4
	vpternlogd zmm8, zmm5, zmm6, 232
	vpaddd zmm3, zmm3, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+704]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+384]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+896]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+832]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+832], zmm9
	vpaddd zmm2, zmm2, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+488]
	vpaddd zmm2, zmm2, zmm8
	vprold zmm11, zmm7, 7
	vprold zmm10, zmm7, 26
	vprold zmm8, zmm7, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm7
	vpternlogd zmm8, zmm0, zmm1, 202
	vpaddd zmm2, zmm2, zmm8
	vpaddd zmm6, zmm6, zmm2
	vprold zmm11, zmm3, 10
	vprold zmm10, zmm3, 30
	vprold zmm8, zmm3, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm2, zmm2, zmm8
	vmovdqa64 zmm8, zmm3
	vpternlogd zmm8, zmm4, zmm5, 232
	vpaddd zmm2, zmm2, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+768]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+448]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+960]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+896]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+896], zmm9
	vpaddd zmm1, zmm1, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+496]
	vpaddd zmm1, zmm1, zmm8
	vprold zmm11, zmm6, 7
	vprold zmm10, zmm6, 26
	vprold zmm8, zmm6, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm6
	vpternlogd zmm8, zmm7, zmm0, 202
	vpaddd zmm1, zmm1, zmm8
	vpaddd zmm5, zmm5, zmm1
	vprold zmm11, zmm2, 10
	vprold zmm10, zmm2, 30
	vprold zmm8, zmm2, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm1, zmm1, zmm8
	vmovdqa64 zmm8, zmm2
	vpternlogd zmm8, zmm3, zmm4, 232
	vpaddd zmm1, zmm1, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+832]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+512]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+960]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+960], zmm9
	vpaddd zmm0, zmm0, zmm9
	vpbroadcastd zmm8, DWORD PTR [r9+504]
	vpaddd zmm0, zmm0, zmm8
	vprold zmm11, zmm5, 7
	vprold zmm10, zmm5, 26
	vprold zmm8, zmm5, 21
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm5
	vpternlogd zmm8, zmm6, zmm7, 202
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm4, zmm4, zmm0
	vprold zmm11, zmm1, 10
	vprold zmm10, zmm1, 30
	vprold zmm8, zmm1, 19
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm0, zmm0, zmm8
	vmovdqa64 zmm8, zmm1
	vpternlogd zmm8, zmm2, zmm3, 232
	vpaddd zmm0, zmm0, zmm8
	vpbroadcastd zmm8, DWORD PTR [rbx+1600]
	vpaddd zmm0, zmm0, zmm8
	vmovdqu32 ZMMWORD PTR [r8], zmm0
	vpbroadcastd zmm8, DWORD PTR [rbx+1604]
	vpaddd zmm1, zmm1, zmm8
	vmovdqu32 ZMMWORD PTR [r8+64], zmm1
	vpbroadcastd zmm8, DWORD PTR [rbx+1608]
	vpaddd zmm2, zmm2, zmm8
	vmovdqu32 ZMMWORD PTR [r8+128], zmm2
	vpbroadcastd zmm8, DWORD PTR [rbx+1612]
	vpaddd zmm3, zmm3, zmm8
	vmovdqu32 ZMMWORD PTR [r8+192], zmm3
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1408]
	vpbroadcastd zmm8, DWORD PTR [r8+1488]
	vpxord zmm9, zmm9, zmm8
	vpbroadcastd zmm8, DWORD PTR [r8+1500]
	vpaddd zmm9, zmm9, zmm8
	vpsrad zmm9, zmm9, 31
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1024]
	vpxord zmm0, zmm0, zmm8
	vpandq zmm0, zmm0, zmm9
	vpxord zmm8, zmm8, zmm0
	vmovdqu32 ZMMWORD PTR [r8+1024], zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1088]
	vpxord zmm1, zmm1, zmm8
	vpandq zmm1, zmm1, zmm9
	vpxord zmm8, zmm8, zmm1
	vmovdqu32 ZMMWORD PTR [r8+1088], zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1152]
	vpxord zmm2, zmm2, zmm8
	vpandq zmm2, zmm2, zmm9
	vpxord zmm8, zmm8, zmm2
	vmovdqu32 ZMMWORD PTR [r8+1152], zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1216]
	vpxord zmm3, zmm3, zmm8
	vpandq zmm3, zmm3, zmm9
	vpxord zmm8, zmm8, zmm3
	vmovdqu32 ZMMWORD PTR [r8+1216], zmm8
	mov eax, DWORD PTR [r8+1480]
	and eax, -16777216
	mov DWORD PTR [r8+1480], eax
	mov rax, r14
	shl rax, 16
	mov DWORD PTR [r8+1484], eax
	add r14, 1
	mov DWORD PTR [r8+1488], r14d
	cmp r14, 16
	jne 21b
	mov r10, r13
	add r10, 4
	mov eax, 35
	cmp r10, rax
	cmova r10, rax
22:
	movzx r14d, BYTE PTR [rbx+r13*1+30368]
	mov eax, DWORD PTR [r8+1024]
	bswap eax
	mov DWORD PTR [rbx+3344], eax
	mov eax, DWORD PTR [r8+1088]
	bswap eax
	mov DWORD PTR [rbx+3348], eax
	mov eax, DWORD PTR [r8+1152]
	bswap eax
	mov DWORD PTR [rbx+3352], eax
	mov eax, DWORD PTR [r8+1216]
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov eax, DWORD PTR [r8+1028]
	bswap eax
	mov DWORD PTR [rbx+3472], eax
	mov eax, DWORD PTR [r8+1092]
	bswap eax
	mov DWORD PTR [rbx+3476], eax
	mov eax, DWORD PTR [r8+1156]
	bswap eax
	mov DWORD PTR [rbx+3480], eax
	mov eax, DWORD PTR [r8+1220]
	bswap eax
	mov DWORD PTR [rbx+3484], eax
	mov eax, DWORD PTR [r8+1032]
	bswap eax
	mov DWORD PTR [rbx+3600], eax
	mov eax, DWORD PTR [r8+1096]
	bswap eax
	mov DWORD PTR [rbx+3604], eax
	mov eax, DWORD PTR [r8+1160]
	bswap eax
	mov DWORD PTR [rbx+3608], eax
	mov eax, DWORD PTR [r8+1224]
	bswap eax
	mov DWORD PTR [rbx+3612], eax
	mov eax, DWORD PTR [r8+1036]
	bswap eax
	mov DWORD PTR [rbx+3728], eax
	mov eax, DWORD PTR [r8+1100]
	bswap eax
	mov DWORD PTR [rbx+3732], eax
	mov eax, DWORD PTR [r8+1164]
	bswap eax
	mov DWORD PTR [rbx+3736], eax
	mov eax, DWORD PTR [r8+1228]
	bswap eax
	mov DWORD PTR [rbx+3740], eax
	movzx ecx, BYTE PTR [rbx+r13*1+30368]
	mov rdx, r14
	xor rdx, rcx
	mov rsi, r13
	shl rsi, 4
	add rsi, r15
	mov rax, r12
	add rax, 0
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3344]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3352]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, r12
	add rax, 1
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3472]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3480]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, r12
	add rax, 2
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3600]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3608]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, r12
	add rax, 3
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3728]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3736]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov eax, DWORD PTR [r8]
	bswap eax
	mov DWORD PTR [rbx+3344], eax
	mov eax, DWORD PTR [r8+64]
	bswap eax
	mov DWORD PTR [rbx+3348], eax
	mov eax, DWORD PTR [r8+128]
	bswap eax
	mov DWORD PTR [rbx+3352], eax
	mov eax, DWORD PTR [r8+192]
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov eax, DWORD PTR [r8+4]
	bswap eax
	mov DWORD PTR [rbx+3472], eax
	mov eax, DWORD PTR [r8+68]
	bswap eax
	mov DWORD PTR [rbx+3476], eax
	mov eax, DWORD PTR [r8+132]
	bswap eax
	mov DWORD PTR [rbx+3480], eax
	mov eax, DWORD PTR [r8+196]
	bswap eax
	mov DWORD PTR [rbx+3484], eax
	mov eax, DWORD PTR [r8+8]
	bswap eax
	mov DWORD PTR [rbx+3600], eax
	mov eax, DWORD PTR [r8+72]
	bswap eax
	mov DWORD PTR [rbx+3604], eax
	mov eax, DWORD PTR [r8+136]
	bswap eax
	mov DWORD PTR [rbx+3608], eax
	mov eax, DWORD PTR [r8+200]
	bswap eax
	mov DWORD PTR [rbx+3612], eax
	mov eax, DWORD PTR [r8+12]
	bswap eax
	mov DWORD PTR [rbx+3728], eax
	mov eax, DWORD PTR [r8+76]
	bswap eax
	mov DWORD PTR [rbx+3732], eax
	mov eax, DWORD PTR [r8+140]
	bswap eax
	mov DWORD PTR [rbx+3736], eax
	mov eax, DWORD PTR [r8+204]
	bswap eax
	mov DWORD PTR [rbx+3740], eax
	mov rdx, r13
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3344]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3352]
	mov QWORD PTR [rdx+3864], rax
	mov rax, QWORD PTR [rbx+3472]
	mov QWORD PTR [rdx+6064], rax
	mov rax, QWORD PTR [rbx+3480]
	mov QWORD PTR [rdx+6072], rax
	mov rax, QWORD PTR [rbx+3600]
	mov QWORD PTR [rdx+8272], rax
	mov rax, QWORD PTR [rbx+3608]
	mov QWORD PTR [rdx+8280], rax
	mov rax, QWORD PTR [rbx+3728]
	mov QWORD PTR [rdx+10480], rax
	mov rax, QWORD PTR [rbx+3736]
	mov QWORD PTR [rdx+10488], rax
	add r8, 16
	add r13, 1
	cmp r13, r10
	jne 22b
	vzeroupper
	cmp r13, 35
	jne 20b
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 608
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call {vg_slhdsa_sha2_thash4_n16_shani}
	mov rdx, r12
	shl rdx, 4
	add rdx, rbx
	add rdx, 12640
	mov rax, QWORD PTR [rbx+3856]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rbx+3864]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rbx+6064]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rbx+6072]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rbx+8272]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rbx+8280]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rbx+10480]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rbx+10488]
	mov QWORD PTR [rdx+56], rax
	mov r15, QWORD PTR [rbx+2432]
	mov r14, QWORD PTR [rbx+2424]
	mov r13, QWORD PTR [rbx+2416]
	mov r12, QWORD PTR [rbx+2408]
	mov rbx, QWORD PTR [rbx+2400]
	ret
	.p2align 6
