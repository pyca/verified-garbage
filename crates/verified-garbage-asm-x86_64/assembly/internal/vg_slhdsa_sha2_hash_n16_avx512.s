// The functions of `src/internal/vg_slhdsa_sha2_hash_n16_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_hash_n16_avx512:
	vmovdqu32 zmm0, ZMMWORD PTR [r8]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+64]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+128]
	vmovdqu32 zmm3, ZMMWORD PTR [r8+192]
	vpsrld zmm8, zmm0, 16
	vpbroadcastd zmm9, DWORD PTR [r8+1484]
	vporq zmm8, zmm8, zmm9
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1344]
	vpslld zmm9, zmm9, 16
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
	vpsrld zmm8, zmm8, 16
	vpslld zmm8, zmm8, 16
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
	lea r9, {VG_SHA256_SHANI_K}
	mov eax, 0
	mov ecx, 0
	mov edx, 512
20:
	vmovdqu ymm10, YMMWORD PTR [r9+rax*1]
	vmovdqu YMMWORD PTR [r8+1504], ymm10
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1]
	vpaddd zmm7, zmm7, zmm9
	vpbroadcastd zmm8, DWORD PTR [r8+1504]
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
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+64]
	vpaddd zmm6, zmm6, zmm9
	vpbroadcastd zmm8, DWORD PTR [r8+1508]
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
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+128]
	vpaddd zmm5, zmm5, zmm9
	vpbroadcastd zmm8, DWORD PTR [r8+1512]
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
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+192]
	vpaddd zmm4, zmm4, zmm9
	vpbroadcastd zmm8, DWORD PTR [r8+1516]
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
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+256]
	vpaddd zmm3, zmm3, zmm9
	vpbroadcastd zmm8, DWORD PTR [r8+1520]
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
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+320]
	vpaddd zmm2, zmm2, zmm9
	vpbroadcastd zmm8, DWORD PTR [r8+1524]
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
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+384]
	vpaddd zmm1, zmm1, zmm9
	vpbroadcastd zmm8, DWORD PTR [r8+1528]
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
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+448]
	vpaddd zmm0, zmm0, zmm9
	vpbroadcastd zmm8, DWORD PTR [r8+1532]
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
	cmp rax, 192
	jb 21f
	jmp 22f
21:
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rdx*1+384]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rdx*1+64]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+64]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+rcx*1], zmm9
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rdx*1+448]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rdx*1+128]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+128]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+64]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+rcx*1+64], zmm9
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rdx*1+192]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+192]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+128]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+rcx*1+128], zmm9
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+64]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rdx*1+256]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+256]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+192]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+rcx*1+192], zmm9
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+128]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rdx*1+320]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+320]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+256]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+rcx*1+256], zmm9
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+192]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rdx*1+384]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+384]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+320]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+rcx*1+320], zmm9
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+256]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rdx*1+448]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+448]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+384]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+rcx*1+384], zmm9
	vmovdqu32 zmm9, ZMMWORD PTR [r8+rcx*1+320]
	vpsrld zmm11, zmm9, 10
	vprold zmm10, zmm9, 15
	vprold zmm9, zmm9, 13
	vpternlogd zmm9, zmm10, zmm11, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rdx*1]
	vpsrld zmm11, zmm8, 3
	vprold zmm10, zmm8, 25
	vprold zmm8, zmm8, 14
	vpternlogd zmm8, zmm10, zmm11, 150
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+rcx*1+448]
	vpaddd zmm9, zmm9, zmm8
	vmovdqu32 ZMMWORD PTR [r8+rcx*1+448], zmm9
22:
	xor rcx, 512
	xor rdx, 512
	add rax, 32
	cmp rax, 256
	jne 20b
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
	ret
	.p2align 6
