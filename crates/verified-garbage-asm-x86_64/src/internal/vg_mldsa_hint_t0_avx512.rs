// Prototype (unproven): hint_t0's seven-term groups unrolled.
#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mldsa_hint_t0_avx512() {
    core::arch::naked_asm!(
        r#"	mov rax, 67108863
	vmovq xmm4, rax
	vpbroadcastq ymm4, xmm4
	movabs rax, 288230371856744448
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	movabs rax, 35180077129727
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	movabs rax, 2305561534773788672
	vmovq xmm7, rax
	vpbroadcastq ymm7, xmm7
	mov eax, 536879104
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	lea r11, QWORD PTR [rsi+1376]
	mov r10d, 16
20:
	mov rax, QWORD PTR [rdi]
	vmovq xmm0, rax
	mov rax, QWORD PTR [rdi+5]
	shr rax, 12
	vmovq xmm1, rax
	vpunpcklqdq xmm0, xmm0, xmm1
	mov rax, QWORD PTR [rdi+13]
	vmovq xmm2, rax
	mov rax, QWORD PTR [rdi+18]
	shr rax, 12
	vmovq xmm1, rax
	vpunpcklqdq xmm2, xmm2, xmm1
	vinserti128 ymm0, ymm0, xmm2, 1
	vpsllq ymm1, ymm0, 6
	vpand ymm0, ymm0, ymm4
	vpand ymm1, ymm1, ymm5
	vpor ymm0, ymm0, ymm1
	vpsllq ymm1, ymm0, 3
	vpand ymm0, ymm0, ymm6
	vpand ymm1, ymm1, ymm7
	vpor ymm0, ymm0, ymm1
	vpsubw ymm2, ymm8, ymm0
	vmovdqu YMMWORD PTR [r11], ymm0
	vmovdqu YMMWORD PTR [r11+512], ymm2
	vmovdqu YMMWORD PTR [r11+1024], ymm0
	add rdi, 26
	add r11, 32
	sub r10, 1
	jne 20b
	mov rdi, rdx
	mov r10, rdi
	shl r10, 12
	mov rax, r10
	add rax, rcx
	vmovq xmm0, rax
	vpbroadcastq zmm0, xmm0
	vpshufd zmm0, zmm0, 0
	vmovdqu32 ZMMWORD PTR [rsi+2912], zmm0
	sub rax, 1
	vmovq xmm0, rax
	vpbroadcastq zmm0, xmm0
	vpshufd zmm0, zmm0, 0
	vmovdqu32 ZMMWORD PTR [rsi+3040], zmm0
	mov rax, r10
	sub rax, rcx
	add rax, 1
	vmovq xmm0, rax
	vpbroadcastq zmm0, xmm0
	vpshufd zmm0, zmm0, 0
	vmovdqu32 ZMMWORD PTR [rsi+2976], zmm0
	mov eax, 4190208
	vmovq xmm0, rax
	vpbroadcastq zmm0, xmm0
	vpshufd zmm0, zmm0, 0
	vmovdqu32 ZMMWORD PTR [rsi+3104], zmm0
	mov eax, 8380417
	vmovq xmm0, rax
	vpbroadcastq zmm0, xmm0
	vpshufd zmm0, zmm0, 0
	vmovdqu32 ZMMWORD PTR [rsi+3168], zmm0
	mov eax, 1
	vmovq xmm12, rax
	vpbroadcastq zmm12, xmm12
	vpshufd zmm12, zmm12, 0
	vpxord zmm14, zmm14, zmm14
	vpxord zmm15, zmm15, zmm15
	lea rdx, QWORD PTR [rsi+1376]
	mov ecx, 2
21:
	vpxord zmm4, zmm4, zmm4
	vpxord zmm5, zmm5, zmm5
	vpxord zmm6, zmm6, zmm6
	vpxord zmm7, zmm7, zmm7
	vpxord zmm8, zmm8, zmm8
	vpxord zmm9, zmm9, zmm9
	vpxord zmm10, zmm10, zmm10
	vpxord zmm11, zmm11, zmm11
	mov r10, rdi
22:
	vpxord zmm0, zmm0, zmm0
	vpxord zmm1, zmm1, zmm1
	vpxord zmm2, zmm2, zmm2
	vpxord zmm3, zmm3, zmm3
	mov r11d, 7
	cmp r10, 7
	jb 23f
	sub r10, 7
	mov eax, DWORD PTR [rsi+0]
	add rax, rax
	add rax, rdx
	vmovdqu32 zmm13, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+64]
	vpaddw zmm1, zmm1, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+128]
	vpaddw zmm2, zmm2, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+192]
	vpaddw zmm3, zmm3, zmm13
	mov eax, DWORD PTR [rsi+4]
	add rax, rax
	add rax, rdx
	vmovdqu32 zmm13, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+64]
	vpaddw zmm1, zmm1, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+128]
	vpaddw zmm2, zmm2, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+192]
	vpaddw zmm3, zmm3, zmm13
	mov eax, DWORD PTR [rsi+8]
	add rax, rax
	add rax, rdx
	vmovdqu32 zmm13, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+64]
	vpaddw zmm1, zmm1, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+128]
	vpaddw zmm2, zmm2, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+192]
	vpaddw zmm3, zmm3, zmm13
	mov eax, DWORD PTR [rsi+12]
	add rax, rax
	add rax, rdx
	vmovdqu32 zmm13, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+64]
	vpaddw zmm1, zmm1, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+128]
	vpaddw zmm2, zmm2, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+192]
	vpaddw zmm3, zmm3, zmm13
	mov eax, DWORD PTR [rsi+16]
	add rax, rax
	add rax, rdx
	vmovdqu32 zmm13, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+64]
	vpaddw zmm1, zmm1, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+128]
	vpaddw zmm2, zmm2, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+192]
	vpaddw zmm3, zmm3, zmm13
	mov eax, DWORD PTR [rsi+20]
	add rax, rax
	add rax, rdx
	vmovdqu32 zmm13, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+64]
	vpaddw zmm1, zmm1, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+128]
	vpaddw zmm2, zmm2, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+192]
	vpaddw zmm3, zmm3, zmm13
	mov eax, DWORD PTR [rsi+24]
	add rax, rax
	add rax, rdx
	vmovdqu32 zmm13, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+64]
	vpaddw zmm1, zmm1, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+128]
	vpaddw zmm2, zmm2, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+192]
	vpaddw zmm3, zmm3, zmm13
	add rsi, 28
	jmp 26f
23:
	mov r11, r10
24:
	sub r10, r11
25:
	mov eax, DWORD PTR [rsi]
	add rsi, 4
	add rax, rax
	add rax, rdx
	vmovdqu32 zmm13, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+64]
	vpaddw zmm1, zmm1, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+128]
	vpaddw zmm2, zmm2, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+192]
	vpaddw zmm3, zmm3, zmm13
	sub r11, 1
	jne 25b
26:
	vpaddd zmm4, zmm4, zmm0
	vpsrld zmm0, zmm0, 16
	vpaddd zmm8, zmm8, zmm0
	vpaddd zmm5, zmm5, zmm1
	vpsrld zmm1, zmm1, 16
	vpaddd zmm9, zmm9, zmm1
	vpaddd zmm6, zmm6, zmm2
	vpsrld zmm2, zmm2, 16
	vpaddd zmm10, zmm10, zmm2
	vpaddd zmm7, zmm7, zmm3
	vpsrld zmm3, zmm3, 16
	vpaddd zmm11, zmm11, zmm3
	test r10, r10
	jne 22b
	mov rax, rdi
	shl rax, 2
	sub rsi, rax
	vmovdqa64 zmm1, zmm8
	vpslld zmm1, zmm1, 16
	vpsubd zmm4, zmm4, zmm1
	vmovdqa64 zmm0, zmm4
	vpunpckldq zmm0, zmm0, zmm8
	vpunpckhdq zmm4, zmm4, zmm8
	vshufi32x4 zmm8, zmm0, zmm4, 238
	vshufi32x4 zmm4, zmm0, zmm4, 68
	vshufi32x4 zmm8, zmm8, zmm8, 216
	vshufi32x4 zmm4, zmm4, zmm4, 216
	vmovdqa64 zmm1, zmm9
	vpslld zmm1, zmm1, 16
	vpsubd zmm5, zmm5, zmm1
	vmovdqa64 zmm0, zmm5
	vpunpckldq zmm0, zmm0, zmm9
	vpunpckhdq zmm5, zmm5, zmm9
	vshufi32x4 zmm9, zmm0, zmm5, 238
	vshufi32x4 zmm5, zmm0, zmm5, 68
	vshufi32x4 zmm9, zmm9, zmm9, 216
	vshufi32x4 zmm5, zmm5, zmm5, 216
	vmovdqa64 zmm1, zmm10
	vpslld zmm1, zmm1, 16
	vpsubd zmm6, zmm6, zmm1
	vmovdqa64 zmm0, zmm6
	vpunpckldq zmm0, zmm0, zmm10
	vpunpckhdq zmm6, zmm6, zmm10
	vshufi32x4 zmm10, zmm0, zmm6, 238
	vshufi32x4 zmm6, zmm0, zmm6, 68
	vshufi32x4 zmm10, zmm10, zmm10, 216
	vshufi32x4 zmm6, zmm6, zmm6, 216
	vmovdqa64 zmm1, zmm11
	vpslld zmm1, zmm1, 16
	vpsubd zmm7, zmm7, zmm1
	vmovdqa64 zmm0, zmm7
	vpunpckldq zmm0, zmm0, zmm11
	vpunpckhdq zmm7, zmm7, zmm11
	vshufi32x4 zmm11, zmm0, zmm7, 238
	vshufi32x4 zmm7, zmm0, zmm7, 68
	vshufi32x4 zmm11, zmm11, zmm11, 216
	vshufi32x4 zmm7, zmm7, zmm7, 216
	vmovdqu32 zmm0, ZMMWORD PTR [r8]
	vmovdqu32 zmm1, ZMMWORD PTR [r9]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+3104]
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+3168]
	vpxord zmm1, zmm1, zmm0
	vpsubd zmm1, zmm1, zmm12
	vpsrld zmm1, zmm1, 31
	vpsubd zmm2, zmm2, zmm0
	vpsrad zmm2, zmm2, 31
	vpandq zmm2, zmm2, zmm3
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm4
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+2912]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+2976]
	vpsubd zmm3, zmm3, zmm0
	vpaddd zmm0, zmm0, zmm1
	vpsubd zmm0, zmm0, zmm2
	vporq zmm0, zmm0, zmm3
	vpsrld zmm0, zmm0, 31
	vpaddd zmm15, zmm15, zmm0
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3040]
	vpsubd zmm1, zmm1, zmm4
	vpsubd zmm4, zmm4, zmm2
	vporq zmm14, zmm14, zmm1
	vporq zmm14, zmm14, zmm4
	vmovdqu32 ZMMWORD PTR [r8], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [r8+64]
	vmovdqu32 zmm1, ZMMWORD PTR [r9+64]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+3104]
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+3168]
	vpxord zmm1, zmm1, zmm0
	vpsubd zmm1, zmm1, zmm12
	vpsrld zmm1, zmm1, 31
	vpsubd zmm2, zmm2, zmm0
	vpsrad zmm2, zmm2, 31
	vpandq zmm2, zmm2, zmm3
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm8
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+2912]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+2976]
	vpsubd zmm3, zmm3, zmm0
	vpaddd zmm0, zmm0, zmm1
	vpsubd zmm0, zmm0, zmm2
	vporq zmm0, zmm0, zmm3
	vpsrld zmm0, zmm0, 31
	vpaddd zmm15, zmm15, zmm0
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3040]
	vpsubd zmm1, zmm1, zmm8
	vpsubd zmm8, zmm8, zmm2
	vporq zmm14, zmm14, zmm1
	vporq zmm14, zmm14, zmm8
	vmovdqu32 ZMMWORD PTR [r8+64], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [r8+128]
	vmovdqu32 zmm1, ZMMWORD PTR [r9+128]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+3104]
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+3168]
	vpxord zmm1, zmm1, zmm0
	vpsubd zmm1, zmm1, zmm12
	vpsrld zmm1, zmm1, 31
	vpsubd zmm2, zmm2, zmm0
	vpsrad zmm2, zmm2, 31
	vpandq zmm2, zmm2, zmm3
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm5
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+2912]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+2976]
	vpsubd zmm3, zmm3, zmm0
	vpaddd zmm0, zmm0, zmm1
	vpsubd zmm0, zmm0, zmm2
	vporq zmm0, zmm0, zmm3
	vpsrld zmm0, zmm0, 31
	vpaddd zmm15, zmm15, zmm0
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3040]
	vpsubd zmm1, zmm1, zmm5
	vpsubd zmm5, zmm5, zmm2
	vporq zmm14, zmm14, zmm1
	vporq zmm14, zmm14, zmm5
	vmovdqu32 ZMMWORD PTR [r8+128], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [r8+192]
	vmovdqu32 zmm1, ZMMWORD PTR [r9+192]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+3104]
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+3168]
	vpxord zmm1, zmm1, zmm0
	vpsubd zmm1, zmm1, zmm12
	vpsrld zmm1, zmm1, 31
	vpsubd zmm2, zmm2, zmm0
	vpsrad zmm2, zmm2, 31
	vpandq zmm2, zmm2, zmm3
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm9
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+2912]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+2976]
	vpsubd zmm3, zmm3, zmm0
	vpaddd zmm0, zmm0, zmm1
	vpsubd zmm0, zmm0, zmm2
	vporq zmm0, zmm0, zmm3
	vpsrld zmm0, zmm0, 31
	vpaddd zmm15, zmm15, zmm0
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3040]
	vpsubd zmm1, zmm1, zmm9
	vpsubd zmm9, zmm9, zmm2
	vporq zmm14, zmm14, zmm1
	vporq zmm14, zmm14, zmm9
	vmovdqu32 ZMMWORD PTR [r8+192], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [r8+256]
	vmovdqu32 zmm1, ZMMWORD PTR [r9+256]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+3104]
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+3168]
	vpxord zmm1, zmm1, zmm0
	vpsubd zmm1, zmm1, zmm12
	vpsrld zmm1, zmm1, 31
	vpsubd zmm2, zmm2, zmm0
	vpsrad zmm2, zmm2, 31
	vpandq zmm2, zmm2, zmm3
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm6
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+2912]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+2976]
	vpsubd zmm3, zmm3, zmm0
	vpaddd zmm0, zmm0, zmm1
	vpsubd zmm0, zmm0, zmm2
	vporq zmm0, zmm0, zmm3
	vpsrld zmm0, zmm0, 31
	vpaddd zmm15, zmm15, zmm0
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3040]
	vpsubd zmm1, zmm1, zmm6
	vpsubd zmm6, zmm6, zmm2
	vporq zmm14, zmm14, zmm1
	vporq zmm14, zmm14, zmm6
	vmovdqu32 ZMMWORD PTR [r8+256], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [r8+320]
	vmovdqu32 zmm1, ZMMWORD PTR [r9+320]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+3104]
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+3168]
	vpxord zmm1, zmm1, zmm0
	vpsubd zmm1, zmm1, zmm12
	vpsrld zmm1, zmm1, 31
	vpsubd zmm2, zmm2, zmm0
	vpsrad zmm2, zmm2, 31
	vpandq zmm2, zmm2, zmm3
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm10
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+2912]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+2976]
	vpsubd zmm3, zmm3, zmm0
	vpaddd zmm0, zmm0, zmm1
	vpsubd zmm0, zmm0, zmm2
	vporq zmm0, zmm0, zmm3
	vpsrld zmm0, zmm0, 31
	vpaddd zmm15, zmm15, zmm0
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3040]
	vpsubd zmm1, zmm1, zmm10
	vpsubd zmm10, zmm10, zmm2
	vporq zmm14, zmm14, zmm1
	vporq zmm14, zmm14, zmm10
	vmovdqu32 ZMMWORD PTR [r8+320], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [r8+384]
	vmovdqu32 zmm1, ZMMWORD PTR [r9+384]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+3104]
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+3168]
	vpxord zmm1, zmm1, zmm0
	vpsubd zmm1, zmm1, zmm12
	vpsrld zmm1, zmm1, 31
	vpsubd zmm2, zmm2, zmm0
	vpsrad zmm2, zmm2, 31
	vpandq zmm2, zmm2, zmm3
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm7
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+2912]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+2976]
	vpsubd zmm3, zmm3, zmm0
	vpaddd zmm0, zmm0, zmm1
	vpsubd zmm0, zmm0, zmm2
	vporq zmm0, zmm0, zmm3
	vpsrld zmm0, zmm0, 31
	vpaddd zmm15, zmm15, zmm0
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3040]
	vpsubd zmm1, zmm1, zmm7
	vpsubd zmm7, zmm7, zmm2
	vporq zmm14, zmm14, zmm1
	vporq zmm14, zmm14, zmm7
	vmovdqu32 ZMMWORD PTR [r8+384], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [r8+448]
	vmovdqu32 zmm1, ZMMWORD PTR [r9+448]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+3104]
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+3168]
	vpxord zmm1, zmm1, zmm0
	vpsubd zmm1, zmm1, zmm12
	vpsrld zmm1, zmm1, 31
	vpsubd zmm2, zmm2, zmm0
	vpsrad zmm2, zmm2, 31
	vpandq zmm2, zmm2, zmm3
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm11
	vmovdqu32 zmm3, ZMMWORD PTR [rsi+2912]
	vmovdqu32 zmm2, ZMMWORD PTR [rsi+2976]
	vpsubd zmm3, zmm3, zmm0
	vpaddd zmm0, zmm0, zmm1
	vpsubd zmm0, zmm0, zmm2
	vporq zmm0, zmm0, zmm3
	vpsrld zmm0, zmm0, 31
	vpaddd zmm15, zmm15, zmm0
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3040]
	vpsubd zmm1, zmm1, zmm11
	vpsubd zmm11, zmm11, zmm2
	vporq zmm14, zmm14, zmm1
	vporq zmm14, zmm14, zmm11
	vmovdqu32 ZMMWORD PTR [r8+448], zmm0
	add r8, 512
	add r9, 512
	add rdx, 256
	sub rcx, 1
	jne 21b
	vshufi32x4 zmm0, zmm14, zmm14, 78
	vporq zmm14, zmm14, zmm0
	vshufi32x4 zmm0, zmm15, zmm15, 78
	vpaddd zmm15, zmm15, zmm0
	vextracti128 xmm0, ymm14, 1
	vpor xmm14, xmm14, xmm0
	vextracti128 xmm0, ymm15, 1
	vpaddd xmm15, xmm15, xmm0
	vzeroupper
	pshufd xmm0, xmm14, 238
	por xmm14, xmm0
	pshufd xmm0, xmm15, 238
	paddd xmm15, xmm0
	movq rax, xmm15
	mov rdx, rax
	shr rdx, 32
	add eax, edx
	movq rdx, xmm14
	mov rcx, rdx
	shr rcx, 32
	or edx, ecx
	shr edx, 31
	xor edx, 1
	shl rdx, 32
	or rax, rdx
	ret
"#,
    )
}
