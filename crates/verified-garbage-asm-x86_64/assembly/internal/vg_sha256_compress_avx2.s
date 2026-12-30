// The functions of `src/internal/vg_sha256_compress_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha256_compress_avx2:
	mov QWORD PTR [rcx+512], rbx
	mov QWORD PTR [rcx+528], r12
	mov QWORD PTR [rcx+536], r13
	mov QWORD PTR [rcx+544], r14
	mov QWORD PTR [rcx+552], r15
	movabs rax, 289644378169868803
	vmovq xmm10, rax
	movabs rax, 868365760874482187
	vmovq xmm11, rax
	vpunpcklqdq xmm10, xmm10, xmm11
	vinserti128 ymm10, ymm10, xmm10, 1
	movabs rax, 795458214199165184
	vmovq xmm8, rax
	mov rax, -1
	vmovq xmm11, rax
	vpunpcklqdq xmm8, xmm8, xmm11
	vinserti128 ymm8, ymm8, xmm8, 1
	mov rax, -1
	vmovq xmm9, rax
	movabs rax, 795458214199165184
	vmovq xmm11, rax
	vpunpcklqdq xmm9, xmm9, xmm11
	vinserti128 ymm9, ymm9, xmm9, 1
	mov QWORD PTR [rcx+520], rdx
	test rdx, rdx
	je 20f
21:
	mov r15, rsi
	cmp rdx, 1
	je 22f
	add r15, 64
22:
	vmovdqu xmm0, XMMWORD PTR [r15]
	vmovdqu xmm11, XMMWORD PTR [rsi]
	vinserti128 ymm0, ymm0, xmm11, 1
	vpshufb ymm0, ymm0, ymm10
	vmovdqu xmm1, XMMWORD PTR [r15+16]
	vmovdqu xmm11, XMMWORD PTR [rsi+16]
	vinserti128 ymm1, ymm1, xmm11, 1
	vpshufb ymm1, ymm1, ymm10
	vmovdqu xmm2, XMMWORD PTR [r15+32]
	vmovdqu xmm11, XMMWORD PTR [rsi+32]
	vinserti128 ymm2, ymm2, xmm11, 1
	vpshufb ymm2, ymm2, ymm10
	vmovdqu xmm3, XMMWORD PTR [r15+48]
	vmovdqu xmm11, XMMWORD PTR [rsi+48]
	vinserti128 ymm3, ymm3, xmm11, 1
	vpshufb ymm3, ymm3, ymm10
	mov eax, DWORD PTR [rdi]
	mov ebx, DWORD PTR [rdi+4]
	mov edx, DWORD PTR [rdi+8]
	mov r8d, DWORD PTR [rdi+12]
	mov r9d, DWORD PTR [rdi+16]
	mov r10d, DWORD PTR [rdi+20]
	mov r11d, DWORD PTR [rdi+24]
	mov r12d, DWORD PTR [rdi+28]
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+504], rsi
	xor esi, esi
	and rsi, 192
	lea r15, {VG_SHA256_K4X2}
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2]
	vpaddd ymm4, ymm4, ymm0
	vmovdqu XMMWORD PTR [rcx+rsi*1], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+320], xmm4
	lea r15, {VG_SHA256_K4X2}
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+32]
	vpaddd ymm4, ymm4, ymm1
	vmovdqu XMMWORD PTR [rcx+rsi*1+16], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+336], xmm4
	lea r15, {VG_SHA256_K4X2}
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+64]
	vpaddd ymm4, ymm4, ymm2
	vmovdqu XMMWORD PTR [rcx+rsi*1+32], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+352], xmm4
	lea r15, {VG_SHA256_K4X2}
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+96]
	vpaddd ymm4, ymm4, ymm3
	vmovdqu XMMWORD PTR [rcx+rsi*1+48], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+368], xmm4
23:
	and rsi, 192
	vpalignr ymm4, ymm1, ymm0, 4
	add r12d, DWORD PTR [rcx+320]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm3, ymm2, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm0, ymm0, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm3, 250
	add r11d, DWORD PTR [rcx+324]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+328]
	andn r15d, edx, r9d
	vpaddd ymm0, ymm0, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm0, ymm0, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm0, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+332]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm0, ymm0, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, {VG_SHA256_K4X2}
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+128]
	vpaddd ymm4, ymm4, ymm0
	vmovdqu XMMWORD PTR [rcx+rsi*1+64], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+320], xmm4
	vpalignr ymm4, ymm2, ymm1, 4
	add r8d, DWORD PTR [rcx+336]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm0, ymm3, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm1, ymm1, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm0, 250
	add edx, DWORD PTR [rcx+340]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+344]
	andn r15d, r11d, eax
	vpaddd ymm1, ymm1, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm1, ymm1, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm1, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+348]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm1, ymm1, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, {VG_SHA256_K4X2}
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+160]
	vpaddd ymm4, ymm4, ymm1
	vmovdqu XMMWORD PTR [rcx+rsi*1+80], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+336], xmm4
	vpalignr ymm4, ymm3, ymm2, 4
	add r12d, DWORD PTR [rcx+352]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm1, ymm0, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm2, ymm2, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm1, 250
	add r11d, DWORD PTR [rcx+356]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+360]
	andn r15d, edx, r9d
	vpaddd ymm2, ymm2, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm2, ymm2, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm2, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+364]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm2, ymm2, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, {VG_SHA256_K4X2}
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+192]
	vpaddd ymm4, ymm4, ymm2
	vmovdqu XMMWORD PTR [rcx+rsi*1+96], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+352], xmm4
	vpalignr ymm4, ymm0, ymm3, 4
	add r8d, DWORD PTR [rcx+368]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm2, ymm1, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm3, ymm3, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm2, 250
	add edx, DWORD PTR [rcx+372]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+376]
	andn r15d, r11d, eax
	vpaddd ymm3, ymm3, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm3, ymm3, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm3, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+380]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm3, ymm3, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, {VG_SHA256_K4X2}
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+224]
	vpaddd ymm4, ymm4, ymm3
	vmovdqu XMMWORD PTR [rcx+rsi*1+112], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+368], xmm4
	add rsi, 64
	cmp rsi, 256
	jne 23b
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+504]
	mov r15, QWORD PTR [rcx+520]
	cmp r15, 1
	je 24f
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+504], rsi
	xor esi, esi
26:
	add r12d, DWORD PTR [rcx+rsi*1]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+rsi*1+4]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*1+8]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*1+12]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+rsi*1+16]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+rsi*1+20]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*1+24]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*1+28]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add rsi, 32
	cmp rsi, 256
	jne 26b
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+504]
	add rsi, 128
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 2
	mov QWORD PTR [rcx+520], rdx
	jmp 25f
24:
	add rsi, 64
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 1
	mov QWORD PTR [rcx+520], rdx
25:
	jne 21b
20:
	mov rbx, QWORD PTR [rcx+512]
	mov r12, QWORD PTR [rcx+528]
	mov r13, QWORD PTR [rcx+536]
	mov r14, QWORD PTR [rcx+544]
	mov r15, QWORD PTR [rcx+552]
	vzeroupper
	ret
	.p2align 6
