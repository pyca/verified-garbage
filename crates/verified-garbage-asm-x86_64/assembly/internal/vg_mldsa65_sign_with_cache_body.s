// The functions of `src/internal/vg_mldsa65_sign_with_cache_body.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_sign_with_cache_body:
	mov QWORD PTR [r8+840], rbx
	mov QWORD PTR [r8+848], rbp
	mov QWORD PTR [r8+856], r12
	mov QWORD PTR [r8+864], r13
	mov QWORD PTR [r8+872], r14
	mov QWORD PTR [r8+880], r15
	mov rbx, r8
	mov r13, rdi
	mov r12, rsi
	mov r14, rcx
	mov r15d, 1
	mov QWORD PTR [r8+952], r9
	mov QWORD PTR [r8+944], r10
	mov rdi, rbx
	add rdi, 1104
	mov rsi, rdx
	add rsi, 0
	mov ecx, 2
20:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 20b
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 21f
	jmp 22f
21:
	mov rdi, rbx
	add rdi, 1152
	mov rsi, r13
	add rsi, 0
	mov ecx, 2
23:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 23b
	mov rdi, rbx
	add rdi, 1186
	mov rsi, r13
	add rsi, 0
	mov ecx, 2
24:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 24b
	mov rdi, rbx
	add rdi, 1220
	mov rsi, r13
	add rsi, 0
	mov ecx, 2
25:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 25b
	mov rdi, rbx
	add rdi, 1254
	mov rsi, r13
	add rsi, 0
	mov ecx, 2
26:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 26b
	mov rdi, rbx
	add rdi, 1288
	mov rsi, r13
	add rsi, 0
	mov ecx, 2
27:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 27b
	mov rdi, rbx
	add rdi, 1322
	mov rsi, r13
	add rsi, 0
	mov ecx, 2
28:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 28b
	mov rdi, rbx
	add rdi, 1356
	mov rsi, r13
	add rsi, 0
	mov ecx, 2
29:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 29b
	mov rdi, rbx
	add rdi, 1390
	mov rsi, r13
	add rsi, 0
	mov ecx, 2
210:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 210b
	xor eax, eax
	mov BYTE PTR [rbx+1184], al
	xor eax, eax
	mov BYTE PTR [rbx+1185], al
	mov eax, 1
	mov BYTE PTR [rbx+1218], al
	xor eax, eax
	mov BYTE PTR [rbx+1219], al
	mov eax, 2
	mov BYTE PTR [rbx+1252], al
	xor eax, eax
	mov BYTE PTR [rbx+1253], al
	mov eax, 3
	mov BYTE PTR [rbx+1286], al
	xor eax, eax
	mov BYTE PTR [rbx+1287], al
	mov eax, 4
	mov BYTE PTR [rbx+1320], al
	xor eax, eax
	mov BYTE PTR [rbx+1321], al
	xor eax, eax
	mov BYTE PTR [rbx+1354], al
	mov eax, 1
	mov BYTE PTR [rbx+1355], al
	mov eax, 1
	mov BYTE PTR [rbx+1388], al
	mov eax, 1
	mov BYTE PTR [rbx+1389], al
	mov eax, 2
	mov BYTE PTR [rbx+1422], al
	mov eax, 1
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 47104
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	mov eax, 3
	mov BYTE PTR [rbx+1184], al
	mov eax, 1
	mov BYTE PTR [rbx+1185], al
	mov eax, 4
	mov BYTE PTR [rbx+1218], al
	mov eax, 1
	mov BYTE PTR [rbx+1219], al
	xor eax, eax
	mov BYTE PTR [rbx+1252], al
	mov eax, 2
	mov BYTE PTR [rbx+1253], al
	mov eax, 1
	mov BYTE PTR [rbx+1286], al
	mov eax, 2
	mov BYTE PTR [rbx+1287], al
	mov eax, 2
	mov BYTE PTR [rbx+1320], al
	mov eax, 2
	mov BYTE PTR [rbx+1321], al
	mov eax, 3
	mov BYTE PTR [rbx+1354], al
	mov eax, 2
	mov BYTE PTR [rbx+1355], al
	mov eax, 4
	mov BYTE PTR [rbx+1388], al
	mov eax, 2
	mov BYTE PTR [rbx+1389], al
	xor eax, eax
	mov BYTE PTR [rbx+1422], al
	mov eax, 3
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 55296
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	mov eax, 1
	mov BYTE PTR [rbx+1184], al
	mov eax, 3
	mov BYTE PTR [rbx+1185], al
	mov eax, 2
	mov BYTE PTR [rbx+1218], al
	mov eax, 3
	mov BYTE PTR [rbx+1219], al
	mov eax, 3
	mov BYTE PTR [rbx+1252], al
	mov eax, 3
	mov BYTE PTR [rbx+1253], al
	mov eax, 4
	mov BYTE PTR [rbx+1286], al
	mov eax, 3
	mov BYTE PTR [rbx+1287], al
	xor eax, eax
	mov BYTE PTR [rbx+1320], al
	mov eax, 4
	mov BYTE PTR [rbx+1321], al
	mov eax, 1
	mov BYTE PTR [rbx+1354], al
	mov eax, 4
	mov BYTE PTR [rbx+1355], al
	mov eax, 2
	mov BYTE PTR [rbx+1388], al
	mov eax, 4
	mov BYTE PTR [rbx+1389], al
	mov eax, 3
	mov BYTE PTR [rbx+1422], al
	mov eax, 4
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 63488
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	mov eax, 2
	mov BYTE PTR [rbx+1184], al
	mov eax, 4
	mov BYTE PTR [rbx+1185], al
	mov eax, 3
	mov BYTE PTR [rbx+1218], al
	mov eax, 4
	mov BYTE PTR [rbx+1219], al
	mov eax, 4
	mov BYTE PTR [rbx+1252], al
	mov eax, 4
	mov BYTE PTR [rbx+1253], al
	xor eax, eax
	mov BYTE PTR [rbx+1286], al
	mov eax, 5
	mov BYTE PTR [rbx+1287], al
	mov eax, 1
	mov BYTE PTR [rbx+1320], al
	mov eax, 5
	mov BYTE PTR [rbx+1321], al
	mov eax, 2
	mov BYTE PTR [rbx+1354], al
	mov eax, 5
	mov BYTE PTR [rbx+1355], al
	mov eax, 3
	mov BYTE PTR [rbx+1388], al
	mov eax, 5
	mov BYTE PTR [rbx+1389], al
	mov eax, 4
	mov BYTE PTR [rbx+1422], al
	mov eax, 5
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 69632
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
22:
	test r15d, r15d
	jne 211f
	lea r9, QWORD PTR [rbx+47104]
	mov r10d, 560
	pxor xmm0, xmm0
213:
	movdqu XMMWORD PTR [r9], xmm0
	movdqu XMMWORD PTR [r9+16], xmm0
	movdqu XMMWORD PTR [r9+32], xmm0
	movdqu XMMWORD PTR [r9+48], xmm0
	add r9, 64
	sub r10, 1
	jne 213b
	jmp 212f
211:
	mov rdi, r13
	add rdi, 128
	mov rsi, rbx
	add rsi, 23552
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 256
	mov rsi, rbx
	add rsi, 24576
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 384
	mov rsi, rbx
	add rsi, 25600
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 512
	mov rsi, rbx
	add rsi, 26624
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 640
	mov rsi, rbx
	add rsi, 27648
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 768
	mov rsi, rbx
	add rsi, 28672
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 896
	mov rsi, rbx
	add rsi, 29696
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 1024
	mov rsi, rbx
	add rsi, 30720
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 1152
	mov rsi, rbx
	add rsi, 31744
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 1280
	mov rsi, rbx
	add rsi, 32768
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 1408
	mov rsi, rbx
	add rsi, 33792
	mov r11, QWORD PTR [rsp+136]
	call r11
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 32
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 32
	mov rcx, rbx
	add rcx, 1104
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 64
	mov rcx, r12
	add rcx, 0
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 128
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 960
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+120]
	call r11
	xor eax, eax
	mov QWORD PTR [rbx+896], rax
	mov eax, 814
	mov QWORD PTR [rbx+888], rax
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 214f
	jmp 215f
214:
	mov rdi, rbx
	add rdi, 1984
	mov rsi, r12
	add rsi, 0
	mov ecx, 4
216:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 216b
	xor eax, eax
	mov QWORD PTR [rbx+1024], rax
	mov rdi, rbx
	add rdi, 960
	mov rsi, rbx
	add rsi, 1984
	mov rdx, rbx
	add rdx, 34816
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 41344
	xor r9d, r9d
	mov r11, QWORD PTR [rsp+40]
	call r11
215:
217:
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 218f
	mov rax, QWORD PTR [rbx+896]
	and rax, 3
	je 220f
	jmp 221f
220:
	mov rdi, rbx
	add rdi, 1424
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
222:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 222b
	mov rax, QWORD PTR [rbx+896]
	add rax, 4
	mov BYTE PTR [rbx+1488], al
	shr rax, 8
	mov BYTE PTR [rbx+1489], al
	mov rdi, rbx
	add rdi, 1490
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
223:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 223b
	mov rax, QWORD PTR [rbx+896]
	add rax, 9
	mov BYTE PTR [rbx+1554], al
	shr rax, 8
	mov BYTE PTR [rbx+1555], al
	mov rdi, rbx
	add rdi, 1556
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
224:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 224b
	mov rax, QWORD PTR [rbx+896]
	add rax, 14
	mov BYTE PTR [rbx+1620], al
	shr rax, 8
	mov BYTE PTR [rbx+1621], al
	mov rdi, rbx
	add rdi, 1622
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
225:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 225b
	mov rax, QWORD PTR [rbx+896]
	add rax, 19
	mov BYTE PTR [rbx+1686], al
	shr rax, 8
	mov BYTE PTR [rbx+1687], al
	mov rdi, rbx
	add rdi, 1424
	mov esi, 524288
	mov rdx, rbx
	add rdx, 43008
	mov rcx, rbx
	add rcx, 34816
	mov r11, QWORD PTR [rsp+40]
	call r11
221:
	mov rdi, rbx
	add rdi, 1424
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
226:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 226b
	mov rax, QWORD PTR [rbx+896]
	add rax, 0
	mov BYTE PTR [rbx+1488], al
	shr rax, 8
	mov BYTE PTR [rbx+1489], al
	mov rdi, rbx
	add rdi, 1490
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
227:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 227b
	mov rax, QWORD PTR [rbx+896]
	add rax, 1
	mov BYTE PTR [rbx+1554], al
	shr rax, 8
	mov BYTE PTR [rbx+1555], al
	mov rdi, rbx
	add rdi, 1556
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
228:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 228b
	mov rax, QWORD PTR [rbx+896]
	add rax, 2
	mov BYTE PTR [rbx+1620], al
	shr rax, 8
	mov BYTE PTR [rbx+1621], al
	mov rdi, rbx
	add rdi, 1622
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
229:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 229b
	mov rax, QWORD PTR [rbx+896]
	add rax, 3
	mov BYTE PTR [rbx+1686], al
	shr rax, 8
	mov BYTE PTR [rbx+1687], al
	mov rdi, rbx
	add rdi, 1424
	mov esi, 524288
	mov rdx, rbx
	add rdx, 12288
	mov rcx, rbx
	add rcx, 34816
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 12288
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 13312
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 14336
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 15360
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rax, QWORD PTR [rbx+896]
	and rax, 3
	shl rax, 10
	add rax, rbx
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rax
	add rsi, 43008
	mov ecx, 16
230:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+16]
	movdqu XMMWORD PTR [rdi+16], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+32]
	movdqu XMMWORD PTR [rdi+32], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+48]
	movdqu XMMWORD PTR [rdi+48], xmm0
	add rdi, 64
	add rsi, 64
	sub rcx, 1
	jne 230b
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+8]
	call r11
	jmp 219f
218:
	mov rdi, rbx
	add rdi, 35496
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 12288
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 12288
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 36176
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 13312
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 13312
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 36856
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 14336
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 14336
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 37536
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 15360
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 15360
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 38216
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 16384
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+8]
	call r11
219:
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 231f
	mov rdi, rbx
	add rdi, 17408
	mov rsi, r13
	add rsi, 5120
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 232f
231:
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 47104
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
232:
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 233f
	mov rdi, rbx
	add rdi, 18432
	mov rsi, r13
	add rsi, 11264
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 234f
233:
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 52224
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
234:
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 235f
	mov rdi, rbx
	add rdi, 19456
	mov rsi, r13
	add rsi, 17408
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 236f
235:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 57344
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
236:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 237f
	mov rdi, rbx
	add rdi, 20480
	mov rsi, r13
	add rsi, 23552
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 238f
237:
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 62464
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
238:
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 239f
	mov rdi, rbx
	add rdi, 21504
	mov rsi, r13
	add rsi, 29696
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 240f
239:
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 67584
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
240:
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 241f
	mov rdi, rbx
	add rdi, 22528
	mov rsi, r13
	add rsi, 35840
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 242f
241:
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 72704
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
242:
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2048
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2176
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2304
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2432
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2560
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2688
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 243f
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 0
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 64
	mov rcx, rbx
	add rcx, 2048
	mov r8d, 768
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 16
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 1040
	mov r8d, 48
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 244f
243:
	mov rax, QWORD PTR [rbx+896]
	add rax, 5
	mov QWORD PTR [rbx+1024], rax
	mov eax, 31
	mov QWORD PTR [rbx+2816], rax
	xor eax, eax
	mov QWORD PTR [rbx+2824], rax
	mov QWORD PTR [rbx+2832], rax
	mov QWORD PTR [rbx+2840], rax
	mov QWORD PTR [rbx+2848], rax
	mov QWORD PTR [rbx+2856], rax
	mov QWORD PTR [rbx+2864], rax
	mov QWORD PTR [rbx+2872], rax
	mov QWORD PTR [rbx+2880], rax
	mov QWORD PTR [rbx+2888], rax
	mov QWORD PTR [rbx+2896], rax
	mov QWORD PTR [rbx+2904], rax
	mov QWORD PTR [rbx+2912], rax
	mov QWORD PTR [rbx+2920], rax
	mov QWORD PTR [rbx+2928], rax
	mov eax, 128
	mov BYTE PTR [rbx+2935], al
	mov rdi, rbx
	add rdi, 960
	mov rsi, rbx
	add rsi, 1984
	mov rdx, rbx
	add rdx, 34816
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 41344
	mov r9d, 1
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 1040
	mov r8d, 48
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+120]
	call r11
244:
	mov rdi, rbx
	add rdi, 1040
	mov esi, 48
	mov edx, 49
	mov rcx, rbx
	add rcx, 5120
	mov r8, rbx
	add r8, 38896
	mov r11, QWORD PTR [rsp+128]
	call r11
	test eax, eax
	jne 245f
	mov r15d, 0
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
	jmp 246f
245:
	mov rdi, rbx
	add rdi, 5120
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 3072
	mov ecx, 49
	mov r8d, 7
	mov r9d, 539
	mov r11, QWORD PTR [rsp+144]
	call r11
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx+904], rax
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 23552
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov esi, 524092
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 247f
	jmp 248f
247:
	mov rdi, rbx
	add rdi, 13312
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 24576
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 13312
	mov esi, 524092
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 249f
	jmp 250f
249:
	mov rdi, rbx
	add rdi, 14336
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 25600
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 14336
	mov esi, 524092
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 251f
	jmp 252f
251:
	mov rdi, rbx
	add rdi, 15360
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 26624
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 15360
	mov esi, 524092
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 253f
	jmp 254f
253:
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 27648
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov esi, 524092
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 255f
255:
254:
252:
250:
248:
	test r15d, r15d
	jne 256f
	jmp 257f
256:
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 28928
	mov ecx, 49
	mov r8d, 10
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov esi, 261888
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov esi, 261692
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 258f
	jmp 259f
258:
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 29952
	mov ecx, 49
	mov r8d, 10
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261692
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 260f
	jmp 261f
260:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 30976
	mov ecx, 49
	mov r8d, 10
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 261888
	mov rdx, rbx
	add rdx, 8192
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov esi, 261692
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 262f
	jmp 263f
262:
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 32000
	mov ecx, 49
	mov r8d, 10
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 261888
	mov rdx, rbx
	add rdx, 9216
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov esi, 261692
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 264f
	jmp 265f
264:
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 33024
	mov ecx, 49
	mov r8d, 10
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov esi, 261888
	mov rdx, rbx
	add rdx, 10240
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov esi, 261692
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 266f
	jmp 267f
266:
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 34048
	mov ecx, 49
	mov r8d, 10
	mov r9d, 539
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov esi, 261888
	mov rdx, rbx
	add rdx, 11264
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 11264
	mov esi, 261692
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 268f
268:
267:
265:
263:
261:
259:
	test r15d, r15d
	jne 269f
	jmp 270f
269:
	mov rdi, r13
	add rdi, 1536
	mov rsi, rbx
	add rsi, 1696
	mov edx, 49
	mov ecx, 261888
	mov r8, rbx
	add r8, 6144
	mov r9, rbx
	add r9, 17408
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 1952
	mov rsi, rbx
	add rsi, 1696
	mov edx, 49
	mov ecx, 261888
	mov r8, rbx
	add r8, 7168
	mov r9, rbx
	add r9, 18432
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 2368
	mov rsi, rbx
	add rsi, 1696
	mov edx, 49
	mov ecx, 261888
	mov r8, rbx
	add r8, 8192
	mov r9, rbx
	add r9, 19456
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 2784
	mov rsi, rbx
	add rsi, 1696
	mov edx, 49
	mov ecx, 261888
	mov r8, rbx
	add r8, 9216
	mov r9, rbx
	add r9, 20480
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 3200
	mov rsi, rbx
	add rsi, 1696
	mov edx, 49
	mov ecx, 261888
	mov r8, rbx
	add r8, 10240
	mov r9, rbx
	add r9, 21504
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 3616
	mov rsi, rbx
	add rsi, 1696
	mov edx, 49
	mov ecx, 261888
	mov r8, rbx
	add r8, 11264
	mov r9, rbx
	add r9, 22528
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov eax, DWORD PTR [rbx+904]
	sub rax, 56
	shr rax, 63
	and r15d, eax
270:
257:
	test r15d, r15d
	jne 271f
	mov rax, QWORD PTR [rbx+896]
	add rax, 5
	mov QWORD PTR [rbx+896], rax
	jmp 272f
271:
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
272:
246:
	mov rax, QWORD PTR [rbx+888]
	sub rax, 1
	mov QWORD PTR [rbx+888], rax
	jne 217b
	test r15d, r15d
	jne 273f
	jmp 274f
273:
	mov rdi, r14
	add rdi, 0
	mov rsi, rbx
	add rsi, 1040
	mov ecx, 3
275:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 275b
	mov rdi, rbx
	add rdi, 12288
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 48
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 13312
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 688
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 14336
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 1328
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 15360
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 1968
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 2608
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov esi, 1536
	mov edx, 55
	mov rcx, r14
	add rcx, 3248
	mov r8d, 61
	call {vg_mldsa_hint_bit_pack}
274:
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 276f
	jmp 277f
276:
	lea r9, QWORD PTR [rbx+77824]
	mov r10d, 80
	pxor xmm0, xmm0
278:
	movdqu XMMWORD PTR [r9], xmm0
	movdqu XMMWORD PTR [r9+16], xmm0
	movdqu XMMWORD PTR [r9+32], xmm0
	movdqu XMMWORD PTR [r9+48], xmm0
	add r9, 64
	sub r10, 1
	jne 278b
277:
212:
	mov eax, r15d
	mov r9, rbx
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	mov r10d, 736
	pxor xmm0, xmm0
279:
	movdqu XMMWORD PTR [r9], xmm0
	movdqu XMMWORD PTR [r9+16], xmm0
	movdqu XMMWORD PTR [r9+32], xmm0
	movdqu XMMWORD PTR [r9+48], xmm0
	add r9, 64
	sub r10, 1
	jne 279b
	ret
	.p2align 6
