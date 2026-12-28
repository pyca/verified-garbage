// The functions of `src/internal/vg_mldsa87_sign_with_cache_body.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_with_cache_body:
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
	mov eax, 5
	mov BYTE PTR [rbx+1354], al
	xor eax, eax
	mov BYTE PTR [rbx+1355], al
	mov eax, 6
	mov BYTE PTR [rbx+1388], al
	xor eax, eax
	mov BYTE PTR [rbx+1389], al
	xor eax, eax
	mov BYTE PTR [rbx+1422], al
	mov eax, 1
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 57344
	mov rdx, rbx
	add rdx, 45056
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	mov eax, 1
	mov BYTE PTR [rbx+1184], al
	mov eax, 1
	mov BYTE PTR [rbx+1185], al
	mov eax, 2
	mov BYTE PTR [rbx+1218], al
	mov eax, 1
	mov BYTE PTR [rbx+1219], al
	mov eax, 3
	mov BYTE PTR [rbx+1252], al
	mov eax, 1
	mov BYTE PTR [rbx+1253], al
	mov eax, 4
	mov BYTE PTR [rbx+1286], al
	mov eax, 1
	mov BYTE PTR [rbx+1287], al
	mov eax, 5
	mov BYTE PTR [rbx+1320], al
	mov eax, 1
	mov BYTE PTR [rbx+1321], al
	mov eax, 6
	mov BYTE PTR [rbx+1354], al
	mov eax, 1
	mov BYTE PTR [rbx+1355], al
	xor eax, eax
	mov BYTE PTR [rbx+1388], al
	mov eax, 2
	mov BYTE PTR [rbx+1389], al
	mov eax, 1
	mov BYTE PTR [rbx+1422], al
	mov eax, 2
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 65536
	mov rdx, rbx
	add rdx, 45056
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	mov eax, 2
	mov BYTE PTR [rbx+1184], al
	mov eax, 2
	mov BYTE PTR [rbx+1185], al
	mov eax, 3
	mov BYTE PTR [rbx+1218], al
	mov eax, 2
	mov BYTE PTR [rbx+1219], al
	mov eax, 4
	mov BYTE PTR [rbx+1252], al
	mov eax, 2
	mov BYTE PTR [rbx+1253], al
	mov eax, 5
	mov BYTE PTR [rbx+1286], al
	mov eax, 2
	mov BYTE PTR [rbx+1287], al
	mov eax, 6
	mov BYTE PTR [rbx+1320], al
	mov eax, 2
	mov BYTE PTR [rbx+1321], al
	xor eax, eax
	mov BYTE PTR [rbx+1354], al
	mov eax, 3
	mov BYTE PTR [rbx+1355], al
	mov eax, 1
	mov BYTE PTR [rbx+1388], al
	mov eax, 3
	mov BYTE PTR [rbx+1389], al
	mov eax, 2
	mov BYTE PTR [rbx+1422], al
	mov eax, 3
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 73728
	mov rdx, rbx
	add rdx, 45056
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	mov eax, 3
	mov BYTE PTR [rbx+1184], al
	mov eax, 3
	mov BYTE PTR [rbx+1185], al
	mov eax, 4
	mov BYTE PTR [rbx+1218], al
	mov eax, 3
	mov BYTE PTR [rbx+1219], al
	mov eax, 5
	mov BYTE PTR [rbx+1252], al
	mov eax, 3
	mov BYTE PTR [rbx+1253], al
	mov eax, 6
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
	add rsi, 81920
	mov rdx, rbx
	add rdx, 45056
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	mov eax, 4
	mov BYTE PTR [rbx+1184], al
	mov eax, 4
	mov BYTE PTR [rbx+1185], al
	mov eax, 5
	mov BYTE PTR [rbx+1218], al
	mov eax, 4
	mov BYTE PTR [rbx+1219], al
	mov eax, 6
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
	add rsi, 90112
	mov rdx, rbx
	add rdx, 45056
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	mov eax, 5
	mov BYTE PTR [rbx+1184], al
	mov eax, 5
	mov BYTE PTR [rbx+1185], al
	mov eax, 6
	mov BYTE PTR [rbx+1218], al
	mov eax, 5
	mov BYTE PTR [rbx+1219], al
	xor eax, eax
	mov BYTE PTR [rbx+1252], al
	mov eax, 6
	mov BYTE PTR [rbx+1253], al
	mov eax, 1
	mov BYTE PTR [rbx+1286], al
	mov eax, 6
	mov BYTE PTR [rbx+1287], al
	mov eax, 2
	mov BYTE PTR [rbx+1320], al
	mov eax, 6
	mov BYTE PTR [rbx+1321], al
	mov eax, 3
	mov BYTE PTR [rbx+1354], al
	mov eax, 6
	mov BYTE PTR [rbx+1355], al
	mov eax, 4
	mov BYTE PTR [rbx+1388], al
	mov eax, 6
	mov BYTE PTR [rbx+1389], al
	mov eax, 5
	mov BYTE PTR [rbx+1422], al
	mov eax, 6
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 98304
	mov rdx, rbx
	add rdx, 45056
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	mov eax, 6
	mov BYTE PTR [rbx+1184], al
	mov eax, 6
	mov BYTE PTR [rbx+1185], al
	xor eax, eax
	mov BYTE PTR [rbx+1218], al
	mov eax, 7
	mov BYTE PTR [rbx+1219], al
	mov eax, 1
	mov BYTE PTR [rbx+1252], al
	mov eax, 7
	mov BYTE PTR [rbx+1253], al
	mov eax, 2
	mov BYTE PTR [rbx+1286], al
	mov eax, 7
	mov BYTE PTR [rbx+1287], al
	mov eax, 3
	mov BYTE PTR [rbx+1320], al
	mov eax, 7
	mov BYTE PTR [rbx+1321], al
	mov eax, 4
	mov BYTE PTR [rbx+1354], al
	mov eax, 7
	mov BYTE PTR [rbx+1355], al
	mov eax, 5
	mov BYTE PTR [rbx+1388], al
	mov eax, 7
	mov BYTE PTR [rbx+1389], al
	mov eax, 6
	mov BYTE PTR [rbx+1422], al
	mov eax, 7
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 106496
	mov rdx, rbx
	add rdx, 45056
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
22:
	test r15d, r15d
	jne 211f
	mov rdi, rbx
	add rdi, 57344
	mov esi, 64512
	mov r11, QWORD PTR [rsp+152]
	call r11
	jmp 212f
211:
	mov rdi, r13
	add rdi, 128
	mov rsi, rbx
	add rsi, 29696
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 224
	mov rsi, rbx
	add rsi, 30720
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 320
	mov rsi, rbx
	add rsi, 31744
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 416
	mov rsi, rbx
	add rsi, 32768
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 512
	mov rsi, rbx
	add rsi, 33792
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 608
	mov rsi, rbx
	add rsi, 34816
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 704
	mov rsi, rbx
	add rsi, 35840
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 800
	mov rsi, rbx
	add rsi, 36864
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 896
	mov rsi, rbx
	add rsi, 37888
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 992
	mov rsi, rbx
	add rsi, 38912
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 1088
	mov rsi, rbx
	add rsi, 39936
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 1184
	mov rsi, rbx
	add rsi, 40960
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 1280
	mov rsi, rbx
	add rsi, 41984
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 1376
	mov rsi, rbx
	add rsi, 43008
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 1472
	mov rsi, rbx
	add rsi, 44032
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
	jne 213f
	jmp 214f
213:
	mov rdi, rbx
	add rdi, 1984
	mov rsi, r12
	add rsi, 0
	mov ecx, 4
215:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 215b
	xor eax, eax
	mov QWORD PTR [rbx+1024], rax
	mov rdi, rbx
	add rdi, 960
	mov rsi, rbx
	add rsi, 1984
	mov rdx, rbx
	add rdx, 45056
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 51584
	xor r9d, r9d
	mov r11, QWORD PTR [rsp+40]
	call r11
214:
216:
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 217f
	mov rdi, rbx
	add rdi, 3072
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
219:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 219b
	mov rax, QWORD PTR [rbx+896]
	add rax, 0
	mov BYTE PTR [rbx+3136], al
	shr rax, 8
	mov BYTE PTR [rbx+3137], al
	mov rdi, rbx
	add rdi, 3138
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
220:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 220b
	mov rax, QWORD PTR [rbx+896]
	add rax, 1
	mov BYTE PTR [rbx+3202], al
	shr rax, 8
	mov BYTE PTR [rbx+3203], al
	mov rdi, rbx
	add rdi, 3204
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
221:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 221b
	mov rax, QWORD PTR [rbx+896]
	add rax, 2
	mov BYTE PTR [rbx+3268], al
	shr rax, 8
	mov BYTE PTR [rbx+3269], al
	mov rdi, rbx
	add rdi, 3270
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
	add rax, 3
	mov BYTE PTR [rbx+3334], al
	shr rax, 8
	mov BYTE PTR [rbx+3335], al
	mov rdi, rbx
	add rdi, 3336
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
	add rax, 4
	mov BYTE PTR [rbx+3400], al
	shr rax, 8
	mov BYTE PTR [rbx+3401], al
	mov rdi, rbx
	add rdi, 3402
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
	add rax, 5
	mov BYTE PTR [rbx+3466], al
	shr rax, 8
	mov BYTE PTR [rbx+3467], al
	mov rdi, rbx
	add rdi, 3468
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
	add rax, 6
	mov BYTE PTR [rbx+3532], al
	shr rax, 8
	mov BYTE PTR [rbx+3533], al
	mov rdi, rbx
	add rdi, 3534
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
	add rax, 7
	mov BYTE PTR [rbx+3598], al
	shr rax, 8
	mov BYTE PTR [rbx+3599], al
	mov rdi, rbx
	add rdi, 3072
	mov esi, 524288
	mov rdx, rbx
	add rdx, 14336
	mov rcx, rbx
	add rcx, 45056
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 14336
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 15360
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 17408
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 18432
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 11264
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 19456
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 20480
	mov r11, QWORD PTR [rsp+8]
	call r11
	jmp 218f
217:
	mov rdi, rbx
	add rdi, 45736
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 14336
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 14336
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 46416
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 15360
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 15360
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 47096
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 16384
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 47776
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 17408
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 17408
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 48456
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 18432
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 18432
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 49136
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 19456
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 11264
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 19456
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 49816
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 20480
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 3072
	mov rdx, rbx
	add rdx, 20480
	mov r11, QWORD PTR [rsp+8]
	call r11
218:
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 227f
	mov rdi, rbx
	add rdi, 21504
	mov rsi, r13
	add rsi, 5952
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 228f
227:
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 57344
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
228:
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 229f
	mov rdi, rbx
	add rdi, 22528
	mov rsi, r13
	add rsi, 14144
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 230f
229:
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 64512
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
230:
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 231f
	mov rdi, rbx
	add rdi, 23552
	mov rsi, r13
	add rsi, 22336
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 232f
231:
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 71680
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
232:
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 233f
	mov rdi, rbx
	add rdi, 24576
	mov rsi, r13
	add rsi, 30528
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 234f
233:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 78848
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
234:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 235f
	mov rdi, rbx
	add rdi, 25600
	mov rsi, r13
	add rsi, 38720
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 236f
235:
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 86016
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
236:
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 237f
	mov rdi, rbx
	add rdi, 26624
	mov rsi, r13
	add rsi, 46912
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 238f
237:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 93184
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
238:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 239f
	mov rdi, rbx
	add rdi, 27648
	mov rsi, r13
	add rsi, 55104
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 240f
239:
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 100352
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
240:
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 241f
	mov rdi, rbx
	add rdi, 28672
	mov rsi, r13
	add rsi, 63296
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
	jmp 242f
241:
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 107520
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+24]
	call r11
242:
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2048
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2176
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2304
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2432
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 25600
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2560
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2688
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2816
	mov ecx, 128
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2944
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
	mov r8d, 1024
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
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
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 244f
243:
	mov rax, QWORD PTR [rbx+896]
	add rax, 7
	mov QWORD PTR [rbx+1024], rax
	mov eax, 31
	mov QWORD PTR [rbx+3072], rax
	xor eax, eax
	mov QWORD PTR [rbx+3080], rax
	mov QWORD PTR [rbx+3088], rax
	mov QWORD PTR [rbx+3096], rax
	mov QWORD PTR [rbx+3104], rax
	mov QWORD PTR [rbx+3112], rax
	mov QWORD PTR [rbx+3120], rax
	mov QWORD PTR [rbx+3128], rax
	mov QWORD PTR [rbx+3136], rax
	mov QWORD PTR [rbx+3144], rax
	mov QWORD PTR [rbx+3152], rax
	mov QWORD PTR [rbx+3160], rax
	mov QWORD PTR [rbx+3168], rax
	mov QWORD PTR [rbx+3176], rax
	mov QWORD PTR [rbx+3184], rax
	mov QWORD PTR [rbx+3192], rax
	mov QWORD PTR [rbx+3200], rax
	mov eax, 128
	mov BYTE PTR [rbx+3207], al
	mov rdi, rbx
	add rdi, 960
	mov rsi, rbx
	add rsi, 1984
	mov rdx, rbx
	add rdx, 45056
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 51584
	mov r9d, 1
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 1040
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+120]
	call r11
244:
	mov rdi, rbx
	add rdi, 1040
	mov esi, 64
	mov edx, 60
	mov rcx, rbx
	add rcx, 5120
	mov r8, rbx
	add r8, 3072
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
	mov ecx, 60
	mov r8d, 3
	mov r9d, 300
	mov r11, QWORD PTR [rsp+144]
	call r11
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx+904], rax
	mov rdi, rbx
	add rdi, 14336
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 29696
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 14336
	mov esi, 524168
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 247f
	jmp 248f
247:
	mov rdi, rbx
	add rdi, 15360
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 30720
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 15360
	mov esi, 524168
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 249f
	jmp 250f
249:
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 31744
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov esi, 524168
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 251f
	jmp 252f
251:
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 32768
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov esi, 524168
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 253f
	jmp 254f
253:
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 33792
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 524168
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 255f
	jmp 256f
255:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 34816
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 524168
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 257f
	jmp 258f
257:
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 35840
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 524168
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 259f
259:
258:
256:
254:
252:
250:
248:
	test r15d, r15d
	jne 260f
	jmp 261f
260:
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 37120
	mov ecx, 60
	mov r8d, 24
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov esi, 261888
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov esi, 261768
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 262f
	jmp 263f
262:
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 38144
	mov ecx, 60
	mov r8d, 24
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261768
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 264f
	jmp 265f
264:
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 39168
	mov ecx, 60
	mov r8d, 24
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov esi, 261888
	mov rdx, rbx
	add rdx, 8192
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov esi, 261768
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 266f
	jmp 267f
266:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 40192
	mov ecx, 60
	mov r8d, 24
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov esi, 261888
	mov rdx, rbx
	add rdx, 9216
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov esi, 261768
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 268f
	jmp 269f
268:
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 41216
	mov ecx, 60
	mov r8d, 24
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 25600
	mov esi, 261888
	mov rdx, rbx
	add rdx, 10240
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov esi, 261768
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 270f
	jmp 271f
270:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 42240
	mov ecx, 60
	mov r8d, 24
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov esi, 261888
	mov rdx, rbx
	add rdx, 11264
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 11264
	mov esi, 261768
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 272f
	jmp 273f
272:
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 43264
	mov ecx, 60
	mov r8d, 24
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov esi, 261888
	mov rdx, rbx
	add rdx, 12288
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov esi, 261768
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 274f
	jmp 275f
274:
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 44288
	mov ecx, 60
	mov r8d, 24
	mov r9d, 300
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov esi, 261888
	mov rdx, rbx
	add rdx, 13312
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 13312
	mov esi, 261768
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 276f
276:
275:
273:
271:
269:
267:
265:
263:
	test r15d, r15d
	jne 277f
	jmp 278f
277:
	mov rdi, r13
	add rdi, 1568
	mov rsi, rbx
	add rsi, 1696
	mov edx, 60
	mov ecx, 261888
	mov r8, rbx
	add r8, 6144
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
	add rdi, 1984
	mov rsi, rbx
	add rsi, 1696
	mov edx, 60
	mov ecx, 261888
	mov r8, rbx
	add r8, 7168
	mov r9, rbx
	add r9, 22528
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 2400
	mov rsi, rbx
	add rsi, 1696
	mov edx, 60
	mov ecx, 261888
	mov r8, rbx
	add r8, 8192
	mov r9, rbx
	add r9, 23552
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 2816
	mov rsi, rbx
	add rsi, 1696
	mov edx, 60
	mov ecx, 261888
	mov r8, rbx
	add r8, 9216
	mov r9, rbx
	add r9, 24576
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 3232
	mov rsi, rbx
	add rsi, 1696
	mov edx, 60
	mov ecx, 261888
	mov r8, rbx
	add r8, 10240
	mov r9, rbx
	add r9, 25600
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 3648
	mov rsi, rbx
	add rsi, 1696
	mov edx, 60
	mov ecx, 261888
	mov r8, rbx
	add r8, 11264
	mov r9, rbx
	add r9, 26624
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 4064
	mov rsi, rbx
	add rsi, 1696
	mov edx, 60
	mov ecx, 261888
	mov r8, rbx
	add r8, 12288
	mov r9, rbx
	add r9, 27648
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov rdi, r13
	add rdi, 4480
	mov rsi, rbx
	add rsi, 1696
	mov edx, 60
	mov ecx, 261888
	mov r8, rbx
	add r8, 13312
	mov r9, rbx
	add r9, 28672
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov eax, DWORD PTR [rbx+904]
	sub rax, 76
	shr rax, 63
	and r15d, eax
278:
261:
	test r15d, r15d
	jne 279f
	mov rax, QWORD PTR [rbx+896]
	add rax, 7
	mov QWORD PTR [rbx+896], rax
	jmp 280f
279:
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
280:
246:
	mov rax, QWORD PTR [rbx+888]
	sub rax, 1
	mov QWORD PTR [rbx+888], rax
	jne 216b
	test r15d, r15d
	jne 281f
	jmp 282f
281:
	mov rdi, r14
	add rdi, 0
	mov rsi, rbx
	add rsi, 1040
	mov ecx, 4
283:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 283b
	mov rdi, rbx
	add rdi, 14336
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 64
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 15360
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 704
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 1344
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 1984
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 2624
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 3264
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 3904
	mov r8d, 640
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov esi, 2048
	mov edx, 75
	mov rcx, r14
	add rcx, 4544
	mov r8d, 83
	call {vg_mldsa_hint_bit_pack}
282:
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	je 284f
	jmp 285f
284:
	mov rdi, rbx
	add rdi, 114688
	mov esi, 7168
	mov r11, QWORD PTR [rsp+152]
	call r11
285:
212:
	mov rdi, rbx
	add rdi, 0
	mov esi, 840
	mov r11, QWORD PTR [rsp+152]
	call r11
	mov rdi, rbx
	add rdi, 896
	mov esi, 56448
	mov r11, QWORD PTR [rsp+152]
	call r11
	mov eax, r15d
	mov r9, rbx
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	xor r10d, r10d
	mov QWORD PTR [r9+840], r10
	mov QWORD PTR [r9+848], r10
	mov QWORD PTR [r9+856], r10
	mov QWORD PTR [r9+864], r10
	mov QWORD PTR [r9+872], r10
	mov QWORD PTR [r9+880], r10
	mov QWORD PTR [r9+888], r10
	ret
	.p2align 6
