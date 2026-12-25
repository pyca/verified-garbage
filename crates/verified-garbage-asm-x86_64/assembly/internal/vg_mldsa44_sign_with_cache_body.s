// The functions of `src/internal/vg_mldsa44_sign_with_cache_body.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_sign_with_cache_body:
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
	jne 21f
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
	xor eax, eax
	mov BYTE PTR [rbx+1320], al
	mov eax, 1
	mov BYTE PTR [rbx+1321], al
	mov eax, 1
	mov BYTE PTR [rbx+1354], al
	mov eax, 1
	mov BYTE PTR [rbx+1355], al
	mov eax, 2
	mov BYTE PTR [rbx+1388], al
	mov eax, 1
	mov BYTE PTR [rbx+1389], al
	mov eax, 3
	mov BYTE PTR [rbx+1422], al
	mov eax, 1
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 30720
	mov rdx, rbx
	add rdx, 47104
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	xor eax, eax
	mov BYTE PTR [rbx+1184], al
	mov eax, 2
	mov BYTE PTR [rbx+1185], al
	mov eax, 1
	mov BYTE PTR [rbx+1218], al
	mov eax, 2
	mov BYTE PTR [rbx+1219], al
	mov eax, 2
	mov BYTE PTR [rbx+1252], al
	mov eax, 2
	mov BYTE PTR [rbx+1253], al
	mov eax, 3
	mov BYTE PTR [rbx+1286], al
	mov eax, 2
	mov BYTE PTR [rbx+1287], al
	xor eax, eax
	mov BYTE PTR [rbx+1320], al
	mov eax, 3
	mov BYTE PTR [rbx+1321], al
	mov eax, 1
	mov BYTE PTR [rbx+1354], al
	mov eax, 3
	mov BYTE PTR [rbx+1355], al
	mov eax, 2
	mov BYTE PTR [rbx+1388], al
	mov eax, 3
	mov BYTE PTR [rbx+1389], al
	mov eax, 3
	mov BYTE PTR [rbx+1422], al
	mov eax, 3
	mov BYTE PTR [rbx+1423], al
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbx
	add rsi, 38912
	mov rdx, rbx
	add rdx, 47104
	mov r11, QWORD PTR [rsp+32]
	call r11
	and r15d, eax
	jmp 22f
21:
	mov rdi, rbx
	add rdi, 30720
	mov rsi, r13
	add rsi, 3648
	mov ecx, 64
211:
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
	jne 211b
	mov rdi, rbx
	add rdi, 34816
	mov rsi, r13
	add rsi, 8768
	mov ecx, 64
212:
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
	jne 212b
	mov rdi, rbx
	add rdi, 38912
	mov rsi, r13
	add rsi, 13888
	mov ecx, 64
213:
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
	jne 213b
	mov rdi, rbx
	add rdi, 43008
	mov rsi, r13
	add rsi, 19008
	mov ecx, 64
214:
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
	jne 214b
22:
	test r15d, r15d
	jne 215f
	jmp 216f
215:
	mov rdi, r13
	add rdi, 128
	mov rsi, rbx
	add rsi, 22528
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 224
	mov rsi, rbx
	add rsi, 23552
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 320
	mov rsi, rbx
	add rsi, 24576
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 416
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
	add rdi, 608
	mov rsi, rbx
	add rsi, 27648
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 704
	mov rsi, rbx
	add rsi, 28672
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, r13
	add rdi, 800
	mov rsi, rbx
	add rsi, 29696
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
	jne 217f
	jmp 218f
217:
	mov rdi, rbx
	add rdi, 1984
	mov rsi, r12
	add rsi, 0
	mov ecx, 4
219:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 219b
	xor eax, eax
	mov QWORD PTR [rbx+1024], rax
	mov rdi, rbx
	add rdi, 960
	mov rsi, rbx
	add rsi, 1984
	mov rdx, rbx
	add rdx, 47104
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 53632
	xor r9d, r9d
	mov r11, QWORD PTR [rsp+40]
	call r11
218:
220:
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 221f
	mov rdi, rbx
	add rdi, 1424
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
	add rax, 0
	mov BYTE PTR [rbx+1488], al
	shr rax, 8
	mov BYTE PTR [rbx+1489], al
	mov rdi, rbx
	add rdi, 1490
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
	add rax, 1
	mov BYTE PTR [rbx+1554], al
	shr rax, 8
	mov BYTE PTR [rbx+1555], al
	mov rdi, rbx
	add rdi, 1556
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
	add rax, 2
	mov BYTE PTR [rbx+1620], al
	shr rax, 8
	mov BYTE PTR [rbx+1621], al
	mov rdi, rbx
	add rdi, 1622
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
	add rax, 3
	mov BYTE PTR [rbx+1686], al
	shr rax, 8
	mov BYTE PTR [rbx+1687], al
	mov rdi, rbx
	add rdi, 1424
	mov esi, 131072
	mov rdx, rbx
	add rdx, 10240
	mov rcx, rbx
	add rcx, 47104
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 14336
	mov rsi, rbx
	add rsi, 10240
	mov ecx, 16
227:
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
	jne 227b
	mov rdi, rbx
	add rdi, 14336
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 15360
	mov rsi, rbx
	add rsi, 11264
	mov ecx, 16
228:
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
	jne 228b
	mov rdi, rbx
	add rdi, 15360
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 12288
	mov ecx, 16
229:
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
	jne 229b
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 13312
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
	add rdi, 17408
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	jmp 222f
221:
	mov rdi, rbx
	add rdi, 47784
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 10240
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 14336
	mov rsi, rbx
	add rsi, 10240
	mov ecx, 16
231:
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
	jne 231b
	mov rdi, rbx
	add rdi, 14336
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 48464
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 11264
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 15360
	mov rsi, rbx
	add rsi, 11264
	mov ecx, 16
232:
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
	jne 232b
	mov rdi, rbx
	add rdi, 15360
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 49144
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 12288
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 12288
	mov ecx, 16
233:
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
	jne 233b
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 49824
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 13312
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 13312
	mov ecx, 16
234:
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
	jne 234b
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
222:
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 30720
	mov rdx, rbx
	add rdx, 14336
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 34816
	mov rdx, rbx
	add rdx, 14336
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 38912
	mov rdx, rbx
	add rdx, 14336
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 43008
	mov rdx, rbx
	add rdx, 14336
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 95232
	mov rdx, rbx
	add rdx, 2048
	mov ecx, 192
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 95232
	mov rdx, rbx
	add rdx, 2240
	mov ecx, 192
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 95232
	mov rdx, rbx
	add rdx, 2432
	mov ecx, 192
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov esi, 95232
	mov rdx, rbx
	add rdx, 2624
	mov ecx, 192
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 235f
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
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 236f
235:
	mov rax, QWORD PTR [rbx+896]
	add rax, 4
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
	add rdx, 47104
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 53632
	mov r9d, 1
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 1040
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+120]
	call r11
236:
	mov rdi, rbx
	add rdi, 1040
	mov esi, 32
	mov edx, 39
	mov rcx, rbx
	add rcx, 5120
	mov r8, rbx
	add r8, 3072
	mov r11, QWORD PTR [rsp+128]
	call r11
	test eax, eax
	jne 237f
	mov r15d, 0
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
	jmp 238f
237:
	mov rdi, rbx
	add rdi, 5120
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 3072
	mov ecx, 39
	mov r8d, 3
	mov r9d, 195
	mov r11, QWORD PTR [rsp+144]
	call r11
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx+904], rax
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 22528
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov esi, 130994
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 239f
	jmp 240f
239:
	mov rdi, rbx
	add rdi, 11264
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 23552
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 11264
	mov esi, 130994
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 241f
	jmp 242f
241:
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 24576
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov esi, 130994
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 243f
	jmp 244f
243:
	mov rdi, rbx
	add rdi, 13312
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 25600
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 13312
	mov esi, 130994
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 245f
245:
244:
242:
240:
	test r15d, r15d
	jne 246f
	jmp 247f
246:
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 26880
	mov ecx, 39
	mov r8d, 24
	mov r9d, 195
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 95232
	mov rdx, rbx
	add rdx, 6144
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov esi, 95154
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 248f
	jmp 249f
248:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 27904
	mov ecx, 39
	mov r8d, 24
	mov r9d, 195
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 95232
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 95154
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 250f
	jmp 251f
250:
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 28928
	mov ecx, 39
	mov r8d, 24
	mov r9d, 195
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 95232
	mov rdx, rbx
	add rdx, 8192
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov esi, 95154
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 252f
	jmp 253f
252:
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 29952
	mov ecx, 39
	mov r8d, 24
	mov r9d, 195
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov esi, 95232
	mov rdx, rbx
	add rdx, 9216
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov esi, 95154
	mov r11, QWORD PTR [rsp+64]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 254f
254:
253:
251:
249:
	test r15d, r15d
	jne 255f
	jmp 256f
255:
	mov rdi, r13
	add rdi, 896
	mov rsi, rbx
	add rsi, 1696
	mov edx, 39
	mov ecx, 95232
	mov r8, rbx
	add r8, 6144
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
	add rdi, 1312
	mov rsi, rbx
	add rsi, 1696
	mov edx, 39
	mov ecx, 95232
	mov r8, rbx
	add r8, 7168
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
	add rdi, 1728
	mov rsi, rbx
	add rsi, 1696
	mov edx, 39
	mov ecx, 95232
	mov r8, rbx
	add r8, 8192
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
	add rdi, 2144
	mov rsi, rbx
	add rsi, 1696
	mov edx, 39
	mov ecx, 95232
	mov r8, rbx
	add r8, 9216
	mov r9, rbx
	add r9, 21504
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	shr rax, 32
	and r15d, eax
	mov eax, DWORD PTR [rbx+904]
	sub rax, 81
	shr rax, 63
	and r15d, eax
256:
247:
	test r15d, r15d
	jne 257f
	mov rax, QWORD PTR [rbx+896]
	add rax, 4
	mov QWORD PTR [rbx+896], rax
	jmp 258f
257:
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
258:
238:
	mov rax, QWORD PTR [rbx+888]
	sub rax, 1
	mov QWORD PTR [rbx+888], rax
	jne 220b
	test r15d, r15d
	jne 259f
	jmp 260f
259:
	mov rdi, r14
	add rdi, 0
	mov rsi, rbx
	add rsi, 1040
	mov ecx, 2
261:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 261b
	mov rdi, rbx
	add rdi, 10240
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 32
	mov r8d, 576
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 11264
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 608
	mov r8d, 576
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 1184
	mov r8d, 576
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 13312
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 1760
	mov r8d, 576
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov esi, 1024
	mov edx, 80
	mov rcx, r14
	add rcx, 2336
	mov r8d, 84
	call {vg_mldsa_hint_bit_pack}
260:
216:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
