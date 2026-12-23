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
	mov rbp, rdi
	mov r12, rsi
	mov r13, rdx
	mov r14, rcx
	mov r15d, 1
	mov QWORD PTR [r8+952], r9
	mov QWORD PTR [r8+944], r10
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	jne 20f
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbp
	add rsi, 0
	mov ecx, 2
22:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 22b
	mov rdi, rbx
	add rdi, 1186
	mov rsi, rbp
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
	add rdi, 1220
	mov rsi, rbp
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
	add rdi, 1254
	mov rsi, rbp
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
	add rdi, 1288
	mov rsi, rbp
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
	add rdi, 1322
	mov rsi, rbp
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
	add rdi, 1356
	mov rsi, rbp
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
	add rdi, 1390
	mov rsi, rbp
	add rsi, 0
	mov ecx, 2
29:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 29b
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
	add rsi, 38912
	mov rdx, rbx
	add rdx, 55296
	mov r11, QWORD PTR [rsp+56]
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
	add rsi, 47104
	mov rdx, rbx
	add rdx, 55296
	mov r11, QWORD PTR [rsp+56]
	call r11
	and r15d, eax
	jmp 21f
20:
	mov rdi, rbx
	add rdi, 38912
	mov rsi, rbp
	add rsi, 3648
	mov ecx, 256
210:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 210b
	mov rdi, rbx
	add rdi, 43008
	mov rsi, rbp
	add rsi, 8768
	mov ecx, 256
211:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 211b
	mov rdi, rbx
	add rdi, 47104
	mov rsi, rbp
	add rsi, 13888
	mov ecx, 256
212:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 212b
	mov rdi, rbx
	add rdi, 51200
	mov rsi, rbp
	add rsi, 19008
	mov ecx, 256
213:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 213b
21:
	test r15d, r15d
	jne 214f
	jmp 215f
214:
	mov rdi, rbp
	add rdi, 128
	mov rsi, rbx
	add rsi, 26624
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 224
	mov rsi, rbx
	add rsi, 27648
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 320
	mov rsi, rbx
	add rsi, 28672
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 416
	mov rsi, rbx
	add rsi, 29696
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 512
	mov rsi, rbx
	add rsi, 30720
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 608
	mov rsi, rbx
	add rsi, 31744
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 704
	mov rsi, rbx
	add rsi, 32768
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 800
	mov rsi, rbx
	add rsi, 33792
	call {vg_mldsa_small_table2}
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	jne 216f
	mov rdi, rbp
	add rdi, 896
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 34816
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 34816
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 1312
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 35840
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 35840
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 1728
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 36864
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 36864
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 2144
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 37888
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 37888
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	jmp 217f
216:
	mov rdi, rbx
	add rdi, 34816
	mov rsi, rbp
	add rsi, 2624
	mov ecx, 64
218:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 218b
	mov rdi, rbx
	add rdi, 35840
	mov rsi, rbp
	add rsi, 7744
	mov ecx, 64
219:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 219b
	mov rdi, rbx
	add rdi, 36864
	mov rsi, rbp
	add rsi, 12864
	mov ecx, 64
220:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 220b
	mov rdi, rbx
	add rdi, 37888
	mov rsi, rbp
	add rsi, 17984
	mov ecx, 64
221:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 221b
217:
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
	mov rcx, rbp
	add rcx, 32
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+128]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 32
	mov rcx, r13
	add rcx, 0
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+128]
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
	mov r11, QWORD PTR [rsp+128]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 128
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	mov r11, QWORD PTR [rsp+136]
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
	mov r11, QWORD PTR [rsp+144]
	call r11
	xor eax, eax
	mov QWORD PTR [rbx+896], rax
	mov eax, 814
	mov QWORD PTR [rbx+888], rax
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 222f
	jmp 223f
222:
	mov rdi, rbx
	add rdi, 1984
	mov rsi, r12
	add rsi, 0
	mov ecx, 4
224:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 224b
	xor eax, eax
	mov QWORD PTR [rbx+1024], rax
	mov rdi, rbx
	add rdi, 960
	mov rsi, rbx
	add rsi, 1984
	mov rdx, rbx
	add rdx, 55296
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 60736
	mov r11, QWORD PTR [rsp+64]
	call r11
223:
225:
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 226f
	mov rdi, rbx
	add rdi, 1424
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
	add rax, 0
	mov BYTE PTR [rbx+1488], al
	shr rax, 8
	mov BYTE PTR [rbx+1489], al
	mov rdi, rbx
	add rdi, 1490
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
	add rax, 1
	mov BYTE PTR [rbx+1554], al
	shr rax, 8
	mov BYTE PTR [rbx+1555], al
	mov rdi, rbx
	add rdi, 1556
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
230:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 230b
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
231:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 231b
	mov rax, QWORD PTR [rbx+896]
	add rax, 3
	mov BYTE PTR [rbx+1686], al
	shr rax, 8
	mov BYTE PTR [rbx+1687], al
	mov rdi, rbx
	add rdi, 1424
	mov esi, 131072
	mov rdx, rbx
	add rdx, 14336
	mov rcx, rbx
	add rcx, 55296
	mov r11, QWORD PTR [rsp+64]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 14336
	mov ecx, 64
232:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 232b
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 15360
	mov ecx, 64
233:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 233b
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 16384
	mov ecx, 64
234:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 234b
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 17408
	mov ecx, 64
235:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 235b
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	jmp 227f
226:
	mov rdi, rbx
	add rdi, 56248
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 14336
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 14336
	mov ecx, 64
236:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 236b
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 55296
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 15360
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 15360
	mov ecx, 64
237:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 237b
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 57472
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 16384
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 16384
	mov ecx, 64
238:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 238b
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 58288
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 17408
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 17408
	mov ecx, 64
239:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 239b
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
227:
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 38912
	mov rdx, rbx
	add rdx, 18432
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 43008
	mov rdx, rbx
	add rdx, 18432
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 47104
	mov rdx, rbx
	add rdx, 18432
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 51200
	mov rdx, rbx
	add rdx, 18432
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov esi, 95232
	mov rdx, rbx
	add rdx, 2048
	mov ecx, 192
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov esi, 95232
	mov rdx, rbx
	add rdx, 2240
	mov ecx, 192
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov esi, 95232
	mov rdx, rbx
	add rdx, 2432
	mov ecx, 192
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 25600
	mov esi, 95232
	mov rdx, rbx
	add rdx, 2624
	mov ecx, 192
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 240f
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
	mov r11, QWORD PTR [rsp+128]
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
	mov r11, QWORD PTR [rsp+128]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 16
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	mov r11, QWORD PTR [rsp+136]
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
	mov r11, QWORD PTR [rsp+144]
	call r11
	jmp 241f
240:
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
	add rdx, 55296
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 60736
	mov r11, QWORD PTR [rsp+64]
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
	mov r11, QWORD PTR [rsp+144]
	call r11
241:
	mov rdi, rbx
	add rdi, 1040
	mov esi, 32
	mov edx, 39
	mov rcx, rbx
	add rcx, 5120
	mov r8, rbx
	add r8, 3072
	mov r11, QWORD PTR [rsp+152]
	call r11
	test eax, eax
	jne 242f
	mov r15d, 0
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
	jmp 243f
242:
	mov rdi, rbx
	add rdi, 5120
	mov rsi, rbx
	add rsi, 1696
	call {vg_mldsa_windows}
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx+904], rax
	mov rdi, rbx
	add rdi, 14336
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 26624
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 14336
	mov esi, 130994
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 244f
	jmp 245f
244:
	mov rdi, rbx
	add rdi, 15360
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 27648
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 15360
	mov esi, 130994
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 246f
	jmp 247f
246:
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 28672
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov esi, 130994
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 248f
	jmp 249f
248:
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 29696
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov esi, 130994
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 250f
250:
249:
247:
245:
	test r15d, r15d
	jne 251f
	jmp 252f
251:
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 30976
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov esi, 95232
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 95154
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 253f
	jmp 254f
253:
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 32000
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov esi, 95232
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 95154
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 255f
	jmp 256f
255:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 33024
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov esi, 95232
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 95154
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 257f
	jmp 258f
257:
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 34048
	mov ecx, 39
	mov r8d, 25
	mov r9d, 195
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 25600
	mov esi, 95232
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 95154
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 259f
259:
258:
256:
254:
	test r15d, r15d
	jne 260f
	jmp 261f
260:
	mov rdi, rbx
	add rdi, 5120
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+32]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov esi, 95232
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 22528
	mov ecx, 64
262:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 262b
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 22528
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 22528
	mov edx, 95232
	mov rcx, rbx
	add rcx, 10240
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 35840
	mov r11, QWORD PTR [rsp+32]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov esi, 95232
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 23552
	mov ecx, 64
263:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 263b
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 23552
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 23552
	mov edx, 95232
	mov rcx, rbx
	add rcx, 11264
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 36864
	mov r11, QWORD PTR [rsp+32]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov esi, 95232
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 24576
	mov ecx, 64
264:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 264b
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 24576
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 24576
	mov edx, 95232
	mov rcx, rbx
	add rcx, 12288
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 37888
	mov r11, QWORD PTR [rsp+32]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov esi, 95232
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 25600
	mov ecx, 64
265:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 265b
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 25600
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 25600
	mov edx, 95232
	mov rcx, rbx
	add rcx, 13312
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	mov eax, DWORD PTR [rbx+904]
	sub rax, 81
	shr rax, 63
	and r15d, eax
261:
252:
	test r15d, r15d
	jne 266f
	mov rax, QWORD PTR [rbx+896]
	add rax, 4
	mov QWORD PTR [rbx+896], rax
	jmp 267f
266:
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
267:
243:
	mov rax, QWORD PTR [rbx+888]
	sub rax, 1
	mov QWORD PTR [rbx+888], rax
	jne 225b
	test r15d, r15d
	jne 268f
	jmp 269f
268:
	mov rdi, r14
	add rdi, 0
	mov rsi, rbx
	add rsi, 1040
	mov ecx, 2
270:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 270b
	mov rdi, rbx
	add rdi, 14336
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 32
	mov r8d, 576
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 15360
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 608
	mov r8d, 576
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 1184
	mov r8d, 576
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 1760
	mov r8d, 576
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov esi, 1024
	mov edx, 80
	mov rcx, r14
	add rcx, 2336
	mov r8d, 84
	call {vg_mldsa_hint_bit_pack}
269:
215:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
