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
	add rsi, 50176
	mov rdx, rbx
	add rdx, 80896
	mov r11, QWORD PTR [rsp+56]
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
	add rsi, 58368
	mov rdx, rbx
	add rdx, 80896
	mov r11, QWORD PTR [rsp+56]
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
	add rsi, 66560
	mov rdx, rbx
	add rdx, 80896
	mov r11, QWORD PTR [rsp+56]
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
	add rsi, 72704
	mov rdx, rbx
	add rdx, 80896
	mov r11, QWORD PTR [rsp+56]
	call r11
	and r15d, eax
	jmp 21f
20:
	mov rdi, rbx
	add rdi, 50176
	mov rsi, rbp
	add rsi, 5120
	mov ecx, 320
210:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 210b
	mov rdi, rbx
	add rdi, 55296
	mov rsi, rbp
	add rsi, 11264
	mov ecx, 320
211:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 211b
	mov rdi, rbx
	add rdi, 60416
	mov rsi, rbp
	add rsi, 17408
	mov ecx, 320
212:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 212b
	mov rdi, rbx
	add rdi, 65536
	mov rsi, rbp
	add rsi, 23552
	mov ecx, 320
213:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 213b
	mov rdi, rbx
	add rdi, 70656
	mov rsi, rbp
	add rsi, 29696
	mov ecx, 320
214:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 214b
	mov rdi, rbx
	add rdi, 75776
	mov rsi, rbp
	add rsi, 35840
	mov ecx, 320
215:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 215b
21:
	test r15d, r15d
	jne 216f
	jmp 217f
216:
	mov rdi, rbp
	add rdi, 128
	mov rsi, rbx
	add rsi, 32768
	call {vg_mldsa_small_table4}
	mov rdi, rbp
	add rdi, 256
	mov rsi, rbx
	add rsi, 33792
	call {vg_mldsa_small_table4}
	mov rdi, rbp
	add rdi, 384
	mov rsi, rbx
	add rsi, 34816
	call {vg_mldsa_small_table4}
	mov rdi, rbp
	add rdi, 512
	mov rsi, rbx
	add rsi, 35840
	call {vg_mldsa_small_table4}
	mov rdi, rbp
	add rdi, 640
	mov rsi, rbx
	add rsi, 36864
	call {vg_mldsa_small_table4}
	mov rdi, rbp
	add rdi, 768
	mov rsi, rbx
	add rsi, 37888
	call {vg_mldsa_small_table4}
	mov rdi, rbp
	add rdi, 896
	mov rsi, rbx
	add rsi, 38912
	call {vg_mldsa_small_table4}
	mov rdi, rbp
	add rdi, 1024
	mov rsi, rbx
	add rsi, 39936
	call {vg_mldsa_small_table4}
	mov rdi, rbp
	add rdi, 1152
	mov rsi, rbx
	add rsi, 40960
	call {vg_mldsa_small_table4}
	mov rdi, rbp
	add rdi, 1280
	mov rsi, rbx
	add rsi, 41984
	call {vg_mldsa_small_table4}
	mov rdi, rbp
	add rdi, 1408
	mov rsi, rbx
	add rsi, 43008
	call {vg_mldsa_small_table4}
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	jne 218f
	mov rdi, rbp
	add rdi, 1536
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 44032
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 44032
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 1952
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 45056
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 45056
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 2368
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 46080
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 2784
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 47104
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 47104
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 3200
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 48128
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 48128
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 3616
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 49152
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 49152
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	jmp 219f
218:
	mov rdi, rbx
	add rdi, 44032
	mov rsi, rbp
	add rsi, 4096
	mov ecx, 64
220:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 220b
	mov rdi, rbx
	add rdi, 45056
	mov rsi, rbp
	add rsi, 10240
	mov ecx, 64
221:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 221b
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbp
	add rsi, 16384
	mov ecx, 64
222:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 222b
	mov rdi, rbx
	add rdi, 47104
	mov rsi, rbp
	add rsi, 22528
	mov ecx, 64
223:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 223b
	mov rdi, rbx
	add rdi, 48128
	mov rsi, rbp
	add rsi, 28672
	mov ecx, 64
224:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 224b
	mov rdi, rbx
	add rdi, 49152
	mov rsi, rbp
	add rsi, 34816
	mov ecx, 64
225:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 225b
219:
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
	jne 226f
	jmp 227f
226:
	mov rdi, rbx
	add rdi, 1984
	mov rsi, r12
	add rsi, 0
	mov ecx, 4
228:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 228b
	xor eax, eax
	mov QWORD PTR [rbx+1024], rax
	mov rdi, rbx
	add rdi, 960
	mov rsi, rbx
	add rsi, 1984
	mov rdx, rbx
	add rdx, 80896
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 87424
	mov r11, QWORD PTR [rsp+64]
	call r11
227:
229:
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 230f
	mov rax, QWORD PTR [rbx+896]
	and rax, 3
	je 232f
	jmp 233f
232:
	mov rdi, rbx
	add rdi, 1424
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
234:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 234b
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
235:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 235b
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
236:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 236b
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
237:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 237b
	mov rax, QWORD PTR [rbx+896]
	add rax, 19
	mov BYTE PTR [rbx+1686], al
	shr rax, 8
	mov BYTE PTR [rbx+1687], al
	mov rdi, rbx
	add rdi, 1424
	mov esi, 524288
	mov rdx, rbx
	add rdx, 89088
	mov rcx, rbx
	add rcx, 80896
	mov r11, QWORD PTR [rsp+64]
	call r11
233:
	mov rdi, rbx
	add rdi, 1424
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
238:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 238b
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
239:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 239b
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
240:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 240b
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
241:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 241b
	mov rax, QWORD PTR [rbx+896]
	add rax, 3
	mov BYTE PTR [rbx+1686], al
	shr rax, 8
	mov BYTE PTR [rbx+1687], al
	mov rdi, rbx
	add rdi, 1424
	mov esi, 524288
	mov rdx, rbx
	add rdx, 16384
	mov rcx, rbx
	add rcx, 80896
	mov r11, QWORD PTR [rsp+64]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 16384
	mov ecx, 64
242:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 242b
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 17408
	mov ecx, 64
243:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 243b
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 18432
	mov ecx, 64
244:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 244b
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 19456
	mov ecx, 64
245:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 245b
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rax, QWORD PTR [rbx+896]
	and rax, 3
	shl rax, 10
	add rax, rbx
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rax
	add rsi, 89088
	mov ecx, 64
246:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 246b
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 20480
	mov ecx, 64
247:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 247b
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	jmp 231f
230:
	mov rdi, rbx
	add rdi, 81576
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 16384
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 16384
	mov ecx, 64
248:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 248b
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 82256
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 17408
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 17408
	mov ecx, 64
249:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 249b
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 82936
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 18432
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 18432
	mov ecx, 64
250:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 250b
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 83616
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 19456
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 19456
	mov ecx, 64
251:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 251b
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 84296
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 20480
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 20480
	mov ecx, 64
252:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 252b
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
231:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 50176
	mov rdx, rbx
	add rdx, 21504
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 55296
	mov rdx, rbx
	add rdx, 21504
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 60416
	mov rdx, rbx
	add rdx, 21504
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 29696
	mov rsi, rbx
	add rsi, 65536
	mov rdx, rbx
	add rdx, 21504
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 29696
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 30720
	mov rsi, rbx
	add rsi, 70656
	mov rdx, rbx
	add rdx, 21504
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 30720
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 31744
	mov rsi, rbx
	add rsi, 75776
	mov rdx, rbx
	add rdx, 21504
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 31744
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2048
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2176
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2304
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 29696
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2432
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 30720
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2560
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 31744
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2688
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 253f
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
	mov r8d, 48
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+144]
	call r11
	jmp 254f
253:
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
	add rdx, 80896
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 87424
	mov r11, QWORD PTR [rsp+64]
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
	mov r11, QWORD PTR [rsp+144]
	call r11
254:
	mov rdi, rbx
	add rdi, 1040
	mov esi, 48
	mov edx, 49
	mov rcx, rbx
	add rcx, 5120
	mov r8, rbx
	add r8, 3072
	mov r11, QWORD PTR [rsp+152]
	call r11
	test eax, eax
	jne 255f
	mov r15d, 0
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
	jmp 256f
255:
	mov rdi, rbx
	add rdi, 5120
	mov rsi, rbx
	add rsi, 1696
	call {vg_mldsa_windows}
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx+904], rax
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 32768
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov esi, 524092
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 257f
	jmp 258f
257:
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 33792
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov esi, 524092
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 259f
	jmp 260f
259:
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 34816
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 524092
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 261f
	jmp 262f
261:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 35840
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 524092
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 263f
	jmp 264f
263:
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 36864
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 524092
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 265f
265:
264:
262:
260:
258:
	test r15d, r15d
	jne 266f
	jmp 267f
266:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 38144
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261692
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 268f
	jmp 269f
268:
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 39168
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261692
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 270f
	jmp 271f
270:
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 40192
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261692
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 272f
	jmp 273f
272:
	mov rdi, rbx
	add rdi, 29696
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 41216
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 29696
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261692
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 274f
	jmp 275f
274:
	mov rdi, rbx
	add rdi, 30720
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 42240
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 30720
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261692
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 276f
	jmp 277f
276:
	mov rdi, rbx
	add rdi, 31744
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 43264
	mov ecx, 49
	mov r8d, 11
	mov r9d, 539
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 31744
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261692
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 278f
278:
277:
275:
273:
271:
269:
	test r15d, r15d
	jne 279f
	jmp 280f
279:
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
	add rdx, 44032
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
	mov esi, 261888
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 26624
	mov ecx, 64
281:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 281b
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 26624
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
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
	add rdx, 45056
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
	mov esi, 261888
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 27648
	mov ecx, 64
282:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 282b
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 27648
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 27648
	mov edx, 261888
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
	add rdx, 46080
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
	mov esi, 261888
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 28672
	mov ecx, 64
283:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 283b
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 28672
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 28672
	mov edx, 261888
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
	add rdx, 47104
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
	mov esi, 261888
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 29696
	mov ecx, 64
284:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 284b
	mov rdi, rbx
	add rdi, 29696
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 29696
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 29696
	mov edx, 261888
	mov rcx, rbx
	add rcx, 13312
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
	add rdx, 48128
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
	mov esi, 261888
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 30720
	mov ecx, 64
285:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 285b
	mov rdi, rbx
	add rdi, 30720
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 30720
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 30720
	mov edx, 261888
	mov rcx, rbx
	add rcx, 14336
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
	add rdx, 49152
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
	mov esi, 261888
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 31744
	mov ecx, 64
286:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 286b
	mov rdi, rbx
	add rdi, 31744
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 31744
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 31744
	mov edx, 261888
	mov rcx, rbx
	add rcx, 15360
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	mov eax, DWORD PTR [rbx+904]
	sub rax, 56
	shr rax, 63
	and r15d, eax
280:
267:
	test r15d, r15d
	jne 287f
	mov rax, QWORD PTR [rbx+896]
	add rax, 5
	mov QWORD PTR [rbx+896], rax
	jmp 288f
287:
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
288:
256:
	mov rax, QWORD PTR [rbx+888]
	sub rax, 1
	mov QWORD PTR [rbx+888], rax
	jne 229b
	test r15d, r15d
	jne 289f
	jmp 290f
289:
	mov rdi, r14
	add rdi, 0
	mov rsi, rbx
	add rsi, 1040
	mov ecx, 3
291:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 291b
	mov rdi, rbx
	add rdi, 16384
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 48
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 688
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 1328
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 1968
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 2608
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov esi, 1536
	mov edx, 55
	mov rcx, r14
	add rcx, 3248
	mov r8d, 61
	call {vg_mldsa_hint_bit_pack}
290:
217:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
