// The functions of `src/internal/vg_mldsa44_keygen_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_keygen_shared:
	mov QWORD PTR [rcx+840], rbx
	mov QWORD PTR [rcx+848], rbp
	mov QWORD PTR [rcx+856], r12
	mov QWORD PTR [rcx+864], r13
	mov QWORD PTR [rcx+872], r14
	mov QWORD PTR [rcx+880], r15
	mov rbx, rcx
	mov r14, rdi
	mov r12, rsi
	mov r13, rdx
	mov r15d, 1
	mov eax, 4
	mov BYTE PTR [rbx+896], al
	mov eax, 4
	mov BYTE PTR [rbx+897], al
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
	mov rcx, r14
	add rcx, 0
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 32
	mov rcx, rbx
	add rcx, 896
	mov r8d, 2
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 34
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 1024
	mov r8d, 128
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, rbx
	add rdi, 1216
	mov rsi, rbx
	add rsi, 1056
	mov ecx, 8
20:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 20b
	xor eax, eax
	mov BYTE PTR [rbx+1281], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
21:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 21b
	mov rdi, rbx
	add rdi, 1442
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
22:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 22b
	mov rdi, rbx
	add rdi, 1476
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
23:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 23b
	mov rdi, rbx
	add rdi, 1510
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
24:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 24b
	mov rdi, rbx
	add rdi, 1544
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
25:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 25b
	mov rdi, rbx
	add rdi, 1578
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
26:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 26b
	mov rdi, rbx
	add rdi, 1612
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
27:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 27b
	mov rdi, rbx
	add rdi, 1646
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
28:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 28b
	mov rdi, rbx
	add rdi, 1216
	mov esi, 7
	mov rdx, rbx
	add rdx, 24576
	mov ecx, 2
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov r14d, eax
	xor eax, eax
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 4096
	mov rcx, rbx
	add rcx, 32640
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 29f
	jmp 210f
29:
	and r15d, eax
	mov rdi, rbx
	add rdi, 4096
	mov ecx, 64
	call {vg_mldsa_mask}
210:
	mov eax, 1
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 5120
	mov rcx, rbx
	add rcx, 31488
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 211f
	jmp 212f
211:
	and r15d, eax
	mov rdi, rbx
	add rdi, 5120
	mov ecx, 64
	call {vg_mldsa_mask}
212:
	mov eax, 2
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 6144
	mov rcx, rbx
	add rcx, 30336
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 213f
	jmp 214f
213:
	and r15d, eax
	mov rdi, rbx
	add rdi, 6144
	mov ecx, 64
	call {vg_mldsa_mask}
214:
	mov eax, 3
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 7168
	mov rcx, rbx
	add rcx, 29184
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 215f
	jmp 216f
215:
	and r15d, eax
	mov rdi, rbx
	add rdi, 7168
	mov ecx, 64
	call {vg_mldsa_mask}
216:
	mov eax, 4
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 8192
	mov rcx, rbx
	add rcx, 28032
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 217f
	jmp 218f
217:
	and r15d, eax
	mov rdi, rbx
	add rdi, 8192
	mov ecx, 64
	call {vg_mldsa_mask}
218:
	mov eax, 5
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 9216
	mov rcx, rbx
	add rcx, 26880
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 219f
	jmp 220f
219:
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov ecx, 64
	call {vg_mldsa_mask}
220:
	mov eax, 6
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 10240
	mov rcx, rbx
	add rcx, 25728
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 221f
	jmp 222f
221:
	and r15d, eax
	mov rdi, rbx
	add rdi, 10240
	mov ecx, 64
	call {vg_mldsa_mask}
222:
	mov eax, 7
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 11264
	mov rcx, rbx
	add rcx, 24576
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 223f
	jmp 224f
223:
	and r15d, eax
	mov rdi, rbx
	add rdi, 11264
	mov ecx, 64
	call {vg_mldsa_mask}
224:
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
225:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 225b
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
226:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 226b
	mov rdi, r13
	add rdi, 32
	mov rsi, rbx
	add rsi, 1120
	mov ecx, 4
227:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 227b
	mov rdi, rbx
	add rdi, 4096
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 128
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 5120
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 224
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 320
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 416
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 512
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 608
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 704
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 11264
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 800
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 4096
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 5120
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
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
	xor eax, eax
	mov BYTE PTR [rbx+1440], al
	xor eax, eax
	mov BYTE PTR [rbx+1441], al
	mov eax, 1
	mov BYTE PTR [rbx+1474], al
	xor eax, eax
	mov BYTE PTR [rbx+1475], al
	mov eax, 2
	mov BYTE PTR [rbx+1508], al
	xor eax, eax
	mov BYTE PTR [rbx+1509], al
	mov eax, 3
	mov BYTE PTR [rbx+1542], al
	xor eax, eax
	mov BYTE PTR [rbx+1543], al
	xor eax, eax
	mov BYTE PTR [rbx+1576], al
	mov eax, 1
	mov BYTE PTR [rbx+1577], al
	mov eax, 1
	mov BYTE PTR [rbx+1610], al
	mov eax, 1
	mov BYTE PTR [rbx+1611], al
	mov eax, 2
	mov BYTE PTR [rbx+1644], al
	mov eax, 1
	mov BYTE PTR [rbx+1645], al
	mov eax, 3
	mov BYTE PTR [rbx+1678], al
	mov eax, 1
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 13312
	mov rdx, rbx
	add rdx, 24576
	mov r11, QWORD PTR [rsp+32]
	call r11
	test eax, eax
	je 228f
	jmp 229f
228:
	and r15d, eax
	mov rdi, rbx
	add rdi, 13312
	mov ecx, 512
	call {vg_mldsa_mask}
229:
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 13312
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 8192
	mov rdx, r12
	add rdx, 32
	mov rcx, r13
	add rcx, 896
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 17408
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 9216
	mov rdx, r12
	add rdx, 352
	mov rcx, r13
	add rcx, 1312
	mov r11, QWORD PTR [rsp+24]
	call r11
	xor eax, eax
	mov BYTE PTR [rbx+1440], al
	mov eax, 2
	mov BYTE PTR [rbx+1441], al
	mov eax, 1
	mov BYTE PTR [rbx+1474], al
	mov eax, 2
	mov BYTE PTR [rbx+1475], al
	mov eax, 2
	mov BYTE PTR [rbx+1508], al
	mov eax, 2
	mov BYTE PTR [rbx+1509], al
	mov eax, 3
	mov BYTE PTR [rbx+1542], al
	mov eax, 2
	mov BYTE PTR [rbx+1543], al
	xor eax, eax
	mov BYTE PTR [rbx+1576], al
	mov eax, 3
	mov BYTE PTR [rbx+1577], al
	mov eax, 1
	mov BYTE PTR [rbx+1610], al
	mov eax, 3
	mov BYTE PTR [rbx+1611], al
	mov eax, 2
	mov BYTE PTR [rbx+1644], al
	mov eax, 3
	mov BYTE PTR [rbx+1645], al
	mov eax, 3
	mov BYTE PTR [rbx+1678], al
	mov eax, 3
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 13312
	mov rdx, rbx
	add rdx, 24576
	mov r11, QWORD PTR [rsp+32]
	call r11
	test eax, eax
	je 230f
	jmp 231f
230:
	and r15d, eax
	mov rdi, rbx
	add rdi, 13312
	mov ecx, 512
	call {vg_mldsa_mask}
231:
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 13312
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 10240
	mov rdx, r12
	add rdx, 672
	mov rcx, r13
	add rcx, 1728
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 17408
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 11264
	mov rdx, r12
	add rdx, 992
	mov rcx, r13
	add rcx, 2144
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 0
	mov r8d, 1312
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 88
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 64
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
