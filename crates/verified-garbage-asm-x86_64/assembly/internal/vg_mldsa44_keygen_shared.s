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
	add rsi, 4096
	mov rdx, rbx
	add rdx, 31744
	mov r11, QWORD PTR [rsp+32]
	call r11
	test eax, eax
	je 29f
	jmp 210f
29:
	and r15d, eax
	mov rdi, rbx
	add rdi, 4096
	mov ecx, 512
	call {vg_mldsa_mask}
210:
	mov rdi, rbx
	add rdi, 1216
	mov esi, 7
	mov rdx, rbx
	add rdx, 31744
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
	add rdx, 20480
	mov rcx, rbx
	add rcx, 39808
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 211f
	jmp 212f
211:
	and r15d, eax
	mov rdi, rbx
	add rdi, 20480
	mov ecx, 64
	call {vg_mldsa_mask}
212:
	mov eax, 1
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 21504
	mov rcx, rbx
	add rcx, 38656
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 213f
	jmp 214f
213:
	and r15d, eax
	mov rdi, rbx
	add rdi, 21504
	mov ecx, 64
	call {vg_mldsa_mask}
214:
	mov eax, 2
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 22528
	mov rcx, rbx
	add rcx, 37504
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 215f
	jmp 216f
215:
	and r15d, eax
	mov rdi, rbx
	add rdi, 22528
	mov ecx, 64
	call {vg_mldsa_mask}
216:
	mov eax, 3
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 23552
	mov rcx, rbx
	add rcx, 36352
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 217f
	jmp 218f
217:
	and r15d, eax
	mov rdi, rbx
	add rdi, 23552
	mov ecx, 64
	call {vg_mldsa_mask}
218:
	mov eax, 4
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 24576
	mov rcx, rbx
	add rcx, 35200
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 219f
	jmp 220f
219:
	and r15d, eax
	mov rdi, rbx
	add rdi, 24576
	mov ecx, 64
	call {vg_mldsa_mask}
220:
	mov eax, 5
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 25600
	mov rcx, rbx
	add rcx, 34048
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 221f
	jmp 222f
221:
	and r15d, eax
	mov rdi, rbx
	add rdi, 25600
	mov ecx, 64
	call {vg_mldsa_mask}
222:
	mov eax, 6
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 26624
	mov rcx, rbx
	add rcx, 32896
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 223f
	jmp 224f
223:
	and r15d, eax
	mov rdi, rbx
	add rdi, 26624
	mov ecx, 64
	call {vg_mldsa_mask}
224:
	mov eax, 7
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 27648
	mov rcx, rbx
	add rcx, 31744
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 225f
	jmp 226f
225:
	and r15d, eax
	mov rdi, rbx
	add rdi, 27648
	mov ecx, 64
	call {vg_mldsa_mask}
226:
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
227:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 227b
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
228:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 228b
	mov rdi, r13
	add rdi, 32
	mov rsi, rbx
	add rsi, 1120
	mov ecx, 4
229:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 229b
	mov rdi, rbx
	add rdi, 20480
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 128
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 224
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 320
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 416
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 512
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 25600
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 608
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 704
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 800
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbx
	add rdx, 20480
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 24576
	mov rdx, r12
	add rdx, 32
	mov rcx, r13
	add rcx, 896
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 8192
	mov rdx, rbx
	add rdx, 20480
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 25600
	mov rdx, r12
	add rdx, 352
	mov rcx, r13
	add rcx, 1312
	mov r11, QWORD PTR [rsp+24]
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
	mov eax, 3
	mov BYTE PTR [rbx+1440], al
	mov eax, 1
	mov BYTE PTR [rbx+1441], al
	xor eax, eax
	mov BYTE PTR [rbx+1474], al
	mov eax, 2
	mov BYTE PTR [rbx+1475], al
	mov eax, 1
	mov BYTE PTR [rbx+1508], al
	mov eax, 2
	mov BYTE PTR [rbx+1509], al
	mov eax, 2
	mov BYTE PTR [rbx+1542], al
	mov eax, 2
	mov BYTE PTR [rbx+1543], al
	mov eax, 3
	mov BYTE PTR [rbx+1576], al
	mov eax, 2
	mov BYTE PTR [rbx+1577], al
	xor eax, eax
	mov BYTE PTR [rbx+1610], al
	mov eax, 3
	mov BYTE PTR [rbx+1611], al
	mov eax, 1
	mov BYTE PTR [rbx+1644], al
	mov eax, 3
	mov BYTE PTR [rbx+1645], al
	mov eax, 2
	mov BYTE PTR [rbx+1678], al
	mov eax, 3
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 11264
	mov rdx, rbx
	add rdx, 31744
	mov rcx, rbx
	add rcx, 0
	mov r8, r12
	add r8, 0
	mov r9d, 1
	mov r11, QWORD PTR [rsp+96]
	call r11
	test eax, eax
	je 230f
	jmp 231f
230:
	and r15d, eax
	mov rdi, rbx
	add rdi, 12288
	mov ecx, 448
	call {vg_mldsa_mask}
231:
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 12288
	mov rdx, rbx
	add rdx, 20480
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 26624
	mov rdx, r12
	add rdx, 672
	mov rcx, r13
	add rcx, 1728
	mov r11, QWORD PTR [rsp+24]
	call r11
	xor eax, eax
	mov BYTE PTR [rbx+1440], al
	mov eax, 3
	mov BYTE PTR [rbx+1441], al
	mov eax, 1
	mov BYTE PTR [rbx+1474], al
	mov eax, 3
	mov BYTE PTR [rbx+1475], al
	mov eax, 2
	mov BYTE PTR [rbx+1508], al
	mov eax, 3
	mov BYTE PTR [rbx+1509], al
	mov eax, 3
	mov BYTE PTR [rbx+1542], al
	mov eax, 3
	mov BYTE PTR [rbx+1543], al
	xor eax, eax
	mov BYTE PTR [rbx+1576], al
	mov eax, 4
	mov BYTE PTR [rbx+1577], al
	mov eax, 1
	mov BYTE PTR [rbx+1610], al
	mov eax, 4
	mov BYTE PTR [rbx+1611], al
	mov eax, 2
	mov BYTE PTR [rbx+1644], al
	mov eax, 4
	mov BYTE PTR [rbx+1645], al
	mov eax, 3
	mov BYTE PTR [rbx+1678], al
	mov eax, 4
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 16384
	mov rdx, rbx
	add rdx, 31744
	mov rcx, rbx
	add rcx, 0
	mov r8, r12
	add r8, 544
	mov r9d, 2
	mov r11, QWORD PTR [rsp+104]
	call r11
	test eax, eax
	je 232f
	jmp 233f
232:
	and r15d, eax
	mov rdi, rbx
	add rdi, 17408
	mov ecx, 192
	call {vg_mldsa_mask}
233:
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 16384
	mov rdx, rbx
	add rdx, 20480
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 27648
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
	add rcx, 952
	mov r8d, 360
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
