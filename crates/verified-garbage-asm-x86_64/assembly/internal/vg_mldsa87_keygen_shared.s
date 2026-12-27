// The functions of `src/internal/vg_mldsa87_keygen_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_keygen_shared:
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
	mov eax, 8
	mov BYTE PTR [rbx+896], al
	mov eax, 7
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
	add rdx, 4096
	mov rcx, rbx
	add rcx, 39808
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
	add rcx, 38656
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
	add rcx, 37504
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
	add rcx, 36352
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
	add rcx, 35200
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
	add rcx, 34048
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
	add rcx, 32896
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
	add rcx, 31744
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
	mov rdi, rbx
	add rdi, 1216
	mov esi, 15
	mov rdx, rbx
	add rdx, 31744
	mov ecx, 2
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov r14d, eax
	mov eax, 8
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 12288
	mov rcx, rbx
	add rcx, 39808
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 225f
	jmp 226f
225:
	and r15d, eax
	mov rdi, rbx
	add rdi, 12288
	mov ecx, 64
	call {vg_mldsa_mask}
226:
	mov eax, 9
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 13312
	mov rcx, rbx
	add rcx, 38656
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 227f
	jmp 228f
227:
	and r15d, eax
	mov rdi, rbx
	add rdi, 13312
	mov ecx, 64
	call {vg_mldsa_mask}
228:
	mov eax, 10
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 14336
	mov rcx, rbx
	add rcx, 37504
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 229f
	jmp 230f
229:
	and r15d, eax
	mov rdi, rbx
	add rdi, 14336
	mov ecx, 64
	call {vg_mldsa_mask}
230:
	mov eax, 11
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 15360
	mov rcx, rbx
	add rcx, 36352
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 231f
	jmp 232f
231:
	and r15d, eax
	mov rdi, rbx
	add rdi, 15360
	mov ecx, 64
	call {vg_mldsa_mask}
232:
	mov eax, 12
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 16384
	mov rcx, rbx
	add rcx, 35200
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 233f
	jmp 234f
233:
	and r15d, eax
	mov rdi, rbx
	add rdi, 16384
	mov ecx, 64
	call {vg_mldsa_mask}
234:
	mov eax, 13
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 17408
	mov rcx, rbx
	add rcx, 34048
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 235f
	jmp 236f
235:
	and r15d, eax
	mov rdi, rbx
	add rdi, 17408
	mov ecx, 64
	call {vg_mldsa_mask}
236:
	mov eax, 14
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 32896
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 237f
	jmp 238f
237:
	and r15d, eax
	mov rdi, rbx
	add rdi, 18432
	mov ecx, 64
	call {vg_mldsa_mask}
238:
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
239:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 239b
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
240:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 240b
	mov rdi, r13
	add rdi, 32
	mov rsi, rbx
	add rsi, 1120
	mov ecx, 4
241:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 241b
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
	add rdi, 12288
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 896
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 13312
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 992
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 14336
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 1088
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 15360
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 1184
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 1280
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 1376
	mov r8d, 96
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 1472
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
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 10240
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
	mov eax, 4
	mov BYTE PTR [rbx+1576], al
	xor eax, eax
	mov BYTE PTR [rbx+1577], al
	mov eax, 5
	mov BYTE PTR [rbx+1610], al
	xor eax, eax
	mov BYTE PTR [rbx+1611], al
	mov eax, 6
	mov BYTE PTR [rbx+1644], al
	xor eax, eax
	mov BYTE PTR [rbx+1645], al
	xor eax, eax
	mov BYTE PTR [rbx+1678], al
	mov eax, 1
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 31744
	mov r11, QWORD PTR [rsp+32]
	call r11
	test eax, eax
	je 242f
	jmp 243f
242:
	and r15d, eax
	mov rdi, rbx
	add rdi, 20480
	mov ecx, 512
	call {vg_mldsa_mask}
243:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 11264
	mov rdx, r12
	add rdx, 32
	mov rcx, r13
	add rcx, 1568
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 27648
	mov ecx, 16
244:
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
	jne 244b
	mov eax, 1
	mov BYTE PTR [rbx+1440], al
	mov eax, 1
	mov BYTE PTR [rbx+1441], al
	mov eax, 2
	mov BYTE PTR [rbx+1474], al
	mov eax, 1
	mov BYTE PTR [rbx+1475], al
	mov eax, 3
	mov BYTE PTR [rbx+1508], al
	mov eax, 1
	mov BYTE PTR [rbx+1509], al
	mov eax, 4
	mov BYTE PTR [rbx+1542], al
	mov eax, 1
	mov BYTE PTR [rbx+1543], al
	mov eax, 5
	mov BYTE PTR [rbx+1576], al
	mov eax, 1
	mov BYTE PTR [rbx+1577], al
	mov eax, 6
	mov BYTE PTR [rbx+1610], al
	mov eax, 1
	mov BYTE PTR [rbx+1611], al
	xor eax, eax
	mov BYTE PTR [rbx+1644], al
	mov eax, 2
	mov BYTE PTR [rbx+1645], al
	mov eax, 1
	mov BYTE PTR [rbx+1678], al
	mov eax, 2
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 21504
	mov rdx, rbx
	add rdx, 31744
	mov r11, QWORD PTR [rsp+32]
	call r11
	test eax, eax
	je 245f
	jmp 246f
245:
	and r15d, eax
	mov rdi, rbx
	add rdi, 21504
	mov ecx, 512
	call {vg_mldsa_mask}
246:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 12288
	mov rdx, r12
	add rdx, 352
	mov rcx, r13
	add rcx, 1984
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 27648
	mov ecx, 32
247:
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
	jne 247b
	mov eax, 2
	mov BYTE PTR [rbx+1440], al
	mov eax, 2
	mov BYTE PTR [rbx+1441], al
	mov eax, 3
	mov BYTE PTR [rbx+1474], al
	mov eax, 2
	mov BYTE PTR [rbx+1475], al
	mov eax, 4
	mov BYTE PTR [rbx+1508], al
	mov eax, 2
	mov BYTE PTR [rbx+1509], al
	mov eax, 5
	mov BYTE PTR [rbx+1542], al
	mov eax, 2
	mov BYTE PTR [rbx+1543], al
	mov eax, 6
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
	add rsi, 22528
	mov rdx, rbx
	add rdx, 31744
	mov r11, QWORD PTR [rsp+32]
	call r11
	test eax, eax
	je 248f
	jmp 249f
248:
	and r15d, eax
	mov rdi, rbx
	add rdi, 22528
	mov ecx, 512
	call {vg_mldsa_mask}
249:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 13312
	mov rdx, r12
	add rdx, 672
	mov rcx, r13
	add rcx, 2400
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 27648
	mov ecx, 48
250:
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
	jne 250b
	mov eax, 3
	mov BYTE PTR [rbx+1440], al
	mov eax, 3
	mov BYTE PTR [rbx+1441], al
	mov eax, 4
	mov BYTE PTR [rbx+1474], al
	mov eax, 3
	mov BYTE PTR [rbx+1475], al
	mov eax, 5
	mov BYTE PTR [rbx+1508], al
	mov eax, 3
	mov BYTE PTR [rbx+1509], al
	mov eax, 6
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
	add rsi, 23552
	mov rdx, rbx
	add rdx, 31744
	mov r11, QWORD PTR [rsp+32]
	call r11
	test eax, eax
	je 251f
	jmp 252f
251:
	and r15d, eax
	mov rdi, rbx
	add rdi, 23552
	mov ecx, 512
	call {vg_mldsa_mask}
252:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 14336
	mov rdx, r12
	add rdx, 992
	mov rcx, r13
	add rcx, 2816
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 27648
	mov ecx, 64
253:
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
	jne 253b
	mov eax, 3
	mov BYTE PTR [rbx+1440], al
	mov eax, 4
	mov BYTE PTR [rbx+1441], al
	mov eax, 4
	mov BYTE PTR [rbx+1474], al
	mov eax, 4
	mov BYTE PTR [rbx+1475], al
	mov eax, 5
	mov BYTE PTR [rbx+1508], al
	mov eax, 4
	mov BYTE PTR [rbx+1509], al
	mov eax, 6
	mov BYTE PTR [rbx+1542], al
	mov eax, 4
	mov BYTE PTR [rbx+1543], al
	xor eax, eax
	mov BYTE PTR [rbx+1576], al
	mov eax, 5
	mov BYTE PTR [rbx+1577], al
	mov eax, 1
	mov BYTE PTR [rbx+1610], al
	mov eax, 5
	mov BYTE PTR [rbx+1611], al
	mov eax, 2
	mov BYTE PTR [rbx+1644], al
	mov eax, 5
	mov BYTE PTR [rbx+1645], al
	mov eax, 3
	mov BYTE PTR [rbx+1678], al
	mov eax, 5
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 23552
	mov rdx, rbx
	add rdx, 31744
	mov rcx, rbx
	add rcx, 0
	mov r8, r12
	add r8, 0
	mov r9d, 0
	mov r11, QWORD PTR [rsp+96]
	call r11
	test eax, eax
	je 254f
	jmp 255f
254:
	and r15d, eax
	mov rdi, rbx
	add rdi, 24576
	mov ecx, 448
	call {vg_mldsa_mask}
255:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 15360
	mov rdx, r12
	add rdx, 1312
	mov rcx, r13
	add rcx, 3232
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 27648
	mov ecx, 64
256:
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
	jne 256b
	mov eax, 3
	mov BYTE PTR [rbx+1440], al
	mov eax, 5
	mov BYTE PTR [rbx+1441], al
	mov eax, 4
	mov BYTE PTR [rbx+1474], al
	mov eax, 5
	mov BYTE PTR [rbx+1475], al
	mov eax, 5
	mov BYTE PTR [rbx+1508], al
	mov eax, 5
	mov BYTE PTR [rbx+1509], al
	mov eax, 6
	mov BYTE PTR [rbx+1542], al
	mov eax, 5
	mov BYTE PTR [rbx+1543], al
	xor eax, eax
	mov BYTE PTR [rbx+1576], al
	mov eax, 6
	mov BYTE PTR [rbx+1577], al
	mov eax, 1
	mov BYTE PTR [rbx+1610], al
	mov eax, 6
	mov BYTE PTR [rbx+1611], al
	mov eax, 2
	mov BYTE PTR [rbx+1644], al
	mov eax, 6
	mov BYTE PTR [rbx+1645], al
	mov eax, 3
	mov BYTE PTR [rbx+1678], al
	mov eax, 6
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 23552
	mov rdx, rbx
	add rdx, 31744
	mov rcx, rbx
	add rcx, 0
	mov r8, r12
	add r8, 680
	mov r9d, 0
	mov r11, QWORD PTR [rsp+104]
	call r11
	test eax, eax
	je 257f
	jmp 258f
257:
	and r15d, eax
	mov rdi, rbx
	add rdi, 24576
	mov ecx, 192
	call {vg_mldsa_mask}
258:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 16384
	mov rdx, r12
	add rdx, 1632
	mov rcx, r13
	add rcx, 3648
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov eax, 6
	mov BYTE PTR [rbx+1440], al
	mov eax, 5
	mov BYTE PTR [rbx+1441], al
	xor eax, eax
	mov BYTE PTR [rbx+1474], al
	mov eax, 6
	mov BYTE PTR [rbx+1475], al
	mov eax, 1
	mov BYTE PTR [rbx+1508], al
	mov eax, 6
	mov BYTE PTR [rbx+1509], al
	mov eax, 2
	mov BYTE PTR [rbx+1542], al
	mov eax, 6
	mov BYTE PTR [rbx+1543], al
	mov eax, 3
	mov BYTE PTR [rbx+1576], al
	mov eax, 6
	mov BYTE PTR [rbx+1577], al
	mov eax, 4
	mov BYTE PTR [rbx+1610], al
	mov eax, 6
	mov BYTE PTR [rbx+1611], al
	mov eax, 5
	mov BYTE PTR [rbx+1644], al
	mov eax, 6
	mov BYTE PTR [rbx+1645], al
	mov eax, 6
	mov BYTE PTR [rbx+1678], al
	mov eax, 6
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 19456
	mov rdx, rbx
	add rdx, 31744
	mov rcx, rbx
	add rcx, 0
	mov r8, r12
	add r8, 1360
	mov r9d, 1
	mov r11, QWORD PTR [rsp+96]
	call r11
	test eax, eax
	je 259f
	jmp 260f
259:
	and r15d, eax
	mov rdi, rbx
	add rdi, 20480
	mov ecx, 448
	call {vg_mldsa_mask}
260:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 17408
	mov rdx, r12
	add rdx, 1952
	mov rcx, r13
	add rcx, 4064
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov eax, 6
	mov BYTE PTR [rbx+1440], al
	mov eax, 6
	mov BYTE PTR [rbx+1441], al
	xor eax, eax
	mov BYTE PTR [rbx+1474], al
	mov eax, 7
	mov BYTE PTR [rbx+1475], al
	mov eax, 1
	mov BYTE PTR [rbx+1508], al
	mov eax, 7
	mov BYTE PTR [rbx+1509], al
	mov eax, 2
	mov BYTE PTR [rbx+1542], al
	mov eax, 7
	mov BYTE PTR [rbx+1543], al
	mov eax, 3
	mov BYTE PTR [rbx+1576], al
	mov eax, 7
	mov BYTE PTR [rbx+1577], al
	mov eax, 4
	mov BYTE PTR [rbx+1610], al
	mov eax, 7
	mov BYTE PTR [rbx+1611], al
	mov eax, 5
	mov BYTE PTR [rbx+1644], al
	mov eax, 7
	mov BYTE PTR [rbx+1645], al
	mov eax, 6
	mov BYTE PTR [rbx+1678], al
	mov eax, 7
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 19456
	mov rdx, rbx
	add rdx, 31744
	mov rcx, rbx
	add rcx, 0
	mov r8, r12
	add r8, 1904
	mov r9d, 3
	mov r11, QWORD PTR [rsp+96]
	call r11
	test eax, eax
	je 261f
	jmp 262f
261:
	and r15d, eax
	mov rdi, rbx
	add rdi, 20480
	mov ecx, 448
	call {vg_mldsa_mask}
262:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 18432
	mov rdx, r12
	add rdx, 2272
	mov rcx, r13
	add rcx, 4480
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 2176
	mov r8d, 416
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 8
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
