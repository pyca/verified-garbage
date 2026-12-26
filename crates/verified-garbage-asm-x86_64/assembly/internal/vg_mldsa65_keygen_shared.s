// The functions of `src/internal/vg_mldsa65_keygen_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_keygen_shared:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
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
	mov eax, 6
	mov BYTE PTR [rbx+896], al
	mov eax, 5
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
	mov eax, 4
	mov BYTE PTR [rbx+1576], al
	xor eax, eax
	mov BYTE PTR [rbx+1577], al
	xor eax, eax
	mov BYTE PTR [rbx+1610], al
	mov eax, 1
	mov BYTE PTR [rbx+1611], al
	mov eax, 1
	mov BYTE PTR [rbx+1644], al
	mov eax, 1
	mov BYTE PTR [rbx+1645], al
	mov eax, 2
	mov BYTE PTR [rbx+1678], al
	mov eax, 1
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbx
	add rdx, 49152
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
	mov eax, 3
	mov BYTE PTR [rbx+1440], al
	mov eax, 1
	mov BYTE PTR [rbx+1441], al
	mov eax, 4
	mov BYTE PTR [rbx+1474], al
	mov eax, 1
	mov BYTE PTR [rbx+1475], al
	xor eax, eax
	mov BYTE PTR [rbx+1508], al
	mov eax, 2
	mov BYTE PTR [rbx+1509], al
	mov eax, 1
	mov BYTE PTR [rbx+1542], al
	mov eax, 2
	mov BYTE PTR [rbx+1543], al
	mov eax, 2
	mov BYTE PTR [rbx+1576], al
	mov eax, 2
	mov BYTE PTR [rbx+1577], al
	mov eax, 3
	mov BYTE PTR [rbx+1610], al
	mov eax, 2
	mov BYTE PTR [rbx+1611], al
	mov eax, 4
	mov BYTE PTR [rbx+1644], al
	mov eax, 2
	mov BYTE PTR [rbx+1645], al
	xor eax, eax
	mov BYTE PTR [rbx+1678], al
	mov eax, 3
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 12288
	mov rdx, rbx
	add rdx, 49152
	mov r11, QWORD PTR [rsp+32]
	call r11
	test eax, eax
	je 211f
	jmp 212f
211:
	and r15d, eax
	mov rdi, rbx
	add rdi, 12288
	mov ecx, 512
	call {vg_mldsa_mask}
212:
	mov rdi, rbx
	add rdi, 1216
	mov esi, 7
	mov rdx, rbx
	add rdx, 49152
	mov ecx, 2
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov r14d, eax
	xor eax, eax
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 34816
	mov rcx, rbx
	add rcx, 57216
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 213f
	jmp 214f
213:
	and r15d, eax
	mov rdi, rbx
	add rdi, 34816
	mov ecx, 64
	call {vg_mldsa_mask}
214:
	mov eax, 1
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 35840
	mov rcx, rbx
	add rcx, 56064
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 215f
	jmp 216f
215:
	and r15d, eax
	mov rdi, rbx
	add rdi, 35840
	mov ecx, 64
	call {vg_mldsa_mask}
216:
	mov eax, 2
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 36864
	mov rcx, rbx
	add rcx, 54912
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 217f
	jmp 218f
217:
	and r15d, eax
	mov rdi, rbx
	add rdi, 36864
	mov ecx, 64
	call {vg_mldsa_mask}
218:
	mov eax, 3
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 37888
	mov rcx, rbx
	add rcx, 53760
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 219f
	jmp 220f
219:
	and r15d, eax
	mov rdi, rbx
	add rdi, 37888
	mov ecx, 64
	call {vg_mldsa_mask}
220:
	mov eax, 4
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 38912
	mov rcx, rbx
	add rcx, 52608
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 221f
	jmp 222f
221:
	and r15d, eax
	mov rdi, rbx
	add rdi, 38912
	mov ecx, 64
	call {vg_mldsa_mask}
222:
	mov eax, 5
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 39936
	mov rcx, rbx
	add rcx, 51456
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 223f
	jmp 224f
223:
	and r15d, eax
	mov rdi, rbx
	add rdi, 39936
	mov ecx, 64
	call {vg_mldsa_mask}
224:
	mov eax, 6
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 40960
	mov rcx, rbx
	add rcx, 50304
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 225f
	jmp 226f
225:
	and r15d, eax
	mov rdi, rbx
	add rdi, 40960
	mov ecx, 64
	call {vg_mldsa_mask}
226:
	mov eax, 7
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 41984
	mov rcx, rbx
	add rcx, 49152
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 227f
	jmp 228f
227:
	and r15d, eax
	mov rdi, rbx
	add rdi, 41984
	mov ecx, 64
	call {vg_mldsa_mask}
228:
	mov rdi, rbx
	add rdi, 1216
	mov esi, 11
	mov rdx, rbx
	add rdx, 49152
	mov ecx, 1
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov r14d, eax
	mov eax, 8
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 43008
	mov rcx, rbx
	add rcx, 52608
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 229f
	jmp 230f
229:
	and r15d, eax
	mov rdi, rbx
	add rdi, 43008
	mov ecx, 64
	call {vg_mldsa_mask}
230:
	mov eax, 9
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 44032
	mov rcx, rbx
	add rcx, 51456
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 231f
	jmp 232f
231:
	and r15d, eax
	mov rdi, rbx
	add rdi, 44032
	mov ecx, 64
	call {vg_mldsa_mask}
232:
	mov eax, 10
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 45056
	mov rcx, rbx
	add rcx, 50304
	mov r8d, r14d
	mov r11, QWORD PTR [rsp+64]
	call r11
	test eax, eax
	je 233f
	jmp 234f
233:
	and r15d, eax
	mov rdi, rbx
	add rdi, 45056
	mov ecx, 64
	call {vg_mldsa_mask}
234:
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
235:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 235b
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
236:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 236b
	mov rdi, r13
	add rdi, 32
	mov rsi, rbx
	add rsi, 1120
	mov ecx, 4
237:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 237b
	mov rdi, rbx
	add rdi, 34816
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 128
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 35840
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 256
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 36864
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 384
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 37888
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 512
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 38912
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 640
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 39936
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 768
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 40960
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 896
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 41984
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 1024
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 43008
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 1152
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 44032
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 1280
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 45056
	mov esi, 4
	mov edx, 4
	mov rcx, r13
	add rcx, 1408
	mov r8d, 128
	mov r11, QWORD PTR [rsp+56]
	call r11
	mov rdi, rbx
	add rdi, 34816
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 35840
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 36864
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 37888
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 38912
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 39936
	mov rdx, r12
	add rdx, 32
	mov rcx, r13
	add rcx, 1536
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 9216
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 40960
	mov rdx, r12
	add rdx, 352
	mov rcx, r13
	add rcx, 1952
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 14336
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 41984
	mov rdx, r12
	add rdx, 672
	mov rcx, r13
	add rcx, 2368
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
	mov eax, 4
	mov BYTE PTR [rbx+1576], al
	mov eax, 3
	mov BYTE PTR [rbx+1577], al
	xor eax, eax
	mov BYTE PTR [rbx+1610], al
	mov eax, 4
	mov BYTE PTR [rbx+1611], al
	mov eax, 1
	mov BYTE PTR [rbx+1644], al
	mov eax, 4
	mov BYTE PTR [rbx+1645], al
	mov eax, 2
	mov BYTE PTR [rbx+1678], al
	mov eax, 4
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 19456
	mov rdx, rbx
	add rdx, 49152
	mov rcx, rbx
	add rcx, 0
	mov r8, r12
	add r8, 0
	mov r9d, 0
	mov r11, QWORD PTR [rsp+96]
	call r11
	test eax, eax
	je 238f
	jmp 239f
238:
	and r15d, eax
	mov rdi, rbx
	add rdi, 20480
	mov ecx, 448
	call {vg_mldsa_mask}
239:
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 19456
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 43008
	mov rdx, r12
	add rdx, 992
	mov rcx, r13
	add rcx, 2784
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov eax, 2
	mov BYTE PTR [rbx+1440], al
	mov eax, 4
	mov BYTE PTR [rbx+1441], al
	mov eax, 3
	mov BYTE PTR [rbx+1474], al
	mov eax, 4
	mov BYTE PTR [rbx+1475], al
	mov eax, 4
	mov BYTE PTR [rbx+1508], al
	mov eax, 4
	mov BYTE PTR [rbx+1509], al
	xor eax, eax
	mov BYTE PTR [rbx+1542], al
	mov eax, 5
	mov BYTE PTR [rbx+1543], al
	mov eax, 1
	mov BYTE PTR [rbx+1576], al
	mov eax, 5
	mov BYTE PTR [rbx+1577], al
	mov eax, 2
	mov BYTE PTR [rbx+1610], al
	mov eax, 5
	mov BYTE PTR [rbx+1611], al
	mov eax, 3
	mov BYTE PTR [rbx+1644], al
	mov eax, 5
	mov BYTE PTR [rbx+1645], al
	mov eax, 4
	mov BYTE PTR [rbx+1678], al
	mov eax, 5
	mov BYTE PTR [rbx+1679], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 26624
	mov rdx, rbx
	add rdx, 49152
	mov rcx, rbx
	add rcx, 0
	mov r8, r12
	add r8, 680
	mov r9d, 1
	mov r11, QWORD PTR [rsp+96]
	call r11
	test eax, eax
	je 240f
	jmp 241f
240:
	and r15d, eax
	mov rdi, rbx
	add rdi, 27648
	mov ecx, 448
	call {vg_mldsa_mask}
241:
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 24576
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 44032
	mov rdx, r12
	add rdx, 1312
	mov rcx, r13
	add rcx, 3200
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 29696
	mov rdx, rbx
	add rdx, 34816
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 2048
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 46080
	mov rsi, rbx
	add rsi, 45056
	mov rdx, r12
	add rdx, 1632
	mov rcx, r13
	add rcx, 3616
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 1224
	mov r8d, 728
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 48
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
	.cfi_endproc
	.p2align 6
