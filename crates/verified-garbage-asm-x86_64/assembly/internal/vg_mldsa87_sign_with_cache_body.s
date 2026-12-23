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
	add rsi, 64512
	mov rdx, rbx
	add rdx, 121856
	mov r11, QWORD PTR [rsp+56]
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
	add rsi, 72704
	mov rdx, rbx
	add rdx, 121856
	mov r11, QWORD PTR [rsp+56]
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
	add rsi, 80896
	mov rdx, rbx
	add rdx, 121856
	mov r11, QWORD PTR [rsp+56]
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
	add rsi, 89088
	mov rdx, rbx
	add rdx, 121856
	mov r11, QWORD PTR [rsp+56]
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
	add rsi, 97280
	mov rdx, rbx
	add rdx, 121856
	mov r11, QWORD PTR [rsp+56]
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
	add rsi, 105472
	mov rdx, rbx
	add rdx, 121856
	mov r11, QWORD PTR [rsp+56]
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
	add rsi, 113664
	mov rdx, rbx
	add rdx, 121856
	mov r11, QWORD PTR [rsp+56]
	call r11
	and r15d, eax
	jmp 21f
20:
	mov rdi, rbx
	add rdi, 64512
	mov rsi, rbp
	add rsi, 5952
	mov ecx, 448
210:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 210b
	mov rdi, rbx
	add rdi, 71680
	mov rsi, rbp
	add rsi, 14144
	mov ecx, 448
211:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 211b
	mov rdi, rbx
	add rdi, 78848
	mov rsi, rbp
	add rsi, 22336
	mov ecx, 448
212:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 212b
	mov rdi, rbx
	add rdi, 86016
	mov rsi, rbp
	add rsi, 30528
	mov ecx, 448
213:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 213b
	mov rdi, rbx
	add rdi, 93184
	mov rsi, rbp
	add rsi, 38720
	mov ecx, 448
214:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 214b
	mov rdi, rbx
	add rdi, 100352
	mov rsi, rbp
	add rsi, 46912
	mov ecx, 448
215:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 215b
	mov rdi, rbx
	add rdi, 107520
	mov rsi, rbp
	add rsi, 55104
	mov ecx, 448
216:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 216b
	mov rdi, rbx
	add rdi, 114688
	mov rsi, rbp
	add rsi, 63296
	mov ecx, 448
217:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 217b
21:
	test r15d, r15d
	jne 218f
	jmp 219f
218:
	mov rdi, rbp
	add rdi, 128
	mov rsi, rbx
	add rsi, 40960
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 224
	mov rsi, rbx
	add rsi, 41984
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 320
	mov rsi, rbx
	add rsi, 43008
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 416
	mov rsi, rbx
	add rsi, 44032
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 512
	mov rsi, rbx
	add rsi, 45056
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 608
	mov rsi, rbx
	add rsi, 46080
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 704
	mov rsi, rbx
	add rsi, 47104
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 800
	mov rsi, rbx
	add rsi, 48128
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 896
	mov rsi, rbx
	add rsi, 49152
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 992
	mov rsi, rbx
	add rsi, 50176
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 1088
	mov rsi, rbx
	add rsi, 51200
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 1184
	mov rsi, rbx
	add rsi, 52224
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 1280
	mov rsi, rbx
	add rsi, 53248
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 1376
	mov rsi, rbx
	add rsi, 54272
	call {vg_mldsa_small_table2}
	mov rdi, rbp
	add rdi, 1472
	mov rsi, rbx
	add rsi, 55296
	call {vg_mldsa_small_table2}
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	jne 220f
	mov rdi, rbp
	add rdi, 1568
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 56320
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 56320
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 1984
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 57344
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 57344
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 2400
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 58368
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 58368
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 2816
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 59392
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 59392
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 3232
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 60416
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 60416
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 3648
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 61440
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 61440
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 4064
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 62464
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 62464
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbp
	add rdi, 4480
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 63488
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 63488
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	jmp 221f
220:
	mov rdi, rbx
	add rdi, 56320
	mov rsi, rbp
	add rsi, 4928
	mov ecx, 64
222:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 222b
	mov rdi, rbx
	add rdi, 57344
	mov rsi, rbp
	add rsi, 13120
	mov ecx, 64
223:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 223b
	mov rdi, rbx
	add rdi, 58368
	mov rsi, rbp
	add rsi, 21312
	mov ecx, 64
224:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 224b
	mov rdi, rbx
	add rdi, 59392
	mov rsi, rbp
	add rsi, 29504
	mov ecx, 64
225:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 225b
	mov rdi, rbx
	add rdi, 60416
	mov rsi, rbp
	add rsi, 37696
	mov ecx, 64
226:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 226b
	mov rdi, rbx
	add rdi, 61440
	mov rsi, rbp
	add rsi, 45888
	mov ecx, 64
227:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 227b
	mov rdi, rbx
	add rdi, 62464
	mov rsi, rbp
	add rsi, 54080
	mov ecx, 64
228:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 228b
	mov rdi, rbx
	add rdi, 63488
	mov rsi, rbp
	add rsi, 62272
	mov ecx, 64
229:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 229b
221:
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
	jne 230f
	jmp 231f
230:
	mov rdi, rbx
	add rdi, 1984
	mov rsi, r12
	add rsi, 0
	mov ecx, 4
232:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 232b
	xor eax, eax
	mov QWORD PTR [rbx+1024], rax
	mov rdi, rbx
	add rdi, 960
	mov rsi, rbx
	add rsi, 1984
	mov rdx, rbx
	add rdx, 121856
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 128384
	mov r11, QWORD PTR [rsp+64]
	call r11
231:
233:
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 234f
	mov rdi, rbx
	add rdi, 3072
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
	add rax, 0
	mov BYTE PTR [rbx+3136], al
	shr rax, 8
	mov BYTE PTR [rbx+3137], al
	mov rdi, rbx
	add rdi, 3138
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
	add rax, 1
	mov BYTE PTR [rbx+3202], al
	shr rax, 8
	mov BYTE PTR [rbx+3203], al
	mov rdi, rbx
	add rdi, 3204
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
	add rax, 2
	mov BYTE PTR [rbx+3268], al
	shr rax, 8
	mov BYTE PTR [rbx+3269], al
	mov rdi, rbx
	add rdi, 3270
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
	add rax, 3
	mov BYTE PTR [rbx+3334], al
	shr rax, 8
	mov BYTE PTR [rbx+3335], al
	mov rdi, rbx
	add rdi, 3336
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
	add rax, 4
	mov BYTE PTR [rbx+3400], al
	shr rax, 8
	mov BYTE PTR [rbx+3401], al
	mov rdi, rbx
	add rdi, 3402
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
	add rax, 5
	mov BYTE PTR [rbx+3466], al
	shr rax, 8
	mov BYTE PTR [rbx+3467], al
	mov rdi, rbx
	add rdi, 3468
	mov rsi, rbx
	add rsi, 960
	mov ecx, 4
242:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 242b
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
243:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 243b
	mov rax, QWORD PTR [rbx+896]
	add rax, 7
	mov BYTE PTR [rbx+3598], al
	shr rax, 8
	mov BYTE PTR [rbx+3599], al
	mov rdi, rbx
	add rdi, 3072
	mov esi, 524288
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 121856
	mov r11, QWORD PTR [rsp+64]
	call r11
	mov rdi, rbx
	add rdi, 25600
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
	add rdi, 25600
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 26624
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
	add rdi, 26624
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 20480
	mov ecx, 64
246:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 246b
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 21504
	mov ecx, 64
247:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 247b
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 29696
	mov rsi, rbx
	add rsi, 22528
	mov ecx, 64
248:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 248b
	mov rdi, rbx
	add rdi, 29696
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 30720
	mov rsi, rbx
	add rsi, 23552
	mov ecx, 64
249:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 249b
	mov rdi, rbx
	add rdi, 30720
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 31744
	mov rsi, rbx
	add rsi, 24576
	mov ecx, 64
250:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 250b
	mov rdi, rbx
	add rdi, 31744
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	jmp 235f
234:
	mov rdi, rbx
	add rdi, 122536
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 18432
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 18432
	mov ecx, 64
251:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 251b
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 123216
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 19456
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 19456
	mov ecx, 64
252:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 252b
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 123896
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 20480
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 20480
	mov ecx, 64
253:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 253b
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 124576
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 21504
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 21504
	mov ecx, 64
254:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 254b
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 125256
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 22528
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 29696
	mov rsi, rbx
	add rsi, 22528
	mov ecx, 64
255:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 255b
	mov rdi, rbx
	add rdi, 29696
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 125936
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 23552
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 30720
	mov rsi, rbx
	add rsi, 23552
	mov ecx, 64
256:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 256b
	mov rdi, rbx
	add rdi, 30720
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 126616
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 24576
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 31744
	mov rsi, rbx
	add rsi, 24576
	mov ecx, 64
257:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 257b
	mov rdi, rbx
	add rdi, 31744
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
235:
	mov rdi, rbx
	add rdi, 32768
	mov rsi, rbx
	add rsi, 64512
	mov rdx, rbx
	add rdx, 25600
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 32768
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 33792
	mov rsi, rbx
	add rsi, 71680
	mov rdx, rbx
	add rdx, 25600
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 33792
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 34816
	mov rsi, rbx
	add rsi, 78848
	mov rdx, rbx
	add rdx, 25600
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 34816
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 35840
	mov rsi, rbx
	add rsi, 86016
	mov rdx, rbx
	add rdx, 25600
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 35840
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 36864
	mov rsi, rbx
	add rsi, 93184
	mov rdx, rbx
	add rdx, 25600
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 36864
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 37888
	mov rsi, rbx
	add rsi, 100352
	mov rdx, rbx
	add rdx, 25600
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 37888
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 38912
	mov rsi, rbx
	add rsi, 107520
	mov rdx, rbx
	add rdx, 25600
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 38912
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 39936
	mov rsi, rbx
	add rsi, 114688
	mov rdx, rbx
	add rdx, 25600
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 39936
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+16]
	call r11
	mov rdi, rbx
	add rdi, 32768
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2048
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 33792
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2176
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 34816
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2304
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 35840
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2432
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 36864
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2560
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 37888
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2688
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 38912
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2816
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rdi, rbx
	add rdi, 39936
	mov esi, 261888
	mov rdx, rbx
	add rdx, 2944
	mov ecx, 128
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 258f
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
	mov r8d, 1024
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+128]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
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
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+144]
	call r11
	jmp 259f
258:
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
	add rdx, 121856
	mov rcx, rbx
	add rcx, 0
	mov r8, rbx
	add r8, 128384
	mov r11, QWORD PTR [rsp+64]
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
	mov r11, QWORD PTR [rsp+144]
	call r11
259:
	mov rdi, rbx
	add rdi, 1040
	mov esi, 64
	mov edx, 60
	mov rcx, rbx
	add rcx, 5120
	mov r8, rbx
	add r8, 3072
	mov r11, QWORD PTR [rsp+152]
	call r11
	test eax, eax
	jne 260f
	mov r15d, 0
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
	jmp 261f
260:
	mov rdi, rbx
	add rdi, 5120
	mov rsi, rbx
	add rsi, 1696
	call {vg_mldsa_windows}
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx+904], rax
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 40960
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 524168
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 262f
	jmp 263f
262:
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 41984
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 524168
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 264f
	jmp 265f
264:
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 43008
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 524168
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 266f
	jmp 267f
266:
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 44032
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov esi, 524168
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 268f
	jmp 269f
268:
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 45056
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov esi, 524168
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 270f
	jmp 271f
270:
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 46080
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov esi, 524168
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 272f
	jmp 273f
272:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 47104
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov esi, 524168
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 274f
274:
273:
271:
269:
267:
265:
263:
	test r15d, r15d
	jne 275f
	jmp 276f
275:
	mov rdi, rbx
	add rdi, 32768
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 48384
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 32768
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261768
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 277f
	jmp 278f
277:
	mov rdi, rbx
	add rdi, 33792
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 49408
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 33792
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261768
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 279f
	jmp 280f
279:
	mov rdi, rbx
	add rdi, 34816
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 50432
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 34816
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261768
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 281f
	jmp 282f
281:
	mov rdi, rbx
	add rdi, 35840
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 51456
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 35840
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261768
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 283f
	jmp 284f
283:
	mov rdi, rbx
	add rdi, 36864
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 52480
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 36864
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261768
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 285f
	jmp 286f
285:
	mov rdi, rbx
	add rdi, 37888
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 53504
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 37888
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261768
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 287f
	jmp 288f
287:
	mov rdi, rbx
	add rdi, 38912
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 54528
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 38912
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261768
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 289f
	jmp 290f
289:
	mov rdi, rbx
	add rdi, 39936
	mov rsi, rbx
	add rsi, 1696
	mov rdx, rbx
	add rdx, 55552
	mov ecx, 60
	mov r8d, 25
	mov r9d, 300
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 39936
	mov esi, 261888
	mov rdx, rbx
	add rdx, 7168
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rdi, rbx
	add rdi, 7168
	mov esi, 261768
	mov r11, QWORD PTR [rsp+88]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 291f
291:
290:
288:
286:
284:
282:
280:
278:
	test r15d, r15d
	jne 292f
	jmp 293f
292:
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
	add rdx, 56320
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
	add rsi, 32768
	mov ecx, 64
294:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 294b
	mov rdi, rbx
	add rdi, 32768
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 32768
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 32768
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
	add rdx, 57344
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
	add rsi, 33792
	mov ecx, 64
295:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 295b
	mov rdi, rbx
	add rdi, 33792
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 33792
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 33792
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
	add rdx, 58368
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
	add rsi, 34816
	mov ecx, 64
296:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 296b
	mov rdi, rbx
	add rdi, 34816
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 34816
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 34816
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
	add rdx, 59392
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
	add rsi, 35840
	mov ecx, 64
297:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 297b
	mov rdi, rbx
	add rdi, 35840
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 35840
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 35840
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
	add rdx, 60416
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
	add rsi, 36864
	mov ecx, 64
298:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 298b
	mov rdi, rbx
	add rdi, 36864
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 36864
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 36864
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
	add rdx, 61440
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
	add rsi, 37888
	mov ecx, 64
299:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 299b
	mov rdi, rbx
	add rdi, 37888
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 37888
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 37888
	mov edx, 261888
	mov rcx, rbx
	add rcx, 15360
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
	add rdx, 62464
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
	add rsi, 38912
	mov ecx, 64
2100:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 2100b
	mov rdi, rbx
	add rdi, 38912
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 38912
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 38912
	mov edx, 261888
	mov rcx, rbx
	add rcx, 16384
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
	add rdx, 63488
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
	add rsi, 39936
	mov ecx, 64
2101:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 2101b
	mov rdi, rbx
	add rdi, 39936
	mov rsi, rbx
	add rsi, 8192
	mov r11, QWORD PTR [rsp+40]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 39936
	mov r11, QWORD PTR [rsp+48]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 39936
	mov edx, 261888
	mov rcx, rbx
	add rcx, 17408
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	mov eax, DWORD PTR [rbx+904]
	sub rax, 76
	shr rax, 63
	and r15d, eax
293:
276:
	test r15d, r15d
	jne 2102f
	mov rax, QWORD PTR [rbx+896]
	add rax, 7
	mov QWORD PTR [rbx+896], rax
	jmp 2103f
2102:
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
2103:
261:
	mov rax, QWORD PTR [rbx+888]
	sub rax, 1
	mov QWORD PTR [rbx+888], rax
	jne 233b
	test r15d, r15d
	jne 2104f
	jmp 2105f
2104:
	mov rdi, r14
	add rdi, 0
	mov rsi, rbx
	add rsi, 1040
	mov ecx, 4
2106:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 2106b
	mov rdi, rbx
	add rdi, 18432
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 64
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 704
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 1344
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 1984
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 2624
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 3264
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 24576
	mov esi, 524287
	mov edx, 524288
	mov rcx, r14
	add rcx, 3904
	mov r8d, 640
	mov r11, QWORD PTR [rsp+120]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov esi, 2048
	mov edx, 75
	mov rcx, r14
	add rcx, 4544
	mov r8d, 83
	call {vg_mldsa_hint_bit_pack}
2105:
219:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
