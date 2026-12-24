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
	jmp 22f
21:
	mov rdi, rbx
	add rdi, 50176
	mov rsi, r13
	add rsi, 5120
	mov ecx, 80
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
	add rdi, 55296
	mov rsi, r13
	add rsi, 11264
	mov ecx, 80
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
	add rdi, 60416
	mov rsi, r13
	add rsi, 17408
	mov ecx, 80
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
	add rdi, 65536
	mov rsi, r13
	add rsi, 23552
	mov ecx, 80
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
	mov rdi, rbx
	add rdi, 70656
	mov rsi, r13
	add rsi, 29696
	mov ecx, 80
215:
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
	jne 215b
	mov rdi, rbx
	add rdi, 75776
	mov rsi, r13
	add rsi, 35840
	mov ecx, 80
216:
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
	jne 216b
22:
	test r15d, r15d
	jne 217f
	jmp 218f
217:
	mov rdi, r13
	add rdi, 128
	mov rsi, rbx
	add rsi, 32768
	call {vg_mldsa_small_table4}
	mov rdi, r13
	add rdi, 256
	mov rsi, rbx
	add rsi, 33792
	call {vg_mldsa_small_table4}
	mov rdi, r13
	add rdi, 384
	mov rsi, rbx
	add rsi, 34816
	call {vg_mldsa_small_table4}
	mov rdi, r13
	add rdi, 512
	mov rsi, rbx
	add rsi, 35840
	call {vg_mldsa_small_table4}
	mov rdi, r13
	add rdi, 640
	mov rsi, rbx
	add rsi, 36864
	call {vg_mldsa_small_table4}
	mov rdi, r13
	add rdi, 768
	mov rsi, rbx
	add rsi, 37888
	call {vg_mldsa_small_table4}
	mov rdi, r13
	add rdi, 896
	mov rsi, rbx
	add rsi, 38912
	call {vg_mldsa_small_table4}
	mov rdi, r13
	add rdi, 1024
	mov rsi, rbx
	add rsi, 39936
	call {vg_mldsa_small_table4}
	mov rdi, r13
	add rdi, 1152
	mov rsi, rbx
	add rsi, 40960
	call {vg_mldsa_small_table4}
	mov rdi, r13
	add rdi, 1280
	mov rsi, rbx
	add rsi, 41984
	call {vg_mldsa_small_table4}
	mov rdi, r13
	add rdi, 1408
	mov rsi, rbx
	add rsi, 43008
	call {vg_mldsa_small_table4}
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	jne 219f
	mov rdi, r13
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
	mov rdi, r13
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
	mov rdi, r13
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
	mov rdi, r13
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
	mov rdi, r13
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
	mov rdi, r13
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
	jmp 220f
219:
	mov rdi, rbx
	add rdi, 44032
	mov rsi, r13
	add rsi, 4096
	mov ecx, 16
221:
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
	jne 221b
	mov rdi, rbx
	add rdi, 45056
	mov rsi, r13
	add rsi, 10240
	mov ecx, 16
222:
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
	jne 222b
	mov rdi, rbx
	add rdi, 46080
	mov rsi, r13
	add rsi, 16384
	mov ecx, 16
223:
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
	jne 223b
	mov rdi, rbx
	add rdi, 47104
	mov rsi, r13
	add rsi, 22528
	mov ecx, 16
224:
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
	jne 224b
	mov rdi, rbx
	add rdi, 48128
	mov rsi, r13
	add rsi, 28672
	mov ecx, 16
225:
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
	jne 225b
	mov rdi, rbx
	add rdi, 49152
	mov rsi, r13
	add rsi, 34816
	mov ecx, 16
226:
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
	jne 226b
220:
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
	mov r11, QWORD PTR [rsp+128]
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
	jne 227f
	jmp 228f
227:
	mov rdi, rbx
	add rdi, 1984
	mov rsi, r12
	add rsi, 0
	mov ecx, 4
229:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 229b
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
228:
230:
	mov rax, QWORD PTR [rbx+944]
	test rax, rax
	jne 231f
	mov rax, QWORD PTR [rbx+896]
	and rax, 3
	je 233f
	jmp 234f
233:
	mov rdi, rbx
	add rdi, 1424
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
	add rax, 4
	mov BYTE PTR [rbx+1488], al
	shr rax, 8
	mov BYTE PTR [rbx+1489], al
	mov rdi, rbx
	add rdi, 1490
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
	add rax, 9
	mov BYTE PTR [rbx+1554], al
	shr rax, 8
	mov BYTE PTR [rbx+1555], al
	mov rdi, rbx
	add rdi, 1556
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
	add rax, 14
	mov BYTE PTR [rbx+1620], al
	shr rax, 8
	mov BYTE PTR [rbx+1621], al
	mov rdi, rbx
	add rdi, 1622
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
234:
	mov rdi, rbx
	add rdi, 1424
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
	add rax, 0
	mov BYTE PTR [rbx+1488], al
	shr rax, 8
	mov BYTE PTR [rbx+1489], al
	mov rdi, rbx
	add rdi, 1490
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
	add rax, 1
	mov BYTE PTR [rbx+1554], al
	shr rax, 8
	mov BYTE PTR [rbx+1555], al
	mov rdi, rbx
	add rdi, 1556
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
	add rax, 2
	mov BYTE PTR [rbx+1620], al
	shr rax, 8
	mov BYTE PTR [rbx+1621], al
	mov rdi, rbx
	add rdi, 1622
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
	mov ecx, 16
243:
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
	jne 243b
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
	mov ecx, 16
245:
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
	jne 245b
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
	mov ecx, 16
246:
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
	jne 246b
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
	mov ecx, 16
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
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 20480
	mov ecx, 16
248:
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
	jne 248b
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
	jmp 232f
231:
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
	mov ecx, 16
249:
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
	jne 249b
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
	mov ecx, 16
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
	mov ecx, 16
251:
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
	jne 251b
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
	mov ecx, 16
252:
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
	jne 252b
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
	mov ecx, 16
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
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 3072
	mov r11, QWORD PTR [rsp+8]
	call r11
232:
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
	jne 254f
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
	jmp 255f
254:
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
255:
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
	jne 256f
	mov r15d, 0
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
	jmp 257f
256:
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
	jne 258f
	jmp 259f
258:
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
	jne 260f
	jmp 261f
260:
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
	jne 262f
	jmp 263f
262:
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
	jne 264f
	jmp 265f
264:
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
	jne 266f
266:
265:
263:
261:
259:
	test r15d, r15d
	jne 267f
	jmp 268f
267:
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
	jne 269f
	jmp 270f
269:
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
	jne 271f
	jmp 272f
271:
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
	jne 273f
	jmp 274f
273:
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
	jne 275f
	jmp 276f
275:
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
	jne 277f
	jmp 278f
277:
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
	jne 279f
279:
278:
276:
274:
272:
270:
	test r15d, r15d
	jne 280f
	jmp 281f
280:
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
	mov ecx, 16
282:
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
	jne 282b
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
	mov ecx, 16
283:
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
	jne 283b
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
	mov ecx, 16
284:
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
	jne 284b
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
	mov ecx, 16
285:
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
	jne 285b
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
	mov ecx, 16
286:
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
	jne 286b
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
	mov ecx, 16
287:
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
	jne 287b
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
281:
268:
	test r15d, r15d
	jne 288f
	mov rax, QWORD PTR [rbx+896]
	add rax, 5
	mov QWORD PTR [rbx+896], rax
	jmp 289f
288:
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
289:
257:
	mov rax, QWORD PTR [rbx+888]
	sub rax, 1
	mov QWORD PTR [rbx+888], rax
	jne 230b
	test r15d, r15d
	jne 290f
	jmp 291f
290:
	mov rdi, r14
	add rdi, 0
	mov rsi, rbx
	add rsi, 1040
	mov ecx, 3
292:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 292b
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
291:
218:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
