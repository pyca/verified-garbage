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
	mov rbp, rdi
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
	mov rcx, rbp
	add rcx, 0
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 32
	mov rcx, rbx
	add rcx, 896
	mov r8d, 2
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 34
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 1024
	mov r8d, 128
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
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
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 4096
	mov ecx, 256
	call {vg_mldsa_mask}
	mov eax, 4
	mov BYTE PTR [rbx+1440], al
	xor eax, eax
	mov BYTE PTR [rbx+1441], al
	mov eax, 5
	mov BYTE PTR [rbx+1474], al
	xor eax, eax
	mov BYTE PTR [rbx+1475], al
	mov eax, 6
	mov BYTE PTR [rbx+1508], al
	xor eax, eax
	mov BYTE PTR [rbx+1509], al
	xor eax, eax
	mov BYTE PTR [rbx+1542], al
	mov eax, 1
	mov BYTE PTR [rbx+1543], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 8192
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 8192
	mov ecx, 256
	call {vg_mldsa_mask}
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
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 12288
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 12288
	mov ecx, 256
	call {vg_mldsa_mask}
	mov eax, 5
	mov BYTE PTR [rbx+1440], al
	mov eax, 1
	mov BYTE PTR [rbx+1441], al
	mov eax, 6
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
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 16384
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 16384
	mov ecx, 256
	call {vg_mldsa_mask}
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
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 20480
	mov ecx, 256
	call {vg_mldsa_mask}
	mov eax, 6
	mov BYTE PTR [rbx+1440], al
	mov eax, 2
	mov BYTE PTR [rbx+1441], al
	xor eax, eax
	mov BYTE PTR [rbx+1474], al
	mov eax, 3
	mov BYTE PTR [rbx+1475], al
	mov eax, 1
	mov BYTE PTR [rbx+1508], al
	mov eax, 3
	mov BYTE PTR [rbx+1509], al
	mov eax, 2
	mov BYTE PTR [rbx+1542], al
	mov eax, 3
	mov BYTE PTR [rbx+1543], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 24576
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 24576
	mov ecx, 256
	call {vg_mldsa_mask}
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
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 28672
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 28672
	mov ecx, 256
	call {vg_mldsa_mask}
	xor eax, eax
	mov BYTE PTR [rbx+1440], al
	mov eax, 4
	mov BYTE PTR [rbx+1441], al
	mov eax, 1
	mov BYTE PTR [rbx+1474], al
	mov eax, 4
	mov BYTE PTR [rbx+1475], al
	mov eax, 2
	mov BYTE PTR [rbx+1508], al
	mov eax, 4
	mov BYTE PTR [rbx+1509], al
	mov eax, 3
	mov BYTE PTR [rbx+1542], al
	mov eax, 4
	mov BYTE PTR [rbx+1543], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 32768
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 32768
	mov ecx, 256
	call {vg_mldsa_mask}
	mov eax, 4
	mov BYTE PTR [rbx+1440], al
	mov eax, 4
	mov BYTE PTR [rbx+1441], al
	mov eax, 5
	mov BYTE PTR [rbx+1474], al
	mov eax, 4
	mov BYTE PTR [rbx+1475], al
	mov eax, 6
	mov BYTE PTR [rbx+1508], al
	mov eax, 4
	mov BYTE PTR [rbx+1509], al
	xor eax, eax
	mov BYTE PTR [rbx+1542], al
	mov eax, 5
	mov BYTE PTR [rbx+1543], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 36864
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 36864
	mov ecx, 256
	call {vg_mldsa_mask}
	mov eax, 1
	mov BYTE PTR [rbx+1440], al
	mov eax, 5
	mov BYTE PTR [rbx+1441], al
	mov eax, 2
	mov BYTE PTR [rbx+1474], al
	mov eax, 5
	mov BYTE PTR [rbx+1475], al
	mov eax, 3
	mov BYTE PTR [rbx+1508], al
	mov eax, 5
	mov BYTE PTR [rbx+1509], al
	mov eax, 4
	mov BYTE PTR [rbx+1542], al
	mov eax, 5
	mov BYTE PTR [rbx+1543], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 40960
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 40960
	mov ecx, 256
	call {vg_mldsa_mask}
	mov eax, 5
	mov BYTE PTR [rbx+1440], al
	mov eax, 5
	mov BYTE PTR [rbx+1441], al
	mov eax, 6
	mov BYTE PTR [rbx+1474], al
	mov eax, 5
	mov BYTE PTR [rbx+1475], al
	xor eax, eax
	mov BYTE PTR [rbx+1508], al
	mov eax, 6
	mov BYTE PTR [rbx+1509], al
	mov eax, 1
	mov BYTE PTR [rbx+1542], al
	mov eax, 6
	mov BYTE PTR [rbx+1543], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 45056
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 45056
	mov ecx, 256
	call {vg_mldsa_mask}
	mov eax, 2
	mov BYTE PTR [rbx+1440], al
	mov eax, 6
	mov BYTE PTR [rbx+1441], al
	mov eax, 3
	mov BYTE PTR [rbx+1474], al
	mov eax, 6
	mov BYTE PTR [rbx+1475], al
	mov eax, 4
	mov BYTE PTR [rbx+1508], al
	mov eax, 6
	mov BYTE PTR [rbx+1509], al
	mov eax, 5
	mov BYTE PTR [rbx+1542], al
	mov eax, 6
	mov BYTE PTR [rbx+1543], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 49152
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 49152
	mov ecx, 256
	call {vg_mldsa_mask}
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
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 53248
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 53248
	mov ecx, 256
	call {vg_mldsa_mask}
	mov eax, 3
	mov BYTE PTR [rbx+1440], al
	mov eax, 7
	mov BYTE PTR [rbx+1441], al
	mov eax, 4
	mov BYTE PTR [rbx+1474], al
	mov eax, 7
	mov BYTE PTR [rbx+1475], al
	mov eax, 5
	mov BYTE PTR [rbx+1508], al
	mov eax, 7
	mov BYTE PTR [rbx+1509], al
	mov eax, 6
	mov BYTE PTR [rbx+1542], al
	mov eax, 7
	mov BYTE PTR [rbx+1543], al
	mov rdi, rbx
	add rdi, 1408
	mov rsi, rbx
	add rsi, 57344
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+32]
	and r15d, eax
	mov rdi, rbx
	add rdi, 57344
	mov ecx, 256
	call {vg_mldsa_mask}
	mov rdi, rbx
	add rdi, 1216
	mov esi, 0
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+40]
	mov r14d, eax
	xor eax, eax
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 61440
	mov rcx, rbx
	add rcx, 79872
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 61440
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 1
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 62464
	mov rcx, rbx
	add rcx, 81920
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 62464
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 2
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 63488
	mov rcx, rbx
	add rcx, 83968
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 63488
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 3
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 64512
	mov rcx, rbx
	add rcx, 86016
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 64512
	mov ecx, 64
	call {vg_mldsa_mask}
	mov rdi, rbx
	add rdi, 1216
	mov esi, 4
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+40]
	mov r14d, eax
	mov eax, 4
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 65536
	mov rcx, rbx
	add rcx, 79872
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 65536
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 5
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 66560
	mov rcx, rbx
	add rcx, 81920
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 66560
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 6
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 67584
	mov rcx, rbx
	add rcx, 83968
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 67584
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 7
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 68608
	mov rcx, rbx
	add rcx, 86016
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 68608
	mov ecx, 64
	call {vg_mldsa_mask}
	mov rdi, rbx
	add rdi, 1216
	mov esi, 8
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+40]
	mov r14d, eax
	mov eax, 8
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 69632
	mov rcx, rbx
	add rcx, 79872
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 69632
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 9
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 70656
	mov rcx, rbx
	add rcx, 81920
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 70656
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 10
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 71680
	mov rcx, rbx
	add rcx, 83968
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 71680
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 11
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 72704
	mov rcx, rbx
	add rcx, 86016
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 72704
	mov ecx, 64
	call {vg_mldsa_mask}
	mov rdi, rbx
	add rdi, 1216
	mov esi, 12
	mov rdx, rbx
	add rdx, 79872
	call QWORD PTR [rsp+40]
	mov r14d, eax
	mov eax, 12
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 73728
	mov rcx, rbx
	add rcx, 79872
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 73728
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 13
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 74752
	mov rcx, rbx
	add rcx, 81920
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 74752
	mov ecx, 64
	call {vg_mldsa_mask}
	mov eax, 14
	mov BYTE PTR [rbx+1280], al
	mov rdi, rbx
	add rdi, 1216
	mov esi, 2
	mov rdx, rbx
	add rdx, 75776
	mov rcx, rbx
	add rcx, 83968
	mov r8d, r14d
	call {vg_mldsa_rej_bounded_poly}
	and r15d, eax
	mov rdi, rbx
	add rdi, 75776
	mov ecx, 64
	call {vg_mldsa_mask}
	mov rdi, r12
	add rdi, 0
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
	mov rdi, r13
	add rdi, 0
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
	mov rdi, r13
	add rdi, 32
	mov rsi, rbx
	add rsi, 1120
	mov ecx, 4
27:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 27b
	mov rdi, rbx
	add rdi, 61440
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 128
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 62464
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 224
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 63488
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 320
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 64512
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 416
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 65536
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 512
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 66560
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 608
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 67584
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 704
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 68608
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 800
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 69632
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 896
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 70656
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 992
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 71680
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 1088
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 72704
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 1184
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 73728
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 1280
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 74752
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 1376
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 75776
	mov esi, 2
	mov edx, 2
	mov rcx, r13
	add rcx, 1472
	mov r8d, 96
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 61440
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 62464
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 63488
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 64512
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 65536
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 66560
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 67584
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbx
	add rdx, 61440
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 68608
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 77824
	mov rdx, rbx
	add rdx, 78848
	call {vg_mldsa_power2round}
	mov rdi, rbx
	add rdi, 77824
	mov esi, 1023
	mov rdx, r12
	add rdx, 32
	mov ecx, 320
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 78848
	mov esi, 4095
	mov edx, 4096
	mov rcx, r13
	add rcx, 1568
	mov r8d, 416
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 11264
	mov rdx, rbx
	add rdx, 61440
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 69632
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 77824
	mov rdx, rbx
	add rdx, 78848
	call {vg_mldsa_power2round}
	mov rdi, rbx
	add rdi, 77824
	mov esi, 1023
	mov rdx, r12
	add rdx, 352
	mov ecx, 320
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 78848
	mov esi, 4095
	mov edx, 4096
	mov rcx, r13
	add rcx, 1984
	mov r8d, 416
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 18432
	mov rdx, rbx
	add rdx, 61440
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 70656
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 77824
	mov rdx, rbx
	add rdx, 78848
	call {vg_mldsa_power2round}
	mov rdi, rbx
	add rdi, 77824
	mov esi, 1023
	mov rdx, r12
	add rdx, 672
	mov ecx, 320
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 78848
	mov esi, 4095
	mov edx, 4096
	mov rcx, r13
	add rcx, 2400
	mov r8d, 416
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 25600
	mov rdx, rbx
	add rdx, 61440
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 71680
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 77824
	mov rdx, rbx
	add rdx, 78848
	call {vg_mldsa_power2round}
	mov rdi, rbx
	add rdi, 77824
	mov esi, 1023
	mov rdx, r12
	add rdx, 992
	mov ecx, 320
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 78848
	mov esi, 4095
	mov edx, 4096
	mov rcx, r13
	add rcx, 2816
	mov r8d, 416
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 32768
	mov rdx, rbx
	add rdx, 61440
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 72704
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 77824
	mov rdx, rbx
	add rdx, 78848
	call {vg_mldsa_power2round}
	mov rdi, rbx
	add rdi, 77824
	mov esi, 1023
	mov rdx, r12
	add rdx, 1312
	mov ecx, 320
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 78848
	mov esi, 4095
	mov edx, 4096
	mov rcx, r13
	add rcx, 3232
	mov r8d, 416
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 39936
	mov rdx, rbx
	add rdx, 61440
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 73728
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 77824
	mov rdx, rbx
	add rdx, 78848
	call {vg_mldsa_power2round}
	mov rdi, rbx
	add rdi, 77824
	mov esi, 1023
	mov rdx, r12
	add rdx, 1632
	mov ecx, 320
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 78848
	mov esi, 4095
	mov edx, 4096
	mov rcx, r13
	add rcx, 3648
	mov r8d, 416
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 47104
	mov rdx, rbx
	add rdx, 61440
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 74752
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 77824
	mov rdx, rbx
	add rdx, 78848
	call {vg_mldsa_power2round}
	mov rdi, rbx
	add rdi, 77824
	mov esi, 1023
	mov rdx, r12
	add rdx, 1952
	mov ecx, 320
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 78848
	mov esi, 4095
	mov edx, 4096
	mov rcx, r13
	add rcx, 4064
	mov r8d, 416
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 54272
	mov rdx, rbx
	add rdx, 61440
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 2048
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 75776
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 76800
	mov rsi, rbx
	add rsi, 77824
	mov rdx, rbx
	add rdx, 78848
	call {vg_mldsa_power2round}
	mov rdi, rbx
	add rdi, 77824
	mov esi, 1023
	mov rdx, r12
	add rdx, 2272
	mov ecx, 320
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 78848
	mov esi, 4095
	mov edx, 4096
	mov rcx, r13
	add rcx, 4480
	mov r8d, 416
	call {vg_mldsa_bit_pack}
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
	mov r8d, 2592
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 8
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 64
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
