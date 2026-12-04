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
	mov rdi, rbx
	add rdi, 1152
	mov rsi, rbp
	add rsi, 0
	mov ecx, 4
20:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 20b
	mov rdi, rbx
	add rdi, 1186
	mov rsi, rbp
	add rsi, 0
	mov ecx, 4
21:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 21b
	mov rdi, rbx
	add rdi, 1220
	mov rsi, rbp
	add rsi, 0
	mov ecx, 4
22:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 22b
	mov rdi, rbx
	add rdi, 1254
	mov rsi, rbp
	add rsi, 0
	mov ecx, 4
23:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 23b
	mov rdi, rbx
	add rdi, 1288
	mov rsi, rbp
	add rsi, 0
	mov ecx, 4
24:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 24b
	mov rdi, rbx
	add rdi, 1322
	mov rsi, rbp
	add rsi, 0
	mov ecx, 4
25:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 25b
	mov rdi, rbx
	add rdi, 1356
	mov rsi, rbp
	add rsi, 0
	mov ecx, 4
26:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 26b
	mov rdi, rbx
	add rdi, 1390
	mov rsi, rbp
	add rsi, 0
	mov ecx, 4
27:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 27b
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
	call QWORD PTR [rsp+56]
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
	call QWORD PTR [rsp+56]
	and r15d, eax
	test r15d, r15d
	jne 28f
	jmp 29f
28:
	mov rax, QWORD PTR [rbx+952]
	test rax, rax
	jne 210f
	mov rdi, rbp
	add rdi, 128
	mov esi, 96
	mov edx, 2
	mov ecx, 2
	mov r8, rbx
	add r8, 26624
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 224
	mov esi, 96
	mov edx, 2
	mov ecx, 2
	mov r8, rbx
	add r8, 27648
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 320
	mov esi, 96
	mov edx, 2
	mov ecx, 2
	mov r8, rbx
	add r8, 28672
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 416
	mov esi, 96
	mov edx, 2
	mov ecx, 2
	mov r8, rbx
	add r8, 29696
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 29696
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 512
	mov esi, 96
	mov edx, 2
	mov ecx, 2
	mov r8, rbx
	add r8, 30720
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 30720
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 608
	mov esi, 96
	mov edx, 2
	mov ecx, 2
	mov r8, rbx
	add r8, 31744
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 31744
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 704
	mov esi, 96
	mov edx, 2
	mov ecx, 2
	mov r8, rbx
	add r8, 32768
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 32768
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 800
	mov esi, 96
	mov edx, 2
	mov ecx, 2
	mov r8, rbx
	add r8, 33792
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 33792
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 896
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 34816
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 34816
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 1312
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 35840
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 35840
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 1728
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 36864
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbp
	add rdi, 2144
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 37888
	call {vg_mldsa_bit_unpack}
	mov rdi, rbx
	add rdi, 37888
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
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
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 32
	mov rcx, r13
	add rcx, 0
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 64
	mov rcx, r12
	add rcx, 0
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 128
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 960
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	jmp 211f
210:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbp
	add rsi, 2560
	mov ecx, 1536
212:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 212b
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
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 32
	mov rcx, r13
	add rcx, 0
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 64
	mov rcx, r12
	add rcx, 0
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 128
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 960
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
211:
	xor eax, eax
	mov QWORD PTR [rbx+896], rax
	mov eax, 814
	mov QWORD PTR [rbx+888], rax
213:
	mov rdi, rbx
	add rdi, 1424
	mov rsi, rbx
	add rsi, 960
	mov ecx, 8
214:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 214b
	mov rax, QWORD PTR [rbx+896]
	add rax, 0
	mov BYTE PTR [rbx+1488], al
	shr rax, 8
	mov BYTE PTR [rbx+1489], al
	mov rdi, rbx
	add rdi, 1490
	mov rsi, rbx
	add rsi, 960
	mov ecx, 8
215:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 215b
	mov rax, QWORD PTR [rbx+896]
	add rax, 1
	mov BYTE PTR [rbx+1554], al
	shr rax, 8
	mov BYTE PTR [rbx+1555], al
	mov rdi, rbx
	add rdi, 1556
	mov rsi, rbx
	add rsi, 960
	mov ecx, 8
216:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 216b
	mov rax, QWORD PTR [rbx+896]
	add rax, 2
	mov BYTE PTR [rbx+1620], al
	shr rax, 8
	mov BYTE PTR [rbx+1621], al
	mov rdi, rbx
	add rdi, 1622
	mov rsi, rbx
	add rsi, 960
	mov ecx, 8
217:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 217b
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
	call QWORD PTR [rsp+64]
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 14336
	mov ecx, 128
218:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 218b
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 15360
	mov ecx, 128
219:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 219b
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 16384
	mov ecx, 128
220:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 220b
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 17408
	mov ecx, 128
221:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 221b
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 38912
	mov rdx, rbx
	add rdx, 18432
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 43008
	mov rdx, rbx
	add rdx, 18432
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 47104
	mov rdx, rbx
	add rdx, 18432
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 51200
	mov rdx, rbx
	add rdx, 18432
	call QWORD PTR [rsp+24]
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 22528
	mov esi, 95232
	mov rdx, rbx
	add rdx, 6144
	call QWORD PTR [rsp+72]
	mov rdi, rbx
	add rdi, 6144
	mov esi, 43
	mov rdx, rbx
	add rdx, 2048
	mov ecx, 192
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 23552
	mov esi, 95232
	mov rdx, rbx
	add rdx, 6144
	call QWORD PTR [rsp+72]
	mov rdi, rbx
	add rdi, 6144
	mov esi, 43
	mov rdx, rbx
	add rdx, 2240
	mov ecx, 192
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 24576
	mov esi, 95232
	mov rdx, rbx
	add rdx, 6144
	call QWORD PTR [rsp+72]
	mov rdi, rbx
	add rdi, 6144
	mov esi, 43
	mov rdx, rbx
	add rdx, 2432
	mov ecx, 192
	call {vg_mldsa_simple_bit_pack}
	mov rdi, rbx
	add rdi, 25600
	mov esi, 95232
	mov rdx, rbx
	add rdx, 6144
	call QWORD PTR [rsp+72]
	mov rdi, rbx
	add rdi, 6144
	mov esi, 43
	mov rdx, rbx
	add rdx, 2624
	mov ecx, 192
	call {vg_mldsa_simple_bit_pack}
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
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 64
	mov rcx, rbx
	add rcx, 2048
	mov r8d, 768
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 16
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 1040
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov rdi, rbx
	add rdi, 1040
	mov esi, 32
	mov edx, 39
	mov rcx, rbx
	add rcx, 5120
	mov r8, rbx
	add r8, 3072
	call {vg_mldsa_sample_in_ball}
	test eax, eax
	jne 222f
	mov r15d, 0
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
	jmp 223f
222:
	mov rdi, rbx
	add rdi, 5120
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+8]
	mov r15d, 1
	xor eax, eax
	mov QWORD PTR [rbx+904], rax
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 26624
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 14336
	mov rsi, rbx
	add rsi, 6144
	call QWORD PTR [rsp+40]
	mov rdi, rbx
	add rdi, 14336
	mov esi, 130994
	call QWORD PTR [rsp+88]
	and r15d, eax
	test r15d, r15d
	jne 224f
	jmp 225f
224:
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 27648
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 15360
	mov rsi, rbx
	add rsi, 6144
	call QWORD PTR [rsp+40]
	mov rdi, rbx
	add rdi, 15360
	mov esi, 130994
	call QWORD PTR [rsp+88]
	and r15d, eax
	test r15d, r15d
	jne 226f
	jmp 227f
226:
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 28672
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 6144
	call QWORD PTR [rsp+40]
	mov rdi, rbx
	add rdi, 16384
	mov esi, 130994
	call QWORD PTR [rsp+88]
	and r15d, eax
	test r15d, r15d
	jne 228f
	jmp 229f
228:
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 29696
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 6144
	call QWORD PTR [rsp+40]
	mov rdi, rbx
	add rdi, 17408
	mov esi, 130994
	call QWORD PTR [rsp+88]
	and r15d, eax
	test r15d, r15d
	jne 230f
230:
229:
227:
225:
	test r15d, r15d
	jne 231f
	jmp 232f
231:
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 30720
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 6144
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 22528
	mov esi, 95232
	mov rdx, rbx
	add rdx, 7168
	call QWORD PTR [rsp+80]
	mov rdi, rbx
	add rdi, 7168
	mov esi, 95154
	call QWORD PTR [rsp+88]
	and r15d, eax
	test r15d, r15d
	jne 233f
	jmp 234f
233:
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 31744
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 6144
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 23552
	mov esi, 95232
	mov rdx, rbx
	add rdx, 7168
	call QWORD PTR [rsp+80]
	mov rdi, rbx
	add rdi, 7168
	mov esi, 95154
	call QWORD PTR [rsp+88]
	and r15d, eax
	test r15d, r15d
	jne 235f
	jmp 236f
235:
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 32768
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 6144
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 24576
	mov esi, 95232
	mov rdx, rbx
	add rdx, 7168
	call QWORD PTR [rsp+80]
	mov rdi, rbx
	add rdi, 7168
	mov esi, 95154
	call QWORD PTR [rsp+88]
	and r15d, eax
	test r15d, r15d
	jne 237f
	jmp 238f
237:
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 33792
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 6144
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 6144
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 25600
	mov esi, 95232
	mov rdx, rbx
	add rdx, 7168
	call QWORD PTR [rsp+80]
	mov rdi, rbx
	add rdi, 7168
	mov esi, 95154
	call QWORD PTR [rsp+88]
	and r15d, eax
	test r15d, r15d
	jne 239f
239:
238:
236:
234:
	test r15d, r15d
	jne 240f
	jmp 241f
240:
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 34816
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 8192
	mov esi, 95232
	call QWORD PTR [rsp+88]
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 22528
	mov ecx, 128
242:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 242b
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 8192
	call QWORD PTR [rsp+40]
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 22528
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 22528
	mov edx, 95232
	mov rcx, rbx
	add rcx, 10240
	call QWORD PTR [rsp+96]
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 35840
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 8192
	mov esi, 95232
	call QWORD PTR [rsp+88]
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 23552
	mov ecx, 128
243:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 243b
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 8192
	call QWORD PTR [rsp+40]
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 23552
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 23552
	mov edx, 95232
	mov rcx, rbx
	add rcx, 11264
	call QWORD PTR [rsp+96]
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 36864
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 8192
	mov esi, 95232
	call QWORD PTR [rsp+88]
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 24576
	mov ecx, 128
244:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 244b
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 8192
	call QWORD PTR [rsp+40]
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 24576
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 24576
	mov edx, 95232
	mov rcx, rbx
	add rcx, 12288
	call QWORD PTR [rsp+96]
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 37888
	call QWORD PTR [rsp+32]
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 3072
	call QWORD PTR [rsp+16]
	mov rdi, rbx
	add rdi, 8192
	mov esi, 95232
	call QWORD PTR [rsp+88]
	and r15d, eax
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 25600
	mov ecx, 128
245:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 245b
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 8192
	call QWORD PTR [rsp+40]
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 25600
	call QWORD PTR [rsp+48]
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 25600
	mov edx, 95232
	mov rcx, rbx
	add rcx, 13312
	call QWORD PTR [rsp+96]
	mov ecx, DWORD PTR [rbx+904]
	add ecx, eax
	mov QWORD PTR [rbx+904], rcx
	mov eax, DWORD PTR [rbx+904]
	sub rax, 81
	shr rax, 63
	and r15d, eax
241:
232:
	test r15d, r15d
	jne 246f
	mov rax, QWORD PTR [rbx+896]
	add rax, 4
	mov QWORD PTR [rbx+896], rax
	jmp 247f
246:
	mov eax, 1
	mov QWORD PTR [rbx+888], rax
247:
223:
	mov rax, QWORD PTR [rbx+888]
	sub rax, 1
	mov QWORD PTR [rbx+888], rax
	jne 213b
	test r15d, r15d
	jne 248f
	jmp 249f
248:
	mov rdi, r14
	add rdi, 0
	mov rsi, rbx
	add rsi, 1040
	mov ecx, 4
250:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 250b
	mov rdi, rbx
	add rdi, 14336
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 32
	mov r8d, 576
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 15360
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 608
	mov r8d, 576
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 16384
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 1184
	mov r8d, 576
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 17408
	mov esi, 131071
	mov edx, 131072
	mov rcx, r14
	add rcx, 1760
	mov r8d, 576
	call {vg_mldsa_bit_pack}
	mov rdi, rbx
	add rdi, 10240
	mov esi, 1024
	mov edx, 80
	mov rcx, r14
	add rcx, 2336
	mov r8d, 84
	call {vg_mldsa_hint_bit_pack}
249:
29:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
