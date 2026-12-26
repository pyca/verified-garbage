// The functions of `src/internal/vg_argon2_compress.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_argon2_compress:
	.cfi_startproc
	.cfi_undefined r12
	mov r9, 16
20:
	mov rax, QWORD PTR [rdi]
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rcx], rax
	mov QWORD PTR [rcx+1024], rax
	mov rax, QWORD PTR [rdi+8]
	xor rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rcx+8], rax
	mov QWORD PTR [rcx+1032], rax
	mov rax, QWORD PTR [rdi+16]
	xor rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rcx+16], rax
	mov QWORD PTR [rcx+1040], rax
	mov rax, QWORD PTR [rdi+24]
	xor rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rcx+24], rax
	mov QWORD PTR [rcx+1048], rax
	mov rax, QWORD PTR [rdi+32]
	xor rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rcx+32], rax
	mov QWORD PTR [rcx+1056], rax
	mov rax, QWORD PTR [rdi+40]
	xor rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rcx+40], rax
	mov QWORD PTR [rcx+1064], rax
	mov rax, QWORD PTR [rdi+48]
	xor rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rcx+48], rax
	mov QWORD PTR [rcx+1072], rax
	mov rax, QWORD PTR [rdi+56]
	xor rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rcx+56], rax
	mov QWORD PTR [rcx+1080], rax
	add rdi, 64
	add rsi, 64
	add rcx, 64
	sub r9, 1
	jne 20b
	sub rcx, 1024
	mov rdi, rdx
	mov QWORD PTR [rcx+2048], r12
	mov r12, 8
21:
	mov r8, QWORD PTR [rcx+1024]
	mov r9, QWORD PTR [rcx+1056]
	mov r10, QWORD PTR [rcx+1088]
	mov r11, QWORD PTR [rcx+1120]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1024], r8
	mov QWORD PTR [rcx+1056], r9
	mov QWORD PTR [rcx+1088], r10
	mov QWORD PTR [rcx+1120], r11
	mov r8, QWORD PTR [rcx+1032]
	mov r9, QWORD PTR [rcx+1064]
	mov r10, QWORD PTR [rcx+1096]
	mov r11, QWORD PTR [rcx+1128]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1032], r8
	mov QWORD PTR [rcx+1064], r9
	mov QWORD PTR [rcx+1096], r10
	mov QWORD PTR [rcx+1128], r11
	mov r8, QWORD PTR [rcx+1040]
	mov r9, QWORD PTR [rcx+1072]
	mov r10, QWORD PTR [rcx+1104]
	mov r11, QWORD PTR [rcx+1136]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1040], r8
	mov QWORD PTR [rcx+1072], r9
	mov QWORD PTR [rcx+1104], r10
	mov QWORD PTR [rcx+1136], r11
	mov r8, QWORD PTR [rcx+1048]
	mov r9, QWORD PTR [rcx+1080]
	mov r10, QWORD PTR [rcx+1112]
	mov r11, QWORD PTR [rcx+1144]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1048], r8
	mov QWORD PTR [rcx+1080], r9
	mov QWORD PTR [rcx+1112], r10
	mov QWORD PTR [rcx+1144], r11
	mov r8, QWORD PTR [rcx+1024]
	mov r9, QWORD PTR [rcx+1064]
	mov r10, QWORD PTR [rcx+1104]
	mov r11, QWORD PTR [rcx+1144]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1024], r8
	mov QWORD PTR [rcx+1064], r9
	mov QWORD PTR [rcx+1104], r10
	mov QWORD PTR [rcx+1144], r11
	mov r8, QWORD PTR [rcx+1032]
	mov r9, QWORD PTR [rcx+1072]
	mov r10, QWORD PTR [rcx+1112]
	mov r11, QWORD PTR [rcx+1120]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1032], r8
	mov QWORD PTR [rcx+1072], r9
	mov QWORD PTR [rcx+1112], r10
	mov QWORD PTR [rcx+1120], r11
	mov r8, QWORD PTR [rcx+1040]
	mov r9, QWORD PTR [rcx+1080]
	mov r10, QWORD PTR [rcx+1088]
	mov r11, QWORD PTR [rcx+1128]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1040], r8
	mov QWORD PTR [rcx+1080], r9
	mov QWORD PTR [rcx+1088], r10
	mov QWORD PTR [rcx+1128], r11
	mov r8, QWORD PTR [rcx+1048]
	mov r9, QWORD PTR [rcx+1056]
	mov r10, QWORD PTR [rcx+1096]
	mov r11, QWORD PTR [rcx+1136]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1048], r8
	mov QWORD PTR [rcx+1056], r9
	mov QWORD PTR [rcx+1096], r10
	mov QWORD PTR [rcx+1136], r11
	add rcx, 128
	sub r12, 1
	jne 21b
	sub rcx, 1024
	mov r12, 8
22:
	mov r8, QWORD PTR [rcx+1024]
	mov r9, QWORD PTR [rcx+1280]
	mov r10, QWORD PTR [rcx+1536]
	mov r11, QWORD PTR [rcx+1792]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1024], r8
	mov QWORD PTR [rcx+1280], r9
	mov QWORD PTR [rcx+1536], r10
	mov QWORD PTR [rcx+1792], r11
	mov r8, QWORD PTR [rcx+1032]
	mov r9, QWORD PTR [rcx+1288]
	mov r10, QWORD PTR [rcx+1544]
	mov r11, QWORD PTR [rcx+1800]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1032], r8
	mov QWORD PTR [rcx+1288], r9
	mov QWORD PTR [rcx+1544], r10
	mov QWORD PTR [rcx+1800], r11
	mov r8, QWORD PTR [rcx+1152]
	mov r9, QWORD PTR [rcx+1408]
	mov r10, QWORD PTR [rcx+1664]
	mov r11, QWORD PTR [rcx+1920]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1152], r8
	mov QWORD PTR [rcx+1408], r9
	mov QWORD PTR [rcx+1664], r10
	mov QWORD PTR [rcx+1920], r11
	mov r8, QWORD PTR [rcx+1160]
	mov r9, QWORD PTR [rcx+1416]
	mov r10, QWORD PTR [rcx+1672]
	mov r11, QWORD PTR [rcx+1928]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1160], r8
	mov QWORD PTR [rcx+1416], r9
	mov QWORD PTR [rcx+1672], r10
	mov QWORD PTR [rcx+1928], r11
	mov r8, QWORD PTR [rcx+1024]
	mov r9, QWORD PTR [rcx+1288]
	mov r10, QWORD PTR [rcx+1664]
	mov r11, QWORD PTR [rcx+1928]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1024], r8
	mov QWORD PTR [rcx+1288], r9
	mov QWORD PTR [rcx+1664], r10
	mov QWORD PTR [rcx+1928], r11
	mov r8, QWORD PTR [rcx+1032]
	mov r9, QWORD PTR [rcx+1408]
	mov r10, QWORD PTR [rcx+1672]
	mov r11, QWORD PTR [rcx+1792]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1032], r8
	mov QWORD PTR [rcx+1408], r9
	mov QWORD PTR [rcx+1672], r10
	mov QWORD PTR [rcx+1792], r11
	mov r8, QWORD PTR [rcx+1152]
	mov r9, QWORD PTR [rcx+1416]
	mov r10, QWORD PTR [rcx+1536]
	mov r11, QWORD PTR [rcx+1800]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1152], r8
	mov QWORD PTR [rcx+1416], r9
	mov QWORD PTR [rcx+1536], r10
	mov QWORD PTR [rcx+1800], r11
	mov r8, QWORD PTR [rcx+1160]
	mov r9, QWORD PTR [rcx+1280]
	mov r10, QWORD PTR [rcx+1544]
	mov r11, QWORD PTR [rcx+1920]
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 32
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 24
	mov eax, r8d
	mov esi, r9d
	mul rsi
	add r8, r9
	add r8, rax
	add r8, rax
	xor r11, r8
	ror r11, 16
	mov eax, r10d
	mov esi, r11d
	mul rsi
	add r10, r11
	add r10, rax
	add r10, rax
	xor r9, r10
	ror r9, 63
	mov QWORD PTR [rcx+1160], r8
	mov QWORD PTR [rcx+1280], r9
	mov QWORD PTR [rcx+1544], r10
	mov QWORD PTR [rcx+1920], r11
	add rcx, 16
	sub r12, 1
	jne 22b
	sub rcx, 128
	mov r12, QWORD PTR [rcx+2048]
	mov r9, 16
23:
	mov rax, QWORD PTR [rcx+1024]
	xor rax, QWORD PTR [rcx]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [rcx+1032]
	xor rax, QWORD PTR [rcx+8]
	mov QWORD PTR [rdi+8], rax
	mov rax, QWORD PTR [rcx+1040]
	xor rax, QWORD PTR [rcx+16]
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [rcx+1048]
	xor rax, QWORD PTR [rcx+24]
	mov QWORD PTR [rdi+24], rax
	mov rax, QWORD PTR [rcx+1056]
	xor rax, QWORD PTR [rcx+32]
	mov QWORD PTR [rdi+32], rax
	mov rax, QWORD PTR [rcx+1064]
	xor rax, QWORD PTR [rcx+40]
	mov QWORD PTR [rdi+40], rax
	mov rax, QWORD PTR [rcx+1072]
	xor rax, QWORD PTR [rcx+48]
	mov QWORD PTR [rdi+48], rax
	mov rax, QWORD PTR [rcx+1080]
	xor rax, QWORD PTR [rcx+56]
	mov QWORD PTR [rdi+56], rax
	add rdi, 64
	add rcx, 64
	sub r9, 1
	jne 23b
	ret
	.cfi_endproc
	.p2align 6
