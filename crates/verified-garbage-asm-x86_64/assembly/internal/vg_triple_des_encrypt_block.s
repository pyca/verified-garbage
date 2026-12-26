// The functions of `src/internal/vg_triple_des_encrypt_block.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_encrypt_block:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [rdx], rbx
	mov QWORD PTR [rdx+8], rsi
	mov QWORD PTR [rdx+16], r12
	mov QWORD PTR [rdx+24], r13
	mov QWORD PTR [rdx+32], r14
	mov QWORD PTR [rdx+40], r15
	mov QWORD PTR [rdx+48], rdi
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov rbx, 0
	mov r8, rax
	and r8, 2097152
	xor rbx, r8
	mov r8, rax
	ror r8, 31
	and r8, 2048
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 3
	and r8, 268435520
	xor rbx, r8
	mov r8, rax
	ror r8, 34
	and r8, 262144
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 6
	and r8, 8192
	xor rbx, r8
	mov r8, rax
	ror r8, 37
	and r8, 33554440
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 5
	and r8, 2
	ror r8, 2
	xor rbx, r8
	mov r8, rax
	ror r8, 9
	and r8, 1048576
	xor rbx, r8
	mov r8, rax
	ror r8, 40
	and r8, 1024
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 12
	and r8, 134217760
	xor rbx, r8
	mov r8, rax
	ror r8, 43
	and r8, 131072
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 44
	and r8, 16777216
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 15
	and r8, 4096
	xor rbx, r8
	mov r8, rax
	ror r8, 46
	and r8, 4
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 14
	and r8, 1
	ror r8, 2
	xor rbx, r8
	mov r8, rax
	ror r8, 18
	and r8, 524288
	xor rbx, r8
	mov r8, rax
	ror r8, 49
	and r8, 512
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 50
	and r8, 65536
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 21
	and r8, 67108880
	xor rbx, r8
	mov r8, rax
	ror r8, 53
	and r8, 8388608
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 24
	and r8, 2048
	xor rbx, r8
	mov r8, rax
	ror r8, 55
	and r8, 2
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 56
	and r8, 1073742080
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 27
	and r8, 262144
	xor rbx, r8
	mov r8, rax
	ror r8, 59
	and r8, 32768
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 30
	and r8, 33554440
	xor rbx, r8
	mov r8, rax
	ror r8, 62
	and r8, 4194304
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 33
	and r8, 1024
	xor rbx, r8
	mov r8, rax
	ror r8, 1
	and r8, 536871040
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 36
	and r8, 131072
	xor rbx, r8
	mov r8, rax
	ror r8, 4
	and r8, 16384
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 39
	and r8, 16777220
	xor rbx, r8
	mov r8, rax
	ror r8, 7
	and r8, 2097153
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 42
	and r8, 512
	xor rbx, r8
	mov r8, rax
	ror r8, 10
	and r8, 268435520
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 45
	and r8, 65536
	xor rbx, r8
	mov r8, rax
	ror r8, 46
	and r8, 8388608
	xor rbx, r8
	mov r8, rax
	ror r8, 13
	and r8, 8192
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 48
	and r8, 2
	xor rbx, r8
	mov r8, rax
	ror r8, 49
	and r8, 1073741824
	xor rbx, r8
	mov r8, rax
	ror r8, 16
	and r8, 1048576
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 51
	and r8, 256
	xor rbx, r8
	mov r8, rax
	ror r8, 52
	and r8, 32768
	xor rbx, r8
	mov r8, rax
	ror r8, 19
	and r8, 134217760
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 55
	and r8, 4194304
	xor rbx, r8
	mov r8, rax
	ror r8, 22
	and r8, 4096
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 57
	and r8, 1
	xor rbx, r8
	mov r8, rax
	ror r8, 58
	and r8, 536871040
	xor rbx, r8
	mov r8, rax
	ror r8, 25
	and r8, 524288
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 61
	and r8, 16384
	xor rbx, r8
	mov r8, rax
	ror r8, 28
	and r8, 67108880
	ror r8, 33
	xor rbx, r8
	mov r12, rbx
	shr r12, 32
	mov r13d, ebx
	mov rax, 3
	mov QWORD PTR [rdx+456], rax
20:
	mov rax, QWORD PTR [rdx+456]
	cmp rax, 3
	je 21f
	cmp rax, 2
	je 23f
	mov rdi, QWORD PTR [rdx+48]
	add rdi, 256
	mov rax, 16
	mov QWORD PTR [rdx+56], rax
	mov rax, 8
	mov QWORD PTR [rdx+448], rax
	jmp 24f
23:
	mov rdi, QWORD PTR [rdx+48]
	add rdi, 248
	mov rax, 16
	mov QWORD PTR [rdx+56], rax
	mov rax, -8
	mov QWORD PTR [rdx+448], rax
24:
	jmp 22f
21:
	mov rdi, QWORD PTR [rdx+48]
	add rdi, 0
	mov rax, 16
	mov QWORD PTR [rdx+56], rax
	mov rax, 8
	mov QWORD PTR [rdx+448], rax
22:
25:
	mov rbx, QWORD PTR [rdi]
	mov rax, r13
	shr rax, 27
	mov rsi, rbx
	shr rsi, 42
	xor rax, rsi
	and rax, 1
	mov rcx, r13
	shr rcx, 28
	mov rsi, rbx
	shr rsi, 43
	xor rcx, rsi
	and rcx, 1
	mov r8, r13
	shr r8, 29
	mov rsi, rbx
	shr rsi, 44
	xor r8, rsi
	and r8, 1
	mov r9, r13
	shr r9, 30
	mov rsi, rbx
	shr rsi, 45
	xor r9, rsi
	and r9, 1
	mov r10, r13
	shr r10, 31
	mov rsi, rbx
	shr rsi, 46
	xor r10, rsi
	and r10, 1
	mov r11, r13
	mov rsi, rbx
	shr rsi, 47
	xor r11, rsi
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rsi, rax
	xor rsi, rbx
	xor rsi, QWORD PTR [rdx+64]
	mov r14, r10
	and r14, rsi
	mov r15, rax
	xor r15, r10
	mov QWORD PTR [rdx+72], r8
	mov r8, rcx
	and r8, r15
	xor r8, r14
	mov QWORD PTR [rdx+80], r15
	mov r15, rsi
	xor r15, r14
	mov QWORD PTR [rdx+88], r14
	mov r14, rcx
	and r14, r15
	xor r14, rax
	and r14, r11
	xor r8, r14
	mov r14, r10
	and r14, rax
	mov QWORD PTR [rdx+96], rax
	mov rax, r14
	xor rax, rbx
	xor rax, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+104], r15
	mov r15, rcx
	and r15, rax
	mov QWORD PTR [rdx+112], rsi
	mov rsi, r14
	xor rsi, r15
	mov QWORD PTR [rdx+120], r14
	mov r14, r10
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+128], rbx
	mov rbx, r14
	xor rbx, r15
	mov QWORD PTR [rdx+136], r15
	mov r15, r11
	and r15, rbx
	xor rsi, r15
	and rsi, r9
	xor r8, rsi
	and r10, rcx
	mov rsi, rax
	xor rsi, r10
	mov r15, rcx
	and r15, r14
	mov QWORD PTR [rdx+144], r10
	mov r10, QWORD PTR [rdx+112]
	xor r10, r15
	and r10, r11
	xor rsi, r10
	mov r10, rcx
	and r10, QWORD PTR [rdx+112]
	mov QWORD PTR [rdx+152], r14
	mov r14, QWORD PTR [rdx+104]
	xor r14, r10
	and r14, r11
	and r14, r9
	xor rsi, r14
	and rsi, QWORD PTR [rdx+72]
	xor r8, rsi
	mov rsi, QWORD PTR [rdx+112]
	xor rsi, QWORD PTR [rdx+120]
	mov r14, rsi
	xor r14, r15
	mov QWORD PTR [rdx+120], r8
	mov r8, QWORD PTR [rdx+88]
	xor r8, QWORD PTR [rdx+128]
	xor r8, QWORD PTR [rdx+64]
	and rsi, rcx
	xor rsi, r8
	mov QWORD PTR [rdx+112], rbx
	mov rbx, r11
	and rbx, rsi
	xor r14, rbx
	mov rbx, QWORD PTR [rdx+104]
	xor rbx, QWORD PTR [rdx+128]
	xor rbx, QWORD PTR [rdx+64]
	xor r15, rbx
	mov QWORD PTR [rdx+160], rbx
	mov rbx, rcx
	and rbx, QWORD PTR [rdx+88]
	xor rbx, QWORD PTR [rdx+88]
	and rbx, r11
	mov QWORD PTR [rdx+88], r10
	mov r10, r15
	xor r10, rbx
	and r10, r9
	xor r14, r10
	xor rsi, rbx
	mov rbx, rcx
	and rbx, QWORD PTR [rdx+96]
	mov r10, r8
	xor r10, rbx
	and r10, r11
	mov QWORD PTR [rdx+168], r8
	mov r8, QWORD PTR [rdx+104]
	xor r8, r10
	and r8, r9
	xor rsi, r8
	and rsi, QWORD PTR [rdx+72]
	xor r14, rsi
	mov rsi, QWORD PTR [rdx+104]
	xor rsi, rbx
	mov r8, r11
	and r8, r15
	xor rsi, r8
	xor rax, QWORD PTR [rdx+88]
	mov r8, rcx
	and r8, QWORD PTR [rdx+160]
	xor r8, QWORD PTR [rdx+168]
	and r8, r11
	xor rax, r8
	and rax, r9
	xor rsi, rax
	mov rax, r11
	and rax, QWORD PTR [rdx+136]
	xor r15, rax
	mov rax, QWORD PTR [rdx+96]
	xor rax, rbx
	xor rax, r10
	and rax, r9
	xor r15, rax
	and r15, QWORD PTR [rdx+72]
	xor rsi, r15
	mov r15, QWORD PTR [rdx+80]
	xor r15, QWORD PTR [rdx+128]
	xor r15, QWORD PTR [rdx+64]
	xor r15, rcx
	mov rax, QWORD PTR [rdx+136]
	xor rax, QWORD PTR [rdx+128]
	xor rax, QWORD PTR [rdx+64]
	and rax, r11
	xor rax, r15
	mov r10, QWORD PTR [rdx+112]
	xor r10, QWORD PTR [rdx+128]
	xor r10, QWORD PTR [rdx+64]
	and r10, r11
	xor r10, QWORD PTR [rdx+152]
	and r10, r9
	xor rax, r10
	mov r10, QWORD PTR [rdx+104]
	xor r10, QWORD PTR [rdx+144]
	and r10, r11
	xor rbx, r10
	xor rcx, QWORD PTR [rdx+104]
	and r11, rcx
	xor r15, r11
	and r9, r15
	xor rbx, r9
	and rbx, QWORD PTR [rdx+72]
	xor rax, rbx
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdx+120]
	mov rcx, r14
	mov r8, rsi
	mov r9, QWORD PTR [rdx+72]
	and rax, 1
	ror rax, 63
	xor r12, rax
	and rcx, 1
	ror rcx, 55
	xor r12, rcx
	and r8, 1
	ror r8, 49
	xor r12, r8
	and r9, 1
	ror r9, 41
	xor r12, r9
	mov rbx, QWORD PTR [rdi]
	mov rax, r13
	shr rax, 23
	mov rsi, rbx
	shr rsi, 36
	xor rax, rsi
	and rax, 1
	mov rcx, r13
	shr rcx, 24
	mov rsi, rbx
	shr rsi, 37
	xor rcx, rsi
	and rcx, 1
	mov r8, r13
	shr r8, 25
	mov rsi, rbx
	shr rsi, 38
	xor r8, rsi
	and r8, 1
	mov r9, r13
	shr r9, 26
	mov rsi, rbx
	shr rsi, 39
	xor r9, rsi
	and r9, 1
	mov r10, r13
	shr r10, 27
	mov rsi, rbx
	shr rsi, 40
	xor r10, rsi
	and r10, 1
	mov r11, r13
	shr r11, 28
	mov rsi, rbx
	shr rsi, 41
	xor r11, rsi
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rsi, rax
	xor rsi, rax
	xor rsi, QWORD PTR [rdx+64]
	mov r14, r11
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov r15, rcx
	and r15, r11
	mov QWORD PTR [rdx+72], r8
	mov r8, r11
	xor r8, r15
	mov QWORD PTR [rdx+80], r11
	mov r11, rax
	and r11, r8
	xor r11, r14
	mov QWORD PTR [rdx+88], rsi
	mov rsi, r15
	xor rsi, rbx
	xor rsi, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+96], r15
	mov r15, rax
	and r15, rsi
	mov QWORD PTR [rdx+104], rsi
	mov rsi, r8
	xor rsi, r15
	and rsi, r10
	xor r11, rsi
	mov QWORD PTR [rdx+112], r15
	mov r15, rcx
	and r15, r14
	mov QWORD PTR [rdx+120], rsi
	mov rsi, r14
	xor rsi, r15
	xor r8, rbx
	xor r8, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+128], r14
	mov r14, rax
	and r14, r8
	mov QWORD PTR [rdx+136], r8
	mov r8, rsi
	xor r8, r14
	mov QWORD PTR [rdx+144], r14
	mov r14, rsi
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+152], rsi
	mov rsi, rax
	and rsi, r14
	xor rsi, rcx
	and rsi, r10
	xor r8, rsi
	and r8, r9
	xor r11, r8
	mov r8, rax
	and r8, r15
	xor r8, QWORD PTR [rdx+88]
	mov rsi, QWORD PTR [rdx+80]
	xor rsi, rcx
	mov QWORD PTR [rdx+160], r15
	mov r15, rax
	and r15, rsi
	mov QWORD PTR [rdx+168], r9
	mov r9, rcx
	xor r9, r15
	and r9, r10
	xor r8, r9
	and r8, QWORD PTR [rdx+72]
	xor r11, r8
	xor rsi, rbx
	xor rsi, QWORD PTR [rdx+64]
	mov r8, rax
	and r8, QWORD PTR [rdx+96]
	mov r9, rsi
	xor r9, r8
	xor r15, QWORD PTR [rdx+136]
	and r15, r10
	xor r9, r15
	xor r14, QWORD PTR [rdx+120]
	and r14, QWORD PTR [rdx+168]
	xor r9, r14
	mov r14, rax
	and r14, QWORD PTR [rdx+152]
	xor r14, QWORD PTR [rdx+80]
	and r14, r10
	xor r14, QWORD PTR [rdx+104]
	mov r15, rax
	and r15, QWORD PTR [rdx+128]
	mov QWORD PTR [rdx+120], r11
	mov r11, QWORD PTR [rdx+152]
	xor r11, r15
	mov QWORD PTR [rdx+152], r15
	mov r15, r10
	and r15, QWORD PTR [rdx+80]
	xor r11, r15
	and r11, QWORD PTR [rdx+168]
	xor r14, r11
	and r14, QWORD PTR [rdx+72]
	xor r9, r14
	mov r14, rsi
	xor r14, rax
	xor r14, r10
	mov r11, QWORD PTR [rdx+104]
	xor r11, r8
	and r11, r10
	xor r11, rax
	and r11, QWORD PTR [rdx+168]
	xor r14, r11
	and rax, rcx
	mov rcx, QWORD PTR [rdx+88]
	xor rcx, rax
	mov r11, QWORD PTR [rdx+104]
	xor r11, QWORD PTR [rdx+112]
	and r11, r10
	xor rcx, r11
	and rax, QWORD PTR [rdx+168]
	xor rcx, rax
	and rcx, QWORD PTR [rdx+72]
	xor r14, rcx
	xor rsi, QWORD PTR [rdx+112]
	mov rcx, r10
	and rcx, QWORD PTR [rdx+144]
	xor rsi, rcx
	mov rcx, r8
	xor rcx, rbx
	xor rcx, QWORD PTR [rdx+64]
	mov rax, QWORD PTR [rdx+128]
	xor rax, QWORD PTR [rdx+152]
	and rax, r10
	xor rcx, rax
	and rcx, QWORD PTR [rdx+168]
	xor rsi, rcx
	xor r8, QWORD PTR [rdx+160]
	xor rbx, r8
	xor rbx, QWORD PTR [rdx+64]
	and r10, rbx
	xor r8, r10
	and r8, QWORD PTR [rdx+72]
	xor rsi, r8
	mov rax, QWORD PTR [rdx+120]
	mov rcx, r9
	mov r8, r14
	mov r9, rsi
	and rax, 1
	ror rax, 50
	xor r12, rax
	and rcx, 1
	ror rcx, 34
	xor r12, rcx
	and r8, 1
	ror r8, 60
	xor r12, r8
	and r9, 1
	ror r9, 45
	xor r12, r9
	mov rbx, QWORD PTR [rdi]
	mov rax, r13
	shr rax, 19
	mov rsi, rbx
	shr rsi, 30
	xor rax, rsi
	and rax, 1
	mov rcx, r13
	shr rcx, 20
	mov rsi, rbx
	shr rsi, 31
	xor rcx, rsi
	and rcx, 1
	mov r8, r13
	shr r8, 21
	mov rsi, rbx
	shr rsi, 32
	xor r8, rsi
	and r8, 1
	mov r9, r13
	shr r9, 22
	mov rsi, rbx
	shr rsi, 33
	xor r9, rsi
	and r9, 1
	mov r10, r13
	shr r10, 23
	mov rsi, rbx
	shr rsi, 34
	xor r10, rsi
	and r10, 1
	mov r11, r13
	shr r11, 24
	mov rsi, rbx
	shr rsi, 35
	xor r11, rsi
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rsi, rax
	xor rsi, rax
	xor rsi, QWORD PTR [rdx+64]
	mov r14, r11
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov r15, r10
	and r15, r14
	mov QWORD PTR [rdx+72], r8
	mov r8, r11
	xor r8, r15
	mov QWORD PTR [rdx+80], r15
	mov r15, r10
	and r15, r11
	mov QWORD PTR [rdx+88], r10
	mov r10, r14
	xor r10, r15
	mov QWORD PTR [rdx+96], r14
	mov r14, rax
	and r14, r10
	mov QWORD PTR [rdx+104], rsi
	mov rsi, r8
	xor rsi, r14
	mov QWORD PTR [rdx+112], r8
	mov r8, r10
	xor r8, rbx
	xor r8, QWORD PTR [rdx+64]
	and r15, rax
	mov QWORD PTR [rdx+120], rbx
	mov rbx, r8
	xor rbx, r15
	mov QWORD PTR [rdx+128], r8
	mov r8, rcx
	and r8, rbx
	xor r8, rsi
	mov QWORD PTR [rdx+136], rsi
	mov rsi, rcx
	and rsi, r10
	xor rbx, rsi
	and rbx, r9
	xor r8, rbx
	and r11, rax
	mov rbx, QWORD PTR [rdx+104]
	xor rbx, r11
	mov rsi, rcx
	and rsi, QWORD PTR [rdx+96]
	xor rbx, rsi
	and r15, r9
	xor rbx, r15
	and rbx, QWORD PTR [rdx+72]
	xor r8, rbx
	mov rbx, QWORD PTR [rdx+96]
	xor rbx, QWORD PTR [rdx+88]
	xor r14, rbx
	mov r15, QWORD PTR [rdx+80]
	xor r15, QWORD PTR [rdx+120]
	xor r15, QWORD PTR [rdx+64]
	mov rsi, rax
	and rsi, QWORD PTR [rdx+80]
	xor rsi, r15
	mov QWORD PTR [rdx+104], r8
	mov r8, rcx
	and r8, rsi
	mov QWORD PTR [rdx+144], r10
	mov r10, r14
	xor r10, r8
	mov QWORD PTR [rdx+152], rbx
	mov rbx, QWORD PTR [rdx+88]
	xor rbx, QWORD PTR [rdx+120]
	xor rbx, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+160], r11
	mov r11, rax
	and r11, rbx
	mov QWORD PTR [rdx+168], rbx
	mov rbx, QWORD PTR [rdx+88]
	xor rbx, r11
	mov QWORD PTR [rdx+88], r11
	mov r11, rax
	and r11, QWORD PTR [rdx+96]
	mov QWORD PTR [rdx+176], r8
	mov r8, QWORD PTR [rdx+96]
	xor r8, r11
	and r8, rcx
	xor rbx, r8
	and rbx, r9
	xor r10, rbx
	mov rbx, QWORD PTR [rdx+136]
	xor rbx, QWORD PTR [rdx+120]
	xor rbx, QWORD PTR [rdx+64]
	xor r14, QWORD PTR [rdx+120]
	xor r14, QWORD PTR [rdx+64]
	and r14, rcx
	xor rbx, r14
	mov r14, QWORD PTR [rdx+112]
	xor r14, QWORD PTR [rdx+120]
	xor r14, QWORD PTR [rdx+64]
	mov r8, rax
	and r8, r14
	mov QWORD PTR [rdx+136], r14
	mov r14, r15
	xor r14, r8
	mov QWORD PTR [rdx+96], r8
	mov r8, r11
	xor r8, QWORD PTR [rdx+120]
	xor r8, QWORD PTR [rdx+64]
	and r8, rcx
	xor r14, r8
	and r14, r9
	xor rbx, r14
	and rbx, QWORD PTR [rdx+72]
	xor r10, rbx
	mov rbx, rax
	and rbx, r15
	xor rbx, QWORD PTR [rdx+128]
	mov r14, rsi
	xor r14, QWORD PTR [rdx+120]
	xor r14, QWORD PTR [rdx+64]
	and r14, rcx
	xor rbx, r14
	xor rsi, QWORD PTR [rdx+176]
	and rsi, r9
	xor rbx, rsi
	mov rsi, QWORD PTR [rdx+80]
	xor rsi, QWORD PTR [rdx+88]
	xor rsi, r8
	mov r8, rcx
	and r8, QWORD PTR [rdx+160]
	xor r8, QWORD PTR [rdx+80]
	and r8, r9
	xor rsi, r8
	and rsi, QWORD PTR [rdx+72]
	xor rbx, rsi
	xor r15, QWORD PTR [rdx+160]
	xor r15, rcx
	mov rsi, QWORD PTR [rdx+152]
	xor rsi, QWORD PTR [rdx+120]
	xor rsi, QWORD PTR [rdx+64]
	and rax, rsi
	xor rax, QWORD PTR [rdx+168]
	and rax, rcx
	xor rax, QWORD PTR [rdx+144]
	and rax, r9
	xor r15, rax
	mov rax, QWORD PTR [rdx+112]
	xor rax, r11
	mov rsi, QWORD PTR [rdx+136]
	xor rsi, QWORD PTR [rdx+96]
	and rsi, rcx
	xor rax, rsi
	and rcx, r11
	xor rcx, QWORD PTR [rdx+136]
	and r9, rcx
	xor rax, r9
	and rax, QWORD PTR [rdx+72]
	xor r15, rax
	mov rax, QWORD PTR [rdx+104]
	mov rcx, r10
	mov r8, rbx
	mov r9, r15
	and rax, 1
	ror rax, 38
	xor r12, rax
	and rcx, 1
	ror rcx, 62
	xor r12, rcx
	and r8, 1
	ror r8, 48
	xor r12, r8
	and r9, 1
	ror r9, 56
	xor r12, r9
	mov rbx, QWORD PTR [rdi]
	mov rax, r13
	shr rax, 15
	mov rsi, rbx
	shr rsi, 24
	xor rax, rsi
	and rax, 1
	mov rcx, r13
	shr rcx, 16
	mov rsi, rbx
	shr rsi, 25
	xor rcx, rsi
	and rcx, 1
	mov r8, r13
	shr r8, 17
	mov rsi, rbx
	shr rsi, 26
	xor r8, rsi
	and r8, 1
	mov r9, r13
	shr r9, 18
	mov rsi, rbx
	shr rsi, 27
	xor r9, rsi
	and r9, 1
	mov r10, r13
	shr r10, 19
	mov rsi, rbx
	shr rsi, 28
	xor r10, rsi
	and r10, 1
	mov r11, r13
	shr r11, 20
	mov rsi, rbx
	shr rsi, 29
	xor r11, rsi
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rsi, rax
	xor rsi, rax
	xor rsi, QWORD PTR [rdx+64]
	mov r14, r9
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov r15, rcx
	and r15, r9
	mov QWORD PTR [rdx+72], rax
	mov rax, r14
	xor rax, r15
	mov QWORD PTR [rdx+80], rsi
	mov rsi, r11
	and rsi, rax
	mov QWORD PTR [rdx+88], r15
	mov r15, r14
	xor r15, rsi
	mov QWORD PTR [rdx+96], rsi
	mov rsi, r9
	xor rsi, rcx
	mov QWORD PTR [rdx+104], r9
	mov r9, rsi
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+112], r14
	mov r14, r11
	and r14, r9
	mov QWORD PTR [rdx+120], r9
	mov r9, rsi
	xor r9, r14
	and r9, r10
	xor r15, r9
	mov r9, rcx
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+128], rsi
	mov rsi, rcx
	xor rsi, r14
	mov QWORD PTR [rdx+136], r14
	mov r14, r10
	and r14, rsi
	mov QWORD PTR [rdx+144], rcx
	mov rcx, r9
	xor rcx, r14
	and rcx, r8
	xor r15, rcx
	mov rcx, rax
	xor rcx, rbx
	xor rcx, QWORD PTR [rdx+64]
	and rcx, r11
	xor rcx, QWORD PTR [rdx+120]
	and rcx, r10
	xor rsi, rcx
	mov rcx, QWORD PTR [rdx+88]
	xor rcx, rbx
	xor rcx, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+88], r14
	mov r14, QWORD PTR [rdx+144]
	and r14, QWORD PTR [rdx+112]
	mov QWORD PTR [rdx+152], r9
	mov r9, QWORD PTR [rdx+80]
	xor r9, r14
	mov QWORD PTR [rdx+80], rax
	mov rax, r11
	and rax, r9
	xor rcx, rax
	mov QWORD PTR [rdx+160], r9
	mov r9, r10
	and r9, QWORD PTR [rdx+128]
	xor rcx, r9
	and rcx, r8
	xor rsi, rcx
	mov rcx, QWORD PTR [rdx+72]
	and rcx, rsi
	xor r15, rcx
	mov rcx, r11
	and rcx, r14
	mov QWORD PTR [rdx+128], r15
	mov r15, QWORD PTR [rdx+120]
	xor r15, rcx
	mov QWORD PTR [rdx+120], r11
	mov r11, rax
	xor r11, rbx
	xor r11, QWORD PTR [rdx+64]
	and r11, r10
	xor r11, r15
	mov QWORD PTR [rdx+168], r9
	mov r9, r14
	xor r9, rax
	mov QWORD PTR [rdx+176], r14
	mov r14, QWORD PTR [rdx+104]
	xor r14, QWORD PTR [rdx+136]
	and r14, r10
	xor r9, r14
	and r9, r8
	xor r11, r9
	xor rsi, rbx
	xor rsi, QWORD PTR [rdx+64]
	and rsi, QWORD PTR [rdx+72]
	xor r11, rsi
	xor rax, QWORD PTR [rdx+80]
	mov rsi, r10
	and rsi, QWORD PTR [rdx+112]
	xor rax, rsi
	xor r14, QWORD PTR [rdx+144]
	and r14, r8
	xor rax, r14
	xor r15, rbx
	xor r15, QWORD PTR [rdx+64]
	mov r14, QWORD PTR [rdx+160]
	xor r14, rcx
	and r14, r10
	xor r15, r14
	mov r14, QWORD PTR [rdx+152]
	xor r14, QWORD PTR [rdx+96]
	xor r14, QWORD PTR [rdx+168]
	and r14, r8
	xor r15, r14
	mov r14, QWORD PTR [rdx+72]
	and r14, r15
	xor rax, r14
	mov r14, QWORD PTR [rdx+176]
	xor r14, QWORD PTR [rdx+120]
	mov rsi, QWORD PTR [rdx+104]
	xor rsi, QWORD PTR [rdx+176]
	xor rsi, rcx
	and r10, rsi
	xor r14, r10
	mov r10, QWORD PTR [rdx+96]
	xor r10, rbx
	xor r10, QWORD PTR [rdx+64]
	xor r10, QWORD PTR [rdx+88]
	and r8, r10
	xor r14, r8
	xor r15, rbx
	xor r15, QWORD PTR [rdx+64]
	and r15, QWORD PTR [rdx+72]
	xor r14, r15
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdx+128]
	mov rcx, r11
	mov r8, QWORD PTR [rdx+72]
	mov r9, r14
	and rax, 1
	ror rax, 33
	xor r12, rax
	and rcx, 1
	ror rcx, 42
	xor r12, rcx
	and r8, 1
	ror r8, 52
	xor r12, r8
	and r9, 1
	ror r9, 58
	xor r12, r9
	mov rbx, QWORD PTR [rdi]
	mov rax, r13
	shr rax, 11
	mov rsi, rbx
	shr rsi, 18
	xor rax, rsi
	and rax, 1
	mov rcx, r13
	shr rcx, 12
	mov rsi, rbx
	shr rsi, 19
	xor rcx, rsi
	and rcx, 1
	mov r8, r13
	shr r8, 13
	mov rsi, rbx
	shr rsi, 20
	xor r8, rsi
	and r8, 1
	mov r9, r13
	shr r9, 14
	mov rsi, rbx
	shr rsi, 21
	xor r9, rsi
	and r9, 1
	mov r10, r13
	shr r10, 15
	mov rsi, rbx
	shr rsi, 22
	xor r10, rsi
	and r10, 1
	mov r11, r13
	shr r11, 16
	mov rsi, rbx
	shr rsi, 23
	xor r11, rsi
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rsi, rax
	xor rsi, rax
	xor rsi, QWORD PTR [rdx+64]
	mov r14, r9
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov r15, r14
	and r15, r11
	mov QWORD PTR [rdx+72], rcx
	mov rcx, rsi
	xor rcx, r15
	xor rax, rbx
	xor rax, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+80], rsi
	mov rsi, rax
	and rsi, rcx
	mov QWORD PTR [rdx+88], rcx
	mov rcx, r11
	xor rcx, rsi
	mov QWORD PTR [rdx+96], rsi
	mov rsi, r11
	xor rsi, rbx
	xor rsi, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+104], r11
	mov r11, r14
	and r11, rsi
	mov QWORD PTR [rdx+112], r14
	mov r14, rsi
	xor r14, r11
	xor r10, rbx
	xor r10, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+120], r11
	mov r11, r10
	and r11, r14
	xor r11, rcx
	mov QWORD PTR [rdx+128], rcx
	mov rcx, rsi
	xor rcx, r15
	mov QWORD PTR [rdx+136], r14
	mov r14, r10
	and r14, rcx
	xor r14, r9
	xor r8, rbx
	xor r8, QWORD PTR [rdx+64]
	and r14, r8
	xor r11, r14
	mov r14, rax
	and r14, rsi
	xor r14, QWORD PTR [rdx+112]
	mov QWORD PTR [rdx+144], r9
	mov r9, QWORD PTR [rdx+104]
	xor r9, QWORD PTR [rdx+112]
	and r15, rax
	xor r15, r9
	and r15, r10
	xor r14, r15
	mov r15, QWORD PTR [rdx+136]
	xor r15, rbx
	xor r15, QWORD PTR [rdx+64]
	and r15, rax
	mov QWORD PTR [rdx+152], r9
	mov r9, rsi
	xor r9, rax
	and r9, r10
	xor r15, r9
	and r15, r8
	xor r14, r15
	mov r15, QWORD PTR [rdx+72]
	xor r15, rbx
	xor r15, QWORD PTR [rdx+64]
	and r14, r15
	xor r11, r14
	mov r14, rax
	and r14, QWORD PTR [rdx+136]
	mov r9, QWORD PTR [rdx+88]
	xor r9, r14
	xor r9, r10
	mov QWORD PTR [rdx+72], r11
	mov r11, QWORD PTR [rdx+120]
	xor r11, rbx
	xor r11, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+160], rbx
	mov rbx, rax
	and rbx, r11
	mov QWORD PTR [rdx+168], r11
	mov r11, QWORD PTR [rdx+80]
	xor r11, rbx
	mov QWORD PTR [rdx+80], r14
	mov r14, rax
	and r14, QWORD PTR [rdx+120]
	mov QWORD PTR [rdx+120], r15
	mov r15, r10
	and r15, r14
	xor r11, r15
	and r11, r8
	xor r9, r11
	xor r14, rcx
	and r14, r10
	xor r14, QWORD PTR [rdx+144]
	mov r11, rax
	and r11, QWORD PTR [rdx+104]
	xor rsi, r11
	mov r15, r10
	and r15, rsi
	xor r15, rbx
	and r15, r8
	xor r14, r15
	and r14, QWORD PTR [rdx+120]
	xor r9, r14
	mov r14, QWORD PTR [rdx+136]
	xor r14, rax
	xor r14, r10
	mov r15, QWORD PTR [rdx+168]
	xor r15, QWORD PTR [rdx+80]
	mov QWORD PTR [rdx+80], r9
	mov r9, QWORD PTR [rdx+152]
	xor r9, rbx
	and r9, r10
	xor r15, r9
	and r15, r8
	xor r14, r15
	mov r15, QWORD PTR [rdx+152]
	xor r15, QWORD PTR [rdx+160]
	xor r15, QWORD PTR [rdx+64]
	mov r9, rax
	and r9, r15
	mov QWORD PTR [rdx+168], r11
	mov r11, QWORD PTR [rdx+136]
	xor r11, r9
	and r11, r8
	xor r11, QWORD PTR [rdx+88]
	and r11, QWORD PTR [rdx+120]
	xor r14, r11
	xor rbx, QWORD PTR [rdx+112]
	mov r11, r10
	and r11, QWORD PTR [rdx+128]
	xor rbx, r11
	mov r11, rcx
	xor r11, rax
	and r11, r10
	xor rsi, r11
	and rsi, r8
	xor rbx, rsi
	xor r15, QWORD PTR [rdx+96]
	and rax, QWORD PTR [rdx+144]
	xor rax, QWORD PTR [rdx+152]
	and rax, r10
	xor r15, rax
	xor rcx, QWORD PTR [rdx+160]
	xor rcx, QWORD PTR [rdx+64]
	xor rcx, r9
	mov r9, QWORD PTR [rdx+168]
	xor r9, QWORD PTR [rdx+160]
	xor r9, QWORD PTR [rdx+64]
	and r10, r9
	xor rcx, r10
	and r8, rcx
	xor r15, r8
	and r15, QWORD PTR [rdx+120]
	xor rbx, r15
	mov rax, QWORD PTR [rdx+72]
	mov rcx, QWORD PTR [rdx+80]
	mov r8, r14
	mov r9, rbx
	and rax, 1
	ror rax, 35
	xor r12, rax
	and rcx, 1
	ror rcx, 57
	xor r12, rcx
	and r8, 1
	ror r8, 46
	xor r12, r8
	and r9, 1
	ror r9, 40
	xor r12, r9
	mov rbx, QWORD PTR [rdi]
	mov rax, r13
	shr rax, 7
	mov rsi, rbx
	shr rsi, 12
	xor rax, rsi
	and rax, 1
	mov rcx, r13
	shr rcx, 8
	mov rsi, rbx
	shr rsi, 13
	xor rcx, rsi
	and rcx, 1
	mov r8, r13
	shr r8, 9
	mov rsi, rbx
	shr rsi, 14
	xor r8, rsi
	and r8, 1
	mov r9, r13
	shr r9, 10
	mov rsi, rbx
	shr rsi, 15
	xor r9, rsi
	and r9, 1
	mov r10, r13
	shr r10, 11
	mov rsi, rbx
	shr rsi, 16
	xor r10, rsi
	and r10, 1
	mov r11, r13
	shr r11, 12
	mov rsi, rbx
	shr rsi, 17
	xor r11, rsi
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rsi, rax
	xor rsi, rax
	xor rsi, QWORD PTR [rdx+64]
	mov r14, r10
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov r15, r9
	and r15, r14
	mov QWORD PTR [rdx+72], rsi
	mov rsi, r15
	xor rsi, rcx
	mov QWORD PTR [rdx+80], rax
	mov rax, r10
	xor rax, r15
	mov QWORD PTR [rdx+88], r10
	mov r10, rcx
	and r10, r9
	mov QWORD PTR [rdx+96], r15
	mov r15, rax
	xor r15, r10
	and r15, r8
	xor rsi, r15
	mov r15, r10
	xor r15, rbx
	xor r15, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+104], r10
	mov r10, r9
	xor r10, rbx
	xor r10, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+112], rax
	mov rax, rcx
	and rax, r10
	mov QWORD PTR [rdx+120], r10
	mov r10, r9
	xor r10, rax
	mov QWORD PTR [rdx+128], rax
	mov rax, r8
	and rax, r10
	xor r15, rax
	and r15, r11
	xor rsi, r15
	mov r15, r14
	xor r15, r9
	mov QWORD PTR [rdx+136], r10
	mov r10, rcx
	and r10, r15
	mov QWORD PTR [rdx+144], rax
	mov rax, QWORD PTR [rdx+96]
	xor rax, r10
	and rax, r8
	and r9, QWORD PTR [rdx+88]
	mov QWORD PTR [rdx+152], rcx
	mov rcx, r14
	xor rcx, r9
	mov QWORD PTR [rdx+160], r14
	mov r14, r15
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	xor r14, r10
	and r14, r8
	xor r14, rcx
	and r14, r11
	xor rax, r14
	and rax, QWORD PTR [rdx+80]
	xor rsi, rax
	mov rax, QWORD PTR [rdx+152]
	and rax, QWORD PTR [rdx+96]
	mov r14, r9
	xor r14, rax
	mov QWORD PTR [rdx+168], rsi
	mov rsi, QWORD PTR [rdx+152]
	and rsi, QWORD PTR [rdx+88]
	mov QWORD PTR [rdx+88], rcx
	mov rcx, QWORD PTR [rdx+72]
	xor rcx, rsi
	mov QWORD PTR [rdx+72], r10
	mov r10, r8
	and r10, rcx
	xor r14, r10
	mov r10, QWORD PTR [rdx+112]
	xor r10, QWORD PTR [rdx+128]
	and rsi, r8
	xor r10, rsi
	and r10, r11
	xor r14, r10
	mov r10, r8
	and r10, QWORD PTR [rdx+152]
	xor rcx, r10
	mov r10, QWORD PTR [rdx+120]
	xor r10, rax
	mov QWORD PTR [rdx+120], rax
	mov rax, QWORD PTR [rdx+152]
	and rax, QWORD PTR [rdx+160]
	mov QWORD PTR [rdx+112], rsi
	mov rsi, r8
	and rsi, rax
	xor r10, rsi
	and r10, r11
	xor rcx, r10
	and rcx, QWORD PTR [rdx+80]
	xor r14, rcx
	xor r15, QWORD PTR [rdx+128]
	mov rcx, QWORD PTR [rdx+160]
	xor rcx, QWORD PTR [rdx+104]
	and rcx, r8
	xor r15, rcx
	mov rcx, QWORD PTR [rdx+96]
	xor rcx, rbx
	xor rcx, QWORD PTR [rdx+64]
	mov r10, QWORD PTR [rdx+152]
	and r10, r9
	xor r10, rcx
	mov rsi, r8
	and rsi, QWORD PTR [rdx+72]
	xor r10, rsi
	and r10, r11
	xor r15, r10
	xor rbx, QWORD PTR [rdx+112]
	xor rbx, QWORD PTR [rdx+64]
	mov r10, QWORD PTR [rdx+96]
	xor r10, QWORD PTR [rdx+120]
	xor r9, QWORD PTR [rdx+152]
	and r9, r8
	xor r10, r9
	and r10, r11
	xor rbx, r10
	and rbx, QWORD PTR [rdx+80]
	xor r15, rbx
	mov rbx, QWORD PTR [rdx+88]
	xor rbx, QWORD PTR [rdx+152]
	xor rbx, QWORD PTR [rdx+144]
	mov r10, r11
	and r10, QWORD PTR [rdx+136]
	xor rbx, r10
	mov r10, rcx
	xor r10, QWORD PTR [rdx+128]
	and r10, r8
	xor r10, QWORD PTR [rdx+136]
	mov r9, QWORD PTR [rdx+152]
	and r9, rcx
	xor rcx, r9
	xor rax, QWORD PTR [rdx+88]
	and r8, rax
	xor rcx, r8
	and r11, rcx
	xor r10, r11
	and r10, QWORD PTR [rdx+80]
	xor rbx, r10
	mov rax, QWORD PTR [rdx+168]
	mov rcx, r14
	mov r8, r15
	mov r9, rbx
	and rax, 1
	ror rax, 51
	xor r12, rax
	and rcx, 1
	ror rcx, 43
	xor r12, rcx
	and r8, 1
	ror r8, 61
	xor r12, r8
	and r9, 1
	ror r9, 36
	xor r12, r9
	mov rbx, QWORD PTR [rdi]
	mov rax, r13
	shr rax, 3
	mov rsi, rbx
	shr rsi, 6
	xor rax, rsi
	and rax, 1
	mov rcx, r13
	shr rcx, 4
	mov rsi, rbx
	shr rsi, 7
	xor rcx, rsi
	and rcx, 1
	mov r8, r13
	shr r8, 5
	mov rsi, rbx
	shr rsi, 8
	xor r8, rsi
	and r8, 1
	mov r9, r13
	shr r9, 6
	mov rsi, rbx
	shr rsi, 9
	xor r9, rsi
	and r9, 1
	mov r10, r13
	shr r10, 7
	mov rsi, rbx
	shr rsi, 10
	xor r10, rsi
	and r10, 1
	mov r11, r13
	shr r11, 8
	mov rsi, rbx
	shr rsi, 11
	xor r11, rsi
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rsi, rax
	xor rsi, rax
	xor rsi, QWORD PTR [rdx+64]
	mov r14, r11
	xor r14, rax
	mov r15, rax
	and r15, r11
	mov QWORD PTR [rdx+72], rcx
	mov rcx, r8
	and rcx, r15
	mov QWORD PTR [rdx+80], r10
	mov r10, r14
	xor r10, rcx
	mov QWORD PTR [rdx+88], rcx
	mov rcx, r15
	xor rcx, rbx
	xor rcx, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+96], r14
	mov r14, r8
	and r14, rcx
	mov QWORD PTR [rdx+104], r15
	mov r15, rsi
	xor r15, r14
	mov QWORD PTR [rdx+112], r14
	mov r14, r9
	and r14, r15
	xor r10, r14
	mov r14, r11
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+120], r11
	mov r11, rax
	and r11, r14
	mov QWORD PTR [rdx+128], r14
	mov r14, r8
	and r14, r11
	mov QWORD PTR [rdx+136], r11
	mov r11, rsi
	xor r11, r14
	mov QWORD PTR [rdx+144], rsi
	mov rsi, r9
	and rsi, rcx
	xor r11, rsi
	and r11, QWORD PTR [rdx+80]
	xor r10, r11
	mov r11, r9
	and r11, QWORD PTR [rdx+112]
	xor r15, r11
	mov r11, r8
	and r11, rax
	xor r11, QWORD PTR [rdx+104]
	and r11, QWORD PTR [rdx+80]
	xor r15, r11
	and r15, QWORD PTR [rdx+72]
	xor r10, r15
	mov r15, QWORD PTR [rdx+104]
	xor r15, r8
	mov r11, QWORD PTR [rdx+96]
	xor r11, rbx
	xor r11, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+152], r10
	mov r10, r11
	xor r10, r14
	and r10, r9
	xor r15, r10
	mov r10, r8
	and r10, QWORD PTR [rdx+120]
	mov QWORD PTR [rdx+160], rsi
	mov rsi, QWORD PTR [rdx+144]
	xor rsi, r10
	mov QWORD PTR [rdx+168], r10
	mov r10, QWORD PTR [rdx+120]
	xor r10, QWORD PTR [rdx+104]
	mov QWORD PTR [rdx+104], rcx
	mov rcx, r10
	xor rcx, r14
	and rcx, r9
	xor rsi, rcx
	and rsi, QWORD PTR [rdx+80]
	xor r15, rsi
	mov rsi, QWORD PTR [rdx+128]
	xor rsi, QWORD PTR [rdx+136]
	xor rax, rbx
	xor rax, QWORD PTR [rdx+64]
	and rax, r8
	xor rax, rsi
	xor rax, rcx
	mov rcx, r8
	and rcx, r11
	mov QWORD PTR [rdx+176], rsi
	mov rsi, r9
	and rsi, r10
	xor rcx, rsi
	and rcx, QWORD PTR [rdx+80]
	xor rax, rcx
	and rax, QWORD PTR [rdx+72]
	xor r15, rax
	xor r10, rbx
	xor r10, QWORD PTR [rdx+64]
	mov rbx, r8
	and rbx, QWORD PTR [rdx+128]
	mov rax, r10
	xor rax, rbx
	mov rcx, r9
	and rcx, QWORD PTR [rdx+120]
	xor rax, rcx
	xor r11, QWORD PTR [rdx+112]
	mov rsi, QWORD PTR [rdx+104]
	xor rsi, QWORD PTR [rdx+168]
	and rsi, r9
	xor r11, rsi
	and r11, QWORD PTR [rdx+80]
	xor rax, r11
	mov r11, r8
	and r11, QWORD PTR [rdx+96]
	and r11, r9
	xor r11, QWORD PTR [rdx+144]
	and r14, QWORD PTR [rdx+80]
	xor r11, r14
	and r11, QWORD PTR [rdx+72]
	xor rax, r11
	mov r11, QWORD PTR [rdx+136]
	xor r11, QWORD PTR [rdx+168]
	xor r11, QWORD PTR [rdx+160]
	xor rbx, QWORD PTR [rdx+120]
	and r8, QWORD PTR [rdx+176]
	mov r14, QWORD PTR [rdx+176]
	xor r14, r8
	and r14, r9
	xor rbx, r14
	and rbx, QWORD PTR [rdx+80]
	xor r11, rbx
	xor r10, QWORD PTR [rdx+88]
	xor r8, QWORD PTR [rdx+120]
	and r9, r8
	xor r10, r9
	xor rcx, QWORD PTR [rdx+168]
	and rcx, QWORD PTR [rdx+80]
	xor r10, rcx
	and r10, QWORD PTR [rdx+72]
	xor r11, r10
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdx+152]
	mov rcx, r15
	mov r8, QWORD PTR [rdx+72]
	mov r9, r11
	and rax, 1
	ror rax, 39
	xor r12, rax
	and rcx, 1
	ror rcx, 54
	xor r12, rcx
	and r8, 1
	ror r8, 44
	xor r12, r8
	and r9, 1
	xor r12, r9
	mov rbx, QWORD PTR [rdi]
	mov rax, r13
	shr rax, 31
	mov rsi, rbx
	xor rax, rsi
	and rax, 1
	mov rcx, r13
	mov rsi, rbx
	shr rsi, 1
	xor rcx, rsi
	and rcx, 1
	mov r8, r13
	shr r8, 1
	mov rsi, rbx
	shr rsi, 2
	xor r8, rsi
	and r8, 1
	mov r9, r13
	shr r9, 2
	mov rsi, rbx
	shr rsi, 3
	xor r9, rsi
	and r9, 1
	mov r10, r13
	shr r10, 3
	mov rsi, rbx
	shr rsi, 4
	xor r10, rsi
	and r10, 1
	mov r11, r13
	shr r11, 4
	mov rsi, rbx
	shr rsi, 5
	xor r11, rsi
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rsi, rax
	xor rsi, rax
	xor rsi, QWORD PTR [rdx+64]
	mov r14, rax
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov r15, r11
	xor r15, r14
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+72], r8
	mov r8, r15
	xor r8, r9
	xor rcx, rbx
	xor rcx, QWORD PTR [rdx+64]
	xor r8, rcx
	mov QWORD PTR [rdx+80], r15
	mov r15, r9
	and r15, rax
	mov QWORD PTR [rdx+88], rax
	mov rax, r14
	and rax, r11
	mov QWORD PTR [rdx+96], rsi
	mov rsi, r9
	and rsi, rax
	mov QWORD PTR [rdx+104], r9
	mov r9, r14
	xor r9, rsi
	and r9, rcx
	xor r9, r15
	xor r10, rbx
	xor r10, QWORD PTR [rdx+64]
	and r9, r10
	xor r8, r9
	mov r9, r11
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+112], rsi
	mov rsi, r14
	and rsi, r9
	mov QWORD PTR [rdx+120], r8
	mov r8, QWORD PTR [rdx+96]
	xor r8, rsi
	mov QWORD PTR [rdx+128], rsi
	mov rsi, r8
	xor rsi, r15
	and rsi, rcx
	xor r14, rsi
	mov rsi, r11
	xor rsi, rax
	mov QWORD PTR [rdx+136], r8
	mov r8, QWORD PTR [rdx+104]
	and r8, rsi
	mov QWORD PTR [rdx+144], r15
	mov r15, QWORD PTR [rdx+96]
	xor r15, r8
	mov QWORD PTR [rdx+96], r11
	mov r11, rcx
	and r11, r9
	xor r15, r11
	and r15, r10
	xor r14, r15
	mov r15, QWORD PTR [rdx+72]
	xor r15, rbx
	xor r15, QWORD PTR [rdx+64]
	and r14, r15
	xor r14, QWORD PTR [rdx+120]
	mov QWORD PTR [rdx+120], r14
	mov r14, rax
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+72], rax
	mov rax, r14
	xor rax, r8
	xor rsi, rbx
	xor rsi, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+152], r8
	mov r8, QWORD PTR [rdx+104]
	and r8, rsi
	xor r9, r8
	and r9, rcx
	xor rax, r9
	mov r9, QWORD PTR [rdx+112]
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+160], rsi
	mov rsi, rcx
	and rsi, QWORD PTR [rdx+112]
	xor rsi, r9
	and rsi, r10
	xor rax, rsi
	mov rsi, QWORD PTR [rdx+96]
	xor rsi, QWORD PTR [rdx+128]
	mov QWORD PTR [rdx+168], r9
	mov r9, rsi
	xor r9, QWORD PTR [rdx+144]
	mov QWORD PTR [rdx+144], r11
	mov r11, rcx
	and r11, QWORD PTR [rdx+80]
	mov QWORD PTR [rdx+80], r8
	mov r8, r9
	xor r8, r11
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	xor rsi, rbx
	xor rsi, QWORD PTR [rdx+64]
	and rsi, rcx
	xor r9, rsi
	and r9, r10
	xor r8, r9
	and r8, r15
	xor rax, r8
	mov r8, QWORD PTR [rdx+128]
	xor r8, QWORD PTR [rdx+112]
	mov r9, QWORD PTR [rdx+104]
	and r9, r14
	xor r9, QWORD PTR [rdx+96]
	mov rsi, rcx
	and rsi, r9
	xor r8, rsi
	mov rsi, r14
	xor rsi, QWORD PTR [rdx+80]
	and rsi, r10
	xor r8, rsi
	xor r14, QWORD PTR [rdx+144]
	mov rsi, QWORD PTR [rdx+72]
	xor rsi, QWORD PTR [rdx+112]
	xor rsi, QWORD PTR [rdx+144]
	and rsi, r10
	xor r14, rsi
	and r14, r15
	xor r8, r14
	mov r14, rcx
	and r14, QWORD PTR [rdx+168]
	xor r9, r14
	mov r14, QWORD PTR [rdx+104]
	and r14, QWORD PTR [rdx+128]
	xor r14, QWORD PTR [rdx+72]
	mov rsi, QWORD PTR [rdx+88]
	xor rsi, QWORD PTR [rdx+152]
	and rsi, rcx
	xor rsi, r14
	and rsi, r10
	xor r9, rsi
	xor r11, QWORD PTR [rdx+136]
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	and rcx, QWORD PTR [rdx+160]
	xor r14, rcx
	and r10, r14
	xor r11, r10
	and r15, r11
	xor r9, r15
	mov QWORD PTR [rdx+160], rax
	mov rax, QWORD PTR [rdx+120]
	mov rcx, QWORD PTR [rdx+160]
	and rax, 1
	ror rax, 53
	xor r12, rax
	and rcx, 1
	ror rcx, 47
	xor r12, rcx
	and r8, 1
	ror r8, 59
	xor r12, r8
	and r9, 1
	ror r9, 37
	xor r12, r9
	mov rax, r12
	mov r12, r13
	mov r13, rax
	mov rax, QWORD PTR [rdx+448]
	add rdi, rax
	mov rax, QWORD PTR [rdx+56]
	sub rax, 1
	mov QWORD PTR [rdx+56], rax
	jne 25b
	mov rax, r12
	mov r12, r13
	mov r13, rax
	mov rax, QWORD PTR [rdx+456]
	sub rax, 1
	mov QWORD PTR [rdx+456], rax
	jne 20b
	mov rax, r12
	ror rax, 32
	xor rax, r13
	mov rbx, 0
	mov r8, rax
	and r8, 2097152
	xor rbx, r8
	mov r8, rax
	ror r8, 31
	and r8, 2048
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 3
	and r8, 2048
	xor rbx, r8
	mov r8, rax
	ror r8, 34
	and r8, 8388610
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 6
	and r8, 8388610
	xor rbx, r8
	mov r8, rax
	ror r8, 37
	and r8, 8192
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 38
	and r8, 67108864
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 9
	and r8, 8192
	xor rbx, r8
	mov r8, rax
	ror r8, 40
	and r8, 8
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 12
	and r8, 16777224
	xor rbx, r8
	mov r8, rax
	ror r8, 43
	and r8, 32768
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 44
	and r8, 268435456
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 15
	and r8, 32768
	xor rbx, r8
	mov r8, rax
	ror r8, 46
	and r8, 32
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 47
	and r8, 262144
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 18
	and r8, 67108896
	xor rbx, r8
	mov r8, rax
	ror r8, 50
	and r8, 1073741824
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 21
	and r8, 65536
	xor rbx, r8
	mov r8, rax
	ror r8, 52
	and r8, 128
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 53
	and r8, 1048576
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 24
	and r8, 268435584
	xor rbx, r8
	mov r8, rax
	ror r8, 56
	and r8, 1024
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 23
	and r8, 2
	ror r8, 2
	xor rbx, r8
	mov r8, rax
	ror r8, 27
	and r8, 262144
	xor rbx, r8
	mov r8, rax
	ror r8, 59
	and r8, 4194304
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 30
	and r8, 1073742080
	xor rbx, r8
	mov r8, rax
	ror r8, 62
	and r8, 4096
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 33
	and r8, 1048576
	xor rbx, r8
	mov r8, rax
	ror r8, 1
	and r8, 16777220
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 36
	and r8, 1024
	xor rbx, r8
	mov r8, rax
	ror r8, 4
	and r8, 16384
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 39
	and r8, 4194305
	xor rbx, r8
	mov r8, rax
	ror r8, 7
	and r8, 33554448
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 42
	and r8, 4096
	xor rbx, r8
	mov r8, rax
	ror r8, 43
	and r8, 33554432
	xor rbx, r8
	mov r8, rax
	ror r8, 10
	and r8, 65536
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 45
	and r8, 4
	xor rbx, r8
	mov r8, rax
	ror r8, 13
	and r8, 134217792
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 48
	and r8, 16384
	xor rbx, r8
	mov r8, rax
	ror r8, 49
	and r8, 134217728
	xor rbx, r8
	mov r8, rax
	ror r8, 16
	and r8, 131072
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 51
	and r8, 16
	xor rbx, r8
	mov r8, rax
	ror r8, 52
	and r8, 131072
	xor rbx, r8
	mov r8, rax
	ror r8, 19
	and r8, 536871168
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 55
	and r8, 536870912
	xor rbx, r8
	mov r8, rax
	ror r8, 22
	and r8, 524288
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 57
	and r8, 64
	xor rbx, r8
	mov r8, rax
	ror r8, 58
	and r8, 524288
	xor rbx, r8
	mov r8, rax
	ror r8, 25
	and r8, 512
	ror r8, 33
	xor rbx, r8
	mov r8, rax
	ror r8, 56
	and r8, 1
	ror r8, 2
	xor rbx, r8
	mov r8, rax
	ror r8, 61
	and r8, 512
	xor rbx, r8
	mov r8, rax
	ror r8, 28
	and r8, 2097153
	ror r8, 33
	xor rbx, r8
	bswap rbx
	mov rax, rbx
	mov rbx, QWORD PTR [rdx]
	mov rsi, QWORD PTR [rdx+8]
	mov r12, QWORD PTR [rdx+16]
	mov r13, QWORD PTR [rdx+24]
	mov r14, QWORD PTR [rdx+32]
	mov r15, QWORD PTR [rdx+40]
	mov rdi, QWORD PTR [rdx+48]
	mov QWORD PTR [rsi], rax
	ret
	.cfi_endproc
	.p2align 6
