// The functions of `src/internal/vg_triple_des_encrypt_block.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_encrypt_block:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov QWORD PTR [rdx], rbx
	mov QWORD PTR [rdx+8], rbp
	mov QWORD PTR [rdx+16], r12
	mov QWORD PTR [rdx+24], r13
	mov QWORD PTR [rdx+32], r14
	mov QWORD PTR [rdx+40], r15
	mov QWORD PTR [rdx+48], rdi
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov rbx, 0
	mov rbp, rax
	and rbp, 2097152
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 31
	and rbp, 2048
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 3
	and rbp, 268435520
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 34
	and rbp, 262144
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 6
	and rbp, 8192
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 37
	and rbp, 33554440
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 5
	and rbp, 2
	ror rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 9
	and rbp, 1048576
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 40
	and rbp, 1024
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 12
	and rbp, 134217760
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 43
	and rbp, 131072
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 44
	and rbp, 16777216
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 15
	and rbp, 4096
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 4
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 14
	and rbp, 1
	ror rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 18
	and rbp, 524288
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 49
	and rbp, 512
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 50
	and rbp, 65536
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 21
	and rbp, 67108880
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 53
	and rbp, 8388608
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 2048
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 55
	and rbp, 2
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 1073742080
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 27
	and rbp, 262144
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 59
	and rbp, 32768
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 30
	and rbp, 33554440
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 62
	and rbp, 4194304
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 1024
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 536871040
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 36
	and rbp, 131072
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 4
	and rbp, 16384
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 39
	and rbp, 16777220
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 7
	and rbp, 2097153
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 512
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 268435520
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 45
	and rbp, 65536
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 8388608
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 13
	and rbp, 8192
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 48
	and rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 49
	and rbp, 1073741824
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 16
	and rbp, 1048576
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 256
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 52
	and rbp, 32768
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 134217760
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 55
	and rbp, 4194304
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 22
	and rbp, 4096
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 57
	and rbp, 1
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 58
	and rbp, 536871040
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 25
	and rbp, 524288
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 61
	and rbp, 16384
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 28
	and rbp, 67108880
	ror rbp, 33
	xor rbx, rbp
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
	mov rbp, rbx
	shr rbp, 42
	xor rax, rbp
	and rax, 1
	mov rcx, r13
	shr rcx, 28
	mov rbp, rbx
	shr rbp, 43
	xor rcx, rbp
	and rcx, 1
	mov r8, r13
	shr r8, 29
	mov rbp, rbx
	shr rbp, 44
	xor r8, rbp
	and r8, 1
	mov r9, r13
	shr r9, 30
	mov rbp, rbx
	shr rbp, 45
	xor r9, rbp
	and r9, 1
	mov r10, r13
	shr r10, 31
	mov rbp, rbx
	shr rbp, 46
	xor r10, rbp
	and r10, 1
	mov r11, r13
	mov rbp, rbx
	shr rbp, 47
	xor r11, rbp
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rbp, rax
	xor rbp, rbx
	xor rbp, QWORD PTR [rdx+64]
	mov r14, r10
	and r14, rbp
	mov r15, rax
	xor r15, r10
	mov QWORD PTR [rdx+72], r8
	mov r8, rcx
	and r8, r15
	xor r8, r14
	mov QWORD PTR [rdx+80], r15
	mov r15, rbp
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
	mov QWORD PTR [rdx+112], rbp
	mov rbp, r14
	xor rbp, r15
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
	xor rbp, r15
	and rbp, r9
	xor r8, rbp
	and r10, rcx
	mov rbp, rax
	xor rbp, r10
	mov r15, rcx
	and r15, r14
	mov QWORD PTR [rdx+144], r10
	mov r10, QWORD PTR [rdx+112]
	xor r10, r15
	and r10, r11
	xor rbp, r10
	mov r10, rcx
	and r10, QWORD PTR [rdx+112]
	mov QWORD PTR [rdx+152], r14
	mov r14, QWORD PTR [rdx+104]
	xor r14, r10
	and r14, r11
	and r14, r9
	xor rbp, r14
	and rbp, QWORD PTR [rdx+72]
	xor r8, rbp
	mov rbp, QWORD PTR [rdx+112]
	xor rbp, QWORD PTR [rdx+120]
	mov r14, rbp
	xor r14, r15
	mov QWORD PTR [rdx+120], r8
	mov r8, QWORD PTR [rdx+88]
	xor r8, QWORD PTR [rdx+128]
	xor r8, QWORD PTR [rdx+64]
	and rbp, rcx
	xor rbp, r8
	mov QWORD PTR [rdx+112], rbx
	mov rbx, r11
	and rbx, rbp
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
	xor rbp, rbx
	mov rbx, rcx
	and rbx, QWORD PTR [rdx+96]
	mov r10, r8
	xor r10, rbx
	and r10, r11
	mov QWORD PTR [rdx+168], r8
	mov r8, QWORD PTR [rdx+104]
	xor r8, r10
	and r8, r9
	xor rbp, r8
	and rbp, QWORD PTR [rdx+72]
	xor r14, rbp
	mov rbp, QWORD PTR [rdx+104]
	xor rbp, rbx
	mov r8, r11
	and r8, r15
	xor rbp, r8
	xor rax, QWORD PTR [rdx+88]
	mov r8, rcx
	and r8, QWORD PTR [rdx+160]
	xor r8, QWORD PTR [rdx+168]
	and r8, r11
	xor rax, r8
	and rax, r9
	xor rbp, rax
	mov rax, r11
	and rax, QWORD PTR [rdx+136]
	xor r15, rax
	mov rax, QWORD PTR [rdx+96]
	xor rax, rbx
	xor rax, r10
	and rax, r9
	xor r15, rax
	and r15, QWORD PTR [rdx+72]
	xor rbp, r15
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
	mov r8, rbp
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
	mov rbp, rbx
	shr rbp, 36
	xor rax, rbp
	and rax, 1
	mov rcx, r13
	shr rcx, 24
	mov rbp, rbx
	shr rbp, 37
	xor rcx, rbp
	and rcx, 1
	mov r8, r13
	shr r8, 25
	mov rbp, rbx
	shr rbp, 38
	xor r8, rbp
	and r8, 1
	mov r9, r13
	shr r9, 26
	mov rbp, rbx
	shr rbp, 39
	xor r9, rbp
	and r9, 1
	mov r10, r13
	shr r10, 27
	mov rbp, rbx
	shr rbp, 40
	xor r10, rbp
	and r10, 1
	mov r11, r13
	shr r11, 28
	mov rbp, rbx
	shr rbp, 41
	xor r11, rbp
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rbp, rax
	xor rbp, rax
	xor rbp, QWORD PTR [rdx+64]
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
	mov QWORD PTR [rdx+88], rbp
	mov rbp, r15
	xor rbp, rbx
	xor rbp, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+96], r15
	mov r15, rax
	and r15, rbp
	mov QWORD PTR [rdx+104], rbp
	mov rbp, r8
	xor rbp, r15
	and rbp, r10
	xor r11, rbp
	mov QWORD PTR [rdx+112], r15
	mov r15, rcx
	and r15, r14
	mov QWORD PTR [rdx+120], rbp
	mov rbp, r14
	xor rbp, r15
	xor r8, rbx
	xor r8, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+128], r14
	mov r14, rax
	and r14, r8
	mov QWORD PTR [rdx+136], r8
	mov r8, rbp
	xor r8, r14
	mov QWORD PTR [rdx+144], r14
	mov r14, rbp
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+152], rbp
	mov rbp, rax
	and rbp, r14
	xor rbp, rcx
	and rbp, r10
	xor r8, rbp
	and r8, r9
	xor r11, r8
	mov r8, rax
	and r8, r15
	xor r8, QWORD PTR [rdx+88]
	mov rbp, QWORD PTR [rdx+80]
	xor rbp, rcx
	mov QWORD PTR [rdx+160], r15
	mov r15, rax
	and r15, rbp
	mov QWORD PTR [rdx+168], r9
	mov r9, rcx
	xor r9, r15
	and r9, r10
	xor r8, r9
	and r8, QWORD PTR [rdx+72]
	xor r11, r8
	xor rbp, rbx
	xor rbp, QWORD PTR [rdx+64]
	mov r8, rax
	and r8, QWORD PTR [rdx+96]
	mov r9, rbp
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
	mov r14, rbp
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
	xor rbp, QWORD PTR [rdx+112]
	mov rcx, r10
	and rcx, QWORD PTR [rdx+144]
	xor rbp, rcx
	mov rcx, r8
	xor rcx, rbx
	xor rcx, QWORD PTR [rdx+64]
	mov rax, QWORD PTR [rdx+128]
	xor rax, QWORD PTR [rdx+152]
	and rax, r10
	xor rcx, rax
	and rcx, QWORD PTR [rdx+168]
	xor rbp, rcx
	xor r8, QWORD PTR [rdx+160]
	xor rbx, r8
	xor rbx, QWORD PTR [rdx+64]
	and r10, rbx
	xor r8, r10
	and r8, QWORD PTR [rdx+72]
	xor rbp, r8
	mov rax, QWORD PTR [rdx+120]
	mov rcx, r9
	mov r8, r14
	mov r9, rbp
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
	mov rbp, rbx
	shr rbp, 30
	xor rax, rbp
	and rax, 1
	mov rcx, r13
	shr rcx, 20
	mov rbp, rbx
	shr rbp, 31
	xor rcx, rbp
	and rcx, 1
	mov r8, r13
	shr r8, 21
	mov rbp, rbx
	shr rbp, 32
	xor r8, rbp
	and r8, 1
	mov r9, r13
	shr r9, 22
	mov rbp, rbx
	shr rbp, 33
	xor r9, rbp
	and r9, 1
	mov r10, r13
	shr r10, 23
	mov rbp, rbx
	shr rbp, 34
	xor r10, rbp
	and r10, 1
	mov r11, r13
	shr r11, 24
	mov rbp, rbx
	shr rbp, 35
	xor r11, rbp
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rbp, rax
	xor rbp, rax
	xor rbp, QWORD PTR [rdx+64]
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
	mov QWORD PTR [rdx+104], rbp
	mov rbp, r8
	xor rbp, r14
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
	xor r8, rbp
	mov QWORD PTR [rdx+136], rbp
	mov rbp, rcx
	and rbp, r10
	xor rbx, rbp
	and rbx, r9
	xor r8, rbx
	and r11, rax
	mov rbx, QWORD PTR [rdx+104]
	xor rbx, r11
	mov rbp, rcx
	and rbp, QWORD PTR [rdx+96]
	xor rbx, rbp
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
	mov rbp, rax
	and rbp, QWORD PTR [rdx+80]
	xor rbp, r15
	mov QWORD PTR [rdx+104], r8
	mov r8, rcx
	and r8, rbp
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
	mov r14, rbp
	xor r14, QWORD PTR [rdx+120]
	xor r14, QWORD PTR [rdx+64]
	and r14, rcx
	xor rbx, r14
	xor rbp, QWORD PTR [rdx+176]
	and rbp, r9
	xor rbx, rbp
	mov rbp, QWORD PTR [rdx+80]
	xor rbp, QWORD PTR [rdx+88]
	xor rbp, r8
	mov r8, rcx
	and r8, QWORD PTR [rdx+160]
	xor r8, QWORD PTR [rdx+80]
	and r8, r9
	xor rbp, r8
	and rbp, QWORD PTR [rdx+72]
	xor rbx, rbp
	xor r15, QWORD PTR [rdx+160]
	xor r15, rcx
	mov rbp, QWORD PTR [rdx+152]
	xor rbp, QWORD PTR [rdx+120]
	xor rbp, QWORD PTR [rdx+64]
	and rax, rbp
	xor rax, QWORD PTR [rdx+168]
	and rax, rcx
	xor rax, QWORD PTR [rdx+144]
	and rax, r9
	xor r15, rax
	mov rax, QWORD PTR [rdx+112]
	xor rax, r11
	mov rbp, QWORD PTR [rdx+136]
	xor rbp, QWORD PTR [rdx+96]
	and rbp, rcx
	xor rax, rbp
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
	mov rbp, rbx
	shr rbp, 24
	xor rax, rbp
	and rax, 1
	mov rcx, r13
	shr rcx, 16
	mov rbp, rbx
	shr rbp, 25
	xor rcx, rbp
	and rcx, 1
	mov r8, r13
	shr r8, 17
	mov rbp, rbx
	shr rbp, 26
	xor r8, rbp
	and r8, 1
	mov r9, r13
	shr r9, 18
	mov rbp, rbx
	shr rbp, 27
	xor r9, rbp
	and r9, 1
	mov r10, r13
	shr r10, 19
	mov rbp, rbx
	shr rbp, 28
	xor r10, rbp
	and r10, 1
	mov r11, r13
	shr r11, 20
	mov rbp, rbx
	shr rbp, 29
	xor r11, rbp
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rbp, rax
	xor rbp, rax
	xor rbp, QWORD PTR [rdx+64]
	mov r14, r9
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov r15, rcx
	and r15, r9
	mov QWORD PTR [rdx+72], rax
	mov rax, r14
	xor rax, r15
	mov QWORD PTR [rdx+80], rbp
	mov rbp, r11
	and rbp, rax
	mov QWORD PTR [rdx+88], r15
	mov r15, r14
	xor r15, rbp
	mov QWORD PTR [rdx+96], rbp
	mov rbp, r9
	xor rbp, rcx
	mov QWORD PTR [rdx+104], r9
	mov r9, rbp
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+112], r14
	mov r14, r11
	and r14, r9
	mov QWORD PTR [rdx+120], r9
	mov r9, rbp
	xor r9, r14
	and r9, r10
	xor r15, r9
	mov r9, rcx
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+128], rbp
	mov rbp, rcx
	xor rbp, r14
	mov QWORD PTR [rdx+136], r14
	mov r14, r10
	and r14, rbp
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
	xor rbp, rcx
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
	xor rbp, rcx
	mov rcx, QWORD PTR [rdx+72]
	and rcx, rbp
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
	xor rbp, rbx
	xor rbp, QWORD PTR [rdx+64]
	and rbp, QWORD PTR [rdx+72]
	xor r11, rbp
	xor rax, QWORD PTR [rdx+80]
	mov rbp, r10
	and rbp, QWORD PTR [rdx+112]
	xor rax, rbp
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
	mov rbp, QWORD PTR [rdx+104]
	xor rbp, QWORD PTR [rdx+176]
	xor rbp, rcx
	and r10, rbp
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
	mov rbp, rbx
	shr rbp, 18
	xor rax, rbp
	and rax, 1
	mov rcx, r13
	shr rcx, 12
	mov rbp, rbx
	shr rbp, 19
	xor rcx, rbp
	and rcx, 1
	mov r8, r13
	shr r8, 13
	mov rbp, rbx
	shr rbp, 20
	xor r8, rbp
	and r8, 1
	mov r9, r13
	shr r9, 14
	mov rbp, rbx
	shr rbp, 21
	xor r9, rbp
	and r9, 1
	mov r10, r13
	shr r10, 15
	mov rbp, rbx
	shr rbp, 22
	xor r10, rbp
	and r10, 1
	mov r11, r13
	shr r11, 16
	mov rbp, rbx
	shr rbp, 23
	xor r11, rbp
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rbp, rax
	xor rbp, rax
	xor rbp, QWORD PTR [rdx+64]
	mov r14, r9
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov r15, r14
	and r15, r11
	mov QWORD PTR [rdx+72], rcx
	mov rcx, rbp
	xor rcx, r15
	xor rax, rbx
	xor rax, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+80], rbp
	mov rbp, rax
	and rbp, rcx
	mov QWORD PTR [rdx+88], rcx
	mov rcx, r11
	xor rcx, rbp
	mov QWORD PTR [rdx+96], rbp
	mov rbp, r11
	xor rbp, rbx
	xor rbp, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+104], r11
	mov r11, r14
	and r11, rbp
	mov QWORD PTR [rdx+112], r14
	mov r14, rbp
	xor r14, r11
	xor r10, rbx
	xor r10, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+120], r11
	mov r11, r10
	and r11, r14
	xor r11, rcx
	mov QWORD PTR [rdx+128], rcx
	mov rcx, rbp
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
	and r14, rbp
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
	mov r9, rbp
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
	xor rbp, r11
	mov r15, r10
	and r15, rbp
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
	xor rbp, r11
	and rbp, r8
	xor rbx, rbp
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
	mov rbp, rbx
	shr rbp, 12
	xor rax, rbp
	and rax, 1
	mov rcx, r13
	shr rcx, 8
	mov rbp, rbx
	shr rbp, 13
	xor rcx, rbp
	and rcx, 1
	mov r8, r13
	shr r8, 9
	mov rbp, rbx
	shr rbp, 14
	xor r8, rbp
	and r8, 1
	mov r9, r13
	shr r9, 10
	mov rbp, rbx
	shr rbp, 15
	xor r9, rbp
	and r9, 1
	mov r10, r13
	shr r10, 11
	mov rbp, rbx
	shr rbp, 16
	xor r10, rbp
	and r10, 1
	mov r11, r13
	shr r11, 12
	mov rbp, rbx
	shr rbp, 17
	xor r11, rbp
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rbp, rax
	xor rbp, rax
	xor rbp, QWORD PTR [rdx+64]
	mov r14, r10
	xor r14, rbx
	xor r14, QWORD PTR [rdx+64]
	mov r15, r9
	and r15, r14
	mov QWORD PTR [rdx+72], rbp
	mov rbp, r15
	xor rbp, rcx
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
	xor rbp, r15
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
	xor rbp, r15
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
	xor rbp, rax
	mov rax, QWORD PTR [rdx+152]
	and rax, QWORD PTR [rdx+96]
	mov r14, r9
	xor r14, rax
	mov QWORD PTR [rdx+168], rbp
	mov rbp, QWORD PTR [rdx+152]
	and rbp, QWORD PTR [rdx+88]
	mov QWORD PTR [rdx+88], rcx
	mov rcx, QWORD PTR [rdx+72]
	xor rcx, rbp
	mov QWORD PTR [rdx+72], r10
	mov r10, r8
	and r10, rcx
	xor r14, r10
	mov r10, QWORD PTR [rdx+112]
	xor r10, QWORD PTR [rdx+128]
	and rbp, r8
	xor r10, rbp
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
	mov QWORD PTR [rdx+112], rbp
	mov rbp, r8
	and rbp, rax
	xor r10, rbp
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
	mov rbp, r8
	and rbp, QWORD PTR [rdx+72]
	xor r10, rbp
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
	mov rbp, rbx
	shr rbp, 6
	xor rax, rbp
	and rax, 1
	mov rcx, r13
	shr rcx, 4
	mov rbp, rbx
	shr rbp, 7
	xor rcx, rbp
	and rcx, 1
	mov r8, r13
	shr r8, 5
	mov rbp, rbx
	shr rbp, 8
	xor r8, rbp
	and r8, 1
	mov r9, r13
	shr r9, 6
	mov rbp, rbx
	shr rbp, 9
	xor r9, rbp
	and r9, 1
	mov r10, r13
	shr r10, 7
	mov rbp, rbx
	shr rbp, 10
	xor r10, rbp
	and r10, 1
	mov r11, r13
	shr r11, 8
	mov rbp, rbx
	shr rbp, 11
	xor r11, rbp
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rbp, rax
	xor rbp, rax
	xor rbp, QWORD PTR [rdx+64]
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
	mov r15, rbp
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
	mov r11, rbp
	xor r11, r14
	mov QWORD PTR [rdx+144], rbp
	mov rbp, r9
	and rbp, rcx
	xor r11, rbp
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
	mov QWORD PTR [rdx+160], rbp
	mov rbp, QWORD PTR [rdx+144]
	xor rbp, r10
	mov QWORD PTR [rdx+168], r10
	mov r10, QWORD PTR [rdx+120]
	xor r10, QWORD PTR [rdx+104]
	mov QWORD PTR [rdx+104], rcx
	mov rcx, r10
	xor rcx, r14
	and rcx, r9
	xor rbp, rcx
	and rbp, QWORD PTR [rdx+80]
	xor r15, rbp
	mov rbp, QWORD PTR [rdx+128]
	xor rbp, QWORD PTR [rdx+136]
	xor rax, rbx
	xor rax, QWORD PTR [rdx+64]
	and rax, r8
	xor rax, rbp
	xor rax, rcx
	mov rcx, r8
	and rcx, r11
	mov QWORD PTR [rdx+176], rbp
	mov rbp, r9
	and rbp, r10
	xor rcx, rbp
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
	mov rbp, QWORD PTR [rdx+104]
	xor rbp, QWORD PTR [rdx+168]
	and rbp, r9
	xor r11, rbp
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
	mov rbp, rbx
	xor rax, rbp
	and rax, 1
	mov rcx, r13
	mov rbp, rbx
	shr rbp, 1
	xor rcx, rbp
	and rcx, 1
	mov r8, r13
	shr r8, 1
	mov rbp, rbx
	shr rbp, 2
	xor r8, rbp
	and r8, 1
	mov r9, r13
	shr r9, 2
	mov rbp, rbx
	shr rbp, 3
	xor r9, rbp
	and r9, 1
	mov r10, r13
	shr r10, 3
	mov rbp, rbx
	shr rbp, 4
	xor r10, rbp
	and r10, 1
	mov r11, r13
	shr r11, 4
	mov rbp, rbx
	shr rbp, 5
	xor r11, rbp
	and r11, 1
	mov rbx, -1
	mov QWORD PTR [rdx+64], rbx
	mov rbx, rax
	xor rbx, rax
	mov rbp, rax
	xor rbp, rax
	xor rbp, QWORD PTR [rdx+64]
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
	mov QWORD PTR [rdx+96], rbp
	mov rbp, r9
	and rbp, rax
	mov QWORD PTR [rdx+104], r9
	mov r9, r14
	xor r9, rbp
	and r9, rcx
	xor r9, r15
	xor r10, rbx
	xor r10, QWORD PTR [rdx+64]
	and r9, r10
	xor r8, r9
	mov r9, r11
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+112], rbp
	mov rbp, r14
	and rbp, r9
	mov QWORD PTR [rdx+120], r8
	mov r8, QWORD PTR [rdx+96]
	xor r8, rbp
	mov QWORD PTR [rdx+128], rbp
	mov rbp, r8
	xor rbp, r15
	and rbp, rcx
	xor r14, rbp
	mov rbp, r11
	xor rbp, rax
	mov QWORD PTR [rdx+136], r8
	mov r8, QWORD PTR [rdx+104]
	and r8, rbp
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
	xor rbp, rbx
	xor rbp, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+152], r8
	mov r8, QWORD PTR [rdx+104]
	and r8, rbp
	xor r9, r8
	and r9, rcx
	xor rax, r9
	mov r9, QWORD PTR [rdx+112]
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+160], rbp
	mov rbp, rcx
	and rbp, QWORD PTR [rdx+112]
	xor rbp, r9
	and rbp, r10
	xor rax, rbp
	mov rbp, QWORD PTR [rdx+96]
	xor rbp, QWORD PTR [rdx+128]
	mov QWORD PTR [rdx+168], r9
	mov r9, rbp
	xor r9, QWORD PTR [rdx+144]
	mov QWORD PTR [rdx+144], r11
	mov r11, rcx
	and r11, QWORD PTR [rdx+80]
	mov QWORD PTR [rdx+80], r8
	mov r8, r9
	xor r8, r11
	xor r9, rbx
	xor r9, QWORD PTR [rdx+64]
	xor rbp, rbx
	xor rbp, QWORD PTR [rdx+64]
	and rbp, rcx
	xor r9, rbp
	and r9, r10
	xor r8, r9
	and r8, r15
	xor rax, r8
	mov r8, QWORD PTR [rdx+128]
	xor r8, QWORD PTR [rdx+112]
	mov r9, QWORD PTR [rdx+104]
	and r9, r14
	xor r9, QWORD PTR [rdx+96]
	mov rbp, rcx
	and rbp, r9
	xor r8, rbp
	mov rbp, r14
	xor rbp, QWORD PTR [rdx+80]
	and rbp, r10
	xor r8, rbp
	xor r14, QWORD PTR [rdx+144]
	mov rbp, QWORD PTR [rdx+72]
	xor rbp, QWORD PTR [rdx+112]
	xor rbp, QWORD PTR [rdx+144]
	and rbp, r10
	xor r14, rbp
	and r14, r15
	xor r8, r14
	mov r14, rcx
	and r14, QWORD PTR [rdx+168]
	xor r9, r14
	mov r14, QWORD PTR [rdx+104]
	and r14, QWORD PTR [rdx+128]
	xor r14, QWORD PTR [rdx+72]
	mov rbp, QWORD PTR [rdx+88]
	xor rbp, QWORD PTR [rdx+152]
	and rbp, rcx
	xor rbp, r14
	and rbp, r10
	xor r9, rbp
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
	mov rbp, rax
	and rbp, 2097152
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 31
	and rbp, 2048
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 3
	and rbp, 2048
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 34
	and rbp, 8388610
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 6
	and rbp, 8388610
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 37
	and rbp, 8192
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 38
	and rbp, 67108864
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 9
	and rbp, 8192
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 40
	and rbp, 8
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 12
	and rbp, 16777224
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 43
	and rbp, 32768
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 44
	and rbp, 268435456
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 15
	and rbp, 32768
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 32
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 47
	and rbp, 262144
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 18
	and rbp, 67108896
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 50
	and rbp, 1073741824
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 21
	and rbp, 65536
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 52
	and rbp, 128
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 53
	and rbp, 1048576
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 268435584
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 1024
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 23
	and rbp, 2
	ror rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 27
	and rbp, 262144
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 59
	and rbp, 4194304
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 30
	and rbp, 1073742080
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 62
	and rbp, 4096
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 1048576
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 16777220
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 36
	and rbp, 1024
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 4
	and rbp, 16384
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 39
	and rbp, 4194305
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 7
	and rbp, 33554448
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 4096
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 43
	and rbp, 33554432
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 65536
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 45
	and rbp, 4
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 13
	and rbp, 134217792
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 48
	and rbp, 16384
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 49
	and rbp, 134217728
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 16
	and rbp, 131072
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 16
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 52
	and rbp, 131072
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 536871168
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 55
	and rbp, 536870912
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 22
	and rbp, 524288
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 57
	and rbp, 64
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 58
	and rbp, 524288
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 25
	and rbp, 512
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 1
	ror rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 61
	and rbp, 512
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 28
	and rbp, 2097153
	ror rbp, 33
	xor rbx, rbp
	bswap rbx
	mov rax, rbx
	mov rbx, QWORD PTR [rdx]
	mov rbp, QWORD PTR [rdx+8]
	mov r12, QWORD PTR [rdx+16]
	mov r13, QWORD PTR [rdx+24]
	mov r14, QWORD PTR [rdx+32]
	mov r15, QWORD PTR [rdx+40]
	mov rdi, QWORD PTR [rdx+48]
	mov QWORD PTR [rsi], rax
	ret
	.cfi_endproc
	.p2align 6
