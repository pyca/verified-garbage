// The functions of `src/triple_des.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_expand_key:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 520
	.cfi_def_cfa_offset 536
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov rax, QWORD PTR [rdi]
	bswap rax
	mov rbx, 0
	mov rbp, rax
	and rbp, 268435456
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 16909312
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 16
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 35
	and rbp, 2048
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 37
	and rbp, 262144
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 8454656
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 8
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 44
	and rbp, 1024
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 131072
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 47
	and rbp, 16777216
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 4227328
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 4
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 53
	and rbp, 512
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 54
	and rbp, 65536
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 8388608
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 28
	and rbp, 2113664
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 60
	and rbp, 2
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 61
	and rbp, 256
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 63
	and rbp, 32768
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 8
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 4194304
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 37
	and rbp, 1056832
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 4
	and rbp, 1
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 38
	and rbp, 134217728
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 6
	and rbp, 128
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 8
	and rbp, 16384
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 4
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 2097152
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 1073745952
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 47
	and rbp, 67633152
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 15
	and rbp, 64
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 17
	and rbp, 8192
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 1048576
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 55
	and rbp, 536870928
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 33818624
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 32
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 26
	and rbp, 4096
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 60
	and rbp, 1
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 28
	and rbp, 524288
	ror rbp, 33
	xor rbx, rbp
	mov r12, rbx
	shr r12, 28
	mov r13, rbx
	and r13, 268435455
	mov r14, 0
	mov r15, rdx
	add r15, 0
20:
	cmp r14, 2
	jb 21f
	cmp r14, 8
	je 23f
	cmp r14, 15
	je 25f
	mov rax, r12
	shr rax, 26
	ror r12, 62
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 26
	ror r13, 62
	xor r13, rax
	and r13, 268435455
	jmp 26f
25:
	mov rax, r12
	shr rax, 27
	ror r12, 63
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 27
	ror r13, 63
	xor r13, rax
	and r13, 268435455
26:
	jmp 24f
23:
	mov rax, r12
	shr rax, 27
	ror r12, 63
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 27
	ror r13, 63
	xor r13, rax
	and r13, 268435455
24:
	jmp 22f
21:
	mov rax, r12
	shr rax, 27
	ror r12, 63
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 27
	ror r13, 63
	xor r13, rax
	and r13, 268435455
22:
	mov rax, r12
	ror rax, 36
	xor rax, r13
	mov rbx, 0
	mov rbp, rax
	and rbp, 65536
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 31
	and rbp, 16384
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 2048
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 2
	and rbp, 134217728
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 256
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 3
	and rbp, 8
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 34
	and rbp, 8
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 4
	and rbp, 2097152
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 5
	and rbp, 32
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 8
	and rbp, 512
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 9
	and rbp, 131072
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 40
	and rbp, 2048
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 67117072
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 41
	and rbp, 32
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 11
	and rbp, 536870912
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 4
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 43
	and rbp, 5248
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 15
	and rbp, 128
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 18
	and rbp, 1107296260
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 2
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 21
	and rbp, 268435456
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 1
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 26
	and rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 30
	and rbp, 16777216
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 4194304
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 47
	and rbp, 262144
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 8704
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 54
	and rbp, 557056
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 8388864
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 32768
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 26
	and rbp, 65536
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 60
	and rbp, 4096
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 61
	and rbp, 17472
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 29
	and rbp, 80
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 63
	and rbp, 1048576
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 30
	and rbp, 1
	ror rbp, 33
	xor rbx, rbp
	mov QWORD PTR [r15], rbx
	add r15, 8
	add r14, 1
	cmp r14, 16
	jne 20b
	mov rax, QWORD PTR [rdi+8]
	bswap rax
	mov rbx, 0
	mov rbp, rax
	and rbp, 268435456
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 16909312
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 16
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 35
	and rbp, 2048
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 37
	and rbp, 262144
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 8454656
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 8
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 44
	and rbp, 1024
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 131072
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 47
	and rbp, 16777216
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 4227328
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 4
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 53
	and rbp, 512
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 54
	and rbp, 65536
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 8388608
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 28
	and rbp, 2113664
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 60
	and rbp, 2
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 61
	and rbp, 256
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 63
	and rbp, 32768
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 8
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 4194304
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 37
	and rbp, 1056832
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 4
	and rbp, 1
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 38
	and rbp, 134217728
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 6
	and rbp, 128
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 8
	and rbp, 16384
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 4
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 2097152
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 1073745952
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 47
	and rbp, 67633152
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 15
	and rbp, 64
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 17
	and rbp, 8192
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 1048576
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 55
	and rbp, 536870928
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 33818624
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 32
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 26
	and rbp, 4096
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 60
	and rbp, 1
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 28
	and rbp, 524288
	ror rbp, 33
	xor rbx, rbp
	mov r12, rbx
	shr r12, 28
	mov r13, rbx
	and r13, 268435455
	mov r14, 0
	mov r15, rdx
	add r15, 128
27:
	cmp r14, 2
	jb 28f
	cmp r14, 8
	je 210f
	cmp r14, 15
	je 212f
	mov rax, r12
	shr rax, 26
	ror r12, 62
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 26
	ror r13, 62
	xor r13, rax
	and r13, 268435455
	jmp 213f
212:
	mov rax, r12
	shr rax, 27
	ror r12, 63
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 27
	ror r13, 63
	xor r13, rax
	and r13, 268435455
213:
	jmp 211f
210:
	mov rax, r12
	shr rax, 27
	ror r12, 63
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 27
	ror r13, 63
	xor r13, rax
	and r13, 268435455
211:
	jmp 29f
28:
	mov rax, r12
	shr rax, 27
	ror r12, 63
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 27
	ror r13, 63
	xor r13, rax
	and r13, 268435455
29:
	mov rax, r12
	ror rax, 36
	xor rax, r13
	mov rbx, 0
	mov rbp, rax
	and rbp, 65536
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 31
	and rbp, 16384
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 2048
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 2
	and rbp, 134217728
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 256
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 3
	and rbp, 8
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 34
	and rbp, 8
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 4
	and rbp, 2097152
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 5
	and rbp, 32
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 8
	and rbp, 512
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 9
	and rbp, 131072
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 40
	and rbp, 2048
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 67117072
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 41
	and rbp, 32
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 11
	and rbp, 536870912
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 4
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 43
	and rbp, 5248
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 15
	and rbp, 128
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 18
	and rbp, 1107296260
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 2
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 21
	and rbp, 268435456
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 1
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 26
	and rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 30
	and rbp, 16777216
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 4194304
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 47
	and rbp, 262144
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 8704
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 54
	and rbp, 557056
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 8388864
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 32768
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 26
	and rbp, 65536
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 60
	and rbp, 4096
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 61
	and rbp, 17472
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 29
	and rbp, 80
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 63
	and rbp, 1048576
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 30
	and rbp, 1
	ror rbp, 33
	xor rbx, rbp
	mov QWORD PTR [r15], rbx
	add r15, 8
	add r14, 1
	cmp r14, 16
	jne 27b
	cmp rsi, 16
	je 214f
	mov rax, QWORD PTR [rdi+16]
	bswap rax
	mov rbx, 0
	mov rbp, rax
	and rbp, 268435456
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 16909312
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 16
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 35
	and rbp, 2048
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 37
	and rbp, 262144
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 8454656
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 8
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 44
	and rbp, 1024
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 131072
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 47
	and rbp, 16777216
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 4227328
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 4
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 53
	and rbp, 512
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 54
	and rbp, 65536
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 8388608
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 28
	and rbp, 2113664
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 60
	and rbp, 2
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 61
	and rbp, 256
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 63
	and rbp, 32768
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 8
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 4194304
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 37
	and rbp, 1056832
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 4
	and rbp, 1
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 38
	and rbp, 134217728
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 6
	and rbp, 128
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 8
	and rbp, 16384
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 4
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 2097152
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 1073745952
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 47
	and rbp, 67633152
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 15
	and rbp, 64
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 17
	and rbp, 8192
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 1048576
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 55
	and rbp, 536870928
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 33818624
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 32
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 26
	and rbp, 4096
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 60
	and rbp, 1
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 28
	and rbp, 524288
	ror rbp, 33
	xor rbx, rbp
	mov r12, rbx
	shr r12, 28
	mov r13, rbx
	and r13, 268435455
	mov r14, 0
	mov r15, rdx
	add r15, 256
216:
	cmp r14, 2
	jb 217f
	cmp r14, 8
	je 219f
	cmp r14, 15
	je 221f
	mov rax, r12
	shr rax, 26
	ror r12, 62
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 26
	ror r13, 62
	xor r13, rax
	and r13, 268435455
	jmp 222f
221:
	mov rax, r12
	shr rax, 27
	ror r12, 63
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 27
	ror r13, 63
	xor r13, rax
	and r13, 268435455
222:
	jmp 220f
219:
	mov rax, r12
	shr rax, 27
	ror r12, 63
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 27
	ror r13, 63
	xor r13, rax
	and r13, 268435455
220:
	jmp 218f
217:
	mov rax, r12
	shr rax, 27
	ror r12, 63
	xor r12, rax
	and r12, 268435455
	mov rax, r13
	shr rax, 27
	ror r13, 63
	xor r13, rax
	and r13, 268435455
218:
	mov rax, r12
	ror rax, 36
	xor rax, r13
	mov rbx, 0
	mov rbp, rax
	and rbp, 65536
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 31
	and rbp, 16384
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 1
	and rbp, 2048
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 2
	and rbp, 134217728
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 33
	and rbp, 256
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 3
	and rbp, 8
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 34
	and rbp, 8
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 4
	and rbp, 2097152
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 5
	and rbp, 32
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 8
	and rbp, 512
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 9
	and rbp, 131072
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 40
	and rbp, 2048
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 10
	and rbp, 67117072
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 41
	and rbp, 32
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 11
	and rbp, 536870912
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 42
	and rbp, 4
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 43
	and rbp, 5248
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 15
	and rbp, 128
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 18
	and rbp, 1107296260
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 51
	and rbp, 2
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 21
	and rbp, 268435456
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 1
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 26
	and rbp, 2
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 30
	and rbp, 16777216
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 46
	and rbp, 4194304
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 47
	and rbp, 262144
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 19
	and rbp, 8704
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 54
	and rbp, 557056
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 56
	and rbp, 8388864
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 24
	and rbp, 32768
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 26
	and rbp, 65536
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 60
	and rbp, 4096
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 61
	and rbp, 17472
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 29
	and rbp, 80
	ror rbp, 33
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 63
	and rbp, 1048576
	xor rbx, rbp
	mov rbp, rax
	ror rbp, 30
	and rbp, 1
	ror rbp, 33
	xor rbx, rbp
	mov QWORD PTR [r15], rbx
	add r15, 8
	add r14, 1
	cmp r14, 16
	jne 216b
	jmp 215f
214:
	mov rax, QWORD PTR [rdx]
	mov QWORD PTR [rdx+256], rax
	mov rax, QWORD PTR [rdx+8]
	mov QWORD PTR [rdx+264], rax
	mov rax, QWORD PTR [rdx+16]
	mov QWORD PTR [rdx+272], rax
	mov rax, QWORD PTR [rdx+24]
	mov QWORD PTR [rdx+280], rax
	mov rax, QWORD PTR [rdx+32]
	mov QWORD PTR [rdx+288], rax
	mov rax, QWORD PTR [rdx+40]
	mov QWORD PTR [rdx+296], rax
	mov rax, QWORD PTR [rdx+48]
	mov QWORD PTR [rdx+304], rax
	mov rax, QWORD PTR [rdx+56]
	mov QWORD PTR [rdx+312], rax
	mov rax, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+320], rax
	mov rax, QWORD PTR [rdx+72]
	mov QWORD PTR [rdx+328], rax
	mov rax, QWORD PTR [rdx+80]
	mov QWORD PTR [rdx+336], rax
	mov rax, QWORD PTR [rdx+88]
	mov QWORD PTR [rdx+344], rax
	mov rax, QWORD PTR [rdx+96]
	mov QWORD PTR [rdx+352], rax
	mov rax, QWORD PTR [rdx+104]
	mov QWORD PTR [rdx+360], rax
	mov rax, QWORD PTR [rdx+112]
	mov QWORD PTR [rdx+368], rax
	mov rax, QWORD PTR [rdx+120]
	mov QWORD PTR [rdx+376], rax
215:
	mov rbx, QWORD PTR [rcx]
	mov rbp, QWORD PTR [rcx+8]
	mov r12, QWORD PTR [rcx+16]
	mov r13, QWORD PTR [rcx+24]
	mov r14, QWORD PTR [rcx+32]
	mov r15, QWORD PTR [rcx+40]
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	add rsp, 520
	.cfi_def_cfa_offset 16
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 512
	.cfi_def_cfa_offset 536
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 512
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_triple_des_ecb_encrypt_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1032
	.cfi_def_cfa_offset 1048
	mov rcx, rsp
	add rcx, 8
	cmp rdx, 512
	jb 20f
	mov QWORD PTR [rcx+1016], rbx
	mov QWORD PTR [rcx+1008], r12
	mov QWORD PTR [rcx+1000], r13
21:
	call {vg_triple_des_transpose_512}
	mov r11, 3
22:
	cmp r11, 3
	je 23f
	cmp r11, 2
	je 25f
	mov r8, rdi
	add r8, 256
	mov r9, 8
	jmp 26f
25:
	mov r8, rdi
	add r8, 248
	mov r9, -8
26:
	jmp 24f
23:
	mov r8, rdi
	add r8, 0
	mov r9, 8
24:
	mov r10, 16
	mov r12, rsi
	add r12, 64
	mov r13, rsi
	call {vg_triple_des_rounds_512}
	jne 22b
	call {vg_triple_des_transpose_512}
	add rsi, 4096
	sub rdx, 512
	cmp rdx, 512
	jae 21b
	mov rbx, QWORD PTR [rcx+1016]
	mov r12, QWORD PTR [rcx+1008]
	mov r13, QWORD PTR [rcx+1000]
	vzeroupper
20:
	cmp rdx, 256
	jb 27f
	mov QWORD PTR [rcx+1016], rbx
	mov QWORD PTR [rcx+1008], r12
	mov QWORD PTR [rcx+1000], r13
28:
	call {vg_triple_des_transpose_256}
	mov rbx, -1
	vmovq xmm15, rbx
	vpbroadcastq ymm15, xmm15
	mov r11, 3
29:
	cmp r11, 3
	je 210f
	cmp r11, 2
	je 212f
	mov r8, rdi
	add r8, 256
	mov r9, 8
	jmp 213f
212:
	mov r8, rdi
	add r8, 248
	mov r9, -8
213:
	jmp 211f
210:
	mov r8, rdi
	add r8, 0
	mov r9, 8
211:
	mov r10, 16
	mov r12, rsi
	add r12, 32
	mov r13, rsi
	call {vg_triple_des_rounds_256}
	jne 29b
	call {vg_triple_des_transpose_256}
	add rsi, 2048
	sub rdx, 256
	cmp rdx, 256
	jae 28b
	mov rbx, QWORD PTR [rcx+1016]
	mov r12, QWORD PTR [rcx+1008]
	mov r13, QWORD PTR [rcx+1000]
	vzeroupper
27:
	call {vg_triple_des_ecb_encrypt_scratch}
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	add rsp, 1032
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1040
	.cfi_def_cfa_offset 1064
	movdqu XMMWORD PTR [rsp+16], xmm0
	add rsp, 1040
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_triple_des_ecb_encrypt_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1032
	.cfi_def_cfa_offset 1048
	mov rcx, rsp
	add rcx, 8
	cmp rdx, 256
	jb 20f
	mov QWORD PTR [rcx+1016], rbx
	mov QWORD PTR [rcx+1008], r12
	mov QWORD PTR [rcx+1000], r13
21:
	call {vg_triple_des_transpose_256}
	mov rbx, -1
	vmovq xmm15, rbx
	vpbroadcastq ymm15, xmm15
	mov r11, 3
22:
	cmp r11, 3
	je 23f
	cmp r11, 2
	je 25f
	mov r8, rdi
	add r8, 256
	mov r9, 8
	jmp 26f
25:
	mov r8, rdi
	add r8, 248
	mov r9, -8
26:
	jmp 24f
23:
	mov r8, rdi
	add r8, 0
	mov r9, 8
24:
	mov r10, 16
	mov r12, rsi
	add r12, 32
	mov r13, rsi
	call {vg_triple_des_rounds_256}
	jne 22b
	call {vg_triple_des_transpose_256}
	add rsi, 2048
	sub rdx, 256
	cmp rdx, 256
	jae 21b
	mov rbx, QWORD PTR [rcx+1016]
	mov r12, QWORD PTR [rcx+1008]
	mov r13, QWORD PTR [rcx+1000]
	vzeroupper
20:
	call {vg_triple_des_ecb_encrypt_scratch}
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	add rsp, 1032
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1040
	.cfi_def_cfa_offset 1064
	movdqu XMMWORD PTR [rsp+16], xmm0
	add rsp, 1040
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_triple_des_ecb_encrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1032
	.cfi_def_cfa_offset 1048
	mov rcx, rsp
	add rcx, 8
	call {vg_triple_des_ecb_encrypt_scratch}
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	add rsp, 1032
	.cfi_def_cfa_offset 16
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1040
	.cfi_def_cfa_offset 1064
	movdqu XMMWORD PTR [rsp+16], xmm0
	add rsp, 1040
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_triple_des_ecb_decrypt_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1032
	.cfi_def_cfa_offset 1048
	mov rcx, rsp
	add rcx, 8
	cmp rdx, 512
	jb 20f
	mov QWORD PTR [rcx+1016], rbx
	mov QWORD PTR [rcx+1008], r12
	mov QWORD PTR [rcx+1000], r13
21:
	call {vg_triple_des_transpose_512}
	mov r11, 3
22:
	cmp r11, 3
	je 23f
	cmp r11, 2
	je 25f
	mov r8, rdi
	add r8, 120
	mov r9, -8
	jmp 26f
25:
	mov r8, rdi
	add r8, 128
	mov r9, 8
26:
	jmp 24f
23:
	mov r8, rdi
	add r8, 376
	mov r9, -8
24:
	mov r10, 16
	mov r12, rsi
	add r12, 64
	mov r13, rsi
	call {vg_triple_des_rounds_512}
	jne 22b
	call {vg_triple_des_transpose_512}
	add rsi, 4096
	sub rdx, 512
	cmp rdx, 512
	jae 21b
	mov rbx, QWORD PTR [rcx+1016]
	mov r12, QWORD PTR [rcx+1008]
	mov r13, QWORD PTR [rcx+1000]
	vzeroupper
20:
	cmp rdx, 256
	jb 27f
	mov QWORD PTR [rcx+1016], rbx
	mov QWORD PTR [rcx+1008], r12
	mov QWORD PTR [rcx+1000], r13
28:
	call {vg_triple_des_transpose_256}
	mov rbx, -1
	vmovq xmm15, rbx
	vpbroadcastq ymm15, xmm15
	mov r11, 3
29:
	cmp r11, 3
	je 210f
	cmp r11, 2
	je 212f
	mov r8, rdi
	add r8, 120
	mov r9, -8
	jmp 213f
212:
	mov r8, rdi
	add r8, 128
	mov r9, 8
213:
	jmp 211f
210:
	mov r8, rdi
	add r8, 376
	mov r9, -8
211:
	mov r10, 16
	mov r12, rsi
	add r12, 32
	mov r13, rsi
	call {vg_triple_des_rounds_256}
	jne 29b
	call {vg_triple_des_transpose_256}
	add rsi, 2048
	sub rdx, 256
	cmp rdx, 256
	jae 28b
	mov rbx, QWORD PTR [rcx+1016]
	mov r12, QWORD PTR [rcx+1008]
	mov r13, QWORD PTR [rcx+1000]
	vzeroupper
27:
	call {vg_triple_des_ecb_decrypt_scratch}
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	add rsp, 1032
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1040
	.cfi_def_cfa_offset 1064
	movdqu XMMWORD PTR [rsp+16], xmm0
	add rsp, 1040
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_triple_des_ecb_decrypt_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1032
	.cfi_def_cfa_offset 1048
	mov rcx, rsp
	add rcx, 8
	cmp rdx, 256
	jb 20f
	mov QWORD PTR [rcx+1016], rbx
	mov QWORD PTR [rcx+1008], r12
	mov QWORD PTR [rcx+1000], r13
21:
	call {vg_triple_des_transpose_256}
	mov rbx, -1
	vmovq xmm15, rbx
	vpbroadcastq ymm15, xmm15
	mov r11, 3
22:
	cmp r11, 3
	je 23f
	cmp r11, 2
	je 25f
	mov r8, rdi
	add r8, 120
	mov r9, -8
	jmp 26f
25:
	mov r8, rdi
	add r8, 128
	mov r9, 8
26:
	jmp 24f
23:
	mov r8, rdi
	add r8, 376
	mov r9, -8
24:
	mov r10, 16
	mov r12, rsi
	add r12, 32
	mov r13, rsi
	call {vg_triple_des_rounds_256}
	jne 22b
	call {vg_triple_des_transpose_256}
	add rsi, 2048
	sub rdx, 256
	cmp rdx, 256
	jae 21b
	mov rbx, QWORD PTR [rcx+1016]
	mov r12, QWORD PTR [rcx+1008]
	mov r13, QWORD PTR [rcx+1000]
	vzeroupper
20:
	call {vg_triple_des_ecb_decrypt_scratch}
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	add rsp, 1032
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1040
	.cfi_def_cfa_offset 1064
	movdqu XMMWORD PTR [rsp+16], xmm0
	add rsp, 1040
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_triple_des_ecb_decrypt:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1032
	.cfi_def_cfa_offset 1048
	mov rcx, rsp
	add rcx, 8
	call {vg_triple_des_ecb_decrypt_scratch}
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	add rsp, 1032
	.cfi_def_cfa_offset 16
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1040
	.cfi_def_cfa_offset 1064
	movdqu XMMWORD PTR [rsp+16], xmm0
	add rsp, 1040
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
