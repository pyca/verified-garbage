// The functions of `src/internal/vg_keccak_f1600_bmi2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_f1600_bmi2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [rsi+392], rbx
	mov QWORD PTR [rsi+408], r12
	mov QWORD PTR [rsi+416], r13
	mov QWORD PTR [rsi+424], r14
	mov QWORD PTR [rsi+432], r15
	mov rax, 1
	mov QWORD PTR [rsi+200], rax
	mov rax, 32898
	mov QWORD PTR [rsi+208], rax
	movabs rax, -9223372036854742902
	mov QWORD PTR [rsi+216], rax
	movabs rax, -9223372034707259392
	mov QWORD PTR [rsi+224], rax
	mov rax, 32907
	mov QWORD PTR [rsi+232], rax
	movabs rax, 2147483649
	mov QWORD PTR [rsi+240], rax
	movabs rax, -9223372034707259263
	mov QWORD PTR [rsi+248], rax
	movabs rax, -9223372036854743031
	mov QWORD PTR [rsi+256], rax
	mov rax, 138
	mov QWORD PTR [rsi+264], rax
	mov rax, 136
	mov QWORD PTR [rsi+272], rax
	movabs rax, 2147516425
	mov QWORD PTR [rsi+280], rax
	movabs rax, 2147483658
	mov QWORD PTR [rsi+288], rax
	movabs rax, 2147516555
	mov QWORD PTR [rsi+296], rax
	movabs rax, -9223372036854775669
	mov QWORD PTR [rsi+304], rax
	movabs rax, -9223372036854742903
	mov QWORD PTR [rsi+312], rax
	movabs rax, -9223372036854743037
	mov QWORD PTR [rsi+320], rax
	movabs rax, -9223372036854743038
	mov QWORD PTR [rsi+328], rax
	movabs rax, -9223372036854775680
	mov QWORD PTR [rsi+336], rax
	mov rax, 32778
	mov QWORD PTR [rsi+344], rax
	movabs rax, -9223372034707292150
	mov QWORD PTR [rsi+352], rax
	movabs rax, -9223372034707259263
	mov QWORD PTR [rsi+360], rax
	movabs rax, -9223372036854742912
	mov QWORD PTR [rsi+368], rax
	movabs rax, 2147483649
	mov QWORD PTR [rsi+376], rax
	movabs rax, -9223372034707259384
	mov QWORD PTR [rsi+384], rax
	mov r14, -192
	mov rax, QWORD PTR [rdi]
	xor rax, QWORD PTR [rdi+40]
	xor rax, QWORD PTR [rdi+80]
	xor rax, QWORD PTR [rdi+120]
	xor rax, QWORD PTR [rdi+160]
	mov rbx, QWORD PTR [rdi+8]
	xor rbx, QWORD PTR [rdi+48]
	xor rbx, QWORD PTR [rdi+88]
	xor rbx, QWORD PTR [rdi+128]
	xor rbx, QWORD PTR [rdi+168]
	mov rcx, QWORD PTR [rdi+16]
	xor rcx, QWORD PTR [rdi+56]
	xor rcx, QWORD PTR [rdi+96]
	xor rcx, QWORD PTR [rdi+136]
	xor rcx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+24]
	xor rdx, QWORD PTR [rdi+64]
	xor rdx, QWORD PTR [rdi+104]
	xor rdx, QWORD PTR [rdi+144]
	xor rdx, QWORD PTR [rdi+184]
	mov r8, QWORD PTR [rdi+32]
	xor r8, QWORD PTR [rdi+72]
	xor r8, QWORD PTR [rdi+112]
	xor r8, QWORD PTR [rdi+152]
	xor r8, QWORD PTR [rdi+192]
20:
	rorx r9, rbx, 63
	rorx r10, rcx, 63
	xor r9, r8
	rorx r8, r8, 63
	rorx r11, rax, 63
	xor r8, rcx
	xor r10, rax
	rorx rax, rdx, 63
	xor rax, rbx
	mov rbx, r10
	xor rbx, QWORD PTR [rdi+48]
	mov rcx, rax
	xor rcx, QWORD PTR [rdi+96]
	mov r12, r9
	xor r12, QWORD PTR [rdi]
	xor r11, rdx
	rorx rcx, rcx, 21
	rorx rbx, rbx, 20
	mov rdx, r8
	xor rdx, QWORD PTR [rdi+144]
	andn r13, rbx, rcx
	mov r15, r11
	xor r15, QWORD PTR [rdi+192]
	xor r13, r12
	rorx r15, r15, 50
	xor r13, QWORD PTR [rsi+r14*1+392]
	rorx rdx, rdx, 43
	mov QWORD PTR [rdi], r13
	andn r13, rcx, rdx
	xor r13, rbx
	andn rbx, r12, rbx
	mov QWORD PTR [rdi+96], r13
	xor rbx, r15
	andn r13, rdx, r15
	andn r15, r15, r12
	mov r12, r9
	xor r12, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+144], rbx
	xor r15, rdx
	mov rdx, r8
	xor rdx, QWORD PTR [rdi+24]
	mov rbx, r11
	xor rbx, QWORD PTR [rdi+72]
	xor r13, rcx
	mov QWORD PTR [rdi+192], r13
	mov QWORD PTR [rdi+48], r15
	rorx r12, r12, 61
	mov r15, r10
	xor r15, QWORD PTR [rdi+128]
	rorx rdx, rdx, 36
	mov r13, rax
	xor r13, QWORD PTR [rdi+176]
	rorx rbx, rbx, 44
	rorx r15, r15, 19
	andn rcx, rbx, r12
	rorx r13, r13, 3
	xor rcx, rdx
	mov QWORD PTR [rdi+128], rcx
	andn rcx, r15, r13
	xor rcx, r12
	mov QWORD PTR [rdi+80], rcx
	andn rcx, rdx, rbx
	xor rcx, r13
	andn r12, r12, r15
	xor r12, rbx
	andn rdx, r13, rdx
	mov r13, r11
	xor r13, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+72], rcx
	mov rcx, r10
	xor rcx, QWORD PTR [rdi+8]
	xor rdx, r15
	mov QWORD PTR [rdi+24], r12
	mov r12, rax
	xor r12, QWORD PTR [rdi+56]
	rorx rcx, rcx, 63
	rorx r13, r13, 56
	mov r15, r8
	xor r15, QWORD PTR [rdi+104]
	rorx r12, r12, 58
	rorx r15, r15, 39
	mov QWORD PTR [rdi+176], rdx
	mov rdx, r9
	xor rdx, QWORD PTR [rdi+160]
	andn rbx, r12, r15
	xor rbx, rcx
	mov QWORD PTR [rdi+56], rbx
	andn rbx, r15, r13
	xor rbx, r12
	rorx rdx, rdx, 46
	mov QWORD PTR [rdi+152], rbx
	andn rbx, rdx, rcx
	xor rbx, r13
	andn r13, r13, rdx
	xor r13, r15
	mov r15, r11
	xor r15, QWORD PTR [rdi+32]
	andn r12, rcx, r12
	mov rcx, r10
	xor rcx, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+8], r13
	mov r13, rax
	xor r13, QWORD PTR [rdi+136]
	xor r12, rdx
	xor rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rdi+104], rbx
	mov rbx, r9
	xor rbx, QWORD PTR [rdi+40]
	xor r10, QWORD PTR [rdi+168]
	mov QWORD PTR [rdi+160], r12
	rorx rbx, rbx, 28
	rorx r15, r15, 37
	rorx rcx, rcx, 54
	andn r12, rbx, rcx
	mov rdx, r8
	xor rdx, QWORD PTR [rdi+184]
	xor r12, r15
	rorx r13, r13, 49
	xor r9, QWORD PTR [rdi+120]
	rorx r9, r9, 23
	mov QWORD PTR [rdi+184], r12
	rorx rdx, rdx, 8
	andn r12, rdx, r15
	andn r15, r15, rbx
	xor r8, QWORD PTR [rdi+64]
	xor r12, r13
	rorx r10, r10, 62
	rorx rax, rax, 2
	mov QWORD PTR [rdi+32], r12
	andn r12, r13, rdx
	andn r13, rcx, r13
	xor r11, QWORD PTR [rdi+112]
	xor r13, rbx
	xor r15, rdx
	mov QWORD PTR [rdi+88], r15
	rorx r8, r8, 9
	mov QWORD PTR [rdi+40], r13
	andn r13, r10, rax
	andn r15, r9, r10
	rorx r11, r11, 25
	andn rdx, r8, r11
	andn rbx, r11, r9
	xor r13, r9
	andn r9, rax, r8
	xor rbx, r8
	mov r8, rbx
	xor r8, QWORD PTR [rdi+96]
	xor r12, rcx
	mov QWORD PTR [rdi+136], r12
	xor r15, r11
	xor r9, r10
	xor rdx, rax
	mov QWORD PTR [rdi+16], r9
	mov rax, rdx
	xor rax, QWORD PTR [rdi]
	xor r8, QWORD PTR [rdi+24]
	mov r10, r15
	xor r10, QWORD PTR [rdi+192]
	xor rax, QWORD PTR [rdi+128]
	xor r8, QWORD PTR [rdi+152]
	xor r10, QWORD PTR [rdi+80]
	mov r11, r13
	xor r11, QWORD PTR [rdi+48]
	xor r8, QWORD PTR [rdi+40]
	xor rax, QWORD PTR [rdi+56]
	xor rax, QWORD PTR [rdi+184]
	xor r11, QWORD PTR [rdi+176]
	xor r10, QWORD PTR [rdi+8]
	xor r9, QWORD PTR [rdi+144]
	xor r10, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+120], r13
	xor r9, QWORD PTR [rdi+72]
	xor r11, QWORD PTR [rdi+104]
	xor r11, QWORD PTR [rdi+32]
	xor r9, QWORD PTR [rdi+160]
	rorx r13, rax, 63
	xor r9, QWORD PTR [rdi+88]
	rorx r12, r8, 63
	rorx rcx, r9, 63
	mov QWORD PTR [rdi+168], rbx
	rorx rbx, r11, 63
	xor r12, r9
	mov QWORD PTR [rdi+64], r15
	xor rcx, r10
	xor rbx, r8
	mov QWORD PTR [rdi+112], rdx
	xor r13, r11
	rorx r10, r10, 63
	mov r11, r12
	xor r11, QWORD PTR [rdi]
	mov rdx, rcx
	xor rdx, QWORD PTR [rdi+32]
	xor r10, rax
	mov rax, rbx
	xor rax, QWORD PTR [rdi+8]
	rorx rax, rax, 21
	mov r8, r13
	xor r8, QWORD PTR [rdi+16]
	mov r15, r10
	xor r15, QWORD PTR [rdi+24]
	rorx r15, r15, 20
	andn r9, r15, rax
	xor r9, r11
	xor r9, QWORD PTR [rsi+r14*1+400]
	mov QWORD PTR [rdi], r9
	rorx rdx, rdx, 43
	rorx r8, r8, 50
	andn r9, rax, rdx
	xor r9, r15
	mov QWORD PTR [rdi+8], r9
	andn r15, r11, r15
	andn r9, rdx, r8
	xor r9, rax
	andn r11, r8, r11
	xor r15, r8
	mov r8, rcx
	xor r8, QWORD PTR [rdi+48]
	rorx r8, r8, 36
	mov rax, rbx
	xor rax, QWORD PTR [rdi+64]
	xor r11, rdx
	mov rdx, r10
	xor rdx, QWORD PTR [rdi+40]
	mov QWORD PTR [rdi+24], r11
	mov QWORD PTR [rdi+32], r15
	mov r15, r13
	xor r15, QWORD PTR [rdi+72]
	rorx rdx, rdx, 19
	mov QWORD PTR [rdi+16], r9
	rorx r15, r15, 44
	rorx rax, rax, 3
	mov r9, r12
	xor r9, QWORD PTR [rdi+56]
	rorx r9, r9, 61
	andn r11, r15, r9
	xor r11, r8
	mov QWORD PTR [rdi+40], r11
	andn r11, r9, rdx
	xor r11, r15
	andn r15, r8, r15
	andn r8, rax, r8
	mov QWORD PTR [rdi+48], r11
	mov r11, r10
	xor r11, QWORD PTR [rdi+96]
	rorx r11, r11, 63
	xor r8, rdx
	mov QWORD PTR [rdi+64], r8
	mov r8, rcx
	xor r8, QWORD PTR [rdi+104]
	andn rdx, rdx, rax
	xor r15, rax
	mov rax, rbx
	xor rax, QWORD PTR [rdi+80]
	xor rdx, r9
	rorx rax, rax, 58
	mov QWORD PTR [rdi+56], rdx
	mov rdx, r13
	xor rdx, QWORD PTR [rdi+88]
	rorx rdx, rdx, 56
	rorx r8, r8, 39
	andn r9, rax, r8
	mov QWORD PTR [rdi+72], r15
	mov r15, r12
	xor r15, QWORD PTR [rdi+112]
	xor r9, r11
	mov QWORD PTR [rdi+80], r9
	rorx r15, r15, 46
	andn r9, r8, rdx
	xor r9, rax
	andn rax, r11, rax
	andn r11, r15, r11
	mov QWORD PTR [rdi+88], r9
	xor r11, rdx
	mov QWORD PTR [rdi+104], r11
	mov r11, r13
	xor r11, QWORD PTR [rdi+144]
	andn rdx, rdx, r15
	mov r9, rbx
	xor r9, QWORD PTR [rdi+192]
	xor rax, r15
	mov r15, r10
	xor r15, QWORD PTR [rdi+152]
	xor rbx, QWORD PTR [rdi+136]
	xor r10, QWORD PTR [rdi+168]
	xor rdx, r8
	rorx r11, r11, 37
	rorx r15, r15, 54
	rorx r10, r10, 62
	mov QWORD PTR [rdi+96], rdx
	mov rdx, r12
	xor rdx, QWORD PTR [rdi+128]
	rorx rdx, rdx, 28
	mov QWORD PTR [rdi+112], rax
	mov rax, rcx
	xor rax, QWORD PTR [rdi+120]
	andn r8, rdx, r15
	rorx rbx, rbx, 49
	xor r8, r11
	mov QWORD PTR [rdi+120], r8
	andn r8, r15, rbx
	xor r8, rdx
	rorx rax, rax, 8
	andn rdx, r11, rdx
	andn r11, rax, r11
	xor r11, rbx
	mov QWORD PTR [rdi+144], r11
	xor r13, QWORD PTR [rdi+160]
	xor rcx, QWORD PTR [rdi+176]
	xor rdx, rax
	andn rax, rbx, rax
	xor rax, r15
	rorx rcx, rcx, 9
	mov QWORD PTR [rdi+152], rdx
	mov QWORD PTR [rdi+136], rax
	rorx r13, r13, 25
	andn rax, rcx, r13
	rorx r9, r9, 2
	xor r12, QWORD PTR [rdi+184]
	rorx r12, r12, 23
	andn rdx, r9, rcx
	xor rax, r9
	andn r15, r13, r12
	mov QWORD PTR [rdi+128], r8
	andn r8, r12, r10
	xor r8, r13
	xor rdx, r10
	mov QWORD PTR [rdi+176], r8
	andn r10, r10, r9
	mov QWORD PTR [rdi+160], rax
	xor r10, r12
	xor rax, QWORD PTR [rdi]
	mov QWORD PTR [rdi+192], rdx
	mov QWORD PTR [rdi+184], r10
	xor rax, QWORD PTR [rdi+40]
	xor r15, rcx
	mov rcx, r15
	xor rcx, QWORD PTR [rdi+8]
	xor rax, QWORD PTR [rdi+80]
	xor rax, QWORD PTR [rdi+120]
	xor rcx, QWORD PTR [rdi+48]
	xor r8, QWORD PTR [rdi+16]
	mov QWORD PTR [rdi+168], r15
	xor r8, QWORD PTR [rdi+56]
	xor r10, QWORD PTR [rdi+24]
	xor rdx, QWORD PTR [rdi+32]
	xor r10, QWORD PTR [rdi+64]
	xor rcx, QWORD PTR [rdi+88]
	xor rcx, QWORD PTR [rdi+128]
	xor r10, QWORD PTR [rdi+104]
	xor rdx, QWORD PTR [rdi+72]
	xor r8, QWORD PTR [rdi+96]
	xor rdx, QWORD PTR [rdi+112]
	xor r8, QWORD PTR [rdi+136]
	xor rdx, QWORD PTR [rdi+152]
	xor r10, QWORD PTR [rdi+144]
	mov rbx, rcx
	mov rcx, r8
	mov r8, rdx
	mov rdx, r10
	add r14, 16
	jne 20b
	mov rbx, QWORD PTR [rsi+392]
	mov r12, QWORD PTR [rsi+408]
	mov r13, QWORD PTR [rsi+416]
	mov r14, QWORD PTR [rsi+424]
	mov r15, QWORD PTR [rsi+432]
	ret
	.cfi_endproc
	.p2align 6
