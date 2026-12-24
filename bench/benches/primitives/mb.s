.globl k_cur
.p2align 6
k_cur:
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
	mov rax, QWORD PTR [rdi+8]
	xor rax, -1
	mov QWORD PTR [rdi+8], rax
	mov rax, QWORD PTR [rdi+16]
	xor rax, -1
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [rdi+64]
	xor rax, -1
	mov QWORD PTR [rdi+64], rax
	mov rax, QWORD PTR [rdi+96]
	xor rax, -1
	mov QWORD PTR [rdi+96], rax
	mov rax, QWORD PTR [rdi+136]
	xor rax, -1
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rdi+160]
	xor rax, -1
	mov QWORD PTR [rdi+160], rax
	mov rbx, QWORD PTR [rdi+168]
	mov rcx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+184]
	mov r15, QWORD PTR [rdi+192]
20:
	mov r8, QWORD PTR [rdi]
	mov r9, QWORD PTR [rdi+48]
	mov r10, QWORD PTR [rdi+96]
	mov r11, QWORD PTR [rdi+144]
	xor rcx, QWORD PTR [rdi+16]
	xor rdx, QWORD PTR [rdi+24]
	xor rax, r8
	xor rbx, QWORD PTR [rdi+8]
	xor rcx, QWORD PTR [rdi+56]
	xor rax, QWORD PTR [rdi+40]
	mov r12, r15
	xor r15, QWORD PTR [rdi+32]
	xor rcx, r10
	xor rax, QWORD PTR [rdi+80]
	xor rdx, QWORD PTR [rdi+64]
	xor rbx, r9
	xor r15, QWORD PTR [rdi+72]
	xor rcx, QWORD PTR [rdi+136]
	xor rax, QWORD PTR [rdi+120]
	xor rdx, QWORD PTR [rdi+104]
	xor rbx, QWORD PTR [rdi+88]
	xor r15, QWORD PTR [rdi+112]
	mov r13, rcx
	ror rcx, 63
	xor rcx, rax
	xor rdx, r11
	ror rax, 63
	xor rax, rdx
	xor rbx, QWORD PTR [rdi+128]
	ror rdx, 63
	xor rdx, rbx
	xor r15, QWORD PTR [rdi+152]
	ror rbx, 63
	xor rbx, r15
	ror r15, 63
	xor r15, r13
	mov QWORD PTR [rsi+192], r15
	xor r9, rcx
	xor r10, rdx
	ror r9, 20
	xor r11, r15
	xor r12, rax
	ror r10, 21
	xor r8, rbx
	mov r13, r9
	ror r11, 43
	or r9, r10
	xor r9, r8
	ror r12, 50
	xor r9, QWORD PTR [rsi+r14*1+392]
	mov r15, r12
	and r12, r11
	mov QWORD PTR [rsi], r9
	xor r12, r10
	xor r10, -1
	mov QWORD PTR [rsi+16], r12
	or r10, r11
	mov r12, QWORD PTR [rdi+176]
	xor r10, r13
	mov QWORD PTR [rsi+8], r10
	and r13, r8
	mov r9, QWORD PTR [rdi+72]
	xor r13, r15
	mov r10, QWORD PTR [rdi+80]
	mov QWORD PTR [rsi+32], r13
	or r15, r8
	mov r8, QWORD PTR [rdi+24]
	xor r15, r11
	mov r11, QWORD PTR [rdi+128]
	mov QWORD PTR [rsi+24], r15
	xor r8, QWORD PTR [rsi+192]
	xor r12, rdx
	ror r8, 36
	xor r11, rcx
	xor r9, rax
	ror r12, 3
	ror r11, 19
	xor r10, rbx
	ror r9, 44
	mov r13, r8
	or r8, r12
	ror r10, 61
	xor r8, r11
	mov QWORD PTR [rsi+64], r8
	mov r15, r9
	and r9, r13
	mov r8, QWORD PTR [rdi+8]
	xor r9, r12
	xor r12, -1
	mov QWORD PTR [rsi+72], r9
	or r12, r11
	mov r9, QWORD PTR [rdi+56]
	xor r12, r10
	mov QWORD PTR [rsi+56], r12
	and r11, r10
	mov r12, QWORD PTR [rdi+160]
	xor r11, r15
	mov QWORD PTR [rsi+48], r11
	or r15, r10
	mov r10, QWORD PTR [rdi+104]
	xor r15, r13
	mov r11, QWORD PTR [rdi+152]
	mov QWORD PTR [rsi+40], r15
	xor r10, QWORD PTR [rsi+192]
	xor r11, rax
	ror r10, 39
	xor r9, rdx
	ror r11, 56
	xor r12, rbx
	ror r9, 58
	xor r8, rcx
	ror r12, 46
	mov r13, r10
	and r10, r11
	ror r8, 63
	xor r11, -1
	xor r10, r9
	mov QWORD PTR [rsi+88], r10
	mov r15, r12
	and r12, r11
	mov r10, QWORD PTR [rdi+88]
	xor r12, r13
	mov QWORD PTR [rsi+96], r12
	or r13, r9
	mov r12, QWORD PTR [rdi+184]
	xor r13, r8
	mov QWORD PTR [rsi+80], r13
	and r9, r8
	xor r9, r15
	mov QWORD PTR [rsi+112], r9
	or r15, r8
	mov r9, QWORD PTR [rdi+40]
	xor r15, r11
	mov r11, QWORD PTR [rdi+136]
	mov QWORD PTR [rsi+104], r15
	mov r8, QWORD PTR [rdi+32]
	xor r10, rcx
	xor r11, rdx
	ror r10, 54
	xor r9, rbx
	ror r11, 49
	xor r12, QWORD PTR [rsi+192]
	ror r9, 28
	xor r8, rax
	ror r12, 8
	mov r13, r10
	or r10, r11
	ror r8, 37
	xor r11, -1
	xor r10, r9
	mov QWORD PTR [rsi+128], r10
	mov r15, r12
	or r12, r11
	xor r12, r13
	mov QWORD PTR [rsi+136], r12
	and r13, r9
	xor r13, r8
	mov QWORD PTR [rsi+120], r13
	or r9, r8
	xor r9, r15
	mov QWORD PTR [rsi+152], r9
	and r8, r15
	xor r8, r11
	mov QWORD PTR [rsi+144], r8
	xor rdx, QWORD PTR [rdi+16]
	mov r8, QWORD PTR [rsi+192]
	xor r8, QWORD PTR [rdi+64]
	ror rdx, 2
	xor rcx, QWORD PTR [rdi+168]
	ror r8, 9
	xor rax, QWORD PTR [rdi+112]
	ror rcx, 62
	xor rbx, QWORD PTR [rdi+120]
	ror rax, 25
	ror rbx, 23
	mov r13, rdx
	and rdx, r8
	xor r8, -1
	xor rdx, rcx
	mov QWORD PTR [rsi+192], rdx
	mov r15, rax
	and rax, r8
	xor rax, r13
	mov QWORD PTR [rsi+160], rax
	or r13, rcx
	xor r13, rbx
	mov QWORD PTR [rsi+184], r13
	and rcx, rbx
	xor rcx, r15
	mov QWORD PTR [rsi+176], rcx
	or rbx, r15
	xor rbx, r8
	mov QWORD PTR [rsi+168], rbx
	mov r15, rdx
	mov rdx, r13
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+48]
	mov r10, QWORD PTR [rsi+96]
	mov r11, QWORD PTR [rsi+144]
	xor rcx, QWORD PTR [rsi+16]
	xor rdx, QWORD PTR [rsi+24]
	xor rax, r8
	xor rbx, QWORD PTR [rsi+8]
	xor rcx, QWORD PTR [rsi+56]
	xor rax, QWORD PTR [rsi+40]
	mov r12, r15
	xor r15, QWORD PTR [rsi+32]
	xor rcx, r10
	xor rax, QWORD PTR [rsi+80]
	xor rdx, QWORD PTR [rsi+64]
	xor rbx, r9
	xor r15, QWORD PTR [rsi+72]
	xor rcx, QWORD PTR [rsi+136]
	xor rax, QWORD PTR [rsi+120]
	xor rdx, QWORD PTR [rsi+104]
	xor rbx, QWORD PTR [rsi+88]
	xor r15, QWORD PTR [rsi+112]
	mov r13, rcx
	ror rcx, 63
	xor rcx, rax
	xor rdx, r11
	ror rax, 63
	xor rax, rdx
	xor rbx, QWORD PTR [rsi+128]
	ror rdx, 63
	xor rdx, rbx
	xor r15, QWORD PTR [rsi+152]
	ror rbx, 63
	xor rbx, r15
	ror r15, 63
	xor r15, r13
	mov QWORD PTR [rdi+192], r15
	xor r9, rcx
	xor r10, rdx
	ror r9, 20
	xor r11, r15
	xor r12, rax
	ror r10, 21
	xor r8, rbx
	mov r13, r9
	ror r11, 43
	or r9, r10
	xor r9, r8
	ror r12, 50
	xor r9, QWORD PTR [rsi+r14*1+400]
	mov r15, r12
	and r12, r11
	mov QWORD PTR [rdi], r9
	xor r12, r10
	xor r10, -1
	mov QWORD PTR [rdi+16], r12
	or r10, r11
	mov r12, QWORD PTR [rsi+176]
	xor r10, r13
	mov QWORD PTR [rdi+8], r10
	and r13, r8
	mov r9, QWORD PTR [rsi+72]
	xor r13, r15
	mov r10, QWORD PTR [rsi+80]
	mov QWORD PTR [rdi+32], r13
	or r15, r8
	mov r8, QWORD PTR [rsi+24]
	xor r15, r11
	mov r11, QWORD PTR [rsi+128]
	mov QWORD PTR [rdi+24], r15
	xor r8, QWORD PTR [rdi+192]
	xor r12, rdx
	ror r8, 36
	xor r11, rcx
	xor r9, rax
	ror r12, 3
	ror r11, 19
	xor r10, rbx
	ror r9, 44
	mov r13, r8
	or r8, r12
	ror r10, 61
	xor r8, r11
	mov QWORD PTR [rdi+64], r8
	mov r15, r9
	and r9, r13
	mov r8, QWORD PTR [rsi+8]
	xor r9, r12
	xor r12, -1
	mov QWORD PTR [rdi+72], r9
	or r12, r11
	mov r9, QWORD PTR [rsi+56]
	xor r12, r10
	mov QWORD PTR [rdi+56], r12
	and r11, r10
	mov r12, QWORD PTR [rsi+160]
	xor r11, r15
	mov QWORD PTR [rdi+48], r11
	or r15, r10
	mov r10, QWORD PTR [rsi+104]
	xor r15, r13
	mov r11, QWORD PTR [rsi+152]
	mov QWORD PTR [rdi+40], r15
	xor r10, QWORD PTR [rdi+192]
	xor r11, rax
	ror r10, 39
	xor r9, rdx
	ror r11, 56
	xor r12, rbx
	ror r9, 58
	xor r8, rcx
	ror r12, 46
	mov r13, r10
	and r10, r11
	ror r8, 63
	xor r11, -1
	xor r10, r9
	mov QWORD PTR [rdi+88], r10
	mov r15, r12
	and r12, r11
	mov r10, QWORD PTR [rsi+88]
	xor r12, r13
	mov QWORD PTR [rdi+96], r12
	or r13, r9
	mov r12, QWORD PTR [rsi+184]
	xor r13, r8
	mov QWORD PTR [rdi+80], r13
	and r9, r8
	xor r9, r15
	mov QWORD PTR [rdi+112], r9
	or r15, r8
	mov r9, QWORD PTR [rsi+40]
	xor r15, r11
	mov r11, QWORD PTR [rsi+136]
	mov QWORD PTR [rdi+104], r15
	mov r8, QWORD PTR [rsi+32]
	xor r10, rcx
	xor r11, rdx
	ror r10, 54
	xor r9, rbx
	ror r11, 49
	xor r12, QWORD PTR [rdi+192]
	ror r9, 28
	xor r8, rax
	ror r12, 8
	mov r13, r10
	or r10, r11
	ror r8, 37
	xor r11, -1
	xor r10, r9
	mov QWORD PTR [rdi+128], r10
	mov r15, r12
	or r12, r11
	xor r12, r13
	mov QWORD PTR [rdi+136], r12
	and r13, r9
	xor r13, r8
	mov QWORD PTR [rdi+120], r13
	or r9, r8
	xor r9, r15
	mov QWORD PTR [rdi+152], r9
	and r8, r15
	xor r8, r11
	mov QWORD PTR [rdi+144], r8
	xor rdx, QWORD PTR [rsi+16]
	mov r8, QWORD PTR [rdi+192]
	xor r8, QWORD PTR [rsi+64]
	ror rdx, 2
	xor rcx, QWORD PTR [rsi+168]
	ror r8, 9
	xor rax, QWORD PTR [rsi+112]
	ror rcx, 62
	xor rbx, QWORD PTR [rsi+120]
	ror rax, 25
	ror rbx, 23
	mov r13, rdx
	and rdx, r8
	xor r8, -1
	xor rdx, rcx
	mov QWORD PTR [rdi+192], rdx
	mov r15, rax
	and rax, r8
	xor rax, r13
	mov QWORD PTR [rdi+160], rax
	or r13, rcx
	xor r13, rbx
	mov QWORD PTR [rdi+184], r13
	and rcx, rbx
	xor rcx, r15
	mov QWORD PTR [rdi+176], rcx
	or rbx, r15
	xor rbx, r8
	mov QWORD PTR [rdi+168], rbx
	mov r15, rdx
	mov rdx, r13
	add r14, 16
	jne 20b
	mov rax, QWORD PTR [rdi+8]
	xor rax, -1
	mov QWORD PTR [rdi+8], rax
	mov rax, QWORD PTR [rdi+16]
	xor rax, -1
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [rdi+64]
	xor rax, -1
	mov QWORD PTR [rdi+64], rax
	mov rax, QWORD PTR [rdi+96]
	xor rax, -1
	mov QWORD PTR [rdi+96], rax
	mov rax, QWORD PTR [rdi+136]
	xor rax, -1
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rdi+160]
	xor rax, -1
	mov QWORD PTR [rdi+160], rax
	mov rbx, QWORD PTR [rsi+392]
	mov r12, QWORD PTR [rsi+408]
	mov r13, QWORD PTR [rsi+416]
	mov r14, QWORD PTR [rsi+424]
	mov r15, QWORD PTR [rsi+432]
	ret
	.p2align 6

.globl k_bmi
.p2align 6
k_bmi:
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
mov rax, [rdi+160]
mov rbx, [rdi+168]
mov rcx, [rdi+176]
mov rdx, [rdi+184]
mov r15, [rdi+192]
.p2align 5
20:
xor rax, [rdi+0]
xor rbx, [rdi+8]
xor rcx, [rdi+16]
xor rdx, [rdi+24]
xor r15, [rdi+32]
xor rax, [rdi+40]
xor rcx, [rdi+56]
xor rbx, [rdi+48]
xor r15, [rdi+72]
xor rdx, [rdi+64]
xor rax, [rdi+80]
xor r15, [rdi+112]
xor rbx, [rdi+88]
xor rcx, [rdi+96]
xor rdx, [rdi+104]
xor rax, [rdi+120]
xor rcx, [rdi+136]
xor rdx, [rdi+144]
xor rbx, [rdi+128]
xor r15, [rdi+152]
rorx r13, rcx, 63
rorx r8, r15, 63
rorx r9, rbx, 63
rorx r11, rax, 63
rorx r10, rdx, 63
xor rax, r13
xor rdx, r11
xor r15, r9
xor rbx, r10
xor rcx, r8
mov r8, [rdi+0]
mov r11, [rdi+144]
xor r8, r15
mov r10, [rdi+96]
mov r9, [rdi+48]
xor r9, rax
rorx r9, r9, 20
xor r10, rbx
rorx r10, r10, 21
xor r11, rcx
mov r12, [rdi+192]
xor r12, rdx
andn r13, r9, r10
rorx r11, r11, 43
xor r13, r8
xor r13, [rsi+r14+392]
mov [rsi+0], r13
andn r13, r10, r11
rorx r12, r12, 50
xor r13, r9
mov [rsi+8], r13
andn r13, r11, r12
xor r13, r10
mov [rsi+16], r13
andn r13, r12, r8
xor r13, r11
mov [rsi+24], r13
mov r10, [rdi+80]
andn r13, r8, r9
mov r9, [rdi+72]
xor r13, r12
mov [rsi+32], r13
mov r8, [rdi+24]
mov r11, [rdi+128]
xor r8, rcx
xor r11, rax
xor r9, rdx
xor r10, r15
rorx r10, r10, 61
mov r12, [rdi+176]
rorx r9, r9, 44
xor r12, rbx
rorx r8, r8, 36
rorx r11, r11, 19
andn r13, r9, r10
rorx r12, r12, 3
xor r13, r8
mov [rsi+40], r13
andn r13, r10, r11
xor r13, r9
mov [rsi+48], r13
andn r13, r11, r12
xor r13, r10
mov [rsi+56], r13
andn r13, r12, r8
xor r13, r11
mov [rsi+64], r13
mov r11, [rdi+152]
andn r13, r8, r9
mov r10, [rdi+104]
xor r13, r12
mov [rsi+72], r13
mov r8, [rdi+8]
xor r8, rax
mov r9, [rdi+56]
rorx r8, r8, 63
xor r9, rbx
rorx r9, r9, 58
xor r10, rcx
xor r11, rdx
rorx r11, r11, 56
rorx r10, r10, 39
mov r12, [rdi+160]
xor r12, r15
rorx r12, r12, 46
andn r13, r9, r10
xor r13, r8
mov [rsi+80], r13
andn r13, r10, r11
xor r13, r9
mov [rsi+88], r13
andn r13, r11, r12
xor r13, r10
mov [rsi+96], r13
andn r13, r12, r8
xor r13, r11
mov [rsi+104], r13
andn r13, r8, r9
xor r13, r12
mov r8, [rdi+32]
xor r8, rdx
rorx r8, r8, 37
mov r9, [rdi+40]
mov r12, [rdi+184]
xor r9, r15
mov r11, [rdi+136]
mov r10, [rdi+88]
xor r10, rax
mov [rsi+112], r13
rorx r9, r9, 28
rorx r10, r10, 54
andn r13, r9, r10
xor rax, [rdi+168]
xor r11, rbx
rorx r11, r11, 49
xor r12, rcx
rorx r12, r12, 8
xor r13, r8
mov [rsi+120], r13
andn r13, r10, r11
xor r13, r9
xor rcx, [rdi+64]
mov [rsi+128], r13
andn r13, r11, r12
xor r15, [rdi+120]
xor r13, r10
mov [rsi+136], r13
andn r13, r12, r8
xor r13, r11
xor rbx, [rdi+16]
mov [rsi+144], r13
andn r13, r8, r9
rorx rbx, rbx, 2
rorx rcx, rcx, 9
xor rdx, [rdi+112]
rorx rdx, rdx, 25
rorx rax, rax, 62
rorx r15, r15, 23
andn r8, rcx, rdx
andn r9, rdx, r15
xor r8, rbx
andn r11, rax, rbx
xor r9, rcx
xor r13, r12
andn r10, r15, rax
xor r10, rdx
mov [rsi+176], r10
xor r11, r15
mov [rsi+184], r11
andn r12, rbx, rcx
xor r12, rax
mov rdx, r11
mov [rsi+192], r12
mov rax, r8
mov [rsi+152], r13
mov r15, r12
mov [rsi+160], r8
mov rcx, r10
mov rbx, r9
mov [rsi+168], r9
xor rax, [rsi+0]
xor rbx, [rsi+8]
xor rcx, [rsi+16]
xor rdx, [rsi+24]
xor r15, [rsi+32]
xor rax, [rsi+40]
xor rcx, [rsi+56]
xor rbx, [rsi+48]
xor r15, [rsi+72]
xor rdx, [rsi+64]
xor rax, [rsi+80]
xor r15, [rsi+112]
xor rbx, [rsi+88]
xor rcx, [rsi+96]
xor rdx, [rsi+104]
xor rax, [rsi+120]
xor rcx, [rsi+136]
xor rdx, [rsi+144]
xor rbx, [rsi+128]
xor r15, [rsi+152]
rorx r13, rcx, 63
rorx r8, r15, 63
rorx r9, rbx, 63
rorx r11, rax, 63
rorx r10, rdx, 63
xor rax, r13
xor rdx, r11
xor r15, r9
xor rbx, r10
xor rcx, r8
mov r8, [rsi+0]
mov r11, [rsi+144]
xor r8, r15
mov r10, [rsi+96]
mov r9, [rsi+48]
xor r9, rax
rorx r9, r9, 20
xor r10, rbx
rorx r10, r10, 21
xor r11, rcx
mov r12, [rsi+192]
xor r12, rdx
andn r13, r9, r10
rorx r11, r11, 43
xor r13, r8
xor r13, [rsi+r14+400]
mov [rdi+0], r13
andn r13, r10, r11
rorx r12, r12, 50
xor r13, r9
mov [rdi+8], r13
andn r13, r11, r12
xor r13, r10
mov [rdi+16], r13
andn r13, r12, r8
xor r13, r11
mov [rdi+24], r13
mov r10, [rsi+80]
andn r13, r8, r9
mov r9, [rsi+72]
xor r13, r12
mov [rdi+32], r13
mov r8, [rsi+24]
mov r11, [rsi+128]
xor r8, rcx
xor r11, rax
xor r9, rdx
xor r10, r15
rorx r10, r10, 61
mov r12, [rsi+176]
rorx r9, r9, 44
xor r12, rbx
rorx r8, r8, 36
rorx r11, r11, 19
andn r13, r9, r10
rorx r12, r12, 3
xor r13, r8
mov [rdi+40], r13
andn r13, r10, r11
xor r13, r9
mov [rdi+48], r13
andn r13, r11, r12
xor r13, r10
mov [rdi+56], r13
andn r13, r12, r8
xor r13, r11
mov [rdi+64], r13
mov r11, [rsi+152]
andn r13, r8, r9
mov r10, [rsi+104]
xor r13, r12
mov [rdi+72], r13
mov r8, [rsi+8]
xor r8, rax
mov r9, [rsi+56]
rorx r8, r8, 63
xor r9, rbx
rorx r9, r9, 58
xor r10, rcx
xor r11, rdx
rorx r11, r11, 56
rorx r10, r10, 39
mov r12, [rsi+160]
xor r12, r15
rorx r12, r12, 46
andn r13, r9, r10
xor r13, r8
mov [rdi+80], r13
andn r13, r10, r11
xor r13, r9
mov [rdi+88], r13
andn r13, r11, r12
xor r13, r10
mov [rdi+96], r13
andn r13, r12, r8
xor r13, r11
mov [rdi+104], r13
andn r13, r8, r9
xor r13, r12
mov r8, [rsi+32]
xor r8, rdx
rorx r8, r8, 37
mov r9, [rsi+40]
mov r12, [rsi+184]
xor r9, r15
mov r11, [rsi+136]
mov r10, [rsi+88]
xor r10, rax
mov [rdi+112], r13
rorx r9, r9, 28
rorx r10, r10, 54
andn r13, r9, r10
xor rax, [rsi+168]
xor r11, rbx
rorx r11, r11, 49
xor r12, rcx
rorx r12, r12, 8
xor r13, r8
mov [rdi+120], r13
andn r13, r10, r11
xor r13, r9
xor rcx, [rsi+64]
mov [rdi+128], r13
andn r13, r11, r12
xor r15, [rsi+120]
xor r13, r10
mov [rdi+136], r13
andn r13, r12, r8
xor r13, r11
xor rbx, [rsi+16]
mov [rdi+144], r13
andn r13, r8, r9
rorx rbx, rbx, 2
rorx rcx, rcx, 9
xor rdx, [rsi+112]
rorx rdx, rdx, 25
rorx rax, rax, 62
rorx r15, r15, 23
andn r8, rcx, rdx
andn r9, rdx, r15
xor r8, rbx
andn r11, rax, rbx
xor r9, rcx
xor r13, r12
andn r10, r15, rax
xor r10, rdx
mov [rdi+176], r10
xor r11, r15
mov [rdi+184], r11
andn r12, rbx, rcx
xor r12, rax
mov rdx, r11
mov [rdi+192], r12
mov rax, r8
mov [rdi+152], r13
mov r15, r12
mov [rdi+160], r8
mov rcx, r10
mov rbx, r9
mov [rdi+168], r9
add r14, 16
jne 20b
mov rbx, [rsi+392]
mov r12, [rsi+408]
mov r13, [rsi+416]
mov r14, [rsi+424]
mov r15, [rsi+432]
ret
.p2align 6

.globl k_z512
.p2align 6
k_z512:
	mov rax, 31
	lea r8, [rip+kztbl]
	mov rcx, -768
	vmovdqu32 zmm15, ZMMWORD PTR [r8+768]
	vmovdqu32 zmm14, ZMMWORD PTR [r8+1048]
	vmovdqu32 zmm13, ZMMWORD PTR [r8+1088]
	vmovdqu32 zmm12, ZMMWORD PTR [r8+808]
	kmovw k1, eax
	vmovdqu64 zmm2 {k1}{z}, ZMMWORD PTR [rdi]
	kmovw k1, eax
	vmovdqu64 zmm4 {k1}{z}, ZMMWORD PTR [rdi+40]
	kmovw k1, eax
	vmovdqu64 zmm1 {k1}{z}, ZMMWORD PTR [rdi+80]
	kmovw k1, eax
	vmovdqu64 zmm3 {k1}{z}, ZMMWORD PTR [rdi+120]
	kmovw k1, eax
	vmovdqu64 zmm0 {k1}{z}, ZMMWORD PTR [rdi+160]
20:
	vmovdqa64 zmm5, zmm2
	vpternlogd zmm5, zmm4, zmm1, 150
	vpternlogd zmm5, zmm3, zmm0, 150
	vpermq zmm6, zmm15, zmm5
	vpermq zmm5, zmm12, zmm5
	vprorq zmm6, zmm6, 63
	vpternlogd zmm4, zmm5, zmm6, 150
	vpternlogd zmm1, zmm5, zmm6, 150
	vpternlogd zmm3, zmm5, zmm6, 150
	vpternlogd zmm0, zmm5, zmm6, 150
	vpternlogd zmm2, zmm5, zmm6, 150
	vmovdqu32 zmm5, ZMMWORD PTR [r8+848]
	vprolvq zmm4, zmm4, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+888]
	vprolvq zmm1, zmm1, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+928]
	vprolvq zmm3, zmm3, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+968]
	vprolvq zmm0, zmm0, zmm5
	vpermq zmm4, zmm15, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1008]
	vprolvq zmm2, zmm2, zmm5
	vpermq zmm1, zmm14, zmm1
	vpermq zmm3, zmm13, zmm3
	vpermq zmm0, zmm12, zmm0
	vmovdqa64 zmm5, zmm2
	vpternlogd zmm5, zmm4, zmm1, 210
	vmovdqu ymm6, YMMWORD PTR [r8+rcx*1+768]
	vpxord zmm5, zmm5, zmm6
	vmovdqa64 zmm6, zmm4
	vpternlogd zmm6, zmm1, zmm3, 210
	vpternlogd zmm1, zmm3, zmm0, 210
	vpternlogd zmm3, zmm0, zmm2, 210
	vpternlogd zmm0, zmm2, zmm4, 210
	vpermq zmm2, zmm15, zmm5
	vpermq zmm4, zmm15, zmm6
	vpermq zmm7, zmm12, zmm5
	vpermq zmm8, zmm12, zmm6
	vpermq zmm9, zmm15, zmm1
	vpermq zmm10, zmm15, zmm3
	vpxord zmm2, zmm5, zmm2
	vpxord zmm4, zmm6, zmm4
	vpxord zmm9, zmm1, zmm9
	vpxord zmm10, zmm3, zmm10
	vpermq zmm11, zmm14, zmm2
	vpternlogd zmm2, zmm11, zmm7, 150
	vpermq zmm7, zmm12, zmm1
	vpermq zmm11, zmm14, zmm4
	vpternlogd zmm4, zmm11, zmm8, 150
	vpermq zmm8, zmm12, zmm3
	vpermq zmm11, zmm14, zmm9
	vpternlogd zmm9, zmm11, zmm7, 150
	vpermq zmm7, zmm15, zmm0
	vpxord zmm7, zmm0, zmm7
	vpermq zmm11, zmm14, zmm10
	vpternlogd zmm10, zmm11, zmm8, 150
	vpermq zmm8, zmm12, zmm0
	vpermq zmm11, zmm14, zmm7
	vpternlogd zmm7, zmm11, zmm8, 150
	vprorq zmm8, zmm2, 63
	vpternlogd zmm0, zmm10, zmm8, 150
	vprorq zmm8, zmm4, 63
	vprorq zmm10, zmm10, 63
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1128]
	vprolvq zmm0, zmm0, zmm11
	vpternlogd zmm1, zmm4, zmm10, 150
	vprorq zmm4, zmm9, 63
	vprorq zmm10, zmm7, 63
	vpternlogd zmm5, zmm7, zmm8, 150
	vmovdqu32 zmm7, ZMMWORD PTR [r8+1168]
	vprolvq zmm1, zmm1, zmm7
	vpermq zmm0, zmm14, zmm0
	vpternlogd zmm6, zmm2, zmm4, 150
	vpternlogd zmm3, zmm9, zmm10, 150
	vpermq zmm1, zmm15, zmm1
	vmovdqu32 zmm2, ZMMWORD PTR [r8+1208]
	vprolvq zmm2, zmm5, zmm2
	vmovdqu32 zmm4, ZMMWORD PTR [r8+1248]
	vprolvq zmm4, zmm6, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1288]
	vprolvq zmm3, zmm3, zmm5
	vpermq zmm4, zmm13, zmm4
	vpermq zmm3, zmm12, zmm3
	vmovdqa64 zmm5, zmm0
	vpternlogd zmm5, zmm2, zmm4, 210
	vmovdqa64 zmm6, zmm2
	vpternlogd zmm6, zmm4, zmm1, 210
	vpternlogd zmm4, zmm1, zmm3, 210
	vpternlogd zmm1, zmm3, zmm0, 210
	vpternlogd zmm3, zmm0, zmm2, 210
	vpermq zmm0, zmm13, zmm5
	vmovdqu ymm2, YMMWORD PTR [r8+rcx*1+800]
	vpxord zmm2, zmm6, zmm2
	vpermq zmm4, zmm14, zmm4
	vpermq zmm1, zmm12, zmm1
	vpermq zmm3, zmm15, zmm3
	vmovdqa64 zmm5, zmm2
	vpternlogd zmm5, zmm4, zmm1, 150
	vpternlogd zmm5, zmm3, zmm0, 150
	vpermq zmm6, zmm13, zmm5
	vpermq zmm5, zmm14, zmm5
	vprorq zmm6, zmm6, 63
	vpternlogd zmm4, zmm5, zmm6, 150
	vpternlogd zmm1, zmm5, zmm6, 150
	vpternlogd zmm0, zmm5, zmm6, 150
	vpternlogd zmm3, zmm5, zmm6, 150
	vpternlogd zmm2, zmm5, zmm6, 150
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1328]
	vprolvq zmm4, zmm4, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1368]
	vprolvq zmm1, zmm1, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1408]
	vprolvq zmm0, zmm0, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1448]
	vprolvq zmm3, zmm3, zmm5
	vpermq zmm4, zmm14, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1488]
	vprolvq zmm2, zmm2, zmm5
	vpermq zmm1, zmm12, zmm1
	vpermq zmm0, zmm13, zmm0
	vpermq zmm3, zmm15, zmm3
	vmovdqa64 zmm5, zmm1
	vpternlogd zmm5, zmm4, zmm2, 210
	vmovdqa64 zmm6, zmm4
	vpternlogd zmm6, zmm2, zmm0, 210
	vpermq zmm5, zmm14, zmm5
	vpermq zmm6, zmm15, zmm6
	vpternlogd zmm4, zmm1, zmm3, 154
	vpternlogd zmm1, zmm3, zmm0, 154
	vpternlogd zmm2, zmm0, zmm3, 210
	vpermq zmm0, zmm13, zmm4
	vpermq zmm1, zmm12, zmm1
	vmovdqu ymm3, YMMWORD PTR [r8+rcx*1+832]
	vpxord zmm2, zmm2, zmm3
	vmovdqa64 zmm3, zmm2
	vpternlogd zmm3, zmm6, zmm5, 150
	vpternlogd zmm3, zmm0, zmm1, 150
	vpermq zmm4, zmm15, zmm3
	vpermq zmm3, zmm12, zmm3
	vprorq zmm4, zmm4, 63
	vpternlogd zmm6, zmm3, zmm4, 150
	vpternlogd zmm5, zmm3, zmm4, 150
	vpternlogd zmm0, zmm3, zmm4, 150
	vpternlogd zmm1, zmm3, zmm4, 150
	vpternlogd zmm2, zmm3, zmm4, 150
	vmovdqu32 zmm3, ZMMWORD PTR [r8+1528]
	vprolvq zmm3, zmm6, zmm3
	vmovdqu32 zmm4, ZMMWORD PTR [r8+1568]
	vprolvq zmm4, zmm5, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1608]
	vprolvq zmm0, zmm0, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1648]
	vprolvq zmm1, zmm1, zmm5
	vpermq zmm3, zmm13, zmm3
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1688]
	vprolvq zmm2, zmm2, zmm5
	vpermq zmm4, zmm15, zmm4
	vpermq zmm0, zmm12, zmm0
	vpermq zmm1, zmm14, zmm1
	vmovdqa64 zmm5, zmm3
	vpternlogd zmm5, zmm0, zmm2, 210
	vmovdqa64 zmm6, zmm0
	vpternlogd zmm6, zmm2, zmm4, 210
	vmovdqa64 zmm7, zmm4
	vpternlogd zmm7, zmm1, zmm3, 210
	vpermq zmm5, zmm15, zmm5
	vpternlogd zmm3, zmm1, zmm0, 198
	vpternlogd zmm2, zmm4, zmm1, 210
	vpermq zmm0, zmm13, zmm6
	vpermq zmm1, zmm14, zmm7
	vpermq zmm3, zmm12, zmm3
	vmovdqu ymm4, YMMWORD PTR [r8+rcx*1+864]
	vpxord zmm2, zmm2, zmm4
	vmovdqa64 zmm4, zmm2
	vpternlogd zmm4, zmm5, zmm1, 150
	vpternlogd zmm4, zmm0, zmm3, 150
	vpermq zmm6, zmm13, zmm4
	vpermq zmm4, zmm14, zmm4
	vprorq zmm6, zmm6, 63
	vpternlogd zmm5, zmm4, zmm6, 150
	vpternlogd zmm1, zmm4, zmm6, 150
	vpternlogd zmm3, zmm4, zmm6, 150
	vpternlogd zmm0, zmm4, zmm6, 150
	vpternlogd zmm2, zmm4, zmm6, 150
	vmovdqu32 zmm4, ZMMWORD PTR [r8+1728]
	vprolvq zmm4, zmm5, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1768]
	vprolvq zmm1, zmm1, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1808]
	vprolvq zmm3, zmm3, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1848]
	vprolvq zmm0, zmm0, zmm5
	vpermq zmm4, zmm14, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1888]
	vprolvq zmm2, zmm2, zmm5
	vpermq zmm1, zmm12, zmm1
	vpermq zmm3, zmm13, zmm3
	vpermq zmm0, zmm15, zmm0
	vmovdqa64 zmm5, zmm1
	vpternlogd zmm5, zmm4, zmm2, 210
	vmovdqa64 zmm6, zmm4
	vpternlogd zmm6, zmm2, zmm3, 210
	vpermq zmm5, zmm12, zmm5
	vpermq zmm6, zmm14, zmm6
	vpternlogd zmm4, zmm1, zmm0, 154
	vpternlogd zmm1, zmm0, zmm3, 154
	vpternlogd zmm2, zmm3, zmm0, 210
	vpermq zmm0, zmm15, zmm4
	vpermq zmm1, zmm13, zmm1
	vmovdqu ymm3, YMMWORD PTR [r8+rcx*1+896]
	vpxord zmm2, zmm2, zmm3
	vmovdqa64 zmm3, zmm2
	vpternlogd zmm3, zmm6, zmm5, 150
	vpternlogd zmm3, zmm0, zmm1, 150
	vpermq zmm4, zmm14, zmm3
	vpermq zmm3, zmm13, zmm3
	vprorq zmm4, zmm4, 63
	vpternlogd zmm2, zmm3, zmm4, 150
	vpternlogd zmm6, zmm3, zmm4, 150
	vpternlogd zmm5, zmm3, zmm4, 150
	vpternlogd zmm0, zmm3, zmm4, 150
	vpternlogd zmm1, zmm3, zmm4, 150
	vmovdqu32 zmm3, ZMMWORD PTR [r8+1928]
	vprolvq zmm2, zmm2, zmm3
	vmovdqu32 zmm3, ZMMWORD PTR [r8+1968]
	vprolvq zmm3, zmm6, zmm3
	vmovdqu32 zmm4, ZMMWORD PTR [r8+2008]
	vprolvq zmm4, zmm5, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+2048]
	vprolvq zmm0, zmm0, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+2088]
	vprolvq zmm1, zmm1, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+2128]
	vpermq zmm5, zmm5, zmm2
	vmovdqu32 zmm6, ZMMWORD PTR [r8+2168]
	vpermq zmm6, zmm6, zmm2
	vmovdqu32 zmm7, ZMMWORD PTR [r8+2208]
	vpermq zmm2, zmm7, zmm2
	vmovdqu32 zmm7, ZMMWORD PTR [r8+2248]
	vpermq zmm7, zmm7, zmm3
	vmovdqu32 zmm8, ZMMWORD PTR [r8+2128]
	vpermq zmm8, zmm8, zmm3
	vmovdqu32 zmm9, ZMMWORD PTR [r8+2168]
	vpermq zmm3, zmm9, zmm3
	vmovdqu32 zmm9, ZMMWORD PTR [r8+2288]
	vpermq zmm9, zmm9, zmm4
	vmovdqu32 zmm10, ZMMWORD PTR [r8+2248]
	vpermq zmm10, zmm10, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r8+2128]
	vpermq zmm4, zmm11, zmm4
	vpternlogd zmm2, zmm6, zmm5, 154
	vmovdqu32 zmm5, ZMMWORD PTR [r8+2208]
	vpermq zmm5, zmm5, zmm0
	vmovdqu32 zmm6, ZMMWORD PTR [r8+2288]
	vpermq zmm6, zmm6, zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r8+2248]
	vpermq zmm0, zmm11, zmm0
	vmovdqu ymm11, YMMWORD PTR [r8+rcx*1+928]
	vpxord zmm2, zmm2, zmm11
	vpternlogd zmm3, zmm8, zmm7, 154
	vmovdqu32 zmm7, ZMMWORD PTR [r8+2168]
	vpermq zmm7, zmm7, zmm1
	vmovdqu32 zmm8, ZMMWORD PTR [r8+2208]
	vpermq zmm8, zmm8, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r8+2288]
	vpermq zmm1, zmm11, zmm1
	vpternlogd zmm4, zmm10, zmm9, 154
	vpternlogd zmm0, zmm6, zmm5, 154
	vpternlogd zmm1, zmm8, zmm7, 154
	add rcx, 192
	jne 20b
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi] {k1}, zmm2
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+40] {k1}, zmm4
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+80] {k1}, zmm1
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+120] {k1}, zmm3
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+160] {k1}, zmm0
	vzeroupper
	ret
	.p2align 6
.globl k_x4vl
.p2align 6
k_x4vl:
	vmovdqu64 ymm0, YMMWORD PTR [rdi]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+32]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+64]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+96]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+128]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+160]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+192]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+224]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+256]
	vmovdqu64 ymm21, YMMWORD PTR [rdi+288]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+320]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+352]
	vmovdqu64 ymm23, YMMWORD PTR [rdi+384]
	vmovdqu64 ymm24, YMMWORD PTR [rdi+416]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+448]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+480]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+512]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+544]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+576]
	vmovdqu64 ymm27, YMMWORD PTR [rdi+608]
	vmovdqu64 ymm28, YMMWORD PTR [rdi+640]
	vmovdqu64 ymm29, YMMWORD PTR [rdi+672]
	vmovdqu64 ymm30, YMMWORD PTR [rdi+704]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+736]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+768]
20:
	vmovdqa64 ymm14, ymm17
	vmovdqa64 ymm13, ymm1
	vpternlogq ymm14, ymm3, ymm24, 150
	vmovdqa64 ymm12, ymm18
	vpternlogq ymm12, ymm21, ymm4, 150
	vmovdqa64 ymm10, ymm0
	vpternlogq ymm10, ymm19, ymm5, 150
	vmovdqa64 ymm11, ymm16
	vpternlogq ymm11, ymm2, ymm23, 150
	vpternlogq ymm11, ymm7, ymm30, 150
	vprorq ymm31, ymm11, 63
	vpternlogq ymm13, ymm20, ymm22, 150
	vpternlogq ymm10, ymm25, ymm28, 150
	vpternlogq ymm22, ymm10, ymm31, 150
	vpternlogq ymm13, ymm6, ymm29, 150
	vpternlogq ymm6, ymm10, ymm31, 150
	vpternlogq ymm12, ymm27, ymm9, 150
	vpternlogq ymm20, ymm10, ymm31, 150
	vpternlogq ymm29, ymm10, ymm31, 150
	vpternlogq ymm1, ymm10, ymm31, 150
	vprorq ymm31, ymm12, 63
	vpternlogq ymm3, ymm11, ymm31, 150
	vpternlogq ymm14, ymm26, ymm8, 150
	vpternlogq ymm8, ymm11, ymm31, 150
	vprorq ymm10, ymm10, 63
	vpternlogq ymm18, ymm14, ymm10, 150
	vpternlogq ymm17, ymm11, ymm31, 150
	vpternlogq ymm26, ymm11, ymm31, 150
	vpternlogq ymm24, ymm11, ymm31, 150
	vprorq ymm11, ymm14, 63
	vpternlogq ymm30, ymm13, ymm11, 150
	vpternlogq ymm9, ymm14, ymm10, 150
	vpternlogq ymm16, ymm13, ymm11, 150
	vprorq ymm31, ymm13, 63
	vpternlogq ymm28, ymm12, ymm31, 150
	vpternlogq ymm25, ymm12, ymm31, 150
	vpternlogq ymm0, ymm12, ymm31, 150
	vpternlogq ymm19, ymm12, ymm31, 150
	vpternlogq ymm5, ymm12, ymm31, 150
	vprorq ymm12, ymm20, 20
	vpternlogq ymm23, ymm13, ymm11, 150
	vprorq ymm31, ymm22, 54
	vprorq ymm20, ymm26, 43
	vprorq ymm26, ymm9, 50
	vprorq ymm9, ymm23, 21
	vpternlogq ymm21, ymm14, ymm10, 150
	vprorq ymm22, ymm6, 19
	vprorq ymm5, ymm5, 61
	vpternlogq ymm4, ymm14, ymm10, 150
	vmovdqa64 ymm23, ymm12
	vprorq ymm6, ymm17, 36
	vpternlogq ymm27, ymm14, ymm10, 150
	vprorq ymm14, ymm1, 63
	vprorq ymm1, ymm24, 39
	vpternlogq ymm23, ymm9, ymm20, 210
	vprorq ymm17, ymm21, 44
	vprorq ymm21, ymm30, 3
	vpternlogq ymm7, ymm13, ymm11, 150
	vpternlogq ymm2, ymm13, ymm11, 150
	vprorq ymm24, ymm27, 56
	vprorq ymm27, ymm2, 58
	vprorq ymm13, ymm29, 62
	vmovdqu64 ymm15, YMMWORD PTR [rdx]
	vmovdqa64 ymm2, ymm9
	vpternlogq ymm9, ymm20, ymm26, 210
	vmovdqa64 ymm11, ymm21
	vmovdqa64 ymm30, ymm22
	vpternlogq ymm30, ymm21, ymm6, 210
	vpternlogq ymm21, ymm6, ymm17, 210
	vpternlogq ymm6, ymm17, ymm5, 210
	vpternlogq ymm17, ymm5, ymm22, 210
	vpternlogq ymm5, ymm22, ymm11, 210
	vmovdqa64 ymm11, ymm9
	vprorq ymm22, ymm8, 8
	vprorq ymm8, ymm18, 37
	vpternlogq ymm20, ymm26, ymm0, 210
	vprorq ymm28, ymm28, 46
	vprorq ymm19, ymm19, 28
	vprorq ymm18, ymm7, 49
	vpternlogq ymm26, ymm0, ymm12, 210
	vmovdqa64 ymm7, ymm31
	vprorq ymm29, ymm3, 9
	vpternlogq ymm0, ymm12, ymm2, 210
	vmovdqa64 ymm2, ymm14
	vmovdqa64 ymm10, ymm27
	vprorq ymm3, ymm4, 25
	vpternlogq ymm2, ymm27, ymm1, 210
	vpternlogq ymm27, ymm1, ymm24, 210
	vpternlogq ymm1, ymm24, ymm28, 210
	vpternlogq ymm11, ymm5, ymm1, 150
	vprorq ymm25, ymm25, 23
	vpxorq ymm0, ymm0, ymm15
	vprorq ymm4, ymm16, 2
	vmovdqa64 ymm16, ymm13
	vpternlogq ymm24, ymm28, ymm14, 210
	vpternlogq ymm28, ymm14, ymm10, 210
	vmovdqa64 ymm10, ymm18
	vmovdqa64 ymm14, ymm4
	vmovdqa64 ymm12, ymm26
	vpternlogq ymm12, ymm21, ymm28, 150
	vpternlogq ymm7, ymm18, ymm22, 210
	vpternlogq ymm18, ymm22, ymm8, 210
	vpternlogq ymm22, ymm8, ymm19, 210
	vpternlogq ymm8, ymm19, ymm31, 210
	vpternlogq ymm19, ymm31, ymm10, 210
	vpternlogq ymm16, ymm4, ymm29, 210
	vpternlogq ymm4, ymm29, ymm3, 210
	vpternlogq ymm29, ymm3, ymm25, 210
	vpternlogq ymm12, ymm22, ymm16, 150
	vpternlogq ymm3, ymm25, ymm13, 210
	vmovdqa64 ymm10, ymm0
	vprorq ymm31, ymm12, 63
	vpternlogq ymm25, ymm13, ymm14, 210
	vmovdqa64 ymm13, ymm23
	vpternlogq ymm13, ymm17, ymm27, 150
	vpternlogq ymm11, ymm7, ymm3, 150
	vprorq ymm14, ymm11, 63
	vpternlogq ymm10, ymm6, ymm2, 150
	vpternlogq ymm13, ymm19, ymm29, 150
	vpternlogq ymm10, ymm8, ymm4, 150
	vpternlogq ymm17, ymm10, ymm14, 150
	vpternlogq ymm23, ymm10, ymm14, 150
	vpternlogq ymm19, ymm10, ymm14, 150
	vpternlogq ymm29, ymm10, ymm14, 150
	vpternlogq ymm27, ymm10, ymm14, 150
	vmovdqa64 ymm14, ymm20
	vpternlogq ymm14, ymm30, ymm24, 150
	vpternlogq ymm30, ymm11, ymm31, 150
	vpternlogq ymm14, ymm18, ymm25, 150
	vprorq ymm10, ymm10, 63
	vpternlogq ymm16, ymm14, ymm10, 150
	vpternlogq ymm25, ymm11, ymm31, 150
	vpternlogq ymm18, ymm11, ymm31, 150
	vpternlogq ymm20, ymm11, ymm31, 150
	vpternlogq ymm24, ymm11, ymm31, 150
	vprorq ymm11, ymm14, 63
	vpternlogq ymm3, ymm13, ymm11, 150
	vprorq ymm31, ymm29, 62
	vpternlogq ymm22, ymm14, ymm10, 150
	vprorq ymm29, ymm13, 63
	vpternlogq ymm6, ymm12, ymm29, 150
	vpternlogq ymm0, ymm12, ymm29, 150
	vpternlogq ymm28, ymm14, ymm10, 150
	vpternlogq ymm21, ymm14, ymm10, 150
	vpternlogq ymm26, ymm14, ymm10, 150
	vprorq ymm10, ymm19, 19
	vprorq ymm19, ymm20, 36
	vprorq ymm20, ymm21, 44
	vprorq ymm21, ymm3, 3
	vpternlogq ymm4, ymm12, ymm29, 150
	vpternlogq ymm2, ymm12, ymm29, 150
	vprorq ymm2, ymm2, 61
	vmovdqu64 ymm15, YMMWORD PTR [rdx+32]
	vpternlogq ymm8, ymm12, ymm29, 150
	vprorq ymm12, ymm23, 63
	vprorq ymm29, ymm17, 20
	vprorq ymm17, ymm18, 43
	vprorq ymm4, ymm4, 46
	vpternlogq ymm1, ymm13, ymm11, 150
	vprorq ymm18, ymm16, 50
	vprorq ymm16, ymm1, 21
	vpternlogq ymm5, ymm13, ymm11, 150
	vmovdqa64 ymm3, ymm10
	vpternlogq ymm3, ymm21, ymm19, 210
	vprorq ymm23, ymm24, 39
	vprorq ymm24, ymm22, 56
	vprorq ymm22, ymm5, 58
	vmovdqa64 ymm5, ymm16
	vprorq ymm14, ymm27, 54
	vmovdqa64 ymm1, ymm29
	vpternlogq ymm1, ymm16, ymm17, 210
	vpternlogq ymm16, ymm17, ymm18, 210
	vpternlogq ymm9, ymm13, ymm11, 150
	vpternlogq ymm17, ymm18, ymm0, 210
	vpternlogq ymm7, ymm13, ymm11, 150
	vpternlogq ymm18, ymm0, ymm29, 210
	vpternlogq ymm0, ymm29, ymm5, 210
	vmovdqa64 ymm13, ymm21
	vmovdqa64 ymm5, ymm12
	vprorq ymm6, ymm6, 28
	vprorq ymm29, ymm30, 9
	vprorq ymm30, ymm28, 25
	vprorq ymm28, ymm9, 2
	vprorq ymm27, ymm25, 8
	vprorq ymm25, ymm26, 37
	vprorq ymm26, ymm7, 49
	vpxorq ymm0, ymm0, ymm15
	vpternlogq ymm5, ymm22, ymm23, 210
	vmovdqa64 ymm11, ymm22
	vpternlogq ymm22, ymm23, ymm24, 210
	vpternlogq ymm23, ymm24, ymm4, 210
	vpternlogq ymm24, ymm4, ymm12, 210
	vpternlogq ymm4, ymm12, ymm11, 210
	vpternlogq ymm21, ymm19, ymm20, 210
	vpternlogq ymm19, ymm20, ymm2, 210
	vmovdqa64 ymm9, ymm31
	vmovdqa64 ymm12, ymm28
	vpternlogq ymm20, ymm2, ymm10, 210
	vmovdqa64 ymm11, ymm26
	vmovdqa64 ymm7, ymm14
	vpternlogq ymm7, ymm26, ymm27, 210
	vpternlogq ymm26, ymm27, ymm25, 210
	vprorq ymm8, ymm8, 23
	vpternlogq ymm9, ymm28, ymm29, 210
	vpternlogq ymm28, ymm29, ymm30, 210
	vpternlogq ymm27, ymm25, ymm6, 210
	vpternlogq ymm29, ymm30, ymm8, 210
	vpternlogq ymm30, ymm8, ymm31, 210
	vpternlogq ymm2, ymm10, ymm13, 210
	vpternlogq ymm25, ymm6, ymm14, 210
	vpternlogq ymm6, ymm14, ymm11, 210
	vpternlogq ymm8, ymm31, ymm12, 210
	add rdx, 64
	cmp rdx, rcx
	jne 20b
	vmovdqu64 YMMWORD PTR [rdi], ymm0
	vmovdqu64 YMMWORD PTR [rdi+32], ymm1
	vmovdqu64 YMMWORD PTR [rdi+64], ymm16
	vmovdqu64 YMMWORD PTR [rdi+96], ymm17
	vmovdqu64 YMMWORD PTR [rdi+128], ymm18
	vmovdqu64 YMMWORD PTR [rdi+160], ymm19
	vmovdqu64 YMMWORD PTR [rdi+192], ymm20
	vmovdqu64 YMMWORD PTR [rdi+224], ymm2
	vmovdqu64 YMMWORD PTR [rdi+256], ymm3
	vmovdqu64 YMMWORD PTR [rdi+288], ymm21
	vmovdqu64 YMMWORD PTR [rdi+320], ymm5
	vmovdqu64 YMMWORD PTR [rdi+352], ymm22
	vmovdqu64 YMMWORD PTR [rdi+384], ymm23
	vmovdqu64 YMMWORD PTR [rdi+416], ymm24
	vmovdqu64 YMMWORD PTR [rdi+448], ymm4
	vmovdqu64 YMMWORD PTR [rdi+480], ymm25
	vmovdqu64 YMMWORD PTR [rdi+512], ymm6
	vmovdqu64 YMMWORD PTR [rdi+544], ymm7
	vmovdqu64 YMMWORD PTR [rdi+576], ymm26
	vmovdqu64 YMMWORD PTR [rdi+608], ymm27
	vmovdqu64 YMMWORD PTR [rdi+640], ymm28
	vmovdqu64 YMMWORD PTR [rdi+672], ymm29
	vmovdqu64 YMMWORD PTR [rdi+704], ymm30
	vmovdqu64 YMMWORD PTR [rdi+736], ymm8
	vmovdqu64 YMMWORD PTR [rdi+768], ymm9
	ret
	.p2align 6
.section .rodata.kz,"a",@progbits
.p2align 6
kztbl: .zero 2048
.text
