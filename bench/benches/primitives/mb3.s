.intel_syntax noprefix
.text
.globl k_n12z
.p2align 6
k_n12z:
mov [rsi+392], rbx
mov [rsi+408], r12
mov [rsi+416], r13
mov [rsi+424], r14
mov [rsi+432], r15
mov [rsi+400], rsi
push rsi
lea r14, [rip+ks_rc]
mov rax, [rdi+0]
xor rax, [rdi+40]
xor rax, [rdi+80]
xor rax, [rdi+120]
xor rax, [rdi+160]
mov rbx, [rdi+8]
xor rbx, [rdi+48]
xor rbx, [rdi+88]
xor rbx, [rdi+128]
xor rbx, [rdi+168]
mov rcx, [rdi+16]
xor rcx, [rdi+56]
xor rcx, [rdi+96]
xor rcx, [rdi+136]
xor rcx, [rdi+176]
mov rdx, [rdi+24]
xor rdx, [rdi+64]
xor rdx, [rdi+104]
xor rdx, [rdi+144]
xor rdx, [rdi+184]
mov r8, [rdi+32]
xor r8, [rdi+72]
xor r8, [rdi+112]
xor r8, [rdi+152]
xor r8, [rdi+192]
.p2align 6
20:
rorx rsi, rbx, 63
rorx r9, rdx, 63
rorx r10, rcx, 63
xor r10, rax
xor rsi, r8
rorx rax, rax, 63
xor r9, rbx
rorx r8, r8, 63
xor rax, rdx
mov rdx, r9
xor rdx, [rdi+96]
mov rbx, r10
xor rbx, [rdi+48]
rorx rbx, rbx, 20
rorx rdx, rdx, 21
xor r8, rcx
mov rcx, r8
xor rcx, [rdi+144]
mov r11, rsi
xor r11, [rdi+0]
rorx rcx, rcx, 43
mov r12, rax
xor r12, [rdi+192]
andn r13, rdx, rcx
andn r15, rbx, rdx
rorx r12, r12, 50
xor r13, rbx
xor r15, r11
mov [rdi+96], r13
andn r13, r12, r11
xor r15, [r14+0]
andn rbx, r11, rbx
xor rbx, r12
mov [rdi+0], r15
mov r15, rax
xor r15, [rdi+72]
andn r12, rcx, r12
xor r12, rdx
mov [rdi+192], r12
mov [rdi+144], rbx
mov rbx, r8
xor rbx, [rdi+24]
xor r13, rcx
rorx rbx, rbx, 36
mov [rdi+48], r13
mov r13, r10
xor r13, [rdi+128]
mov rcx, r9
xor rcx, [rdi+176]
mov r12, rsi
xor r12, [rdi+80]
rorx r12, r12, 61
rorx rcx, rcx, 3
rorx r15, r15, 44
andn rdx, r15, r12
rorx r13, r13, 19
xor rdx, rbx
mov [rdi+128], rdx
andn rdx, r13, rcx
andn r11, rcx, rbx
xor rdx, r12
xor r11, r13
andn r13, r12, r13
mov r12, r8
xor r12, [rdi+104]
mov [rdi+80], rdx
mov [rdi+176], r11
mov r11, rsi
xor r11, [rdi+160]
andn rbx, rbx, r15
xor r13, r15
mov r15, r10
xor r15, [rdi+8]
mov rdx, r9
xor rdx, [rdi+56]
rorx r12, r12, 39
rorx rdx, rdx, 58
xor rbx, rcx
mov [rdi+72], rbx
rorx r15, r15, 63
mov [rdi+24], r13
andn r13, rdx, r12
mov rbx, rax
xor rbx, [rdi+152]
rorx rbx, rbx, 56
andn rcx, r12, rbx
xor r13, r15
rorx r11, r11, 46
mov [rdi+56], r13
andn r13, rbx, r11
xor rcx, rdx
mov [rdi+152], rcx
andn rcx, r11, r15
xor r13, r12
mov r12, rax
xor r12, [rdi+32]
xor rcx, rbx
mov [rdi+104], rcx
mov [rdi+8], r13
mov r13, rsi
xor r13, [rdi+40]
mov rcx, r10
xor rcx, [rdi+88]
mov rbx, r9
xor rbx, [rdi+136]
rorx r13, r13, 28
andn rdx, r15, rdx
rorx rcx, rcx, 54
mov r15, r8
xor r15, [rdi+184]
xor rsi, [rdi+120]
xor r8, [rdi+64]
xor rdx, r11
rorx rbx, rbx, 49
rorx r15, r15, 8
rorx rsi, rsi, 23
mov [rdi+160], rdx
xor r9, [rdi+16]
andn rdx, r13, rcx
andn r11, rbx, r15
rorx r12, r12, 37
rorx r9, r9, 2
xor rax, [rdi+112]
rorx r8, r8, 9
xor r11, rcx
andn rcx, rcx, rbx
xor rcx, r13
xor r10, [rdi+168]
mov [rdi+136], r11
xor rdx, r12
rorx r10, r10, 62
mov [rdi+40], rcx
mov [rdi+184], rdx
rorx rax, rax, 25
andn rdx, r15, r12
andn r13, r12, r13
xor r13, r15
andn r15, rsi, r10
xor rdx, rbx
andn rbx, r8, rax
mov [rdi+32], rdx
xor rbx, r9
andn rdx, rax, rsi
andn r12, r9, r8
xor rdx, r8
andn r9, r10, r9
mov r8, rdx
xor r8, [rdi+96]
xor r9, rsi
mov rsi, rbx
xor rsi, [rdi+0]
xor r15, rax
xor rsi, [rdi+128]
mov rax, r15
xor rax, [rdi+192]
xor r12, r10
mov r10, r12
xor r10, [rdi+144]
mov rcx, r9
xor rcx, [rdi+48]
xor r8, [rdi+24]
xor r8, [rdi+152]
mov [rdi+88], r13
xor r8, [rdi+40]
xor rax, [rdi+80]
mov [rdi+120], r9
xor r10, [rdi+72]
mov [rdi+64], r15
xor rsi, [rdi+56]
xor rax, [rdi+8]
xor rax, [rdi+136]
xor rcx, [rdi+176]
xor rsi, [rdi+184]
mov [rdi+168], rdx
mov [rdi+112], rbx
xor rcx, [rdi+104]
mov [rdi+16], r12
xor r10, [rdi+160]
xor rcx, [rdi+32]
rorx r12, r8, 63
xor r10, [rdi+88]
rorx rbx, rax, 63
rorx rdx, r10, 63
xor rbx, rsi
rorx r15, rcx, 63
xor rdx, rax
rorx rsi, rsi, 63
mov rax, rbx
xor rax, [rdi+24]
rorx rax, rax, 20
xor r15, r8
xor r12, r10
mov r10, r12
xor r10, [rdi+0]
mov r8, r15
xor r8, [rdi+8]
xor rsi, rcx
mov rcx, rsi
xor rcx, [rdi+16]
mov r9, rdx
xor r9, [rdi+32]
rorx r8, r8, 21
andn r13, r10, rax
andn r11, rax, r8
xor r11, r10
rorx r9, r9, 43
xor r11, [r14+8]
mov [rdi+0], r11
andn r11, r8, r9
xor r11, rax
rorx rcx, rcx, 50
andn rax, r9, rcx
mov [rdi+8], r11
xor r13, rcx
xor rax, r8
andn r10, rcx, r10
mov rcx, rsi
xor rcx, [rdi+72]
mov [rdi+32], r13
mov r13, r15
xor r13, [rdi+64]
mov r8, r12
xor r8, [rdi+56]
rorx r8, r8, 61
xor r10, r9
mov [rdi+16], rax
mov [rdi+24], r10
mov r10, rbx
xor r10, [rdi+40]
rorx r13, r13, 3
mov rax, rdx
xor rax, [rdi+48]
rorx rax, rax, 36
andn r9, r13, rax
rorx rcx, rcx, 44
rorx r10, r10, 19
xor r9, r10
andn r11, rcx, r8
xor r11, rax
mov [rdi+64], r9
andn rax, rax, rcx
xor rax, r13
mov [rdi+40], r11
andn r11, r8, r10
xor r11, rcx
mov rcx, r15
xor rcx, [rdi+80]
mov r9, rsi
xor r9, [rdi+88]
rorx rcx, rcx, 58
mov [rdi+72], rax
mov [rdi+48], r11
mov r11, r12
xor r11, [rdi+112]
mov rax, rbx
xor rax, [rdi+96]
rorx r11, r11, 46
andn r13, r10, r13
mov r10, rdx
xor r10, [rdi+104]
xor r13, r8
rorx rax, rax, 63
andn r8, r11, rax
rorx r10, r10, 39
mov [rdi+56], r13
rorx r9, r9, 56
mov r13, r15
xor r13, [rdi+192]
xor r8, r9
mov [rdi+104], r8
andn r8, r10, r9
xor r8, rcx
andn r9, r9, r11
xor r15, [rdi+136]
mov [rdi+88], r8
andn r8, rcx, r10
xor r8, rax
mov [rdi+80], r8
xor r9, r10
mov [rdi+96], r9
andn rax, rax, rcx
mov rcx, rdx
xor rcx, [rdi+120]
xor rax, r11
mov [rdi+112], rax
mov rax, rsi
xor rax, [rdi+144]
xor rdx, [rdi+176]
mov r11, r12
xor r11, [rdi+128]
rorx rax, rax, 37
mov r9, rbx
xor r9, [rdi+152]
rorx r15, r15, 49
rorx rcx, rcx, 8
rorx r9, r9, 54
andn r10, r15, rcx
rorx r11, r11, 28
xor rbx, [rdi+168]
andn r8, r11, r9
xor r10, r9
xor rsi, [rdi+160]
andn r9, r9, r15
rorx rbx, rbx, 62
xor r12, [rdi+184]
xor r8, rax
rorx rsi, rsi, 25
mov [rdi+136], r10
mov [rdi+120], r8
andn r8, rcx, rax
xor r8, r15
rorx rdx, rdx, 9
rorx r13, r13, 2
andn r15, rbx, r13
rorx r12, r12, 23
andn r10, rdx, rsi
xor r9, r11
andn r11, rax, r11
andn rax, r13, rdx
xor r10, r13
xor r11, rcx
mov [rdi+128], r9
xor r15, r12
andn r9, r12, rbx
xor r9, rsi
andn r12, rsi, r12
mov rsi, r9
xor rsi, [rdi+16]
mov rcx, r10
xor rcx, [rdi+0]
xor rax, rbx
xor r12, rdx
xor rcx, [rdi+40]
xor rcx, [rdi+80]
mov rdx, r15
xor rdx, [rdi+24]
mov rbx, r12
xor rbx, [rdi+8]
xor rbx, [rdi+48]
xor rbx, [rdi+88]
xor rsi, [rdi+56]
mov [rdi+184], r15
mov [rdi+192], rax
xor rbx, [rdi+128]
xor rdx, [rdi+64]
xor rdx, [rdi+104]
mov [rdi+160], r10
mov [rdi+152], r11
xor rsi, [rdi+96]
xor rsi, [rdi+136]
xor rax, [rdi+32]
mov [rdi+176], r9
mov [rdi+168], r12
mov [rdi+144], r8
xor rax, [rdi+72]
xor rcx, [rdi+120]
xor rdx, [rdi+144]
xor rax, [rdi+112]
xor rax, [rdi+152]
mov r8, rax
mov rax, rcx
mov rcx, rsi
add r14, 16
test r14b, r14b
jne 20b
pop rsi
mov rbx, [rsi+392]
mov r12, [rsi+408]
mov r13, [rsi+416]
mov r14, [rsi+424]
mov r15, [rsi+432]
ret
.globl k_n12g
.p2align 6
k_n12g:
mov [rsi+392], rbx
mov [rsi+408], r12
mov [rsi+416], r13
mov [rsi+424], r14
mov [rsi+432], r15
mov [rsi+400], rsi
push rsi
lea r14, [rip+ks_rc]
mov rax, [rdi+0]
xor rax, [rdi+40]
xor rax, [rdi+80]
xor rax, [rdi+120]
xor rax, [rdi+160]
mov rbx, [rdi+8]
xor rbx, [rdi+48]
xor rbx, [rdi+88]
xor rbx, [rdi+128]
xor rbx, [rdi+168]
mov rcx, [rdi+16]
xor rcx, [rdi+56]
xor rcx, [rdi+96]
xor rcx, [rdi+136]
xor rcx, [rdi+176]
mov rdx, [rdi+24]
xor rdx, [rdi+64]
xor rdx, [rdi+104]
xor rdx, [rdi+144]
xor rdx, [rdi+184]
mov r8, [rdi+32]
xor r8, [rdi+72]
xor r8, [rdi+112]
xor r8, [rdi+152]
xor r8, [rdi+192]
.p2align 6
20:
rorx rsi, rbx, 63
rorx r9, rax, 63
rorx r10, r8, 63
rorx r11, rdx, 63
xor r10, rcx
rorx rcx, rcx, 63
xor r9, rdx
xor rcx, rax
mov rax, r10
xor rax, [rdi+144]
rorx rax, rax, 43
xor r11, rbx
mov rbx, r11
xor rbx, [rdi+96]
mov rdx, r9
xor rdx, [rdi+192]
mov r12, rcx
xor r12, [rdi+48]
xor rsi, r8
rorx rbx, rbx, 21
rorx r12, r12, 20
andn r8, r12, rbx
andn r13, rbx, rax
xor r13, r12
mov r15, rsi
xor r15, [rdi+0]
xor r8, r15
rorx rdx, rdx, 50
xor r8, [r14+0]
mov [rdi+0], r8
andn r12, r15, r12
xor r12, rdx
mov r8, r11
xor r8, [rdi+176]
mov [rdi+96], r13
andn r13, rax, rdx
xor r13, rbx
andn rdx, rdx, r15
mov r15, r10
xor r15, [rdi+24]
rorx r15, r15, 36
mov [rdi+144], r12
mov r12, rcx
xor r12, [rdi+128]
xor rdx, rax
rorx r8, r8, 3
mov rax, r9
xor rax, [rdi+72]
rorx r12, r12, 19
mov [rdi+192], r13
rorx rax, rax, 44
mov [rdi+48], rdx
mov rdx, rsi
xor rdx, [rdi+80]
andn r13, r8, r15
xor r13, r12
rorx rdx, rdx, 61
andn rbx, r12, r8
xor rbx, rdx
andn r12, rdx, r12
mov [rdi+176], r13
mov [rdi+80], rbx
andn rbx, r15, rax
mov r13, r9
xor r13, [rdi+152]
andn rdx, rax, rdx
xor r12, rax
xor rdx, r15
mov [rdi+24], r12
mov r12, r10
xor r12, [rdi+104]
xor rbx, r8
mov r8, rsi
xor r8, [rdi+160]
mov [rdi+72], rbx
rorx r12, r12, 39
mov rbx, rcx
xor rbx, [rdi+8]
mov r15, r11
xor r15, [rdi+56]
rorx r8, r8, 46
rorx r13, r13, 56
andn rax, r13, r8
rorx rbx, rbx, 63
mov [rdi+128], rdx
rorx r15, r15, 58
andn rdx, r15, r12
xor rax, r12
mov [rdi+8], rax
andn r12, r12, r13
mov rax, r9
xor rax, [rdi+112]
xor rdx, rbx
mov [rdi+56], rdx
xor r12, r15
rorx rax, rax, 25
xor r9, [rdi+32]
mov rdx, rcx
xor rdx, [rdi+168]
andn r15, rbx, r15
xor r15, r8
andn rbx, r8, rbx
mov r8, rsi
xor r8, [rdi+120]
rorx rdx, rdx, 62
rorx r8, r8, 23
mov [rdi+160], r15
mov [rdi+152], r12
mov r12, r10
xor r12, [rdi+184]
xor r10, [rdi+64]
rorx r10, r10, 9
xor rbx, r13
mov r13, r11
xor r13, [rdi+16]
rorx r13, r13, 2
mov [rdi+104], rbx
andn rbx, rdx, r13
xor rbx, r8
andn r15, r8, rdx
andn r8, rax, r8
xor r15, rax
xor r8, r10
andn rax, r10, rax
andn r10, r13, r10
xor r11, [rdi+136]
xor rcx, [rdi+88]
rorx r11, r11, 49
xor rax, r13
xor rsi, [rdi+40]
mov r13, r8
xor r13, [rdi+96]
mov [rdi+168], r8
rorx r12, r12, 8
mov r8, rax
xor r8, [rdi+0]
mov [rdi+112], rax
xor r8, [rdi+128]
rorx rcx, rcx, 54
rorx rsi, rsi, 28
andn rax, rsi, rcx
mov [rdi+120], rbx
xor r10, rdx
andn rdx, r11, r12
xor rbx, [rdi+48]
rorx r9, r9, 37
xor rdx, rcx
mov [rdi+136], rdx
xor rbx, [rdi+176]
xor r13, [rdi+24]
andn rdx, r12, r9
andn rcx, rcx, r11
xor rdx, r11
xor rax, r9
mov r11, r15
xor r11, [rdi+192]
mov [rdi+32], rdx
xor rcx, rsi
xor r11, [rdi+80]
mov [rdi+40], rcx
xor rbx, [rdi+104]
mov rcx, r10
xor rcx, [rdi+144]
xor rcx, [rdi+72]
xor r13, [rdi+152]
xor rbx, [rdi+32]
xor r11, [rdi+8]
rorx rdx, rbx, 63
xor r8, [rdi+56]
xor rcx, [rdi+160]
xor r11, [rdi+136]
xor r13, [rdi+40]
mov [rdi+184], rax
rorx rax, r11, 63
andn rsi, r9, rsi
xor rsi, r12
xor r8, [rdi+184]
mov [rdi+88], rsi
rorx rsi, r13, 63
xor rcx, [rdi+88]
rorx r12, rcx, 63
mov [rdi+16], r10
xor rdx, r13
mov r13, rdx
xor r13, [rdi+8]
rorx r10, r8, 63
xor r10, rbx
xor rsi, rcx
mov rcx, rsi
xor rcx, [rdi+0]
xor r12, r11
mov [rdi+64], r15
mov r15, r12
xor r15, [rdi+32]
xor rax, r8
mov r8, r10
xor r8, [rdi+16]
mov r11, rax
xor r11, [rdi+24]
rorx r15, r15, 43
rorx r11, r11, 20
andn rbx, rcx, r11
rorx r8, r8, 50
rorx r13, r13, 21
xor rbx, r8
andn r9, r13, r15
xor r9, r11
mov [rdi+8], r9
mov [rdi+32], rbx
andn rbx, r8, rcx
mov r9, rdx
xor r9, [rdi+64]
rorx r9, r9, 3
xor rbx, r15
andn r11, r11, r13
andn r8, r15, r8
xor r11, rcx
mov rcx, r10
xor rcx, [rdi+72]
xor r8, r13
mov r13, r12
xor r13, [rdi+48]
xor r11, [r14+8]
rorx rcx, rcx, 44
rorx r13, r13, 36
mov [rdi+16], r8
andn r8, r9, r13
andn r15, r13, rcx
xor r15, r9
mov [rdi+72], r15
mov r15, rsi
xor r15, [rdi+56]
mov [rdi+24], rbx
rorx r15, r15, 61
mov rbx, rax
xor rbx, [rdi+40]
rorx rbx, rbx, 19
mov [rdi+0], r11
xor r8, rbx
andn r9, rbx, r9
andn rbx, r15, rbx
xor rbx, rcx
mov r11, r12
xor r11, [rdi+104]
mov [rdi+64], r8
mov r8, rdx
xor r8, [rdi+80]
andn rcx, rcx, r15
xor r9, r15
rorx r8, r8, 58
xor rcx, r13
mov r13, rsi
xor r13, [rdi+112]
rorx r13, r13, 46
rorx r11, r11, 39
mov [rdi+40], rcx
mov [rdi+56], r9
mov r9, rax
xor r9, [rdi+96]
mov rcx, r10
xor rcx, [rdi+88]
rorx rcx, rcx, 56
andn r15, r11, rcx
rorx r9, r9, 63
xor r15, r8
mov [rdi+48], rbx
mov [rdi+88], r15
andn r15, r8, r11
andn rbx, rcx, r13
andn r8, r9, r8
xor rbx, r11
andn r11, r13, r9
xor r8, r13
mov r13, rsi
xor r13, [rdi+184]
xor r15, r9
mov r9, rdx
xor r9, [rdi+192]
rorx r13, r13, 23
xor r11, rcx
mov [rdi+80], r15
mov [rdi+112], r8
mov [rdi+96], rbx
mov rbx, rax
xor rbx, [rdi+168]
mov r8, r12
xor r8, [rdi+176]
mov r15, r10
xor r15, [rdi+144]
rorx r8, r8, 9
mov [rdi+104], r11
xor r10, [rdi+160]
rorx r10, r10, 25
rorx r9, r9, 2
andn r11, r10, r13
andn rcx, r8, r10
rorx rbx, rbx, 62
xor r11, r8
xor rcx, r9
xor rdx, [rdi+136]
andn r8, r9, r8
xor rsi, [rdi+128]
xor r12, [rdi+120]
andn r9, rbx, r9
xor rax, [rdi+152]
xor r8, rbx
rorx rsi, rsi, 28
andn rbx, r13, rbx
mov [rdi+168], r11
xor rbx, r10
rorx r15, r15, 37
rorx rax, rax, 54
mov [rdi+176], rbx
rorx rdx, rdx, 49
andn r10, rsi, rax
xor r10, r15
xor r9, r13
rorx r12, r12, 8
mov [rdi+184], r9
mov r13, r8
xor r13, [rdi+32]
xor rbx, [rdi+16]
xor r11, [rdi+8]
mov [rdi+120], r10
mov [rdi+160], rcx
xor rcx, [rdi+0]
xor rbx, [rdi+56]
mov [rdi+192], r8
andn r8, rdx, r12
andn r10, r15, rsi
xor r10, r12
xor rcx, [rdi+40]
andn r12, r12, r15
xor r12, rdx
xor rcx, [rdi+80]
andn rdx, rax, rdx
xor r13, [rdi+72]
xor r13, [rdi+112]
xor r11, [rdi+48]
xor r11, [rdi+88]
xor r9, [rdi+24]
xor r9, [rdi+64]
mov [rdi+144], r12
xor r8, rax
mov [rdi+136], r8
xor rdx, rsi
xor r9, [rdi+104]
mov [rdi+152], r10
xor rcx, [rdi+120]
mov [rdi+128], rdx
xor rbx, [rdi+96]
xor r11, [rdi+128]
xor r13, [rdi+152]
xor r9, [rdi+144]
xor rbx, [rdi+136]
mov rax, rcx
mov rcx, rbx
mov rbx, r11
mov rdx, r9
mov r8, r13
add r14, 16
test r14b, r14b
jne 20b
pop rsi
mov rbx, [rsi+392]
mov r12, [rsi+408]
mov r13, [rsi+416]
mov r14, [rsi+424]
mov r15, [rsi+432]
ret
.globl k_n11
.p2align 6
k_n11:
mov [rsi+392], rbx
mov [rsi+408], r12
mov [rsi+416], r13
mov [rsi+424], r14
mov [rsi+432], r15
movq xmm0, rsi
lea rsi, [rip+ks_rc]
mov r14, -192
mov rax, [rdi+0]
xor rax, [rdi+40]
xor rax, [rdi+80]
xor rax, [rdi+120]
xor rax, [rdi+160]
mov rbx, [rdi+8]
xor rbx, [rdi+48]
xor rbx, [rdi+88]
xor rbx, [rdi+128]
xor rbx, [rdi+168]
mov rcx, [rdi+16]
xor rcx, [rdi+56]
xor rcx, [rdi+96]
xor rcx, [rdi+136]
xor rcx, [rdi+176]
mov rdx, [rdi+24]
xor rdx, [rdi+64]
xor rdx, [rdi+104]
xor rdx, [rdi+144]
xor rdx, [rdi+184]
mov r8, [rdi+32]
xor r8, [rdi+72]
xor r8, [rdi+112]
xor r8, [rdi+152]
xor r8, [rdi+192]
.p2align 6
20:
rorx r9, rbx, 63
xor r9, r8
rorx r10, rcx, 63
rorx r11, rdx, 63
rorx r8, r8, 63
rorx r12, rax, 63
xor r10, rax
xor r11, rbx
xor r12, rdx
xor r8, rcx
mov rcx, r9
xor rcx, [rdi+0]
mov rdx, r10
xor rdx, [rdi+48]
mov rbx, r11
xor rbx, [rdi+96]
mov rax, r8
xor rax, [rdi+144]
mov r13, r12
xor r13, [rdi+192]
rorx rdx, rdx, 20
rorx rbx, rbx, 21
rorx rax, rax, 43
andn r15, rdx, rbx
rorx r13, r13, 50
xor r15, rcx
xor r15, [rsi+r14+192]
mov [rdi+0], r15
andn r15, rbx, rax
xor r15, rdx
mov [rdi+96], r15
andn r15, rax, r13
xor r15, rbx
andn rbx, r13, rcx
mov [rdi+192], r15
andn rdx, rcx, rdx
xor rbx, rax
mov rax, r8
xor rax, [rdi+24]
xor rdx, r13
mov [rdi+48], rbx
mov rbx, r12
xor rbx, [rdi+72]
mov [rdi+144], rdx
mov rdx, r9
xor rdx, [rdi+80]
rorx rax, rax, 36
mov r13, r10
xor r13, [rdi+128]
mov rcx, r11
xor rcx, [rdi+176]
rorx rbx, rbx, 44
rorx rdx, rdx, 61
rorx r13, r13, 19
rorx rcx, rcx, 3
andn r15, rbx, rdx
xor r15, rax
mov [rdi+128], r15
andn r15, rdx, r13
xor r15, rbx
mov [rdi+24], r15
andn r15, r13, rcx
xor r15, rdx
andn rdx, rcx, rax
xor rdx, r13
mov r13, r10
xor r13, [rdi+8]
mov [rdi+80], r15
andn rbx, rax, rbx
mov [rdi+176], rdx
xor rbx, rcx
mov [rdi+72], rbx
mov rbx, r11
xor rbx, [rdi+56]
mov rcx, r8
xor rcx, [rdi+104]
rorx r13, r13, 63
mov rdx, r12
xor rdx, [rdi+152]
mov rax, r9
xor rax, [rdi+160]
rorx rbx, rbx, 58
rorx rcx, rcx, 39
rorx rdx, rdx, 56
rorx rax, rax, 46
andn r15, rbx, rcx
xor r15, r13
mov [rdi+56], r15
andn r15, rcx, rdx
xor r15, rbx
mov [rdi+152], r15
andn r15, rdx, rax
xor r15, rcx
andn rcx, rax, r13
mov [rdi+8], r15
mov r15, r12
xor r15, [rdi+32]
xor rcx, rdx
andn rbx, r13, rbx
mov [rdi+104], rcx
xor rbx, rax
mov rax, r9
xor rax, [rdi+40]
mov [rdi+160], rbx
mov rbx, r10
xor rbx, [rdi+88]
mov rcx, r11
xor rcx, [rdi+136]
rorx r15, r15, 37
mov r13, r8
xor r13, [rdi+184]
rorx rax, rax, 28
rorx rbx, rbx, 54
rorx rcx, rcx, 49
rorx r13, r13, 8
andn rdx, rax, rbx
xor rdx, r15
mov [rdi+184], rdx
andn rdx, rbx, rcx
xor rdx, rax
mov [rdi+40], rdx
andn rdx, rcx, r13
xor r11, [rdi+16]
xor rdx, rbx
andn rbx, r13, r15
rorx r11, r11, 2
mov [rdi+136], rdx
andn rax, r15, rax
xor rbx, rcx
xor r8, [rdi+64]
mov [rdi+32], rbx
xor rax, r13
xor r12, [rdi+112]
mov [rdi+88], rax
xor r9, [rdi+120]
rorx r8, r8, 9
xor r10, [rdi+168]
rorx r12, r12, 25
rorx r9, r9, 23
rorx r10, r10, 62
andn rax, r8, r12
xor rax, r11
andn r13, r12, r9
xor r13, r8
andn rbx, r9, r10
xor rbx, r12
mov [rdi+168], r13
andn r12, r10, r11
andn r8, r11, r8
xor r12, r9
xor r8, r10
mov [rdi+64], rbx
mov r10, rax
xor r10, [rdi+0]
mov [rdi+16], r8
mov [rdi+120], r12
xor r13, [rdi+96]
xor r10, [rdi+128]
xor rbx, [rdi+192]
xor r13, [rdi+24]
mov [rdi+112], rax
xor r12, [rdi+48]
xor r10, [rdi+56]
xor r8, [rdi+144]
xor rbx, [rdi+80]
xor r13, [rdi+152]
xor r12, [rdi+176]
xor r10, [rdi+184]
xor r8, [rdi+72]
xor r8, [rdi+160]
xor rbx, [rdi+8]
xor r12, [rdi+104]
xor r13, [rdi+40]
xor rbx, [rdi+136]
xor r12, [rdi+32]
xor r8, [rdi+88]
rorx rax, r13, 63
rorx r9, rbx, 63
rorx r11, r12, 63
rorx rcx, r8, 63
rorx r15, r10, 63
xor rax, r8
xor r9, r10
xor r11, r13
xor rcx, rbx
xor r15, r12
mov r12, rax
xor r12, [rdi+0]
mov rbx, r9
xor rbx, [rdi+24]
mov r13, r11
xor r13, [rdi+8]
mov r10, rcx
xor r10, [rdi+32]
mov r8, r15
xor r8, [rdi+16]
rorx rbx, rbx, 20
rorx r13, r13, 21
rorx r10, r10, 43
rorx r8, r8, 50
andn rdx, rbx, r13
xor rdx, r12
xor rdx, [rsi+r14+200]
mov [rdi+0], rdx
andn rdx, r10, r8
xor rdx, r13
andn r13, r13, r10
xor r13, rbx
mov [rdi+8], r13
mov r13, rcx
xor r13, [rdi+48]
mov [rdi+16], rdx
mov rdx, r15
xor rdx, [rdi+72]
andn rbx, r12, rbx
andn r12, r8, r12
xor r12, r10
mov r10, rax
xor r10, [rdi+56]
mov [rdi+24], r12
mov r12, r9
xor r12, [rdi+40]
xor rbx, r8
rorx r13, r13, 36
mov r8, r11
xor r8, [rdi+64]
mov [rdi+32], rbx
rorx rdx, rdx, 44
rorx r10, r10, 61
rorx r12, r12, 19
rorx r8, r8, 3
andn rbx, rdx, r10
xor rbx, r13
mov [rdi+40], rbx
andn rbx, r10, r12
xor rbx, rdx
mov [rdi+48], rbx
andn rbx, r12, r8
xor rbx, r10
mov r10, r9
xor r10, [rdi+96]
mov [rdi+56], rbx
andn rbx, r8, r13
andn rdx, r13, rdx
mov r13, r11
xor r13, [rdi+80]
xor rbx, r12
mov r12, rcx
xor r12, [rdi+104]
xor rdx, r8
mov r8, r15
xor r8, [rdi+88]
mov [rdi+64], rbx
mov rbx, rax
xor rbx, [rdi+112]
rorx r10, r10, 63
mov [rdi+72], rdx
rorx r12, r12, 39
rorx r13, r13, 58
rorx r8, r8, 56
rorx rbx, rbx, 46
andn rdx, r13, r12
xor rdx, r10
mov [rdi+80], rdx
andn rdx, r12, r8
xor rdx, r13
mov [rdi+88], rdx
andn rdx, r8, rbx
xor rdx, r12
mov r12, r15
xor r12, [rdi+144]
mov [rdi+96], rdx
andn rdx, rbx, r10
xor rdx, r8
mov r8, rax
xor r8, [rdi+128]
andn r10, r10, r13
mov r13, r9
xor r13, [rdi+152]
mov [rdi+104], rdx
mov rdx, r11
xor rdx, [rdi+136]
xor r10, rbx
rorx r12, r12, 37
mov rbx, rcx
xor rbx, [rdi+120]
mov [rdi+112], r10
rorx r8, r8, 28
rorx r13, r13, 54
rorx rdx, rdx, 49
rorx rbx, rbx, 8
andn r10, r8, r13
xor r10, r12
xor r11, [rdi+192]
mov [rdi+120], r10
andn r10, r13, rdx
xor rcx, [rdi+176]
xor r15, [rdi+160]
xor r10, r8
mov [rdi+128], r10
andn r10, rdx, rbx
xor r10, r13
andn r13, rbx, r12
xor rax, [rdi+184]
mov [rdi+136], r10
xor r13, rdx
andn r8, r12, r8
mov [rdi+144], r13
rorx r11, r11, 2
xor r9, [rdi+168]
xor r8, rbx
rorx rcx, rcx, 9
rorx r15, r15, 25
mov [rdi+152], r8
rorx rax, rax, 23
rorx r9, r9, 62
andn r8, rcx, r15
xor r8, r11
andn rbx, r15, rax
xor rbx, rcx
mov [rdi+160], r8
andn r13, rax, r9
mov [rdi+168], rbx
xor r13, r15
andn r15, r9, r11
andn r11, r11, rcx
mov [rdi+176], r13
xor r11, r9
xor r15, rax
mov [rdi+184], r15
mov [rdi+192], r11
xor rbx, [rdi+8]
xor r8, [rdi+0]
xor r13, [rdi+16]
xor r15, [rdi+24]
xor rbx, [rdi+48]
xor r8, [rdi+40]
xor r11, [rdi+32]
xor r15, [rdi+64]
xor r13, [rdi+56]
xor rbx, [rdi+88]
xor r8, [rdi+80]
xor r13, [rdi+96]
xor r11, [rdi+72]
xor rbx, [rdi+128]
xor r15, [rdi+104]
xor r8, [rdi+120]
xor r13, [rdi+136]
xor r11, [rdi+112]
xor r11, [rdi+152]
xor r15, [rdi+144]
mov rax, r8
mov rcx, r13
mov rdx, r15
mov r8, r11
add r14, 16
jne 20b
movq rsi, xmm0
mov rbx, [rsi+392]
mov r12, [rsi+408]
mov r13, [rsi+416]
mov r14, [rsi+424]
mov r15, [rsi+432]
ret
.section .rodata
.p2align 8
.zero 64
ks_rc:
.quad 0x1
.quad 0x8082
.quad 0x800000000000808a
.quad 0x8000000080008000
.quad 0x808b
.quad 0x80000001
.quad 0x8000000080008081
.quad 0x8000000000008009
.quad 0x8a
.quad 0x88
.quad 0x80008009
.quad 0x8000000a
.quad 0x8000808b
.quad 0x800000000000008b
.quad 0x8000000000008089
.quad 0x8000000000008003
.quad 0x8000000000008002
.quad 0x8000000000000080
.quad 0x800a
.quad 0x800000008000000a
.quad 0x8000000080008081
.quad 0x8000000000008080
.quad 0x80000001
.quad 0x8000000080008008

.text
