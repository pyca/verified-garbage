#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_double_in_adx() {
    core::arch::naked_asm!(
        r#"mov rdx, QWORD PTR [rdi+832]
xor esi, esi
mulx r9, r8, QWORD PTR [rdi+840]
mulx r10, rax, QWORD PTR [rdi+848]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+856]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+864]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+872]
adcx r12, rax
adcx r13, rsi
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+840]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+848]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+872]
adox r13, rax
adcx r14, rsi
adox r14, rsi
mov rdx, QWORD PTR [rdi+848]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+856]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+872]
adox r14, rax
adcx r15, rsi
adox r15, rsi
mov rdx, QWORD PTR [rdi+856]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+864]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+872]
adox r15, rax
adcx r8, rsi
adox r8, rsi
mov rdx, QWORD PTR [rdi+864]
xor esi, esi
mulx r9, rax, QWORD PTR [rdi+872]
adox r8, rax
adcx r9, rsi
adox r9, rsi
xor esi, esi
mov rdx, QWORD PTR [rdi+832]
mulx rcx, rax, rdx
adcx rsi, rsi
adox rsi, rax
mov QWORD PTR [rdi+4048], rsi
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+840]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+848]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+856]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+864]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+872]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r8
mov QWORD PTR [rdi+1200], r9
mov QWORD PTR [rdi+1208], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor esi, esi
add rax, r13
adc rcx, rdx
adc rsi, rsi
sub r14, rax
sbb r15, rcx
sbb r10, rsi
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor esi, esi
add rax, r14
adc rcx, rdx
adc rsi, rsi
sub r15, rax
sbb r10, rcx
sbb r11, rsi
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor esi, esi
add rax, r15
adc rcx, rdx
adc rsi, rsi
sub r10, rax
sbb r11, rcx
sbb r12, rsi
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor esi, esi
add rax, r10
adc rcx, rdx
adc rsi, rsi
sub r11, rax
sbb r12, rcx
sbb r13, rsi
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor esi, esi
add rax, r11
adc rcx, rdx
adc rsi, rsi
sub r12, rax
sbb r13, rcx
sbb r14, rsi
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor esi, esi
add rax, r12
adc rcx, rdx
adc rsi, rsi
sub r13, rax
sbb r14, rcx
sbb r15, rsi
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1168]
adc r14, QWORD PTR [rdi+1176]
adc r15, QWORD PTR [rdi+1184]
adc r10, QWORD PTR [rdi+1192]
adc r11, QWORD PTR [rdi+1200]
adc r12, QWORD PTR [rdi+1208]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r8, rax
shl r8, 1
add r13, rcx
adc r14, rdx
adc r15, r8
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r10
mov QWORD PTR [rdi+1200], r11
mov QWORD PTR [rdi+1208], r12
mov rdx, QWORD PTR [rdi+784]
xor esi, esi
mulx r9, r8, QWORD PTR [rdi+792]
mulx r10, rax, QWORD PTR [rdi+800]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+808]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+816]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+824]
adcx r12, rax
adcx r13, rsi
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+792]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+800]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+824]
adox r13, rax
adcx r14, rsi
adox r14, rsi
mov rdx, QWORD PTR [rdi+800]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+808]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+824]
adox r14, rax
adcx r15, rsi
adox r15, rsi
mov rdx, QWORD PTR [rdi+808]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+816]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+824]
adox r15, rax
adcx r8, rsi
adox r8, rsi
mov rdx, QWORD PTR [rdi+816]
xor esi, esi
mulx r9, rax, QWORD PTR [rdi+824]
adox r8, rax
adcx r9, rsi
adox r9, rsi
xor esi, esi
mov rdx, QWORD PTR [rdi+784]
mulx rcx, rax, rdx
adcx rsi, rsi
adox rsi, rax
mov QWORD PTR [rdi+4048], rsi
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+792]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+800]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+808]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+816]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+824]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1216], r13
mov QWORD PTR [rdi+1224], r14
mov QWORD PTR [rdi+1232], r15
mov QWORD PTR [rdi+1240], r8
mov QWORD PTR [rdi+1248], r9
mov QWORD PTR [rdi+1256], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor esi, esi
add rax, r13
adc rcx, rdx
adc rsi, rsi
sub r14, rax
sbb r15, rcx
sbb r10, rsi
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor esi, esi
add rax, r14
adc rcx, rdx
adc rsi, rsi
sub r15, rax
sbb r10, rcx
sbb r11, rsi
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor esi, esi
add rax, r15
adc rcx, rdx
adc rsi, rsi
sub r10, rax
sbb r11, rcx
sbb r12, rsi
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor esi, esi
add rax, r10
adc rcx, rdx
adc rsi, rsi
sub r11, rax
sbb r12, rcx
sbb r13, rsi
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor esi, esi
add rax, r11
adc rcx, rdx
adc rsi, rsi
sub r12, rax
sbb r13, rcx
sbb r14, rsi
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor esi, esi
add rax, r12
adc rcx, rdx
adc rsi, rsi
sub r13, rax
sbb r14, rcx
sbb r15, rsi
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1216]
adc r14, QWORD PTR [rdi+1224]
adc r15, QWORD PTR [rdi+1232]
adc r10, QWORD PTR [rdi+1240]
adc r11, QWORD PTR [rdi+1248]
adc r12, QWORD PTR [rdi+1256]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r8, rax
shl r8, 1
add r13, rcx
adc r14, rdx
adc r15, r8
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1216], r13
mov QWORD PTR [rdi+1224], r14
mov QWORD PTR [rdi+1232], r15
mov QWORD PTR [rdi+1240], r10
mov QWORD PTR [rdi+1248], r11
mov QWORD PTR [rdi+1256], r12
mov r8, QWORD PTR [rdi+1216]
mov r9, QWORD PTR [rdi+1224]
mov r10, QWORD PTR [rdi+1232]
mov r11, QWORD PTR [rdi+1240]
mov r12, QWORD PTR [rdi+1248]
mov r13, QWORD PTR [rdi+1256]
xor r14d, r14d
add r8, QWORD PTR [rdi+1216]
adc r9, QWORD PTR [rdi+1224]
adc r10, QWORD PTR [rdi+1232]
adc r11, QWORD PTR [rdi+1240]
adc r12, QWORD PTR [rdi+1248]
adc r13, QWORD PTR [rdi+1256]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1216], r8
mov QWORD PTR [rdi+1224], r9
mov QWORD PTR [rdi+1232], r10
mov QWORD PTR [rdi+1240], r11
mov QWORD PTR [rdi+1248], r12
mov QWORD PTR [rdi+1256], r13
mov rdx, QWORD PTR [rdi+736]
xor esi, esi
mulx r9, r8, QWORD PTR [rdi+1216]
mulx r10, rax, QWORD PTR [rdi+1224]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1232]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1240]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1248]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1256]
adcx r13, rax
adcx r14, rsi
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor esi, esi
add rax, r8
adc rcx, rdx
adc rsi, rsi
sub r9, rax
sbb r10, rcx
sbb r11, rsi
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+744]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r14, rax
adcx r15, rcx
adox r15, rsi
adcx r8, rsi
adox r8, rsi
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor esi, esi
add rax, r9
adc rcx, rdx
adc rsi, rsi
sub r10, rax
sbb r11, rcx
sbb r12, rsi
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+752]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r15, rax
adcx r8, rcx
adox r8, rsi
adcx r9, rsi
adox r9, rsi
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor esi, esi
add rax, r10
adc rcx, rdx
adc rsi, rsi
sub r11, rax
sbb r12, rcx
sbb r13, rsi
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+760]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r8, rax
adcx r9, rcx
adox r9, rsi
adcx r10, rsi
adox r10, rsi
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor esi, esi
add rax, r11
adc rcx, rdx
adc rsi, rsi
sub r12, rax
sbb r13, rcx
sbb r14, rsi
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+768]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r9, rax
adcx r10, rcx
adox r10, rsi
adcx r11, rsi
adox r11, rsi
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor esi, esi
add rax, r12
adc rcx, rdx
adc rsi, rsi
sub r13, rax
sbb r14, rcx
sbb r15, rsi
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+776]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r10, rax
adcx r11, rcx
adox r11, rsi
adcx r12, rsi
adox r12, rsi
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor esi, esi
add rax, r13
adc rcx, rdx
adc rsi, rsi
sub r14, rax
sbb r15, rcx
sbb r8, rsi
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r12, rax
shl r12, 1
add r14, rcx
adc r15, rdx
adc r8, r12
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1264], r14
mov QWORD PTR [rdi+1272], r15
mov QWORD PTR [rdi+1280], r8
mov QWORD PTR [rdi+1288], r9
mov QWORD PTR [rdi+1296], r10
mov QWORD PTR [rdi+1304], r11
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
sub r8, QWORD PTR [rdi+1168]
sbb r9, QWORD PTR [rdi+1176]
sbb r10, QWORD PTR [rdi+1184]
sbb r11, QWORD PTR [rdi+1192]
sbb r12, QWORD PTR [rdi+1200]
sbb r13, QWORD PTR [rdi+1208]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1312], r8
mov QWORD PTR [rdi+1320], r9
mov QWORD PTR [rdi+1328], r10
mov QWORD PTR [rdi+1336], r11
mov QWORD PTR [rdi+1344], r12
mov QWORD PTR [rdi+1352], r13
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
xor r14d, r14d
add r8, QWORD PTR [rdi+1168]
adc r9, QWORD PTR [rdi+1176]
adc r10, QWORD PTR [rdi+1184]
adc r11, QWORD PTR [rdi+1192]
adc r12, QWORD PTR [rdi+1200]
adc r13, QWORD PTR [rdi+1208]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov rdx, QWORD PTR [rdi+1312]
xor esi, esi
mulx r9, r8, QWORD PTR [rdi+736]
mulx r10, rax, QWORD PTR [rdi+744]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+752]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+760]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+768]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+776]
adcx r13, rax
adcx r14, rsi
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor esi, esi
add rax, r8
adc rcx, rdx
adc rsi, rsi
sub r9, rax
sbb r10, rcx
sbb r11, rsi
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1320]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+736]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+744]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+752]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+760]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+768]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+776]
adox r14, rax
adcx r15, rcx
adox r15, rsi
adcx r8, rsi
adox r8, rsi
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor esi, esi
add rax, r9
adc rcx, rdx
adc rsi, rsi
sub r10, rax
sbb r11, rcx
sbb r12, rsi
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1328]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+736]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+744]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+752]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+760]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+768]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+776]
adox r15, rax
adcx r8, rcx
adox r8, rsi
adcx r9, rsi
adox r9, rsi
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor esi, esi
add rax, r10
adc rcx, rdx
adc rsi, rsi
sub r11, rax
sbb r12, rcx
sbb r13, rsi
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1336]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+736]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+744]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+752]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+760]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+768]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+776]
adox r8, rax
adcx r9, rcx
adox r9, rsi
adcx r10, rsi
adox r10, rsi
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor esi, esi
add rax, r11
adc rcx, rdx
adc rsi, rsi
sub r12, rax
sbb r13, rcx
sbb r14, rsi
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1344]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+736]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+744]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+752]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+760]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+768]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+776]
adox r9, rax
adcx r10, rcx
adox r10, rsi
adcx r11, rsi
adox r11, rsi
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor esi, esi
add rax, r12
adc rcx, rdx
adc rsi, rsi
sub r13, rax
sbb r14, rcx
sbb r15, rsi
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1352]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+736]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+744]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+752]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+760]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+768]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+776]
adox r10, rax
adcx r11, rcx
adox r11, rsi
adcx r12, rsi
adox r12, rsi
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor esi, esi
add rax, r13
adc rcx, rdx
adc rsi, rsi
sub r14, rax
sbb r15, rcx
sbb r8, rsi
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r12, rax
shl r12, 1
add r14, rcx
adc r15, rdx
adc r8, r12
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1312], r14
mov QWORD PTR [rdi+1320], r15
mov QWORD PTR [rdi+1328], r8
mov QWORD PTR [rdi+1336], r9
mov QWORD PTR [rdi+1344], r10
mov QWORD PTR [rdi+1352], r11
mov r8, QWORD PTR [rdi+1312]
mov r9, QWORD PTR [rdi+1320]
mov r10, QWORD PTR [rdi+1328]
mov r11, QWORD PTR [rdi+1336]
mov r12, QWORD PTR [rdi+1344]
mov r13, QWORD PTR [rdi+1352]
xor r14d, r14d
add r8, QWORD PTR [rdi+1312]
adc r9, QWORD PTR [rdi+1320]
adc r10, QWORD PTR [rdi+1328]
adc r11, QWORD PTR [rdi+1336]
adc r12, QWORD PTR [rdi+1344]
adc r13, QWORD PTR [rdi+1352]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
xor r14d, r14d
add r8, QWORD PTR [rdi+1312]
adc r9, QWORD PTR [rdi+1320]
adc r10, QWORD PTR [rdi+1328]
adc r11, QWORD PTR [rdi+1336]
adc r12, QWORD PTR [rdi+1344]
adc r13, QWORD PTR [rdi+1352]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1312], r8
mov QWORD PTR [rdi+1320], r9
mov QWORD PTR [rdi+1328], r10
mov QWORD PTR [rdi+1336], r11
mov QWORD PTR [rdi+1344], r12
mov QWORD PTR [rdi+1352], r13
mov r8, QWORD PTR [rdi+1264]
mov r9, QWORD PTR [rdi+1272]
mov r10, QWORD PTR [rdi+1280]
mov r11, QWORD PTR [rdi+1288]
mov r12, QWORD PTR [rdi+1296]
mov r13, QWORD PTR [rdi+1304]
xor r14d, r14d
add r8, QWORD PTR [rdi+1264]
adc r9, QWORD PTR [rdi+1272]
adc r10, QWORD PTR [rdi+1280]
adc r11, QWORD PTR [rdi+1288]
adc r12, QWORD PTR [rdi+1296]
adc r13, QWORD PTR [rdi+1304]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1264], r8
mov QWORD PTR [rdi+1272], r9
mov QWORD PTR [rdi+1280], r10
mov QWORD PTR [rdi+1288], r11
mov QWORD PTR [rdi+1296], r12
mov QWORD PTR [rdi+1304], r13
mov rdx, QWORD PTR [rdi+784]
xor esi, esi
mulx r9, r8, QWORD PTR [rdi+832]
mulx r10, rax, QWORD PTR [rdi+840]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+848]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+856]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+864]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+872]
adcx r13, rax
adcx r14, rsi
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor esi, esi
add rax, r8
adc rcx, rdx
adc rsi, rsi
sub r9, rax
sbb r10, rcx
sbb r11, rsi
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+792]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+832]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r14, rax
adcx r15, rcx
adox r15, rsi
adcx r8, rsi
adox r8, rsi
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor esi, esi
add rax, r9
adc rcx, rdx
adc rsi, rsi
sub r10, rax
sbb r11, rcx
sbb r12, rsi
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+800]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+832]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r15, rax
adcx r8, rcx
adox r8, rsi
adcx r9, rsi
adox r9, rsi
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor esi, esi
add rax, r10
adc rcx, rdx
adc rsi, rsi
sub r11, rax
sbb r12, rcx
sbb r13, rsi
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+808]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+832]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r8, rax
adcx r9, rcx
adox r9, rsi
adcx r10, rsi
adox r10, rsi
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor esi, esi
add rax, r11
adc rcx, rdx
adc rsi, rsi
sub r12, rax
sbb r13, rcx
sbb r14, rsi
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+816]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+832]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r9, rax
adcx r10, rcx
adox r10, rsi
adcx r11, rsi
adox r11, rsi
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor esi, esi
add rax, r12
adc rcx, rdx
adc rsi, rsi
sub r13, rax
sbb r14, rcx
sbb r15, rsi
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+824]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+832]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r10, rax
adcx r11, rcx
adox r11, rsi
adcx r12, rsi
adox r12, rsi
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor esi, esi
add rax, r13
adc rcx, rdx
adc rsi, rsi
sub r14, rax
sbb r15, rcx
sbb r8, rsi
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r12, rax
shl r12, 1
add r14, rcx
adc r15, rdx
adc r8, r12
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+832], r14
mov QWORD PTR [rdi+840], r15
mov QWORD PTR [rdi+848], r8
mov QWORD PTR [rdi+856], r9
mov QWORD PTR [rdi+864], r10
mov QWORD PTR [rdi+872], r11
mov r8, QWORD PTR [rdi+832]
mov r9, QWORD PTR [rdi+840]
mov r10, QWORD PTR [rdi+848]
mov r11, QWORD PTR [rdi+856]
mov r12, QWORD PTR [rdi+864]
mov r13, QWORD PTR [rdi+872]
xor r14d, r14d
add r8, QWORD PTR [rdi+832]
adc r9, QWORD PTR [rdi+840]
adc r10, QWORD PTR [rdi+848]
adc r11, QWORD PTR [rdi+856]
adc r12, QWORD PTR [rdi+864]
adc r13, QWORD PTR [rdi+872]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], r9
mov QWORD PTR [rdi+848], r10
mov QWORD PTR [rdi+856], r11
mov QWORD PTR [rdi+864], r12
mov QWORD PTR [rdi+872], r13
mov rdx, QWORD PTR [rdi+1312]
xor esi, esi
mulx r9, r8, QWORD PTR [rdi+1320]
mulx r10, rax, QWORD PTR [rdi+1328]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1336]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1344]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1352]
adcx r12, rax
adcx r13, rsi
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1320]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1352]
adox r13, rax
adcx r14, rsi
adox r14, rsi
mov rdx, QWORD PTR [rdi+1328]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1352]
adox r14, rax
adcx r15, rsi
adox r15, rsi
mov rdx, QWORD PTR [rdi+1336]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1352]
adox r15, rax
adcx r8, rsi
adox r8, rsi
mov rdx, QWORD PTR [rdi+1344]
xor esi, esi
mulx r9, rax, QWORD PTR [rdi+1352]
adox r8, rax
adcx r9, rsi
adox r9, rsi
xor esi, esi
mov rdx, QWORD PTR [rdi+1312]
mulx rcx, rax, rdx
adcx rsi, rsi
adox rsi, rax
mov QWORD PTR [rdi+4048], rsi
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1320]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1328]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1336]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1344]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1352]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+736], r13
mov QWORD PTR [rdi+744], r14
mov QWORD PTR [rdi+752], r15
mov QWORD PTR [rdi+760], r8
mov QWORD PTR [rdi+768], r9
mov QWORD PTR [rdi+776], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor esi, esi
add rax, r13
adc rcx, rdx
adc rsi, rsi
sub r14, rax
sbb r15, rcx
sbb r10, rsi
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor esi, esi
add rax, r14
adc rcx, rdx
adc rsi, rsi
sub r15, rax
sbb r10, rcx
sbb r11, rsi
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor esi, esi
add rax, r15
adc rcx, rdx
adc rsi, rsi
sub r10, rax
sbb r11, rcx
sbb r12, rsi
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor esi, esi
add rax, r10
adc rcx, rdx
adc rsi, rsi
sub r11, rax
sbb r12, rcx
sbb r13, rsi
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor esi, esi
add rax, r11
adc rcx, rdx
adc rsi, rsi
sub r12, rax
sbb r13, rcx
sbb r14, rsi
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor esi, esi
add rax, r12
adc rcx, rdx
adc rsi, rsi
sub r13, rax
sbb r14, rcx
sbb r15, rsi
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+736]
adc r14, QWORD PTR [rdi+744]
adc r15, QWORD PTR [rdi+752]
adc r10, QWORD PTR [rdi+760]
adc r11, QWORD PTR [rdi+768]
adc r12, QWORD PTR [rdi+776]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r8, rax
shl r8, 1
add r13, rcx
adc r14, rdx
adc r15, r8
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+736], r13
mov QWORD PTR [rdi+744], r14
mov QWORD PTR [rdi+752], r15
mov QWORD PTR [rdi+760], r10
mov QWORD PTR [rdi+768], r11
mov QWORD PTR [rdi+776], r12
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
sub r8, QWORD PTR [rdi+1264]
sbb r9, QWORD PTR [rdi+1272]
sbb r10, QWORD PTR [rdi+1280]
sbb r11, QWORD PTR [rdi+1288]
sbb r12, QWORD PTR [rdi+1296]
sbb r13, QWORD PTR [rdi+1304]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
sub r8, QWORD PTR [rdi+1264]
sbb r9, QWORD PTR [rdi+1272]
sbb r10, QWORD PTR [rdi+1280]
sbb r11, QWORD PTR [rdi+1288]
sbb r12, QWORD PTR [rdi+1296]
sbb r13, QWORD PTR [rdi+1304]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov r8, QWORD PTR [rdi+1264]
mov r9, QWORD PTR [rdi+1272]
mov r10, QWORD PTR [rdi+1280]
mov r11, QWORD PTR [rdi+1288]
mov r12, QWORD PTR [rdi+1296]
mov r13, QWORD PTR [rdi+1304]
sub r8, QWORD PTR [rdi+736]
sbb r9, QWORD PTR [rdi+744]
sbb r10, QWORD PTR [rdi+752]
sbb r11, QWORD PTR [rdi+760]
sbb r12, QWORD PTR [rdi+768]
sbb r13, QWORD PTR [rdi+776]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
mov rdx, QWORD PTR [rdi+1312]
xor esi, esi
mulx r9, r8, QWORD PTR [rdi+784]
mulx r10, rax, QWORD PTR [rdi+792]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+800]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+808]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+816]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+824]
adcx r13, rax
adcx r14, rsi
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor esi, esi
add rax, r8
adc rcx, rdx
adc rsi, rsi
sub r9, rax
sbb r10, rcx
sbb r11, rsi
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1320]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+784]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+792]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+800]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+824]
adox r14, rax
adcx r15, rcx
adox r15, rsi
adcx r8, rsi
adox r8, rsi
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor esi, esi
add rax, r9
adc rcx, rdx
adc rsi, rsi
sub r10, rax
sbb r11, rcx
sbb r12, rsi
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1328]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+784]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+792]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+800]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+824]
adox r15, rax
adcx r8, rcx
adox r8, rsi
adcx r9, rsi
adox r9, rsi
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor esi, esi
add rax, r10
adc rcx, rdx
adc rsi, rsi
sub r11, rax
sbb r12, rcx
sbb r13, rsi
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1336]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+784]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+792]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+800]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+824]
adox r8, rax
adcx r9, rcx
adox r9, rsi
adcx r10, rsi
adox r10, rsi
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor esi, esi
add rax, r11
adc rcx, rdx
adc rsi, rsi
sub r12, rax
sbb r13, rcx
sbb r14, rsi
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1344]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+784]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+792]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+800]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+824]
adox r9, rax
adcx r10, rcx
adox r10, rsi
adcx r11, rsi
adox r11, rsi
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor esi, esi
add rax, r12
adc rcx, rdx
adc rsi, rsi
sub r13, rax
sbb r14, rcx
sbb r15, rsi
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1352]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+784]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+792]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+800]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+824]
adox r10, rax
adcx r11, rcx
adox r11, rsi
adcx r12, rsi
adox r12, rsi
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor esi, esi
add rax, r13
adc rcx, rdx
adc rsi, rsi
sub r14, rax
sbb r15, rcx
sbb r8, rsi
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r12, rax
shl r12, 1
add r14, rcx
adc r15, rdx
adc r8, r12
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+784], r14
mov QWORD PTR [rdi+792], r15
mov QWORD PTR [rdi+800], r8
mov QWORD PTR [rdi+808], r9
mov QWORD PTR [rdi+816], r10
mov QWORD PTR [rdi+824], r11
mov rdx, QWORD PTR [rdi+1216]
xor esi, esi
mulx r9, r8, QWORD PTR [rdi+1224]
mulx r10, rax, QWORD PTR [rdi+1232]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1240]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1248]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1256]
adcx r12, rax
adcx r13, rsi
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1224]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1256]
adox r13, rax
adcx r14, rsi
adox r14, rsi
mov rdx, QWORD PTR [rdi+1232]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1256]
adox r14, rax
adcx r15, rsi
adox r15, rsi
mov rdx, QWORD PTR [rdi+1240]
xor esi, esi
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1256]
adox r15, rax
adcx r8, rsi
adox r8, rsi
mov rdx, QWORD PTR [rdi+1248]
xor esi, esi
mulx r9, rax, QWORD PTR [rdi+1256]
adox r8, rax
adcx r9, rsi
adox r9, rsi
xor esi, esi
mov rdx, QWORD PTR [rdi+1216]
mulx rcx, rax, rdx
adcx rsi, rsi
adox rsi, rax
mov QWORD PTR [rdi+4048], rsi
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1224]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1232]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1240]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1248]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1256]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1216], r13
mov QWORD PTR [rdi+1224], r14
mov QWORD PTR [rdi+1232], r15
mov QWORD PTR [rdi+1240], r8
mov QWORD PTR [rdi+1248], r9
mov QWORD PTR [rdi+1256], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor esi, esi
add rax, r13
adc rcx, rdx
adc rsi, rsi
sub r14, rax
sbb r15, rcx
sbb r10, rsi
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor esi, esi
add rax, r14
adc rcx, rdx
adc rsi, rsi
sub r15, rax
sbb r10, rcx
sbb r11, rsi
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor esi, esi
add rax, r15
adc rcx, rdx
adc rsi, rsi
sub r10, rax
sbb r11, rcx
sbb r12, rsi
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor esi, esi
add rax, r10
adc rcx, rdx
adc rsi, rsi
sub r11, rax
sbb r12, rcx
sbb r13, rsi
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor esi, esi
add rax, r11
adc rcx, rdx
adc rsi, rsi
sub r12, rax
sbb r13, rcx
sbb r14, rsi
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor esi, esi
add rax, r12
adc rcx, rdx
adc rsi, rsi
sub r13, rax
sbb r14, rcx
sbb r15, rsi
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1216]
adc r14, QWORD PTR [rdi+1224]
adc r15, QWORD PTR [rdi+1232]
adc r10, QWORD PTR [rdi+1240]
adc r11, QWORD PTR [rdi+1248]
adc r12, QWORD PTR [rdi+1256]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r8, rax
shl r8, 1
add r13, rcx
adc r14, rdx
adc r15, r8
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1216], r13
mov QWORD PTR [rdi+1224], r14
mov QWORD PTR [rdi+1232], r15
mov QWORD PTR [rdi+1240], r10
mov QWORD PTR [rdi+1248], r11
mov QWORD PTR [rdi+1256], r12
mov r8, QWORD PTR [rdi+1216]
mov r9, QWORD PTR [rdi+1224]
mov r10, QWORD PTR [rdi+1232]
mov r11, QWORD PTR [rdi+1240]
mov r12, QWORD PTR [rdi+1248]
mov r13, QWORD PTR [rdi+1256]
xor r14d, r14d
add r8, QWORD PTR [rdi+1216]
adc r9, QWORD PTR [rdi+1224]
adc r10, QWORD PTR [rdi+1232]
adc r11, QWORD PTR [rdi+1240]
adc r12, QWORD PTR [rdi+1248]
adc r13, QWORD PTR [rdi+1256]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1216], r8
mov QWORD PTR [rdi+1224], r9
mov QWORD PTR [rdi+1232], r10
mov QWORD PTR [rdi+1240], r11
mov QWORD PTR [rdi+1248], r12
mov QWORD PTR [rdi+1256], r13
mov r8, QWORD PTR [rdi+784]
mov r9, QWORD PTR [rdi+792]
mov r10, QWORD PTR [rdi+800]
mov r11, QWORD PTR [rdi+808]
mov r12, QWORD PTR [rdi+816]
mov r13, QWORD PTR [rdi+824]
sub r8, QWORD PTR [rdi+1216]
sbb r9, QWORD PTR [rdi+1224]
sbb r10, QWORD PTR [rdi+1232]
sbb r11, QWORD PTR [rdi+1240]
sbb r12, QWORD PTR [rdi+1248]
sbb r13, QWORD PTR [rdi+1256]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
ret
.p2align 6"#,
    )
}
