mldsa_rowp:
sub sp, sp, #160
str d8, [sp, #0]
str d9, [sp, #8]
str d10, [sp, #16]
str d11, [sp, #24]
str d12, [sp, #32]
str d13, [sp, #40]
str d14, [sp, #48]
str d15, [sp, #56]
str x19, [sp, #64]
str x20, [sp, #72]
str x21, [sp, #80]
str x22, [sp, #88]
str x23, [sp, #96]
str x24, [sp, #104]
str x25, [sp, #112]
str x26, [sp, #120]
str x27, [sp, #128]
str x28, [sp, #136]
str x29, [sp, #144]
mov x29, x7
8:
ldr q0, [x29, #0]
ldr q1, [x29, #16]
ldr q2, [x29, #32]
ldr q3, [x29, #48]
ldr q4, [x29, #64]
ldr q5, [x29, #80]
ldr q6, [x29, #96]
ldr q7, [x29, #112]
ldr q8, [x29, #128]
ldr q9, [x29, #144]
ldr q10, [x29, #160]
ldr q11, [x29, #176]
ldr q12, [x29, #192]
ldr q13, [x29, #208]
ldr q14, [x29, #224]
ldr q15, [x29, #240]
ldr q16, [x29, #256]
ldr q17, [x29, #272]
ldr q18, [x29, #288]
ldr q19, [x29, #304]
ldr q20, [x29, #320]
ldr q21, [x29, #336]
ldr q22, [x29, #352]
ldr q23, [x29, #368]
8:
ldr q24, [x29, #384]
ldr q25, [x29, #400]
ldr q26, [x29, #416]
ldr q27, [x29, #432]
ldr q28, [x29, #448]
ldr q29, [x29, #464]
ldr q30, [x29, #480]
ldr q31, [x29, #496]
8:
mov x28, x0
movz x29, #0, lsl #0
movk x29, #0, lsl #16
add x0, x28, x29
movz x29, #20544, lsl #0
movk x29, #0, lsl #16
add x1, x28, x29
movz x29, #41088, lsl #0
movk x29, #0, lsl #16
add x2, x28, x29
movz x29, #61632, lsl #0
movk x29, #0, lsl #16
add x3, x28, x29
movz x10, #8, lsl #0
9:
ldr q0, [x0, #0]
ldr q4, [x1, #0]
add v0.4s, v0.4s, v4.4s
sub v4.4s, v0.4s, v16.4s
umin v0.4s, v0.4s, v4.4s
add v4.4s, v0.4s, v17.4s
ushr v4.4s, v4.4s, #13
ldr q1, [x0, #16]
ldr q5, [x1, #16]
add v1.4s, v1.4s, v5.4s
sub v5.4s, v1.4s, v16.4s
umin v1.4s, v1.4s, v5.4s
add v5.4s, v1.4s, v17.4s
ushr v5.4s, v5.4s, #13
ldr q2, [x0, #32]
ldr q6, [x1, #32]
add v2.4s, v2.4s, v6.4s
sub v6.4s, v2.4s, v16.4s
umin v2.4s, v2.4s, v6.4s
add v6.4s, v2.4s, v17.4s
ushr v6.4s, v6.4s, #13
ldr q3, [x0, #48]
ldr q7, [x1, #48]
add v3.4s, v3.4s, v7.4s
sub v7.4s, v3.4s, v16.4s
umin v3.4s, v3.4s, v7.4s
add v7.4s, v3.4s, v17.4s
ushr v7.4s, v7.4s, #13
uzp1 v4.8h, v4.8h, v5.8h
uzp1 v5.8h, v6.8h, v7.8h
rev32 v6.8h, v4.8h
sli v4.4s, v6.4s, #10
rev64 v6.4s, v4.4s
sli v4.2d, v6.2d, #20
rev32 v7.8h, v5.8h
sli v5.4s, v7.4s, #10
rev64 v7.4s, v5.4s
sli v5.2d, v7.2d, #20
tbl v6.16b, {v4.16b, v5.16b}, v19.16b
tbl v7.16b, {v4.16b, v5.16b}, v20.16b
str q6, [x2, #0]
add x2, x2, #4
str q7, [x2, #0]
add x2, x2, #16
uzp1 v0.8h, v0.8h, v1.8h
uzp1 v1.8h, v2.8h, v3.8h
sub v0.8h, v18.8h, v0.8h
sub v1.8h, v18.8h, v1.8h
rev32 v2.8h, v0.8h
sli v0.4s, v2.4s, #13
rev64 v2.4s, v0.4s
sli v0.2d, v2.2d, #26
rev32 v3.8h, v1.8h
sli v1.4s, v3.4s, #13
rev64 v3.4s, v1.4s
sli v1.2d, v3.2d, #26
zip1 v2.2d, v0.2d, v1.2d
zip2 v1.2d, v0.2d, v1.2d
ushr v3.2d, v2.2d, #48
sli v3.2d, v1.2d, #4
tbl v0.16b, {v2.16b, v3.16b}, v21.16b
tbl v1.16b, {v2.16b, v3.16b}, v22.16b
str q0, [x3, #0]
add x3, x3, #10
str q1, [x3, #0]
add x3, x3, #16
add x0, x0, #64
add x1, x1, #64
sub x10, x10, #1
cbnz x10, 9b
8:
ldr d8, [sp, #0]
ldr d9, [sp, #8]
ldr d10, [sp, #16]
ldr d11, [sp, #24]
ldr d12, [sp, #32]
ldr d13, [sp, #40]
ldr d14, [sp, #48]
ldr d15, [sp, #56]
ldr x19, [sp, #64]
ldr x20, [sp, #72]
ldr x21, [sp, #80]
ldr x22, [sp, #88]
ldr x23, [sp, #96]
ldr x24, [sp, #104]
ldr x25, [sp, #112]
ldr x26, [sp, #120]
ldr x27, [sp, #128]
ldr x28, [sp, #136]
ldr x29, [sp, #144]
add sp, sp, #160
ret
