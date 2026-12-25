mldsa_uh1:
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
add x4, x28, x29
movz x29, #41088, lsl #0
movk x29, #0, lsl #16
add x1, x28, x29
movz x9, #1243, lsl #0
movz x11, #8, lsl #0
9:
ldr q0, [x0, #0]
ldr q1, [x0, #16]
ldr q2, [x0, #32]
ldr q3, [x0, #48]
sub v0.4s, v0.4s, v16.4s
sub v1.4s, v1.4s, v16.4s
sub v2.4s, v2.4s, v16.4s
sub v3.4s, v3.4s, v16.4s
tbl v0.16b, {v0.16b, v1.16b}, v17.16b
tbl v2.16b, {v2.16b, v3.16b}, v17.16b
sqrdmulh v0.8h, v0.8h, v18.8h
sqrdmulh v2.8h, v2.8h, v18.8h
uzp2 v4.16b, v0.16b, v2.16b
ldr q0, [x4, #0]
ldr q1, [x4, #16]
ldr q2, [x4, #32]
ldr q3, [x4, #48]
uzp1 v0.8h, v0.8h, v1.8h
uzp1 v2.8h, v2.8h, v3.8h
uzp1 v0.16b, v0.16b, v2.16b
eor v4.16b, v4.16b, v0.16b
add v4.16b, v4.16b, v19.16b
ushr v4.16b, v4.16b, #1
tbl v4.16b, {v20.16b, v21.16b, v22.16b}, v4.16b
ushr v0.8h, v4.8h, #8
sli v4.8h, v0.8h, #6
ushr v0.4s, v4.4s, #16
sli v4.4s, v0.4s, #12
ldr q0, [x0, #64]
ldr q1, [x0, #80]
ldr q2, [x0, #96]
ldr q3, [x0, #112]
sub v0.4s, v0.4s, v16.4s
sub v1.4s, v1.4s, v16.4s
sub v2.4s, v2.4s, v16.4s
sub v3.4s, v3.4s, v16.4s
tbl v0.16b, {v0.16b, v1.16b}, v17.16b
tbl v2.16b, {v2.16b, v3.16b}, v17.16b
sqrdmulh v0.8h, v0.8h, v18.8h
sqrdmulh v2.8h, v2.8h, v18.8h
uzp2 v5.16b, v0.16b, v2.16b
ldr q0, [x4, #64]
ldr q1, [x4, #80]
ldr q2, [x4, #96]
ldr q3, [x4, #112]
uzp1 v0.8h, v0.8h, v1.8h
uzp1 v2.8h, v2.8h, v3.8h
uzp1 v0.16b, v0.16b, v2.16b
eor v5.16b, v5.16b, v0.16b
add v5.16b, v5.16b, v19.16b
ushr v5.16b, v5.16b, #1
tbl v5.16b, {v20.16b, v21.16b, v22.16b}, v5.16b
ushr v0.8h, v5.8h, #8
sli v5.8h, v0.8h, #6
ushr v0.4s, v5.4s, #16
sli v5.4s, v0.4s, #12
tbl v0.16b, {v4.16b, v5.16b}, v23.16b
tbl v1.16b, {v5.16b}, v24.16b
str q0, [x1, #0]
umov x9, v1.d[0]
str x9, [x1, #16]
add x4, x4, #128
add x0, x0, #128
add x1, x1, #24
sub x11, x11, #1
cbnz x11, 9b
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
