mlkem_mo:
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
add x27, x28, x29
movz x29, #20544, lsl #0
movk x29, #0, lsl #16
add x3, x28, x29
movz x29, #41088, lsl #0
movk x29, #0, lsl #16
add x0, x28, x29
movz x11, #8, lsl #0
movz x12, #0, lsl #0
movz x29, #3329, lsl #0
dup v16.8h, w29
movz x29, #62209, lsl #0
dup v17.8h, w29
9:
movz x1, #4312, lsl #0
add x1, x27, x1
movz x2, #8664, lsl #0
add x2, x27, x2
add x1, x1, x12
add x2, x2, x12
ldr q0, [x1, #0]
ldr q1, [x1, #16]
ldr q4, [x2, #0]
ldr q5, [x2, #16]
uzp1 v6.8h, v0.8h, v1.8h
uzp2 v7.8h, v0.8h, v1.8h
uzp1 v19.8h, v4.8h, v5.8h
uzp2 v20.8h, v4.8h, v5.8h
smull v21.4s, v6.4h, v19.4h
smull2 v25.4s, v6.8h, v19.8h
smull v22.4s, v7.4h, v20.4h
smull2 v26.4s, v7.8h, v20.8h
smull v23.4s, v6.4h, v20.4h
smull2 v27.4s, v6.8h, v20.8h
smlal v23.4s, v7.4h, v19.4h
smlal2 v27.4s, v7.8h, v19.8h
movz x1, #5944, lsl #0
add x1, x27, x1
movz x2, #9208, lsl #0
add x2, x27, x2
add x1, x1, x12
add x2, x2, x12
ldr q0, [x1, #0]
ldr q1, [x1, #16]
ldr q4, [x2, #0]
ldr q5, [x2, #16]
uzp1 v6.8h, v0.8h, v1.8h
uzp2 v7.8h, v0.8h, v1.8h
uzp1 v19.8h, v4.8h, v5.8h
uzp2 v20.8h, v4.8h, v5.8h
smlal v21.4s, v6.4h, v19.4h
smlal2 v25.4s, v6.8h, v19.8h
smlal v22.4s, v7.4h, v20.4h
smlal2 v26.4s, v7.8h, v20.8h
smlal v23.4s, v6.4h, v20.4h
smlal2 v27.4s, v6.8h, v20.8h
smlal v23.4s, v7.4h, v19.4h
smlal2 v27.4s, v7.8h, v19.8h
movz x1, #7576, lsl #0
add x1, x27, x1
movz x2, #9752, lsl #0
add x2, x27, x2
add x1, x1, x12
add x2, x2, x12
ldr q0, [x1, #0]
ldr q1, [x1, #16]
ldr q4, [x2, #0]
ldr q5, [x2, #16]
uzp1 v6.8h, v0.8h, v1.8h
uzp2 v7.8h, v0.8h, v1.8h
uzp1 v19.8h, v4.8h, v5.8h
uzp2 v20.8h, v4.8h, v5.8h
smlal v21.4s, v6.4h, v19.4h
smlal2 v25.4s, v6.8h, v19.8h
smlal v22.4s, v7.4h, v20.4h
smlal2 v26.4s, v7.8h, v20.8h
smlal v23.4s, v6.4h, v20.4h
smlal2 v27.4s, v6.8h, v20.8h
smlal v23.4s, v7.4h, v19.4h
smlal2 v27.4s, v7.8h, v19.8h
ldr q18, [x3, #0]
uzp1 v24.8h, v22.8h, v26.8h
uzp2 v22.8h, v22.8h, v26.8h
mul v24.8h, v24.8h, v17.8h
sqdmulh v24.8h, v24.8h, v16.8h
sshr v24.8h, v24.8h, #1
sub v22.8h, v22.8h, v24.8h
smlal v21.4s, v22.4h, v18.4h
smlal2 v25.4s, v22.8h, v18.8h
uzp1 v24.8h, v21.8h, v25.8h
uzp2 v0.8h, v21.8h, v25.8h
mul v24.8h, v24.8h, v17.8h
sqdmulh v24.8h, v24.8h, v16.8h
sshr v24.8h, v24.8h, #1
sub v0.8h, v0.8h, v24.8h
uzp1 v28.8h, v23.8h, v27.8h
uzp2 v1.8h, v23.8h, v27.8h
mul v28.8h, v28.8h, v17.8h
sqdmulh v28.8h, v28.8h, v16.8h
sshr v28.8h, v28.8h, #1
sub v1.8h, v1.8h, v28.8h
zip1 v2.8h, v0.8h, v1.8h
zip2 v3.8h, v0.8h, v1.8h
str q2, [x0, #0]
str q3, [x0, #16]
add x0, x0, #32
add x3, x3, #16
add x12, x12, #32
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

