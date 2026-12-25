mlkem_r4:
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
add x3, x28, x29
movz x29, #20544, lsl #0
movk x29, #0, lsl #16
add x0, x28, x29
movz x1, #0, lsl #0
movz x2, #0, lsl #0
movz x12, #0, lsl #0
movz x29, #49280, lsl #0
movk x29, #0, lsl #16
add x13, x28, x29
movz x29, #16576, lsl #0
movk x29, #1, lsl #16
add x14, x28, x29
movz x11, #8, lsl #0
9:
movi v21.2d, #0
movi v22.2d, #0
movi v23.2d, #0
movi v25.2d, #0
movi v26.2d, #0
movi v27.2d, #0
add x1, x13, #0
add x2, x14, #0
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
add x1, x13, #2176
add x2, x14, #544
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
movz x1, #4352, lsl #0 ; add x1, x13, x1
add x2, x14, #1088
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
movz x1, #6528, lsl #0 ; add x1, x13, x1
add x2, x14, #1632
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
ldr q28, [x3, #16]
sqdmulh v24.4s, v22.4s, v17.4s
mls v22.4s, v24.4s, v16.4s
mla v21.4s, v22.4s, v18.4s
sqdmulh v24.4s, v21.4s, v17.4s
mls v21.4s, v24.4s, v16.4s
sqdmulh v24.4s, v23.4s, v17.4s
mls v23.4s, v24.4s, v16.4s
sqdmulh v24.4s, v26.4s, v17.4s
mls v26.4s, v24.4s, v16.4s
mla v25.4s, v26.4s, v28.4s
sqdmulh v24.4s, v25.4s, v17.4s
mls v25.4s, v24.4s, v16.4s
sqdmulh v24.4s, v27.4s, v17.4s
mls v27.4s, v24.4s, v16.4s
uzp1 v0.8h, v21.8h, v25.8h
uzp1 v1.8h, v23.8h, v27.8h
zip1 v2.8h, v0.8h, v1.8h
zip2 v3.8h, v0.8h, v1.8h
str q2, [x0, #0]
str q3, [x0, #16]
add x0, x0, #32
add x3, x3, #32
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
