mldsa_d8k4:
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
add x13, x28, x29
movz x29, #20544, lsl #0
movk x29, #0, lsl #16
add x14, x28, x29
movz x29, #41088, lsl #0
movk x29, #0, lsl #16
add x0, x28, x29
movz x12, #8, lsl #0
9:
ldr q16, [x13, #0]
ldr q17, [x14, #0]
smull v18.2d, v16.2s, v17.2s
smull2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #1024]
ldr q17, [x14, #1024]
smull v29.2d, v16.2s, v17.2s
add v18.2d, v18.2d, v29.2d
smull2 v28.2d, v16.4s, v17.4s
add v19.2d, v19.2d, v28.2d
ldr q16, [x13, #2048]
ldr q17, [x14, #2048]
smull v27.2d, v16.2s, v17.2s
add v18.2d, v18.2d, v27.2d
smull2 v26.2d, v16.4s, v17.4s
add v19.2d, v19.2d, v26.2d
ldr q16, [x13, #3072]
ldr q17, [x14, #3072]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #4096]
ldr q17, [x14, #4096]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #5120]
ldr q17, [x14, #5120]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #6144]
ldr q17, [x14, #6144]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #7168]
ldr q17, [x14, #7168]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
uzp1 v20.4s, v18.4s, v19.4s
uzp2 v16.4s, v18.4s, v19.4s
mul v20.4s, v20.4s, v30.4s
sqdmulh v20.4s, v20.4s, v31.4s
sshr v20.4s, v20.4s, #1
sub v16.4s, v16.4s, v20.4s
str q16, [x0, #0]
add x0, x0, #16
add x13, x13, #16
add x14, x14, #16
sub x12, x12, #1
cbnz x12, 9b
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
