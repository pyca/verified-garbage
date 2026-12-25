mldsa_ctail:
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
add x16, x28, x29
movz x17, #8, lsl #0
9:
eor3 v25.16b, v0.16b, v5.16b, v10.16b
eor3 v25.16b, v25.16b, v15.16b, v20.16b
eor3 v26.16b, v1.16b, v6.16b, v11.16b
eor3 v26.16b, v26.16b, v16.16b, v21.16b
eor3 v27.16b, v2.16b, v7.16b, v12.16b
eor3 v27.16b, v27.16b, v17.16b, v22.16b
eor3 v28.16b, v3.16b, v8.16b, v13.16b
eor3 v28.16b, v28.16b, v18.16b, v23.16b
eor3 v29.16b, v4.16b, v9.16b, v14.16b
eor3 v29.16b, v29.16b, v19.16b, v24.16b
rax1 v30.2d, v29.2d, v26.2d
rax1 v26.2d, v26.2d, v28.2d
rax1 v28.2d, v28.2d, v25.2d
rax1 v25.2d, v25.2d, v27.2d
rax1 v27.2d, v27.2d, v29.2d
eor v0.16b, v0.16b, v30.16b
xar v5.2d, v5.2d, v30.2d, #28
xar v10.2d, v10.2d, v30.2d, #61
xar v15.2d, v15.2d, v30.2d, #23
xar v20.2d, v20.2d, v30.2d, #46
xar v2.2d, v2.2d, v26.2d, #2
xar v7.2d, v7.2d, v26.2d, #58
xar v12.2d, v12.2d, v26.2d, #21
xar v17.2d, v17.2d, v26.2d, #49
xar v22.2d, v22.2d, v26.2d, #3
xar v4.2d, v4.2d, v28.2d, #37
xar v9.2d, v9.2d, v28.2d, #44
xar v14.2d, v14.2d, v28.2d, #25
xar v19.2d, v19.2d, v28.2d, #56
xar v24.2d, v24.2d, v28.2d, #50
xar v29.2d, v6.2d, v25.2d, #20
xar v31.2d, v18.2d, v27.2d, #43
bcax v6.16b, v31.16b, v0.16b, v24.16b
bcax v18.16b, v24.16b, v29.16b, v0.16b
bcax v24.16b, v12.16b, v24.16b, v31.16b
bcax v0.16b, v0.16b, v12.16b, v29.16b
bcax v12.16b, v29.16b, v31.16b, v12.16b
xar v29.2d, v16.2d, v25.2d, #19
xar v31.2d, v3.2d, v27.2d, #36
bcax v16.16b, v31.16b, v10.16b, v9.16b
bcax v3.16b, v9.16b, v29.16b, v10.16b
bcax v9.16b, v22.16b, v9.16b, v31.16b
bcax v10.16b, v10.16b, v22.16b, v29.16b
bcax v22.16b, v29.16b, v31.16b, v22.16b
xar v29.2d, v1.2d, v25.2d, #63
xar v31.2d, v13.2d, v27.2d, #39
bcax v1.16b, v31.16b, v20.16b, v19.16b
bcax v13.16b, v19.16b, v29.16b, v20.16b
bcax v19.16b, v7.16b, v19.16b, v31.16b
bcax v20.16b, v20.16b, v7.16b, v29.16b
bcax v7.16b, v29.16b, v31.16b, v7.16b
xar v29.2d, v11.2d, v25.2d, #54
xar v31.2d, v23.2d, v27.2d, #8
bcax v11.16b, v31.16b, v5.16b, v4.16b
bcax v23.16b, v4.16b, v29.16b, v5.16b
bcax v4.16b, v17.16b, v4.16b, v31.16b
bcax v5.16b, v5.16b, v17.16b, v29.16b
bcax v17.16b, v29.16b, v31.16b, v17.16b
xar v29.2d, v21.2d, v25.2d, #62
xar v31.2d, v8.2d, v27.2d, #9
bcax v21.16b, v31.16b, v15.16b, v14.16b
bcax v8.16b, v14.16b, v29.16b, v15.16b
bcax v14.16b, v2.16b, v14.16b, v31.16b
bcax v15.16b, v15.16b, v2.16b, v29.16b
bcax v2.16b, v29.16b, v31.16b, v2.16b
ldr q31, [x16, #0]
eor v0.16b, v0.16b, v31.16b
eor3 v25.16b, v0.16b, v16.16b, v7.16b
eor3 v25.16b, v25.16b, v23.16b, v14.16b
eor3 v26.16b, v12.16b, v3.16b, v19.16b
eor3 v26.16b, v26.16b, v5.16b, v21.16b
eor3 v27.16b, v24.16b, v10.16b, v1.16b
eor3 v27.16b, v27.16b, v17.16b, v8.16b
eor3 v28.16b, v6.16b, v22.16b, v13.16b
eor3 v28.16b, v28.16b, v4.16b, v15.16b
eor3 v29.16b, v18.16b, v9.16b, v20.16b
eor3 v29.16b, v29.16b, v11.16b, v2.16b
rax1 v30.2d, v29.2d, v26.2d
rax1 v26.2d, v26.2d, v28.2d
rax1 v28.2d, v28.2d, v25.2d
rax1 v25.2d, v25.2d, v27.2d
rax1 v27.2d, v27.2d, v29.2d
eor v0.16b, v0.16b, v30.16b
xar v16.2d, v16.2d, v30.2d, #28
xar v7.2d, v7.2d, v30.2d, #61
xar v23.2d, v23.2d, v30.2d, #23
xar v14.2d, v14.2d, v30.2d, #46
xar v24.2d, v24.2d, v26.2d, #2
xar v10.2d, v10.2d, v26.2d, #58
xar v1.2d, v1.2d, v26.2d, #21
xar v17.2d, v17.2d, v26.2d, #49
xar v8.2d, v8.2d, v26.2d, #3
xar v18.2d, v18.2d, v28.2d, #37
xar v9.2d, v9.2d, v28.2d, #44
xar v20.2d, v20.2d, v28.2d, #25
xar v11.2d, v11.2d, v28.2d, #56
xar v2.2d, v2.2d, v28.2d, #50
xar v29.2d, v3.2d, v25.2d, #20
xar v31.2d, v4.2d, v27.2d, #43
bcax v3.16b, v31.16b, v0.16b, v2.16b
bcax v4.16b, v2.16b, v29.16b, v0.16b
bcax v2.16b, v1.16b, v2.16b, v31.16b
bcax v0.16b, v0.16b, v1.16b, v29.16b
bcax v1.16b, v29.16b, v31.16b, v1.16b
xar v29.2d, v5.2d, v25.2d, #19
xar v31.2d, v6.2d, v27.2d, #36
bcax v5.16b, v31.16b, v7.16b, v9.16b
bcax v6.16b, v9.16b, v29.16b, v7.16b
bcax v9.16b, v8.16b, v9.16b, v31.16b
bcax v7.16b, v7.16b, v8.16b, v29.16b
bcax v8.16b, v29.16b, v31.16b, v8.16b
xar v29.2d, v12.2d, v25.2d, #63
xar v31.2d, v13.2d, v27.2d, #39
bcax v12.16b, v31.16b, v14.16b, v11.16b
bcax v13.16b, v11.16b, v29.16b, v14.16b
bcax v11.16b, v10.16b, v11.16b, v31.16b
bcax v14.16b, v14.16b, v10.16b, v29.16b
bcax v10.16b, v29.16b, v31.16b, v10.16b
xar v29.2d, v19.2d, v25.2d, #54
xar v31.2d, v15.2d, v27.2d, #8
bcax v19.16b, v31.16b, v16.16b, v18.16b
bcax v15.16b, v18.16b, v29.16b, v16.16b
bcax v18.16b, v17.16b, v18.16b, v31.16b
bcax v16.16b, v16.16b, v17.16b, v29.16b
bcax v17.16b, v29.16b, v31.16b, v17.16b
xar v29.2d, v21.2d, v25.2d, #62
xar v31.2d, v22.2d, v27.2d, #9
bcax v21.16b, v31.16b, v23.16b, v20.16b
bcax v22.16b, v20.16b, v29.16b, v23.16b
bcax v20.16b, v24.16b, v20.16b, v31.16b
bcax v23.16b, v23.16b, v24.16b, v29.16b
bcax v24.16b, v29.16b, v31.16b, v24.16b
ldr q31, [x16, #16]
eor v0.16b, v0.16b, v31.16b
add x16, x16, #32
sub x17, x17, #1
cbnz x17, 9b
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
