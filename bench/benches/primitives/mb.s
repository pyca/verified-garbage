.text
.globl mb_outer_cur
.p2align 6
mb_outer_cur:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    add x11, x1, #0
    add x1, x3, #0
    add x2, x0, #0
    ldr q25, [x1, #3840]
    ldr q26, [x1, #3856]
    ldr q27, [x1, #3872]
    ldr q28, [x1, #3888]
    movz x5, #8
20:
    ldr q0, [x11, #0]
    ldr q1, [x11, #128]
    ldr q5, [x11, #256]
    ldr q6, [x11, #384]
    ldr q7, [x11, #512]
    ldr q21, [x11, #640]
    ldr q22, [x11, #768]
    ldr q23, [x11, #896]
    dup v18.4s, v25.s[0]
    dup v19.4s, v25.s[1]
    sqdmulh v4.4s, v7.4s, v19.4s
    sqdmulh v29.4s, v21.4s, v19.4s
    sqdmulh v30.4s, v22.4s, v19.4s
    sqdmulh v31.4s, v23.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mul v21.4s, v21.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    mul v23.4s, v23.4s, v18.4s
    mls v7.4s, v4.4s, v16.4s
    mls v21.4s, v29.4s, v16.4s
    mls v22.4s, v30.4s, v16.4s
    mls v23.4s, v31.4s, v16.4s
    sub v24.4s, v0.4s, v7.4s
    add v0.4s, v0.4s, v7.4s
    sub v7.4s, v1.4s, v21.4s
    add v1.4s, v1.4s, v21.4s
    sub v21.4s, v5.4s, v22.4s
    add v5.4s, v5.4s, v22.4s
    sub v22.4s, v6.4s, v23.4s
    add v6.4s, v6.4s, v23.4s
    dup v18.4s, v25.s[2]
    dup v19.4s, v25.s[3]
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v29.4s, v6.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mul v6.4s, v6.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    mls v6.4s, v29.4s, v16.4s
    sub v23.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    sub v5.4s, v1.4s, v6.4s
    add v1.4s, v1.4s, v6.4s
    dup v18.4s, v26.s[0]
    dup v19.4s, v26.s[1]
    sqdmulh v4.4s, v21.4s, v19.4s
    sqdmulh v29.4s, v22.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    mls v21.4s, v4.4s, v16.4s
    mls v22.4s, v29.4s, v16.4s
    sub v6.4s, v24.4s, v21.4s
    add v24.4s, v24.4s, v21.4s
    sub v21.4s, v7.4s, v22.4s
    add v7.4s, v7.4s, v22.4s
    dup v18.4s, v26.s[2]
    dup v19.4s, v26.s[3]
    sqdmulh v4.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v4.4s, v16.4s
    sub v22.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    dup v18.4s, v27.s[0]
    dup v19.4s, v27.s[1]
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    sub v1.4s, v23.4s, v5.4s
    add v23.4s, v23.4s, v5.4s
    dup v18.4s, v27.s[2]
    dup v19.4s, v27.s[3]
    sqdmulh v4.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v4.4s, v16.4s
    sub v5.4s, v24.4s, v7.4s
    add v24.4s, v24.4s, v7.4s
    dup v18.4s, v28.s[0]
    dup v19.4s, v28.s[1]
    sqdmulh v4.4s, v21.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mls v21.4s, v4.4s, v16.4s
    sub v7.4s, v6.4s, v21.4s
    add v6.4s, v6.4s, v21.4s
    str q0, [x2, #0]
    str q22, [x2, #128]
    str q23, [x2, #256]
    str q1, [x2, #384]
    str q24, [x2, #512]
    str q5, [x2, #640]
    str q6, [x2, #768]
    str q7, [x2, #896]
    add x2, x2, #16
    add x11, x11, #16
    sub x5, x5, #1
    cbnz x5, 20b
    ret
.globl mb_outer_hoist
.p2align 6
mb_outer_hoist:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    add x11, x1, #0
    add x1, x3, #0
    add x2, x0, #0
    ldr q2, [x1, #3904]
    ldr q3, [x1, #3920]
    ldr q4, [x1, #3936]
    ldr q17, [x1, #3952]
    ldr q18, [x1, #3968]
    ldr q19, [x1, #3984]
    ldr q20, [x1, #4000]
    ldr q25, [x1, #4016]
    ldr q26, [x1, #4032]
    ldr q27, [x1, #4048]
    ldr q28, [x1, #4064]
    ldr q29, [x1, #4080]
    ldr q30, [x1, #4096]
    ldr q31, [x1, #4112]
    movz x5, #8
20:
    ldr q0, [x11, #0]
    ldr q1, [x11, #128]
    ldr q5, [x11, #256]
    ldr q6, [x11, #384]
    ldr q7, [x11, #512]
    ldr q21, [x11, #640]
    ldr q22, [x11, #768]
    ldr q23, [x11, #896]
    sqdmulh v24.4s, v7.4s, v3.4s
    mul v7.4s, v7.4s, v2.4s
    mls v7.4s, v24.4s, v16.4s
    sub v24.4s, v0.4s, v7.4s
    add v0.4s, v0.4s, v7.4s
    sqdmulh v7.4s, v21.4s, v3.4s
    mul v21.4s, v21.4s, v2.4s
    mls v21.4s, v7.4s, v16.4s
    sub v7.4s, v1.4s, v21.4s
    add v1.4s, v1.4s, v21.4s
    sqdmulh v21.4s, v22.4s, v3.4s
    mul v22.4s, v22.4s, v2.4s
    mls v22.4s, v21.4s, v16.4s
    sub v21.4s, v5.4s, v22.4s
    add v5.4s, v5.4s, v22.4s
    sqdmulh v22.4s, v23.4s, v3.4s
    mul v23.4s, v23.4s, v2.4s
    mls v23.4s, v22.4s, v16.4s
    sub v22.4s, v6.4s, v23.4s
    add v6.4s, v6.4s, v23.4s
    sqdmulh v23.4s, v5.4s, v17.4s
    mul v5.4s, v5.4s, v4.4s
    mls v5.4s, v23.4s, v16.4s
    sub v23.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v17.4s
    mul v6.4s, v6.4s, v4.4s
    mls v6.4s, v5.4s, v16.4s
    sub v5.4s, v1.4s, v6.4s
    add v1.4s, v1.4s, v6.4s
    sqdmulh v6.4s, v21.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mls v21.4s, v6.4s, v16.4s
    sub v6.4s, v24.4s, v21.4s
    add v24.4s, v24.4s, v21.4s
    sqdmulh v21.4s, v22.4s, v19.4s
    mul v22.4s, v22.4s, v18.4s
    mls v22.4s, v21.4s, v16.4s
    sub v21.4s, v7.4s, v22.4s
    add v7.4s, v7.4s, v22.4s
    sqdmulh v22.4s, v1.4s, v25.4s
    mul v1.4s, v1.4s, v20.4s
    mls v1.4s, v22.4s, v16.4s
    sub v22.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    sqdmulh v1.4s, v5.4s, v27.4s
    mul v5.4s, v5.4s, v26.4s
    mls v5.4s, v1.4s, v16.4s
    sub v1.4s, v23.4s, v5.4s
    add v23.4s, v23.4s, v5.4s
    sqdmulh v5.4s, v7.4s, v29.4s
    mul v7.4s, v7.4s, v28.4s
    mls v7.4s, v5.4s, v16.4s
    sub v5.4s, v24.4s, v7.4s
    add v24.4s, v24.4s, v7.4s
    sqdmulh v7.4s, v21.4s, v31.4s
    mul v21.4s, v21.4s, v30.4s
    mls v21.4s, v7.4s, v16.4s
    sub v7.4s, v6.4s, v21.4s
    add v6.4s, v6.4s, v21.4s
    str q0, [x2, #0]
    str q22, [x2, #128]
    str q23, [x2, #256]
    str q1, [x2, #384]
    str q24, [x2, #512]
    str q5, [x2, #640]
    str q6, [x2, #768]
    str q7, [x2, #896]
    add x2, x2, #16
    add x11, x11, #16
    sub x5, x5, #1
    cbnz x5, 20b
    ret
.globl mb_outer_hoist_sched
.p2align 6
mb_outer_hoist_sched:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    add x11, x1, #0
    add x1, x3, #0
    add x2, x0, #0
    ldr q2, [x1, #3904]
    ldr q3, [x1, #3920]
    ldr q4, [x1, #3936]
    ldr q17, [x1, #3952]
    ldr q18, [x1, #3968]
    ldr q19, [x1, #3984]
    ldr q20, [x1, #4000]
    ldr q25, [x1, #4016]
    ldr q26, [x1, #4032]
    ldr q27, [x1, #4048]
    ldr q28, [x1, #4064]
    ldr q29, [x1, #4080]
    ldr q30, [x1, #4096]
    ldr q31, [x1, #4112]
    movz x5, #8
20:
    ldr q7, [x11, #512]
    ldr q0, [x11, #0]
    sub x5, x5, #1
    ldr q21, [x11, #640]
    ldr q1, [x11, #128]
    ldr q22, [x11, #768]
    ldr q5, [x11, #256]
    ldr q23, [x11, #896]
    ldr q6, [x11, #384]
    add x11, x11, #16
    sqdmulh v24.4s, v7.4s, v3.4s
    mul v7.4s, v7.4s, v2.4s
    mls v7.4s, v24.4s, v16.4s
    sub v24.4s, v0.4s, v7.4s
    add v0.4s, v0.4s, v7.4s
    sqdmulh v7.4s, v21.4s, v3.4s
    mul v21.4s, v21.4s, v2.4s
    mls v21.4s, v7.4s, v16.4s
    sub v7.4s, v1.4s, v21.4s
    add v1.4s, v1.4s, v21.4s
    sqdmulh v21.4s, v22.4s, v3.4s
    mul v22.4s, v22.4s, v2.4s
    mls v22.4s, v21.4s, v16.4s
    sub v21.4s, v5.4s, v22.4s
    add v5.4s, v5.4s, v22.4s
    sqdmulh v22.4s, v23.4s, v3.4s
    mul v23.4s, v23.4s, v2.4s
    mls v23.4s, v22.4s, v16.4s
    sub v22.4s, v6.4s, v23.4s
    add v6.4s, v6.4s, v23.4s
    sqdmulh v23.4s, v5.4s, v17.4s
    mul v5.4s, v5.4s, v4.4s
    mls v5.4s, v23.4s, v16.4s
    sub v23.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v17.4s
    mul v6.4s, v6.4s, v4.4s
    mls v6.4s, v5.4s, v16.4s
    sub v5.4s, v1.4s, v6.4s
    add v1.4s, v1.4s, v6.4s
    sqdmulh v6.4s, v21.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mls v21.4s, v6.4s, v16.4s
    sub v6.4s, v24.4s, v21.4s
    add v24.4s, v24.4s, v21.4s
    sqdmulh v21.4s, v22.4s, v19.4s
    mul v22.4s, v22.4s, v18.4s
    mls v22.4s, v21.4s, v16.4s
    sub v21.4s, v7.4s, v22.4s
    add v7.4s, v7.4s, v22.4s
    sqdmulh v22.4s, v1.4s, v25.4s
    mul v1.4s, v1.4s, v20.4s
    mls v1.4s, v22.4s, v16.4s
    sub v22.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    sqdmulh v1.4s, v5.4s, v27.4s
    mul v5.4s, v5.4s, v26.4s
    str q0, [x2, #0]
    str q22, [x2, #128]
    mls v5.4s, v1.4s, v16.4s
    sub v1.4s, v23.4s, v5.4s
    add v23.4s, v23.4s, v5.4s
    sqdmulh v5.4s, v7.4s, v29.4s
    mul v7.4s, v7.4s, v28.4s
    str q23, [x2, #256]
    str q1, [x2, #384]
    mls v7.4s, v5.4s, v16.4s
    sub v5.4s, v24.4s, v7.4s
    add v24.4s, v24.4s, v7.4s
    sqdmulh v7.4s, v21.4s, v31.4s
    mul v21.4s, v21.4s, v30.4s
    str q24, [x2, #512]
    str q5, [x2, #640]
    mls v21.4s, v7.4s, v16.4s
    sub v7.4s, v6.4s, v21.4s
    add v6.4s, v6.4s, v21.4s
    str q6, [x2, #768]
    str q7, [x2, #896]
    add x2, x2, #16
    cbnz x5, 20b
    ret
.globl mb_outer_load
.p2align 6
mb_outer_load:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    add x11, x1, #0
    add x1, x3, #0
    add x2, x0, #0
    add x1, x1, #3904
    movz x5, #8
20:
    ldr q0, [x11, #0]
    ldr q1, [x11, #128]
    ldr q5, [x11, #256]
    ldr q6, [x11, #384]
    ldr q7, [x11, #512]
    ldr q21, [x11, #640]
    ldr q22, [x11, #768]
    ldr q23, [x11, #896]
    ldr q18, [x1, #0]
    ldr q19, [x1, #16]
    sqdmulh v4.4s, v7.4s, v19.4s
    sqdmulh v29.4s, v21.4s, v19.4s
    sqdmulh v30.4s, v22.4s, v19.4s
    sqdmulh v31.4s, v23.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mul v21.4s, v21.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    mul v23.4s, v23.4s, v18.4s
    mls v7.4s, v4.4s, v16.4s
    mls v21.4s, v29.4s, v16.4s
    mls v22.4s, v30.4s, v16.4s
    mls v23.4s, v31.4s, v16.4s
    sub v24.4s, v0.4s, v7.4s
    add v0.4s, v0.4s, v7.4s
    sub v7.4s, v1.4s, v21.4s
    add v1.4s, v1.4s, v21.4s
    sub v21.4s, v5.4s, v22.4s
    add v5.4s, v5.4s, v22.4s
    sub v22.4s, v6.4s, v23.4s
    add v6.4s, v6.4s, v23.4s
    ldr q18, [x1, #32]
    ldr q19, [x1, #48]
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v29.4s, v6.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mul v6.4s, v6.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    mls v6.4s, v29.4s, v16.4s
    sub v23.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    sub v5.4s, v1.4s, v6.4s
    add v1.4s, v1.4s, v6.4s
    ldr q18, [x1, #64]
    ldr q19, [x1, #80]
    sqdmulh v4.4s, v21.4s, v19.4s
    sqdmulh v29.4s, v22.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    mls v21.4s, v4.4s, v16.4s
    mls v22.4s, v29.4s, v16.4s
    sub v6.4s, v24.4s, v21.4s
    add v24.4s, v24.4s, v21.4s
    sub v21.4s, v7.4s, v22.4s
    add v7.4s, v7.4s, v22.4s
    ldr q18, [x1, #96]
    ldr q19, [x1, #112]
    sqdmulh v4.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v4.4s, v16.4s
    sub v22.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    ldr q18, [x1, #128]
    ldr q19, [x1, #144]
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    sub v1.4s, v23.4s, v5.4s
    add v23.4s, v23.4s, v5.4s
    ldr q18, [x1, #160]
    ldr q19, [x1, #176]
    sqdmulh v4.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v4.4s, v16.4s
    sub v5.4s, v24.4s, v7.4s
    add v24.4s, v24.4s, v7.4s
    ldr q18, [x1, #192]
    ldr q19, [x1, #208]
    sqdmulh v4.4s, v21.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mls v21.4s, v4.4s, v16.4s
    sub v7.4s, v6.4s, v21.4s
    add v6.4s, v6.4s, v21.4s
    str q0, [x2, #0]
    str q22, [x2, #128]
    str q23, [x2, #256]
    str q1, [x2, #384]
    str q24, [x2, #512]
    str q5, [x2, #640]
    str q6, [x2, #768]
    str q7, [x2, #896]
    add x2, x2, #16
    add x11, x11, #16
    sub x5, x5, #1
    cbnz x5, 20b
    ret
.globl mb_outer_load_sched
.p2align 6
mb_outer_load_sched:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    add x11, x1, #0
    add x1, x3, #0
    add x2, x0, #0
    add x1, x1, #3904
    movz x5, #8
20:
    ldr q19, [x1, #16]
    ldr q21, [x11, #640]
    sub x5, x5, #1
    ldr q22, [x11, #768]
    ldr q18, [x1, #0]
    ldr q23, [x11, #896]
    ldr q7, [x11, #512]
    ldr q5, [x11, #256]
    ldr q6, [x11, #384]
    ldr q1, [x11, #128]
    ldr q0, [x11, #0]
    add x11, x11, #16
    sqdmulh v29.4s, v21.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    sqdmulh v31.4s, v23.4s, v19.4s
    mul v23.4s, v23.4s, v18.4s
    sqdmulh v4.4s, v7.4s, v19.4s
    mls v21.4s, v29.4s, v16.4s
    mul v7.4s, v7.4s, v18.4s
    mls v23.4s, v31.4s, v16.4s
    sqdmulh v30.4s, v22.4s, v19.4s
    ldr q19, [x1, #48]
    mul v22.4s, v22.4s, v18.4s
    ldr q18, [x1, #32]
    mls v7.4s, v4.4s, v16.4s
    mls v22.4s, v30.4s, v16.4s
    sub v24.4s, v0.4s, v7.4s
    add v0.4s, v0.4s, v7.4s
    sub v7.4s, v1.4s, v21.4s
    add v1.4s, v1.4s, v21.4s
    sub v21.4s, v5.4s, v22.4s
    add v5.4s, v5.4s, v22.4s
    sub v22.4s, v6.4s, v23.4s
    add v6.4s, v6.4s, v23.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v29.4s, v6.4s, v19.4s
    ldr q19, [x1, #80]
    mul v6.4s, v6.4s, v18.4s
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x1, #64]
    mls v6.4s, v29.4s, v16.4s
    sqdmulh v29.4s, v22.4s, v19.4s
    mls v5.4s, v4.4s, v16.4s
    sqdmulh v4.4s, v21.4s, v19.4s
    ldr q19, [x1, #112]
    mul v21.4s, v21.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    ldr q18, [x1, #96]
    sub v23.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    sub v5.4s, v1.4s, v6.4s
    add v1.4s, v1.4s, v6.4s
    mls v21.4s, v4.4s, v16.4s
    sqdmulh v4.4s, v1.4s, v19.4s
    ldr q19, [x1, #144]
    mls v22.4s, v29.4s, v16.4s
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x1, #128]
    sub v6.4s, v24.4s, v21.4s
    add v24.4s, v24.4s, v21.4s
    sub v21.4s, v7.4s, v22.4s
    add v7.4s, v7.4s, v22.4s
    mls v1.4s, v4.4s, v16.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    ldr q19, [x1, #176]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x1, #160]
    sub v22.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    mls v5.4s, v4.4s, v16.4s
    str q0, [x2, #0]
    sqdmulh v4.4s, v7.4s, v19.4s
    ldr q19, [x1, #208]
    str q22, [x2, #128]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #192]
    sub v1.4s, v23.4s, v5.4s
    add v23.4s, v23.4s, v5.4s
    mls v7.4s, v4.4s, v16.4s
    str q23, [x2, #256]
    sqdmulh v4.4s, v21.4s, v19.4s
    str q1, [x2, #384]
    mul v21.4s, v21.4s, v18.4s
    sub v5.4s, v24.4s, v7.4s
    add v24.4s, v24.4s, v7.4s
    mls v21.4s, v4.4s, v16.4s
    str q5, [x2, #640]
    str q24, [x2, #512]
    sub v7.4s, v6.4s, v21.4s
    add v6.4s, v6.4s, v21.4s
    str q6, [x2, #768]
    str q7, [x2, #896]
    add x2, x2, #16
    cbnz x5, 20b
    ret
.globl mb_outer_w2
.p2align 6
mb_outer_w2:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    add x11, x1, #0
    add x1, x3, #0
    add x2, x0, #0
    add x1, x1, #3872
    movz x5, #4
20:
    ldr q0, [x11, #0]
    ldr q20, [x11, #16]
    ldr q1, [x11, #128]
    ldr q21, [x11, #144]
    ldr q2, [x11, #256]
    ldr q22, [x11, #272]
    ldr q3, [x11, #384]
    ldr q23, [x11, #400]
    ldr q4, [x11, #512]
    ldr q24, [x11, #528]
    ldr q5, [x11, #640]
    ldr q25, [x11, #656]
    ldr q6, [x11, #768]
    ldr q26, [x11, #784]
    ldr q7, [x11, #896]
    ldr q27, [x11, #912]
    ldr q18, [x1, #32]
    ldr q19, [x1, #48]
    sqdmulh v28.4s, v4.4s, v19.4s
    mul v4.4s, v4.4s, v18.4s
    mls v4.4s, v28.4s, v16.4s
    sub v28.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sqdmulh v29.4s, v24.4s, v19.4s
    mul v24.4s, v24.4s, v18.4s
    mls v24.4s, v29.4s, v16.4s
    sub v29.4s, v20.4s, v24.4s
    add v20.4s, v20.4s, v24.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    sub v4.4s, v1.4s, v5.4s
    add v1.4s, v1.4s, v5.4s
    sqdmulh v24.4s, v25.4s, v19.4s
    mul v25.4s, v25.4s, v18.4s
    mls v25.4s, v24.4s, v16.4s
    sub v24.4s, v21.4s, v25.4s
    add v21.4s, v21.4s, v25.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    mul v6.4s, v6.4s, v18.4s
    mls v6.4s, v5.4s, v16.4s
    sub v5.4s, v2.4s, v6.4s
    add v2.4s, v2.4s, v6.4s
    sqdmulh v25.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v25.4s, v16.4s
    sub v25.4s, v22.4s, v26.4s
    add v22.4s, v22.4s, v26.4s
    sqdmulh v6.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v6.4s, v16.4s
    sub v6.4s, v3.4s, v7.4s
    add v3.4s, v3.4s, v7.4s
    sqdmulh v26.4s, v27.4s, v19.4s
    mul v27.4s, v27.4s, v18.4s
    mls v27.4s, v26.4s, v16.4s
    sub v26.4s, v23.4s, v27.4s
    add v23.4s, v23.4s, v27.4s
    ldr q18, [x1, #64]
    ldr q19, [x1, #80]
    sqdmulh v7.4s, v2.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mls v2.4s, v7.4s, v16.4s
    sub v7.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sqdmulh v27.4s, v22.4s, v19.4s
    mul v22.4s, v22.4s, v18.4s
    mls v22.4s, v27.4s, v16.4s
    sub v27.4s, v20.4s, v22.4s
    add v20.4s, v20.4s, v22.4s
    sqdmulh v2.4s, v3.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mls v3.4s, v2.4s, v16.4s
    sub v2.4s, v1.4s, v3.4s
    add v1.4s, v1.4s, v3.4s
    sqdmulh v22.4s, v23.4s, v19.4s
    mul v23.4s, v23.4s, v18.4s
    mls v23.4s, v22.4s, v16.4s
    sub v22.4s, v21.4s, v23.4s
    add v21.4s, v21.4s, v23.4s
    ldr q18, [x1, #96]
    ldr q19, [x1, #112]
    sqdmulh v3.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v3.4s, v16.4s
    sub v3.4s, v28.4s, v5.4s
    add v28.4s, v28.4s, v5.4s
    sqdmulh v23.4s, v25.4s, v19.4s
    mul v25.4s, v25.4s, v18.4s
    mls v25.4s, v23.4s, v16.4s
    sub v23.4s, v29.4s, v25.4s
    add v29.4s, v29.4s, v25.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    mul v6.4s, v6.4s, v18.4s
    mls v6.4s, v5.4s, v16.4s
    sub v5.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    sqdmulh v25.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v25.4s, v16.4s
    sub v25.4s, v24.4s, v26.4s
    add v24.4s, v24.4s, v26.4s
    ldr q18, [x1, #128]
    ldr q19, [x1, #144]
    sqdmulh v6.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v6.4s, v16.4s
    sub v6.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    sqdmulh v26.4s, v21.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mls v21.4s, v26.4s, v16.4s
    sub v26.4s, v20.4s, v21.4s
    add v20.4s, v20.4s, v21.4s
    ldr q18, [x1, #160]
    ldr q19, [x1, #176]
    sqdmulh v1.4s, v2.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mls v2.4s, v1.4s, v16.4s
    sub v1.4s, v7.4s, v2.4s
    add v7.4s, v7.4s, v2.4s
    sqdmulh v21.4s, v22.4s, v19.4s
    mul v22.4s, v22.4s, v18.4s
    mls v22.4s, v21.4s, v16.4s
    sub v21.4s, v27.4s, v22.4s
    add v27.4s, v27.4s, v22.4s
    ldr q18, [x1, #192]
    ldr q19, [x1, #208]
    sqdmulh v2.4s, v4.4s, v19.4s
    mul v4.4s, v4.4s, v18.4s
    mls v4.4s, v2.4s, v16.4s
    sub v2.4s, v28.4s, v4.4s
    add v28.4s, v28.4s, v4.4s
    sqdmulh v22.4s, v24.4s, v19.4s
    mul v24.4s, v24.4s, v18.4s
    mls v24.4s, v22.4s, v16.4s
    sub v22.4s, v29.4s, v24.4s
    add v29.4s, v29.4s, v24.4s
    ldr q18, [x1, #224]
    ldr q19, [x1, #240]
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    sub v4.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    sqdmulh v24.4s, v25.4s, v19.4s
    mul v25.4s, v25.4s, v18.4s
    mls v25.4s, v24.4s, v16.4s
    sub v24.4s, v23.4s, v25.4s
    add v23.4s, v23.4s, v25.4s
    str q0, [x2, #0]
    str q20, [x2, #16]
    str q6, [x2, #128]
    str q26, [x2, #144]
    str q7, [x2, #256]
    str q27, [x2, #272]
    str q1, [x2, #384]
    str q21, [x2, #400]
    str q28, [x2, #512]
    str q29, [x2, #528]
    str q2, [x2, #640]
    str q22, [x2, #656]
    str q3, [x2, #768]
    str q23, [x2, #784]
    str q4, [x2, #896]
    str q24, [x2, #912]
    add x2, x2, #32
    add x11, x11, #32
    sub x5, x5, #1
    cbnz x5, 20b
    ret
.globl mb_outer_w2_sched
.p2align 6
mb_outer_w2_sched:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    add x11, x1, #0
    add x1, x3, #0
    add x2, x0, #0
    add x1, x1, #3872
    movz x5, #4
20:
    ldr q4, [x11, #512]
    ldr q24, [x11, #528]
    sub x5, x5, #1
    ldr q18, [x1, #32]
    ldr q19, [x1, #48]
    ldr q0, [x11, #0]
    ldr q20, [x11, #16]
    ldr q5, [x11, #640]
    ldr q25, [x11, #656]
    ldr q1, [x11, #128]
    ldr q21, [x11, #144]
    ldr q6, [x11, #768]
    ldr q26, [x11, #784]
    ldr q2, [x11, #256]
    ldr q22, [x11, #272]
    sqdmulh v28.4s, v4.4s, v19.4s
    ldr q7, [x11, #896]
    ldr q27, [x11, #912]
    mul v4.4s, v4.4s, v18.4s
    ldr q3, [x11, #384]
    ldr q23, [x11, #400]
    add x11, x11, #32
    sqdmulh v29.4s, v24.4s, v19.4s
    mul v24.4s, v24.4s, v18.4s
    mls v4.4s, v28.4s, v16.4s
    mls v24.4s, v29.4s, v16.4s
    sub v28.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    sub v29.4s, v20.4s, v24.4s
    add v20.4s, v20.4s, v24.4s
    mul v5.4s, v5.4s, v18.4s
    sqdmulh v24.4s, v25.4s, v19.4s
    mul v25.4s, v25.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    mls v25.4s, v24.4s, v16.4s
    sub v4.4s, v1.4s, v5.4s
    add v1.4s, v1.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    sub v24.4s, v21.4s, v25.4s
    add v21.4s, v21.4s, v25.4s
    mul v6.4s, v6.4s, v18.4s
    sqdmulh v25.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v6.4s, v5.4s, v16.4s
    mls v26.4s, v25.4s, v16.4s
    sub v5.4s, v2.4s, v6.4s
    add v2.4s, v2.4s, v6.4s
    sqdmulh v6.4s, v7.4s, v19.4s
    sub v25.4s, v22.4s, v26.4s
    add v22.4s, v22.4s, v26.4s
    mul v7.4s, v7.4s, v18.4s
    sqdmulh v26.4s, v27.4s, v19.4s
    ldr q19, [x1, #80]
    mul v27.4s, v27.4s, v18.4s
    ldr q18, [x1, #64]
    mls v7.4s, v6.4s, v16.4s
    mls v27.4s, v26.4s, v16.4s
    sub v6.4s, v3.4s, v7.4s
    add v3.4s, v3.4s, v7.4s
    sqdmulh v7.4s, v2.4s, v19.4s
    sub v26.4s, v23.4s, v27.4s
    add v23.4s, v23.4s, v27.4s
    mul v2.4s, v2.4s, v18.4s
    sqdmulh v27.4s, v22.4s, v19.4s
    mul v22.4s, v22.4s, v18.4s
    mls v2.4s, v7.4s, v16.4s
    mls v22.4s, v27.4s, v16.4s
    sub v7.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sqdmulh v2.4s, v3.4s, v19.4s
    sub v27.4s, v20.4s, v22.4s
    add v20.4s, v20.4s, v22.4s
    mul v3.4s, v3.4s, v18.4s
    sqdmulh v22.4s, v23.4s, v19.4s
    ldr q19, [x1, #112]
    mul v23.4s, v23.4s, v18.4s
    ldr q18, [x1, #96]
    mls v3.4s, v2.4s, v16.4s
    mls v23.4s, v22.4s, v16.4s
    sub v2.4s, v1.4s, v3.4s
    add v1.4s, v1.4s, v3.4s
    sqdmulh v3.4s, v5.4s, v19.4s
    sub v22.4s, v21.4s, v23.4s
    add v21.4s, v21.4s, v23.4s
    mul v5.4s, v5.4s, v18.4s
    sqdmulh v23.4s, v25.4s, v19.4s
    mul v25.4s, v25.4s, v18.4s
    mls v5.4s, v3.4s, v16.4s
    mls v25.4s, v23.4s, v16.4s
    sub v3.4s, v28.4s, v5.4s
    add v28.4s, v28.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    sub v23.4s, v29.4s, v25.4s
    add v29.4s, v29.4s, v25.4s
    mul v6.4s, v6.4s, v18.4s
    sqdmulh v25.4s, v26.4s, v19.4s
    ldr q19, [x1, #144]
    mul v26.4s, v26.4s, v18.4s
    ldr q18, [x1, #128]
    mls v6.4s, v5.4s, v16.4s
    mls v26.4s, v25.4s, v16.4s
    sub v5.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    sqdmulh v6.4s, v1.4s, v19.4s
    sub v25.4s, v24.4s, v26.4s
    add v24.4s, v24.4s, v26.4s
    mul v1.4s, v1.4s, v18.4s
    sqdmulh v26.4s, v21.4s, v19.4s
    ldr q19, [x1, #176]
    mul v21.4s, v21.4s, v18.4s
    ldr q18, [x1, #160]
    mls v1.4s, v6.4s, v16.4s
    mls v21.4s, v26.4s, v16.4s
    sub v6.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    sqdmulh v1.4s, v2.4s, v19.4s
    sub v26.4s, v20.4s, v21.4s
    add v20.4s, v20.4s, v21.4s
    mul v2.4s, v2.4s, v18.4s
    str q0, [x2, #0]
    sqdmulh v21.4s, v22.4s, v19.4s
    ldr q19, [x1, #208]
    str q20, [x2, #16]
    mul v22.4s, v22.4s, v18.4s
    ldr q18, [x1, #192]
    str q6, [x2, #128]
    str q26, [x2, #144]
    mls v2.4s, v1.4s, v16.4s
    mls v22.4s, v21.4s, v16.4s
    sub v1.4s, v7.4s, v2.4s
    add v7.4s, v7.4s, v2.4s
    sqdmulh v2.4s, v4.4s, v19.4s
    sub v21.4s, v27.4s, v22.4s
    add v27.4s, v27.4s, v22.4s
    mul v4.4s, v4.4s, v18.4s
    str q7, [x2, #256]
    sqdmulh v22.4s, v24.4s, v19.4s
    ldr q19, [x1, #240]
    str q27, [x2, #272]
    mul v24.4s, v24.4s, v18.4s
    ldr q18, [x1, #224]
    str q1, [x2, #384]
    str q21, [x2, #400]
    mls v4.4s, v2.4s, v16.4s
    mls v24.4s, v22.4s, v16.4s
    sub v2.4s, v28.4s, v4.4s
    add v28.4s, v28.4s, v4.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    sub v22.4s, v29.4s, v24.4s
    add v29.4s, v29.4s, v24.4s
    mul v5.4s, v5.4s, v18.4s
    str q28, [x2, #512]
    sqdmulh v24.4s, v25.4s, v19.4s
    str q29, [x2, #528]
    mul v25.4s, v25.4s, v18.4s
    str q2, [x2, #640]
    str q22, [x2, #656]
    mls v5.4s, v4.4s, v16.4s
    mls v25.4s, v24.4s, v16.4s
    sub v4.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    sub v24.4s, v23.4s, v25.4s
    add v23.4s, v23.4s, v25.4s
    str q3, [x2, #768]
    str q23, [x2, #784]
    str q4, [x2, #896]
    str q24, [x2, #912]
    add x2, x2, #32
    cbnz x5, 20b
    ret
.globl mb_inner_cur
.p2align 6
mb_inner_cur:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    movz w9, #57353
    movk w9, #1150, lsl #16
    dup v17.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    add x3, x1, #0
    add x4, x1, #32
    add x5, x1, #96
    add x7, x1, #224
    add x8, x1, #352
    movz x10, #8
21:
    ldr q0, [x2, #0]
    ldr q1, [x2, #16]
    ldr q5, [x2, #32]
    ldr q6, [x2, #48]
    ldr q7, [x2, #64]
    ldr q21, [x2, #80]
    ldr q22, [x2, #96]
    ldr q23, [x2, #112]
    ldr q18, [x3, #0]
    ldr q19, [x3, #16]
    sqdmulh v4.4s, v7.4s, v19.4s
    sqdmulh v29.4s, v21.4s, v19.4s
    sqdmulh v30.4s, v22.4s, v19.4s
    sqdmulh v31.4s, v23.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mul v21.4s, v21.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    mul v23.4s, v23.4s, v18.4s
    mls v7.4s, v4.4s, v16.4s
    mls v21.4s, v29.4s, v16.4s
    mls v22.4s, v30.4s, v16.4s
    mls v23.4s, v31.4s, v16.4s
    sub v24.4s, v0.4s, v7.4s
    add v0.4s, v0.4s, v7.4s
    sub v7.4s, v1.4s, v21.4s
    add v1.4s, v1.4s, v21.4s
    sub v21.4s, v5.4s, v22.4s
    add v5.4s, v5.4s, v22.4s
    sub v22.4s, v6.4s, v23.4s
    add v6.4s, v6.4s, v23.4s
    ldr q18, [x4, #0]
    ldr q19, [x4, #16]
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v29.4s, v6.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mul v6.4s, v6.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    mls v6.4s, v29.4s, v16.4s
    sub v23.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    sub v5.4s, v1.4s, v6.4s
    add v1.4s, v1.4s, v6.4s
    ldr q18, [x4, #32]
    ldr q19, [x4, #48]
    sqdmulh v4.4s, v21.4s, v19.4s
    sqdmulh v29.4s, v22.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    mls v21.4s, v4.4s, v16.4s
    mls v22.4s, v29.4s, v16.4s
    sub v6.4s, v24.4s, v21.4s
    add v24.4s, v24.4s, v21.4s
    sub v21.4s, v7.4s, v22.4s
    add v7.4s, v7.4s, v22.4s
    ldr q18, [x5, #0]
    ldr q19, [x5, #16]
    sqdmulh v4.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v4.4s, v16.4s
    sub v22.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    ldr q18, [x5, #32]
    ldr q19, [x5, #48]
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    sub v1.4s, v23.4s, v5.4s
    add v23.4s, v23.4s, v5.4s
    ldr q18, [x5, #64]
    ldr q19, [x5, #80]
    sqdmulh v4.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v4.4s, v16.4s
    sub v5.4s, v24.4s, v7.4s
    add v24.4s, v24.4s, v7.4s
    ldr q18, [x5, #96]
    ldr q19, [x5, #112]
    sqdmulh v4.4s, v21.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mls v21.4s, v4.4s, v16.4s
    sub v7.4s, v6.4s, v21.4s
    add v6.4s, v6.4s, v21.4s
    ldr q18, [x7, #0]
    ldr q19, [x7, #16]
    trn1 v25.2d, v0.2d, v22.2d
    trn2 v26.2d, v0.2d, v22.2d
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    trn1 v0.2d, v25.2d, v21.2d
    trn2 v22.2d, v25.2d, v21.2d
    ldr q18, [x8, #0]
    ldr q19, [x8, #16]
    uzp1 v25.4s, v0.4s, v22.4s
    uzp2 v26.4s, v0.4s, v22.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    zip1 v0.4s, v25.4s, v21.4s
    zip2 v22.4s, v25.4s, v21.4s
    ldr q18, [x7, #32]
    ldr q19, [x7, #48]
    trn1 v25.2d, v23.2d, v1.2d
    trn2 v26.2d, v23.2d, v1.2d
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    trn1 v23.2d, v25.2d, v21.2d
    trn2 v1.2d, v25.2d, v21.2d
    ldr q18, [x8, #32]
    ldr q19, [x8, #48]
    uzp1 v25.4s, v23.4s, v1.4s
    uzp2 v26.4s, v23.4s, v1.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    zip1 v23.4s, v25.4s, v21.4s
    zip2 v1.4s, v25.4s, v21.4s
    ldr q18, [x7, #64]
    ldr q19, [x7, #80]
    trn1 v25.2d, v24.2d, v5.2d
    trn2 v26.2d, v24.2d, v5.2d
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    trn1 v24.2d, v25.2d, v21.2d
    trn2 v5.2d, v25.2d, v21.2d
    ldr q18, [x8, #64]
    ldr q19, [x8, #80]
    uzp1 v25.4s, v24.4s, v5.4s
    uzp2 v26.4s, v24.4s, v5.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    zip1 v24.4s, v25.4s, v21.4s
    zip2 v5.4s, v25.4s, v21.4s
    ldr q18, [x7, #96]
    ldr q19, [x7, #112]
    trn1 v25.2d, v6.2d, v7.2d
    trn2 v26.2d, v6.2d, v7.2d
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    trn1 v6.2d, v25.2d, v21.2d
    trn2 v7.2d, v25.2d, v21.2d
    ldr q18, [x8, #96]
    ldr q19, [x8, #112]
    uzp1 v25.4s, v6.4s, v7.4s
    uzp2 v26.4s, v6.4s, v7.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    zip1 v6.4s, v25.4s, v21.4s
    zip2 v7.4s, v25.4s, v21.4s
    sshr v4.4s, v0.4s, #23
    mls v0.4s, v4.4s, v16.4s
    add v0.4s, v0.4s, v16.4s
    sshr v4.4s, v22.4s, #23
    mls v22.4s, v4.4s, v16.4s
    add v22.4s, v22.4s, v16.4s
    sshr v4.4s, v23.4s, #23
    mls v23.4s, v4.4s, v16.4s
    add v23.4s, v23.4s, v16.4s
    sshr v4.4s, v1.4s, #23
    mls v1.4s, v4.4s, v16.4s
    add v1.4s, v1.4s, v16.4s
    sshr v4.4s, v24.4s, #23
    mls v24.4s, v4.4s, v16.4s
    add v24.4s, v24.4s, v16.4s
    sshr v4.4s, v5.4s, #23
    mls v5.4s, v4.4s, v16.4s
    add v5.4s, v5.4s, v16.4s
    sshr v4.4s, v6.4s, #23
    mls v6.4s, v4.4s, v16.4s
    add v6.4s, v6.4s, v16.4s
    sshr v4.4s, v7.4s, #23
    mls v7.4s, v4.4s, v16.4s
    add v7.4s, v7.4s, v16.4s
    str q0, [x2, #0]
    str q22, [x2, #16]
    str q23, [x2, #32]
    str q1, [x2, #48]
    str q24, [x2, #64]
    str q5, [x2, #80]
    str q6, [x2, #96]
    str q7, [x2, #112]
    add x2, x2, #128
    add x3, x3, #480
    add x4, x4, #480
    add x5, x5, #480
    add x7, x7, #480
    add x8, x8, #480
    sub x10, x10, #1
    cbnz x10, 21b
    ret
.globl mb_inner_both
.p2align 6
mb_inner_both:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    movz w9, #57353
    movk w9, #1150, lsl #16
    dup v17.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    add x3, x1, #0
    add x4, x1, #32
    add x5, x1, #96
    add x7, x1, #224
    add x8, x1, #352
    movz x10, #8
21:
    ldr q0, [x2, #0]
    ldr q1, [x2, #16]
    ldr q5, [x2, #32]
    ldr q6, [x2, #48]
    ldr q7, [x2, #64]
    ldr q21, [x2, #80]
    ldr q22, [x2, #96]
    ldr q23, [x2, #112]
    ldr q18, [x3, #0]
    ldr q19, [x3, #16]
    sqdmulh v4.4s, v7.4s, v19.4s
    sqdmulh v29.4s, v21.4s, v19.4s
    sqdmulh v30.4s, v22.4s, v19.4s
    sqdmulh v31.4s, v23.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mul v21.4s, v21.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    mul v23.4s, v23.4s, v18.4s
    mls v7.4s, v4.4s, v16.4s
    mls v21.4s, v29.4s, v16.4s
    mls v22.4s, v30.4s, v16.4s
    mls v23.4s, v31.4s, v16.4s
    sub v24.4s, v0.4s, v7.4s
    add v0.4s, v0.4s, v7.4s
    sub v7.4s, v1.4s, v21.4s
    add v1.4s, v1.4s, v21.4s
    sub v21.4s, v5.4s, v22.4s
    add v5.4s, v5.4s, v22.4s
    sub v22.4s, v6.4s, v23.4s
    add v6.4s, v6.4s, v23.4s
    ldr q18, [x4, #0]
    ldr q19, [x4, #16]
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v29.4s, v6.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mul v6.4s, v6.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    mls v6.4s, v29.4s, v16.4s
    sub v23.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    sub v5.4s, v1.4s, v6.4s
    add v1.4s, v1.4s, v6.4s
    ldr q18, [x4, #32]
    ldr q19, [x4, #48]
    sqdmulh v4.4s, v21.4s, v19.4s
    sqdmulh v29.4s, v22.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    mls v21.4s, v4.4s, v16.4s
    mls v22.4s, v29.4s, v16.4s
    sub v6.4s, v24.4s, v21.4s
    add v24.4s, v24.4s, v21.4s
    sub v21.4s, v7.4s, v22.4s
    add v7.4s, v7.4s, v22.4s
    ldr q18, [x5, #0]
    ldr q19, [x5, #16]
    sqdmulh v4.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v4.4s, v16.4s
    sub v22.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    ldr q18, [x5, #32]
    ldr q19, [x5, #48]
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    sub v1.4s, v23.4s, v5.4s
    add v23.4s, v23.4s, v5.4s
    ldr q18, [x5, #64]
    ldr q19, [x5, #80]
    sqdmulh v4.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v4.4s, v16.4s
    sub v5.4s, v24.4s, v7.4s
    add v24.4s, v24.4s, v7.4s
    ldr q18, [x5, #96]
    ldr q19, [x5, #112]
    sqdmulh v4.4s, v21.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mls v21.4s, v4.4s, v16.4s
    sub v7.4s, v6.4s, v21.4s
    add v6.4s, v6.4s, v21.4s
    ldr q18, [x7, #0]
    ldr q19, [x7, #16]
    trn1 v25.2d, v0.2d, v22.2d
    trn2 v26.2d, v0.2d, v22.2d
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    ldr q18, [x8, #0]
    ldr q19, [x8, #16]
    trn1 v27.4s, v25.4s, v21.4s
    trn2 v26.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v27.4s, v26.4s
    add v25.4s, v27.4s, v26.4s
    zip1 v0.4s, v25.4s, v21.4s
    zip2 v22.4s, v25.4s, v21.4s
    ldr q18, [x7, #32]
    ldr q19, [x7, #48]
    trn1 v25.2d, v23.2d, v1.2d
    trn2 v26.2d, v23.2d, v1.2d
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    ldr q18, [x8, #32]
    ldr q19, [x8, #48]
    trn1 v27.4s, v25.4s, v21.4s
    trn2 v26.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v27.4s, v26.4s
    add v25.4s, v27.4s, v26.4s
    zip1 v23.4s, v25.4s, v21.4s
    zip2 v1.4s, v25.4s, v21.4s
    ldr q18, [x7, #64]
    ldr q19, [x7, #80]
    trn1 v25.2d, v24.2d, v5.2d
    trn2 v26.2d, v24.2d, v5.2d
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    ldr q18, [x8, #64]
    ldr q19, [x8, #80]
    trn1 v27.4s, v25.4s, v21.4s
    trn2 v26.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v27.4s, v26.4s
    add v25.4s, v27.4s, v26.4s
    zip1 v24.4s, v25.4s, v21.4s
    zip2 v5.4s, v25.4s, v21.4s
    ldr q18, [x7, #96]
    ldr q19, [x7, #112]
    trn1 v25.2d, v6.2d, v7.2d
    trn2 v26.2d, v6.2d, v7.2d
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    ldr q18, [x8, #96]
    ldr q19, [x8, #112]
    trn1 v27.4s, v25.4s, v21.4s
    trn2 v26.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v27.4s, v26.4s
    add v25.4s, v27.4s, v26.4s
    zip1 v6.4s, v25.4s, v21.4s
    zip2 v7.4s, v25.4s, v21.4s
    add v0.4s, v0.4s, v17.4s
    add v22.4s, v22.4s, v17.4s
    add v23.4s, v23.4s, v17.4s
    add v1.4s, v1.4s, v17.4s
    add v24.4s, v24.4s, v17.4s
    add v5.4s, v5.4s, v17.4s
    add v6.4s, v6.4s, v17.4s
    add v7.4s, v7.4s, v17.4s
    str q0, [x2, #0]
    str q22, [x2, #16]
    str q23, [x2, #32]
    str q1, [x2, #48]
    str q24, [x2, #64]
    str q5, [x2, #80]
    str q6, [x2, #96]
    str q7, [x2, #112]
    add x2, x2, #128
    add x3, x3, #480
    add x4, x4, #480
    add x5, x5, #480
    add x7, x7, #480
    add x8, x8, #480
    sub x10, x10, #1
    cbnz x10, 21b
    ret
.globl mb_inner_both_sched
.p2align 6
mb_inner_both_sched:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    movz w9, #57353
    movk w9, #1150, lsl #16
    dup v17.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    add x3, x1, #0
    add x4, x1, #32
    add x5, x1, #96
    add x7, x1, #224
    add x8, x1, #352
    movz x10, #8
21:
    ldr q22, [x2, #96]
    ldr q21, [x2, #80]
    sub x10, x10, #1
    ldr q23, [x2, #112]
    ldr q18, [x3, #0]
    ldr q19, [x3, #16]
    ldr q7, [x2, #64]
    add x3, x3, #480
    ldr q1, [x2, #16]
    ldr q5, [x2, #32]
    ldr q6, [x2, #48]
    ldr q0, [x2, #0]
    sqdmulh v30.4s, v22.4s, v19.4s
    sqdmulh v29.4s, v21.4s, v19.4s
    mul v22.4s, v22.4s, v18.4s
    mul v21.4s, v21.4s, v18.4s
    sqdmulh v31.4s, v23.4s, v19.4s
    mul v23.4s, v23.4s, v18.4s
    mls v22.4s, v30.4s, v16.4s
    mls v21.4s, v29.4s, v16.4s
    sqdmulh v4.4s, v7.4s, v19.4s
    ldr q19, [x4, #16]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x4, #0]
    mls v23.4s, v31.4s, v16.4s
    mls v7.4s, v4.4s, v16.4s
    sub v24.4s, v0.4s, v7.4s
    add v0.4s, v0.4s, v7.4s
    sub v7.4s, v1.4s, v21.4s
    add v1.4s, v1.4s, v21.4s
    sub v21.4s, v5.4s, v22.4s
    add v5.4s, v5.4s, v22.4s
    sub v22.4s, v6.4s, v23.4s
    add v6.4s, v6.4s, v23.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v29.4s, v6.4s, v19.4s
    ldr q19, [x4, #48]
    mul v6.4s, v6.4s, v18.4s
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x4, #32]
    add x4, x4, #480
    mls v6.4s, v29.4s, v16.4s
    sqdmulh v29.4s, v22.4s, v19.4s
    mls v5.4s, v4.4s, v16.4s
    sqdmulh v4.4s, v21.4s, v19.4s
    ldr q19, [x5, #16]
    mul v22.4s, v22.4s, v18.4s
    mul v21.4s, v21.4s, v18.4s
    ldr q18, [x5, #0]
    sub v23.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    sub v5.4s, v1.4s, v6.4s
    add v1.4s, v1.4s, v6.4s
    mls v22.4s, v29.4s, v16.4s
    mls v21.4s, v4.4s, v16.4s
    sqdmulh v4.4s, v1.4s, v19.4s
    ldr q19, [x5, #48]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x5, #32]
    sub v6.4s, v24.4s, v21.4s
    add v24.4s, v24.4s, v21.4s
    sub v21.4s, v7.4s, v22.4s
    add v7.4s, v7.4s, v22.4s
    mls v1.4s, v4.4s, v16.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    ldr q19, [x5, #80]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x5, #64]
    sub v22.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    mls v5.4s, v4.4s, v16.4s
    trn2 v26.2d, v0.2d, v22.2d
    sqdmulh v4.4s, v7.4s, v19.4s
    ldr q19, [x5, #112]
    trn1 v25.2d, v0.2d, v22.2d
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x5, #96]
    add x5, x5, #480
    sub v1.4s, v23.4s, v5.4s
    add v23.4s, v23.4s, v5.4s
    mls v7.4s, v4.4s, v16.4s
    sqdmulh v4.4s, v21.4s, v19.4s
    ldr q19, [x7, #16]
    mul v21.4s, v21.4s, v18.4s
    ldr q18, [x7, #0]
    sub v5.4s, v24.4s, v7.4s
    add v24.4s, v24.4s, v7.4s
    mls v21.4s, v4.4s, v16.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    ldr q19, [x8, #16]
    mul v26.4s, v26.4s, v18.4s
    ldr q18, [x8, #0]
    sub v7.4s, v6.4s, v21.4s
    add v6.4s, v6.4s, v21.4s
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    trn2 v26.4s, v25.4s, v21.4s
    trn1 v27.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    ldr q19, [x7, #48]
    mul v26.4s, v26.4s, v18.4s
    ldr q18, [x7, #32]
    mls v26.4s, v4.4s, v16.4s
    add v25.4s, v27.4s, v26.4s
    sub v21.4s, v27.4s, v26.4s
    trn2 v26.2d, v23.2d, v1.2d
    zip1 v0.4s, v25.4s, v21.4s
    zip2 v22.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    ldr q19, [x8, #48]
    trn1 v25.2d, v23.2d, v1.2d
    mul v26.4s, v26.4s, v18.4s
    ldr q18, [x8, #32]
    add v22.4s, v22.4s, v17.4s
    add v0.4s, v0.4s, v17.4s
    str q22, [x2, #16]
    str q0, [x2, #0]
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    trn2 v26.4s, v25.4s, v21.4s
    trn1 v27.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    ldr q19, [x7, #80]
    mul v26.4s, v26.4s, v18.4s
    ldr q18, [x7, #64]
    mls v26.4s, v4.4s, v16.4s
    add v25.4s, v27.4s, v26.4s
    sub v21.4s, v27.4s, v26.4s
    trn2 v26.2d, v24.2d, v5.2d
    zip1 v23.4s, v25.4s, v21.4s
    zip2 v1.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    ldr q19, [x8, #80]
    trn1 v25.2d, v24.2d, v5.2d
    mul v26.4s, v26.4s, v18.4s
    ldr q18, [x8, #64]
    add v1.4s, v1.4s, v17.4s
    add v23.4s, v23.4s, v17.4s
    str q1, [x2, #48]
    str q23, [x2, #32]
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    trn1 v27.4s, v25.4s, v21.4s
    trn2 v26.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    ldr q19, [x7, #112]
    mul v26.4s, v26.4s, v18.4s
    ldr q18, [x7, #96]
    add x7, x7, #480
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v27.4s, v26.4s
    add v25.4s, v27.4s, v26.4s
    trn2 v26.2d, v6.2d, v7.2d
    zip2 v5.4s, v25.4s, v21.4s
    zip1 v24.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    ldr q19, [x8, #112]
    trn1 v25.2d, v6.2d, v7.2d
    mul v26.4s, v26.4s, v18.4s
    ldr q18, [x8, #96]
    add v5.4s, v5.4s, v17.4s
    add x8, x8, #480
    add v24.4s, v24.4s, v17.4s
    str q5, [x2, #80]
    str q24, [x2, #64]
    mls v26.4s, v4.4s, v16.4s
    sub v21.4s, v25.4s, v26.4s
    add v25.4s, v25.4s, v26.4s
    trn2 v26.4s, v25.4s, v21.4s
    trn1 v27.4s, v25.4s, v21.4s
    sqdmulh v4.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    mls v26.4s, v4.4s, v16.4s
    add v25.4s, v27.4s, v26.4s
    sub v21.4s, v27.4s, v26.4s
    zip1 v6.4s, v25.4s, v21.4s
    zip2 v7.4s, v25.4s, v21.4s
    add v7.4s, v7.4s, v17.4s
    add v6.4s, v6.4s, v17.4s
    str q6, [x2, #96]
    str q7, [x2, #112]
    add x2, x2, #128
    cbnz x10, 21b
    ret
.globl mb_inner_1reg
.p2align 6
mb_inner_1reg:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    movz w9, #57353
    movk w9, #1150, lsl #16
    dup v17.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    add x3, x1, #0
    add x4, x1, #32
    add x5, x1, #96
    add x7, x1, #224
    add x8, x1, #352
    movz x10, #8
21:
    ldr q0, [x2, #0]
    ldr q1, [x2, #16]
    ldr q2, [x2, #32]
    ldr q3, [x2, #48]
    ldr q4, [x2, #64]
    ldr q5, [x2, #80]
    ldr q6, [x2, #96]
    ldr q7, [x2, #112]
    ldr q18, [x3, #0]
    ldr q19, [x3, #16]
    sqdmulh v28.4s, v4.4s, v19.4s
    mul v4.4s, v4.4s, v18.4s
    mls v4.4s, v28.4s, v16.4s
    sub v28.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    sub v4.4s, v1.4s, v5.4s
    add v1.4s, v1.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    mul v6.4s, v6.4s, v18.4s
    mls v6.4s, v5.4s, v16.4s
    sub v5.4s, v2.4s, v6.4s
    add v2.4s, v2.4s, v6.4s
    sqdmulh v6.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v6.4s, v16.4s
    sub v6.4s, v3.4s, v7.4s
    add v3.4s, v3.4s, v7.4s
    ldr q18, [x3, #32]
    ldr q19, [x3, #48]
    sqdmulh v7.4s, v2.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mls v2.4s, v7.4s, v16.4s
    sub v7.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sqdmulh v2.4s, v3.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mls v3.4s, v2.4s, v16.4s
    sub v2.4s, v1.4s, v3.4s
    add v1.4s, v1.4s, v3.4s
    ldr q18, [x3, #64]
    ldr q19, [x3, #80]
    sqdmulh v3.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v3.4s, v16.4s
    sub v3.4s, v28.4s, v5.4s
    add v28.4s, v28.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    mul v6.4s, v6.4s, v18.4s
    mls v6.4s, v5.4s, v16.4s
    sub v5.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    ldr q18, [x3, #96]
    ldr q19, [x3, #112]
    sqdmulh v6.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v6.4s, v16.4s
    sub v6.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    ldr q18, [x3, #128]
    ldr q19, [x3, #144]
    sqdmulh v1.4s, v2.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mls v2.4s, v1.4s, v16.4s
    sub v1.4s, v7.4s, v2.4s
    add v7.4s, v7.4s, v2.4s
    ldr q18, [x3, #160]
    ldr q19, [x3, #176]
    sqdmulh v2.4s, v4.4s, v19.4s
    mul v4.4s, v4.4s, v18.4s
    mls v4.4s, v2.4s, v16.4s
    sub v2.4s, v28.4s, v4.4s
    add v28.4s, v28.4s, v4.4s
    ldr q18, [x3, #192]
    ldr q19, [x3, #208]
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    sub v4.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    ldr q18, [x3, #224]
    ldr q19, [x3, #240]
    trn2 v5.2d, v0.2d, v6.2d
    trn1 v0.2d, v0.2d, v6.2d
    sqdmulh v6.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v6.4s, v16.4s
    sub v6.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    ldr q18, [x3, #256]
    ldr q19, [x3, #272]
    trn2 v5.2d, v7.2d, v1.2d
    trn1 v7.2d, v7.2d, v1.2d
    sqdmulh v1.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v1.4s, v16.4s
    sub v1.4s, v7.4s, v5.4s
    add v7.4s, v7.4s, v5.4s
    ldr q18, [x3, #288]
    ldr q19, [x3, #304]
    trn2 v5.2d, v28.2d, v2.2d
    trn1 v28.2d, v28.2d, v2.2d
    sqdmulh v2.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v2.4s, v16.4s
    sub v2.4s, v28.4s, v5.4s
    add v28.4s, v28.4s, v5.4s
    ldr q18, [x3, #320]
    ldr q19, [x3, #336]
    trn2 v5.2d, v3.2d, v4.2d
    trn1 v3.2d, v3.2d, v4.2d
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    sub v4.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    ldr q18, [x3, #352]
    ldr q19, [x3, #368]
    trn2 v5.4s, v0.4s, v6.4s
    trn1 v0.4s, v0.4s, v6.4s
    sqdmulh v6.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v6.4s, v16.4s
    sub v6.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    ldr q18, [x3, #384]
    ldr q19, [x3, #400]
    trn2 v5.4s, v7.4s, v1.4s
    trn1 v7.4s, v7.4s, v1.4s
    sqdmulh v1.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v1.4s, v16.4s
    sub v1.4s, v7.4s, v5.4s
    add v7.4s, v7.4s, v5.4s
    ldr q18, [x3, #416]
    ldr q19, [x3, #432]
    trn2 v5.4s, v28.4s, v2.4s
    trn1 v28.4s, v28.4s, v2.4s
    sqdmulh v2.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v2.4s, v16.4s
    sub v2.4s, v28.4s, v5.4s
    add v28.4s, v28.4s, v5.4s
    ldr q18, [x3, #448]
    ldr q19, [x3, #464]
    trn2 v5.4s, v3.4s, v4.4s
    trn1 v3.4s, v3.4s, v4.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v16.4s
    sub v4.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    zip1 v5.4s, v0.4s, v6.4s
    zip2 v6.4s, v0.4s, v6.4s
    zip1 v0.4s, v7.4s, v1.4s
    zip2 v1.4s, v7.4s, v1.4s
    zip1 v7.4s, v28.4s, v2.4s
    zip2 v2.4s, v28.4s, v2.4s
    zip1 v28.4s, v3.4s, v4.4s
    zip2 v4.4s, v3.4s, v4.4s
    add v5.4s, v5.4s, v17.4s
    add v6.4s, v6.4s, v17.4s
    add v0.4s, v0.4s, v17.4s
    add v1.4s, v1.4s, v17.4s
    add v7.4s, v7.4s, v17.4s
    add v2.4s, v2.4s, v17.4s
    add v28.4s, v28.4s, v17.4s
    add v4.4s, v4.4s, v17.4s
    str q5, [x2, #0]
    str q6, [x2, #16]
    str q0, [x2, #32]
    str q1, [x2, #48]
    str q7, [x2, #64]
    str q2, [x2, #80]
    str q28, [x2, #96]
    str q4, [x2, #112]
    add x2, x2, #128
    add x3, x3, #480
    sub x10, x10, #1
    cbnz x10, 21b
    ret
.globl mb_inner_w2
.p2align 6
mb_inner_w2:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    movz w9, #57353
    movk w9, #1150, lsl #16
    dup v17.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    add x3, x1, #0
    add x4, x1, #32
    add x5, x1, #96
    add x7, x1, #224
    add x8, x1, #352
    movz x10, #4
21:
    ldr q0, [x2, #0]
    ldr q20, [x2, #128]
    ldr q1, [x2, #16]
    ldr q21, [x2, #144]
    ldr q2, [x2, #32]
    ldr q22, [x2, #160]
    ldr q3, [x2, #48]
    ldr q23, [x2, #176]
    ldr q4, [x2, #64]
    ldr q24, [x2, #192]
    ldr q5, [x2, #80]
    ldr q25, [x2, #208]
    ldr q6, [x2, #96]
    ldr q26, [x2, #224]
    ldr q7, [x2, #112]
    ldr q27, [x2, #240]
    ldr q18, [x3, #0]
    ldr q30, [x3, #480]
    ldr q19, [x3, #16]
    ldr q31, [x3, #496]
    sqdmulh v28.4s, v4.4s, v19.4s
    sqdmulh v29.4s, v24.4s, v31.4s
    mul v4.4s, v4.4s, v18.4s
    mul v24.4s, v24.4s, v30.4s
    mls v4.4s, v28.4s, v16.4s
    mls v24.4s, v29.4s, v16.4s
    sub v28.4s, v0.4s, v4.4s
    sub v29.4s, v20.4s, v24.4s
    add v0.4s, v0.4s, v4.4s
    add v20.4s, v20.4s, v24.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v24.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v4.4s, v16.4s
    mls v25.4s, v24.4s, v16.4s
    sub v4.4s, v1.4s, v5.4s
    sub v24.4s, v21.4s, v25.4s
    add v1.4s, v1.4s, v5.4s
    add v21.4s, v21.4s, v25.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    sqdmulh v25.4s, v26.4s, v31.4s
    mul v6.4s, v6.4s, v18.4s
    mul v26.4s, v26.4s, v30.4s
    mls v6.4s, v5.4s, v16.4s
    mls v26.4s, v25.4s, v16.4s
    sub v5.4s, v2.4s, v6.4s
    sub v25.4s, v22.4s, v26.4s
    add v2.4s, v2.4s, v6.4s
    add v22.4s, v22.4s, v26.4s
    sqdmulh v6.4s, v7.4s, v19.4s
    sqdmulh v26.4s, v27.4s, v31.4s
    mul v7.4s, v7.4s, v18.4s
    mul v27.4s, v27.4s, v30.4s
    mls v7.4s, v6.4s, v16.4s
    mls v27.4s, v26.4s, v16.4s
    sub v6.4s, v3.4s, v7.4s
    sub v26.4s, v23.4s, v27.4s
    add v3.4s, v3.4s, v7.4s
    add v23.4s, v23.4s, v27.4s
    ldr q18, [x3, #32]
    ldr q30, [x3, #512]
    ldr q19, [x3, #48]
    ldr q31, [x3, #528]
    sqdmulh v7.4s, v2.4s, v19.4s
    sqdmulh v27.4s, v22.4s, v31.4s
    mul v2.4s, v2.4s, v18.4s
    mul v22.4s, v22.4s, v30.4s
    mls v2.4s, v7.4s, v16.4s
    mls v22.4s, v27.4s, v16.4s
    sub v7.4s, v0.4s, v2.4s
    sub v27.4s, v20.4s, v22.4s
    add v0.4s, v0.4s, v2.4s
    add v20.4s, v20.4s, v22.4s
    sqdmulh v2.4s, v3.4s, v19.4s
    sqdmulh v22.4s, v23.4s, v31.4s
    mul v3.4s, v3.4s, v18.4s
    mul v23.4s, v23.4s, v30.4s
    mls v3.4s, v2.4s, v16.4s
    mls v23.4s, v22.4s, v16.4s
    sub v2.4s, v1.4s, v3.4s
    sub v22.4s, v21.4s, v23.4s
    add v1.4s, v1.4s, v3.4s
    add v21.4s, v21.4s, v23.4s
    ldr q18, [x3, #64]
    ldr q30, [x3, #544]
    ldr q19, [x3, #80]
    ldr q31, [x3, #560]
    sqdmulh v3.4s, v5.4s, v19.4s
    sqdmulh v23.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v3.4s, v16.4s
    mls v25.4s, v23.4s, v16.4s
    sub v3.4s, v28.4s, v5.4s
    sub v23.4s, v29.4s, v25.4s
    add v28.4s, v28.4s, v5.4s
    add v29.4s, v29.4s, v25.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    sqdmulh v25.4s, v26.4s, v31.4s
    mul v6.4s, v6.4s, v18.4s
    mul v26.4s, v26.4s, v30.4s
    mls v6.4s, v5.4s, v16.4s
    mls v26.4s, v25.4s, v16.4s
    sub v5.4s, v4.4s, v6.4s
    sub v25.4s, v24.4s, v26.4s
    add v4.4s, v4.4s, v6.4s
    add v24.4s, v24.4s, v26.4s
    ldr q18, [x3, #96]
    ldr q30, [x3, #576]
    ldr q19, [x3, #112]
    ldr q31, [x3, #592]
    sqdmulh v6.4s, v1.4s, v19.4s
    sqdmulh v26.4s, v21.4s, v31.4s
    mul v1.4s, v1.4s, v18.4s
    mul v21.4s, v21.4s, v30.4s
    mls v1.4s, v6.4s, v16.4s
    mls v21.4s, v26.4s, v16.4s
    sub v6.4s, v0.4s, v1.4s
    sub v26.4s, v20.4s, v21.4s
    add v0.4s, v0.4s, v1.4s
    add v20.4s, v20.4s, v21.4s
    ldr q18, [x3, #128]
    ldr q30, [x3, #608]
    ldr q19, [x3, #144]
    ldr q31, [x3, #624]
    sqdmulh v1.4s, v2.4s, v19.4s
    sqdmulh v21.4s, v22.4s, v31.4s
    mul v2.4s, v2.4s, v18.4s
    mul v22.4s, v22.4s, v30.4s
    mls v2.4s, v1.4s, v16.4s
    mls v22.4s, v21.4s, v16.4s
    sub v1.4s, v7.4s, v2.4s
    sub v21.4s, v27.4s, v22.4s
    add v7.4s, v7.4s, v2.4s
    add v27.4s, v27.4s, v22.4s
    ldr q18, [x3, #160]
    ldr q30, [x3, #640]
    ldr q19, [x3, #176]
    ldr q31, [x3, #656]
    sqdmulh v2.4s, v4.4s, v19.4s
    sqdmulh v22.4s, v24.4s, v31.4s
    mul v4.4s, v4.4s, v18.4s
    mul v24.4s, v24.4s, v30.4s
    mls v4.4s, v2.4s, v16.4s
    mls v24.4s, v22.4s, v16.4s
    sub v2.4s, v28.4s, v4.4s
    sub v22.4s, v29.4s, v24.4s
    add v28.4s, v28.4s, v4.4s
    add v29.4s, v29.4s, v24.4s
    ldr q18, [x3, #192]
    ldr q30, [x3, #672]
    ldr q19, [x3, #208]
    ldr q31, [x3, #688]
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v24.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v4.4s, v16.4s
    mls v25.4s, v24.4s, v16.4s
    sub v4.4s, v3.4s, v5.4s
    sub v24.4s, v23.4s, v25.4s
    add v3.4s, v3.4s, v5.4s
    add v23.4s, v23.4s, v25.4s
    ldr q18, [x3, #224]
    ldr q30, [x3, #704]
    ldr q19, [x3, #240]
    ldr q31, [x3, #720]
    trn2 v5.2d, v0.2d, v6.2d
    trn2 v25.2d, v20.2d, v26.2d
    trn1 v0.2d, v0.2d, v6.2d
    trn1 v20.2d, v20.2d, v26.2d
    sqdmulh v6.4s, v5.4s, v19.4s
    sqdmulh v26.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v6.4s, v16.4s
    mls v25.4s, v26.4s, v16.4s
    sub v6.4s, v0.4s, v5.4s
    sub v26.4s, v20.4s, v25.4s
    add v0.4s, v0.4s, v5.4s
    add v20.4s, v20.4s, v25.4s
    ldr q18, [x3, #256]
    ldr q30, [x3, #736]
    ldr q19, [x3, #272]
    ldr q31, [x3, #752]
    trn2 v5.2d, v7.2d, v1.2d
    trn2 v25.2d, v27.2d, v21.2d
    trn1 v7.2d, v7.2d, v1.2d
    trn1 v27.2d, v27.2d, v21.2d
    sqdmulh v1.4s, v5.4s, v19.4s
    sqdmulh v21.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v1.4s, v16.4s
    mls v25.4s, v21.4s, v16.4s
    sub v1.4s, v7.4s, v5.4s
    sub v21.4s, v27.4s, v25.4s
    add v7.4s, v7.4s, v5.4s
    add v27.4s, v27.4s, v25.4s
    ldr q18, [x3, #288]
    ldr q30, [x3, #768]
    ldr q19, [x3, #304]
    ldr q31, [x3, #784]
    trn2 v5.2d, v28.2d, v2.2d
    trn2 v25.2d, v29.2d, v22.2d
    trn1 v28.2d, v28.2d, v2.2d
    trn1 v29.2d, v29.2d, v22.2d
    sqdmulh v2.4s, v5.4s, v19.4s
    sqdmulh v22.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v2.4s, v16.4s
    mls v25.4s, v22.4s, v16.4s
    sub v2.4s, v28.4s, v5.4s
    sub v22.4s, v29.4s, v25.4s
    add v28.4s, v28.4s, v5.4s
    add v29.4s, v29.4s, v25.4s
    ldr q18, [x3, #320]
    ldr q30, [x3, #800]
    ldr q19, [x3, #336]
    ldr q31, [x3, #816]
    trn2 v5.2d, v3.2d, v4.2d
    trn2 v25.2d, v23.2d, v24.2d
    trn1 v3.2d, v3.2d, v4.2d
    trn1 v23.2d, v23.2d, v24.2d
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v24.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v4.4s, v16.4s
    mls v25.4s, v24.4s, v16.4s
    sub v4.4s, v3.4s, v5.4s
    sub v24.4s, v23.4s, v25.4s
    add v3.4s, v3.4s, v5.4s
    add v23.4s, v23.4s, v25.4s
    ldr q18, [x3, #352]
    ldr q30, [x3, #832]
    ldr q19, [x3, #368]
    ldr q31, [x3, #848]
    trn2 v5.4s, v0.4s, v6.4s
    trn2 v25.4s, v20.4s, v26.4s
    trn1 v0.4s, v0.4s, v6.4s
    trn1 v20.4s, v20.4s, v26.4s
    sqdmulh v6.4s, v5.4s, v19.4s
    sqdmulh v26.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v6.4s, v16.4s
    mls v25.4s, v26.4s, v16.4s
    sub v6.4s, v0.4s, v5.4s
    sub v26.4s, v20.4s, v25.4s
    add v0.4s, v0.4s, v5.4s
    add v20.4s, v20.4s, v25.4s
    ldr q18, [x3, #384]
    ldr q30, [x3, #864]
    ldr q19, [x3, #400]
    ldr q31, [x3, #880]
    trn2 v5.4s, v7.4s, v1.4s
    trn2 v25.4s, v27.4s, v21.4s
    trn1 v7.4s, v7.4s, v1.4s
    trn1 v27.4s, v27.4s, v21.4s
    sqdmulh v1.4s, v5.4s, v19.4s
    sqdmulh v21.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v1.4s, v16.4s
    mls v25.4s, v21.4s, v16.4s
    sub v1.4s, v7.4s, v5.4s
    sub v21.4s, v27.4s, v25.4s
    add v7.4s, v7.4s, v5.4s
    add v27.4s, v27.4s, v25.4s
    ldr q18, [x3, #416]
    ldr q30, [x3, #896]
    ldr q19, [x3, #432]
    ldr q31, [x3, #912]
    trn2 v5.4s, v28.4s, v2.4s
    trn2 v25.4s, v29.4s, v22.4s
    trn1 v28.4s, v28.4s, v2.4s
    trn1 v29.4s, v29.4s, v22.4s
    sqdmulh v2.4s, v5.4s, v19.4s
    sqdmulh v22.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v2.4s, v16.4s
    mls v25.4s, v22.4s, v16.4s
    sub v2.4s, v28.4s, v5.4s
    sub v22.4s, v29.4s, v25.4s
    add v28.4s, v28.4s, v5.4s
    add v29.4s, v29.4s, v25.4s
    ldr q18, [x3, #448]
    ldr q30, [x3, #928]
    ldr q19, [x3, #464]
    ldr q31, [x3, #944]
    trn2 v5.4s, v3.4s, v4.4s
    trn2 v25.4s, v23.4s, v24.4s
    trn1 v3.4s, v3.4s, v4.4s
    trn1 v23.4s, v23.4s, v24.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v24.4s, v25.4s, v31.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v30.4s
    mls v5.4s, v4.4s, v16.4s
    mls v25.4s, v24.4s, v16.4s
    sub v4.4s, v3.4s, v5.4s
    sub v24.4s, v23.4s, v25.4s
    add v3.4s, v3.4s, v5.4s
    add v23.4s, v23.4s, v25.4s
    zip1 v5.4s, v0.4s, v6.4s
    zip1 v25.4s, v20.4s, v26.4s
    zip2 v6.4s, v0.4s, v6.4s
    zip2 v26.4s, v20.4s, v26.4s
    zip1 v0.4s, v7.4s, v1.4s
    zip1 v20.4s, v27.4s, v21.4s
    zip2 v1.4s, v7.4s, v1.4s
    zip2 v21.4s, v27.4s, v21.4s
    zip1 v7.4s, v28.4s, v2.4s
    zip1 v27.4s, v29.4s, v22.4s
    zip2 v2.4s, v28.4s, v2.4s
    zip2 v22.4s, v29.4s, v22.4s
    zip1 v28.4s, v3.4s, v4.4s
    zip1 v29.4s, v23.4s, v24.4s
    zip2 v4.4s, v3.4s, v4.4s
    zip2 v24.4s, v23.4s, v24.4s
    add v5.4s, v5.4s, v17.4s
    add v25.4s, v25.4s, v17.4s
    add v6.4s, v6.4s, v17.4s
    add v26.4s, v26.4s, v17.4s
    add v0.4s, v0.4s, v17.4s
    add v20.4s, v20.4s, v17.4s
    add v1.4s, v1.4s, v17.4s
    add v21.4s, v21.4s, v17.4s
    add v7.4s, v7.4s, v17.4s
    add v27.4s, v27.4s, v17.4s
    add v2.4s, v2.4s, v17.4s
    add v22.4s, v22.4s, v17.4s
    add v28.4s, v28.4s, v17.4s
    add v29.4s, v29.4s, v17.4s
    add v4.4s, v4.4s, v17.4s
    add v24.4s, v24.4s, v17.4s
    str q5, [x2, #0]
    str q25, [x2, #128]
    str q6, [x2, #16]
    str q26, [x2, #144]
    str q0, [x2, #32]
    str q20, [x2, #160]
    str q1, [x2, #48]
    str q21, [x2, #176]
    str q7, [x2, #64]
    str q27, [x2, #192]
    str q2, [x2, #80]
    str q22, [x2, #208]
    str q28, [x2, #96]
    str q29, [x2, #224]
    str q4, [x2, #112]
    str q24, [x2, #240]
    add x2, x2, #256
    add x3, x3, #960
    sub x10, x10, #1
    cbnz x10, 21b
    ret
.globl mb_inner_w2_sched
.p2align 6
mb_inner_w2_sched:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    movz w9, #57353
    movk w9, #1150, lsl #16
    dup v17.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    add x3, x1, #0
    add x4, x1, #32
    add x5, x1, #96
    add x7, x1, #224
    add x8, x1, #352
    movz x10, #4
21:
    ldr q30, [x3, #480]
    ldr q24, [x2, #192]
    sub x10, x10, #1
    ldr q19, [x3, #16]
    ldr q4, [x2, #64]
    ldr q18, [x3, #0]
    ldr q31, [x3, #496]
    ldr q25, [x2, #208]
    ldr q20, [x2, #128]
    ldr q5, [x2, #80]
    ldr q21, [x2, #144]
    ldr q0, [x2, #0]
    ldr q1, [x2, #16]
    ldr q7, [x2, #112]
    ldr q26, [x2, #224]
    sqdmulh v28.4s, v4.4s, v19.4s
    ldr q6, [x2, #96]
    ldr q27, [x2, #240]
    sqdmulh v29.4s, v24.4s, v31.4s
    ldr q2, [x2, #32]
    ldr q22, [x2, #160]
    mul v24.4s, v24.4s, v30.4s
    ldr q3, [x2, #48]
    ldr q23, [x2, #176]
    mul v4.4s, v4.4s, v18.4s
    mls v24.4s, v29.4s, v16.4s
    mls v4.4s, v28.4s, v16.4s
    sub v29.4s, v20.4s, v24.4s
    add v20.4s, v20.4s, v24.4s
    sqdmulh v24.4s, v25.4s, v31.4s
    sub v28.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v25.4s, v25.4s, v30.4s
    mul v5.4s, v5.4s, v18.4s
    mls v25.4s, v24.4s, v16.4s
    mls v5.4s, v4.4s, v16.4s
    sub v24.4s, v21.4s, v25.4s
    add v21.4s, v21.4s, v25.4s
    sub v4.4s, v1.4s, v5.4s
    sqdmulh v25.4s, v26.4s, v31.4s
    mul v26.4s, v26.4s, v30.4s
    add v1.4s, v1.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    mul v6.4s, v6.4s, v18.4s
    mls v26.4s, v25.4s, v16.4s
    mls v6.4s, v5.4s, v16.4s
    sub v25.4s, v22.4s, v26.4s
    add v22.4s, v22.4s, v26.4s
    sqdmulh v26.4s, v27.4s, v31.4s
    ldr q31, [x3, #528]
    sub v5.4s, v2.4s, v6.4s
    add v2.4s, v2.4s, v6.4s
    sqdmulh v6.4s, v7.4s, v19.4s
    ldr q19, [x3, #48]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x3, #32]
    mul v27.4s, v27.4s, v30.4s
    ldr q30, [x3, #512]
    mls v7.4s, v6.4s, v16.4s
    mls v27.4s, v26.4s, v16.4s
    sub v6.4s, v3.4s, v7.4s
    add v3.4s, v3.4s, v7.4s
    sub v26.4s, v23.4s, v27.4s
    sqdmulh v7.4s, v2.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    add v23.4s, v23.4s, v27.4s
    sqdmulh v27.4s, v22.4s, v31.4s
    mul v22.4s, v22.4s, v30.4s
    mls v2.4s, v7.4s, v16.4s
    mls v22.4s, v27.4s, v16.4s
    sub v7.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sqdmulh v2.4s, v3.4s, v19.4s
    ldr q19, [x3, #80]
    sub v27.4s, v20.4s, v22.4s
    add v20.4s, v20.4s, v22.4s
    sqdmulh v22.4s, v23.4s, v31.4s
    ldr q31, [x3, #560]
    mul v23.4s, v23.4s, v30.4s
    ldr q30, [x3, #544]
    mul v3.4s, v3.4s, v18.4s
    ldr q18, [x3, #64]
    mls v23.4s, v22.4s, v16.4s
    mls v3.4s, v2.4s, v16.4s
    sub v22.4s, v21.4s, v23.4s
    add v21.4s, v21.4s, v23.4s
    sqdmulh v23.4s, v25.4s, v31.4s
    sub v2.4s, v1.4s, v3.4s
    mul v25.4s, v25.4s, v30.4s
    add v1.4s, v1.4s, v3.4s
    sqdmulh v3.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v25.4s, v23.4s, v16.4s
    mls v5.4s, v3.4s, v16.4s
    sub v23.4s, v29.4s, v25.4s
    add v29.4s, v29.4s, v25.4s
    sqdmulh v25.4s, v26.4s, v31.4s
    ldr q31, [x3, #592]
    mul v26.4s, v26.4s, v30.4s
    ldr q30, [x3, #576]
    sub v3.4s, v28.4s, v5.4s
    add v28.4s, v28.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    ldr q19, [x3, #112]
    mul v6.4s, v6.4s, v18.4s
    ldr q18, [x3, #96]
    mls v26.4s, v25.4s, v16.4s
    mls v6.4s, v5.4s, v16.4s
    sub v25.4s, v24.4s, v26.4s
    add v24.4s, v24.4s, v26.4s
    sqdmulh v26.4s, v21.4s, v31.4s
    ldr q31, [x3, #624]
    sub v5.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    mul v21.4s, v21.4s, v30.4s
    ldr q30, [x3, #608]
    sqdmulh v6.4s, v1.4s, v19.4s
    ldr q19, [x3, #144]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x3, #128]
    mls v21.4s, v26.4s, v16.4s
    mls v1.4s, v6.4s, v16.4s
    sub v26.4s, v20.4s, v21.4s
    add v20.4s, v20.4s, v21.4s
    sqdmulh v21.4s, v22.4s, v31.4s
    ldr q31, [x3, #656]
    sub v6.4s, v0.4s, v1.4s
    mul v22.4s, v22.4s, v30.4s
    ldr q30, [x3, #640]
    add v0.4s, v0.4s, v1.4s
    sqdmulh v1.4s, v2.4s, v19.4s
    ldr q19, [x3, #176]
    mul v2.4s, v2.4s, v18.4s
    ldr q18, [x3, #160]
    mls v22.4s, v21.4s, v16.4s
    mls v2.4s, v1.4s, v16.4s
    sub v21.4s, v27.4s, v22.4s
    add v27.4s, v27.4s, v22.4s
    sqdmulh v22.4s, v24.4s, v31.4s
    ldr q31, [x3, #688]
    sub v1.4s, v7.4s, v2.4s
    add v7.4s, v7.4s, v2.4s
    sqdmulh v2.4s, v4.4s, v19.4s
    ldr q19, [x3, #208]
    mul v4.4s, v4.4s, v18.4s
    ldr q18, [x3, #192]
    mul v24.4s, v24.4s, v30.4s
    ldr q30, [x3, #672]
    mls v4.4s, v2.4s, v16.4s
    mls v24.4s, v22.4s, v16.4s
    sub v2.4s, v28.4s, v4.4s
    add v28.4s, v28.4s, v4.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    sub v22.4s, v29.4s, v24.4s
    ldr q19, [x3, #240]
    add v29.4s, v29.4s, v24.4s
    sqdmulh v24.4s, v25.4s, v31.4s
    ldr q31, [x3, #720]
    mul v25.4s, v25.4s, v30.4s
    ldr q30, [x3, #704]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x3, #224]
    mls v25.4s, v24.4s, v16.4s
    mls v5.4s, v4.4s, v16.4s
    sub v24.4s, v23.4s, v25.4s
    add v23.4s, v23.4s, v25.4s
    trn2 v25.2d, v20.2d, v26.2d
    trn1 v20.2d, v20.2d, v26.2d
    sub v4.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    trn2 v5.2d, v0.2d, v6.2d
    trn1 v0.2d, v0.2d, v6.2d
    sqdmulh v26.4s, v25.4s, v31.4s
    ldr q31, [x3, #752]
    mul v25.4s, v25.4s, v30.4s
    ldr q30, [x3, #736]
    sqdmulh v6.4s, v5.4s, v19.4s
    ldr q19, [x3, #272]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x3, #256]
    mls v25.4s, v26.4s, v16.4s
    mls v5.4s, v6.4s, v16.4s
    sub v26.4s, v20.4s, v25.4s
    add v20.4s, v20.4s, v25.4s
    trn2 v25.2d, v27.2d, v21.2d
    trn1 v27.2d, v27.2d, v21.2d
    sub v6.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    trn2 v5.2d, v7.2d, v1.2d
    trn1 v7.2d, v7.2d, v1.2d
    sqdmulh v21.4s, v25.4s, v31.4s
    ldr q31, [x3, #784]
    mul v25.4s, v25.4s, v30.4s
    ldr q30, [x3, #768]
    sqdmulh v1.4s, v5.4s, v19.4s
    ldr q19, [x3, #304]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x3, #288]
    mls v25.4s, v21.4s, v16.4s
    mls v5.4s, v1.4s, v16.4s
    sub v21.4s, v27.4s, v25.4s
    add v27.4s, v27.4s, v25.4s
    trn2 v25.2d, v29.2d, v22.2d
    trn1 v29.2d, v29.2d, v22.2d
    sub v1.4s, v7.4s, v5.4s
    add v7.4s, v7.4s, v5.4s
    sqdmulh v22.4s, v25.4s, v31.4s
    trn2 v5.2d, v28.2d, v2.2d
    ldr q31, [x3, #816]
    trn1 v28.2d, v28.2d, v2.2d
    mul v25.4s, v25.4s, v30.4s
    ldr q30, [x3, #800]
    sqdmulh v2.4s, v5.4s, v19.4s
    ldr q19, [x3, #336]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x3, #320]
    mls v25.4s, v22.4s, v16.4s
    mls v5.4s, v2.4s, v16.4s
    sub v22.4s, v29.4s, v25.4s
    add v29.4s, v29.4s, v25.4s
    trn2 v25.2d, v23.2d, v24.2d
    trn1 v23.2d, v23.2d, v24.2d
    sub v2.4s, v28.4s, v5.4s
    add v28.4s, v28.4s, v5.4s
    trn2 v5.2d, v3.2d, v4.2d
    trn1 v3.2d, v3.2d, v4.2d
    sqdmulh v24.4s, v25.4s, v31.4s
    ldr q31, [x3, #848]
    mul v25.4s, v25.4s, v30.4s
    ldr q30, [x3, #832]
    sqdmulh v4.4s, v5.4s, v19.4s
    ldr q19, [x3, #368]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x3, #352]
    mls v25.4s, v24.4s, v16.4s
    mls v5.4s, v4.4s, v16.4s
    sub v24.4s, v23.4s, v25.4s
    add v23.4s, v23.4s, v25.4s
    trn2 v25.4s, v20.4s, v26.4s
    trn1 v20.4s, v20.4s, v26.4s
    sub v4.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    trn2 v5.4s, v0.4s, v6.4s
    sqdmulh v26.4s, v25.4s, v31.4s
    ldr q31, [x3, #880]
    trn1 v0.4s, v0.4s, v6.4s
    mul v25.4s, v25.4s, v30.4s
    ldr q30, [x3, #864]
    sqdmulh v6.4s, v5.4s, v19.4s
    ldr q19, [x3, #400]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x3, #384]
    mls v25.4s, v26.4s, v16.4s
    mls v5.4s, v6.4s, v16.4s
    sub v26.4s, v20.4s, v25.4s
    add v20.4s, v20.4s, v25.4s
    trn2 v25.4s, v27.4s, v21.4s
    trn1 v27.4s, v27.4s, v21.4s
    sub v6.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    sqdmulh v21.4s, v25.4s, v31.4s
    trn2 v5.4s, v7.4s, v1.4s
    ldr q31, [x3, #912]
    mul v25.4s, v25.4s, v30.4s
    trn1 v7.4s, v7.4s, v1.4s
    ldr q30, [x3, #896]
    sqdmulh v1.4s, v5.4s, v19.4s
    ldr q19, [x3, #432]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x3, #416]
    mls v25.4s, v21.4s, v16.4s
    mls v5.4s, v1.4s, v16.4s
    sub v21.4s, v27.4s, v25.4s
    add v27.4s, v27.4s, v25.4s
    trn2 v25.4s, v29.4s, v22.4s
    trn1 v29.4s, v29.4s, v22.4s
    sub v1.4s, v7.4s, v5.4s
    add v7.4s, v7.4s, v5.4s
    trn2 v5.4s, v28.4s, v2.4s
    sqdmulh v22.4s, v25.4s, v31.4s
    ldr q31, [x3, #944]
    trn1 v28.4s, v28.4s, v2.4s
    mul v25.4s, v25.4s, v30.4s
    ldr q30, [x3, #928]
    sqdmulh v2.4s, v5.4s, v19.4s
    ldr q19, [x3, #464]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x3, #448]
    add x3, x3, #960
    mls v25.4s, v22.4s, v16.4s
    mls v5.4s, v2.4s, v16.4s
    sub v22.4s, v29.4s, v25.4s
    add v29.4s, v29.4s, v25.4s
    trn2 v25.4s, v23.4s, v24.4s
    trn1 v23.4s, v23.4s, v24.4s
    sub v2.4s, v28.4s, v5.4s
    add v28.4s, v28.4s, v5.4s
    trn2 v5.4s, v3.4s, v4.4s
    sqdmulh v24.4s, v25.4s, v31.4s
    trn1 v3.4s, v3.4s, v4.4s
    mul v25.4s, v25.4s, v30.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v25.4s, v24.4s, v16.4s
    mls v5.4s, v4.4s, v16.4s
    sub v24.4s, v23.4s, v25.4s
    add v23.4s, v23.4s, v25.4s
    zip1 v25.4s, v20.4s, v26.4s
    zip2 v26.4s, v20.4s, v26.4s
    zip1 v20.4s, v27.4s, v21.4s
    sub v4.4s, v3.4s, v5.4s
    zip2 v21.4s, v27.4s, v21.4s
    zip1 v27.4s, v29.4s, v22.4s
    add v3.4s, v3.4s, v5.4s
    zip2 v22.4s, v29.4s, v22.4s
    add v21.4s, v21.4s, v17.4s
    zip1 v29.4s, v23.4s, v24.4s
    zip2 v24.4s, v23.4s, v24.4s
    add v20.4s, v20.4s, v17.4s
    add v29.4s, v29.4s, v17.4s
    add v25.4s, v25.4s, v17.4s
    add v26.4s, v26.4s, v17.4s
    zip1 v5.4s, v0.4s, v6.4s
    zip2 v6.4s, v0.4s, v6.4s
    str q29, [x2, #224]
    add v5.4s, v5.4s, v17.4s
    str q26, [x2, #144]
    add v6.4s, v6.4s, v17.4s
    str q25, [x2, #128]
    str q5, [x2, #0]
    zip1 v0.4s, v7.4s, v1.4s
    str q6, [x2, #16]
    zip2 v1.4s, v7.4s, v1.4s
    zip1 v7.4s, v28.4s, v2.4s
    add v0.4s, v0.4s, v17.4s
    add v1.4s, v1.4s, v17.4s
    zip2 v2.4s, v28.4s, v2.4s
    zip1 v28.4s, v3.4s, v4.4s
    add v7.4s, v7.4s, v17.4s
    str q1, [x2, #48]
    add v2.4s, v2.4s, v17.4s
    str q0, [x2, #32]
    zip2 v4.4s, v3.4s, v4.4s
    str q2, [x2, #80]
    add v24.4s, v24.4s, v17.4s
    str q21, [x2, #176]
    add v4.4s, v4.4s, v17.4s
    str q24, [x2, #240]
    add v28.4s, v28.4s, v17.4s
    str q7, [x2, #64]
    add v27.4s, v27.4s, v17.4s
    str q28, [x2, #96]
    add v22.4s, v22.4s, v17.4s
    str q27, [x2, #192]
    str q22, [x2, #208]
    str q20, [x2, #160]
    str q4, [x2, #112]
    add x2, x2, #256
    cbnz x10, 21b
    ret
.globl mb_inner_w2_v15_sched
.p2align 6
mb_inner_w2_v15_sched:
    sub sp, sp, #64
    stp d8, d9, [sp, #0]
    stp d10, d11, [sp, #16]
    stp d12, d13, [sp, #32]
    stp d14, d15, [sp, #48]
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v16.4s, w9
    movz w9, #57353
    movk w9, #1150, lsl #16
    dup v17.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    add x3, x1, #0
    add x4, x1, #32
    add x5, x1, #96
    add x7, x1, #224
    add x8, x1, #352
    movz x10, #4
21:
    ldr q30, [x3, #480]
    ldr q24, [x2, #192]
    sub x10, x10, #1
    ldr q19, [x3, #16]
    ldr q4, [x2, #64]
    ldr q18, [x3, #0]
    ldr q31, [x3, #496]
    ldr q25, [x2, #208]
    ldr q20, [x2, #128]
    ldr q5, [x2, #80]
    ldr q21, [x2, #144]
    ldr q0, [x2, #0]
    ldr q1, [x2, #16]
    ldr q7, [x2, #112]
    ldr q26, [x2, #224]
    sqdmulh v28.4s, v4.4s, v19.4s
    ldr q6, [x2, #96]
    ldr q27, [x2, #240]
    sqdmulh v29.4s, v24.4s, v31.4s
    ldr q2, [x2, #32]
    ldr q22, [x2, #160]
    mul v24.4s, v24.4s, v30.4s
    ldr q3, [x2, #48]
    ldr q23, [x2, #176]
    mul v4.4s, v4.4s, v18.4s
    ldr q9, [x3, #48]
    ldr q8, [x3, #32]
    ldr q12, [x3, #512]
    ldr q13, [x3, #528]
    ldr q14, [x3, #544]
    ldr q15, [x3, #560]
    mls v24.4s, v29.4s, v16.4s
    ldr q10, [x3, #64]
    ldr q11, [x3, #80]
    mls v4.4s, v28.4s, v16.4s
    sub v29.4s, v20.4s, v24.4s
    add v20.4s, v20.4s, v24.4s
    sqdmulh v24.4s, v25.4s, v31.4s
    sub v28.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v25.4s, v25.4s, v30.4s
    mul v5.4s, v5.4s, v18.4s
    mls v25.4s, v24.4s, v16.4s
    mls v5.4s, v4.4s, v16.4s
    sub v24.4s, v21.4s, v25.4s
    add v21.4s, v21.4s, v25.4s
    sub v4.4s, v1.4s, v5.4s
    sqdmulh v25.4s, v26.4s, v31.4s
    mul v26.4s, v26.4s, v30.4s
    add v1.4s, v1.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    mul v6.4s, v6.4s, v18.4s
    mls v26.4s, v25.4s, v16.4s
    mls v6.4s, v5.4s, v16.4s
    sub v25.4s, v22.4s, v26.4s
    add v22.4s, v22.4s, v26.4s
    sqdmulh v26.4s, v27.4s, v31.4s
    ldr q31, [x3, #592]
    sub v5.4s, v2.4s, v6.4s
    add v2.4s, v2.4s, v6.4s
    sqdmulh v6.4s, v7.4s, v19.4s
    ldr q19, [x3, #112]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x3, #96]
    mul v27.4s, v27.4s, v30.4s
    ldr q30, [x3, #576]
    mls v7.4s, v6.4s, v16.4s
    mls v27.4s, v26.4s, v16.4s
    sub v6.4s, v3.4s, v7.4s
    add v3.4s, v3.4s, v7.4s
    sub v26.4s, v23.4s, v27.4s
    sqdmulh v7.4s, v2.4s, v9.4s
    mul v2.4s, v2.4s, v8.4s
    add v23.4s, v23.4s, v27.4s
    sqdmulh v27.4s, v22.4s, v13.4s
    mul v22.4s, v22.4s, v12.4s
    mls v2.4s, v7.4s, v16.4s
    mls v22.4s, v27.4s, v16.4s
    sub v7.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sqdmulh v2.4s, v3.4s, v9.4s
    ldr q9, [x3, #144]
    sub v27.4s, v20.4s, v22.4s
    add v20.4s, v20.4s, v22.4s
    sqdmulh v22.4s, v23.4s, v13.4s
    ldr q13, [x3, #624]
    mul v23.4s, v23.4s, v12.4s
    ldr q12, [x3, #608]
    mul v3.4s, v3.4s, v8.4s
    ldr q8, [x3, #128]
    mls v23.4s, v22.4s, v16.4s
    mls v3.4s, v2.4s, v16.4s
    sub v22.4s, v21.4s, v23.4s
    add v21.4s, v21.4s, v23.4s
    sqdmulh v23.4s, v25.4s, v15.4s
    sub v2.4s, v1.4s, v3.4s
    mul v25.4s, v25.4s, v14.4s
    add v1.4s, v1.4s, v3.4s
    sqdmulh v3.4s, v5.4s, v11.4s
    mul v5.4s, v5.4s, v10.4s
    mls v25.4s, v23.4s, v16.4s
    mls v5.4s, v3.4s, v16.4s
    sub v23.4s, v29.4s, v25.4s
    add v29.4s, v29.4s, v25.4s
    sqdmulh v25.4s, v26.4s, v15.4s
    ldr q15, [x3, #656]
    mul v26.4s, v26.4s, v14.4s
    sub v3.4s, v28.4s, v5.4s
    ldr q14, [x3, #640]
    add v28.4s, v28.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v11.4s
    ldr q11, [x3, #176]
    mul v6.4s, v6.4s, v10.4s
    ldr q10, [x3, #160]
    mls v26.4s, v25.4s, v16.4s
    mls v6.4s, v5.4s, v16.4s
    sub v25.4s, v24.4s, v26.4s
    add v24.4s, v24.4s, v26.4s
    sqdmulh v26.4s, v21.4s, v31.4s
    ldr q31, [x3, #688]
    sub v5.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    mul v21.4s, v21.4s, v30.4s
    ldr q30, [x3, #672]
    sqdmulh v6.4s, v1.4s, v19.4s
    ldr q19, [x3, #208]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x3, #192]
    mls v21.4s, v26.4s, v16.4s
    mls v1.4s, v6.4s, v16.4s
    sub v26.4s, v20.4s, v21.4s
    add v20.4s, v20.4s, v21.4s
    sqdmulh v21.4s, v22.4s, v13.4s
    ldr q13, [x3, #720]
    sub v6.4s, v0.4s, v1.4s
    mul v22.4s, v22.4s, v12.4s
    ldr q12, [x3, #704]
    add v0.4s, v0.4s, v1.4s
    sqdmulh v1.4s, v2.4s, v9.4s
    ldr q9, [x3, #240]
    mul v2.4s, v2.4s, v8.4s
    ldr q8, [x3, #224]
    mls v22.4s, v21.4s, v16.4s
    mls v2.4s, v1.4s, v16.4s
    sub v21.4s, v27.4s, v22.4s
    add v27.4s, v27.4s, v22.4s
    sqdmulh v22.4s, v24.4s, v15.4s
    ldr q15, [x3, #752]
    sub v1.4s, v7.4s, v2.4s
    add v7.4s, v7.4s, v2.4s
    sqdmulh v2.4s, v4.4s, v11.4s
    ldr q11, [x3, #272]
    mul v4.4s, v4.4s, v10.4s
    ldr q10, [x3, #256]
    mul v24.4s, v24.4s, v14.4s
    ldr q14, [x3, #736]
    mls v4.4s, v2.4s, v16.4s
    mls v24.4s, v22.4s, v16.4s
    sub v2.4s, v28.4s, v4.4s
    add v28.4s, v28.4s, v4.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    sub v22.4s, v29.4s, v24.4s
    ldr q19, [x3, #304]
    add v29.4s, v29.4s, v24.4s
    sqdmulh v24.4s, v25.4s, v31.4s
    ldr q31, [x3, #784]
    mul v25.4s, v25.4s, v30.4s
    ldr q30, [x3, #768]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x3, #288]
    mls v25.4s, v24.4s, v16.4s
    mls v5.4s, v4.4s, v16.4s
    sub v24.4s, v23.4s, v25.4s
    add v23.4s, v23.4s, v25.4s
    trn2 v25.2d, v20.2d, v26.2d
    trn1 v20.2d, v20.2d, v26.2d
    sub v4.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    trn2 v5.2d, v0.2d, v6.2d
    trn1 v0.2d, v0.2d, v6.2d
    sqdmulh v26.4s, v25.4s, v13.4s
    ldr q13, [x3, #816]
    mul v25.4s, v25.4s, v12.4s
    ldr q12, [x3, #800]
    sqdmulh v6.4s, v5.4s, v9.4s
    ldr q9, [x3, #336]
    mul v5.4s, v5.4s, v8.4s
    ldr q8, [x3, #320]
    mls v25.4s, v26.4s, v16.4s
    mls v5.4s, v6.4s, v16.4s
    sub v26.4s, v20.4s, v25.4s
    add v20.4s, v20.4s, v25.4s
    trn2 v25.2d, v27.2d, v21.2d
    trn1 v27.2d, v27.2d, v21.2d
    sub v6.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    trn2 v5.2d, v7.2d, v1.2d
    trn1 v7.2d, v7.2d, v1.2d
    sqdmulh v21.4s, v25.4s, v15.4s
    ldr q15, [x3, #848]
    mul v25.4s, v25.4s, v14.4s
    ldr q14, [x3, #832]
    sqdmulh v1.4s, v5.4s, v11.4s
    ldr q11, [x3, #368]
    mul v5.4s, v5.4s, v10.4s
    ldr q10, [x3, #352]
    mls v25.4s, v21.4s, v16.4s
    mls v5.4s, v1.4s, v16.4s
    sub v21.4s, v27.4s, v25.4s
    add v27.4s, v27.4s, v25.4s
    trn2 v25.2d, v29.2d, v22.2d
    trn1 v29.2d, v29.2d, v22.2d
    sub v1.4s, v7.4s, v5.4s
    add v7.4s, v7.4s, v5.4s
    sqdmulh v22.4s, v25.4s, v31.4s
    trn2 v5.2d, v28.2d, v2.2d
    ldr q31, [x3, #880]
    trn1 v28.2d, v28.2d, v2.2d
    mul v25.4s, v25.4s, v30.4s
    ldr q30, [x3, #864]
    sqdmulh v2.4s, v5.4s, v19.4s
    ldr q19, [x3, #400]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x3, #384]
    mls v25.4s, v22.4s, v16.4s
    mls v5.4s, v2.4s, v16.4s
    sub v22.4s, v29.4s, v25.4s
    add v29.4s, v29.4s, v25.4s
    trn2 v25.2d, v23.2d, v24.2d
    trn1 v23.2d, v23.2d, v24.2d
    sub v2.4s, v28.4s, v5.4s
    add v28.4s, v28.4s, v5.4s
    trn2 v5.2d, v3.2d, v4.2d
    trn1 v3.2d, v3.2d, v4.2d
    sqdmulh v24.4s, v25.4s, v13.4s
    ldr q13, [x3, #912]
    mul v25.4s, v25.4s, v12.4s
    ldr q12, [x3, #896]
    sqdmulh v4.4s, v5.4s, v9.4s
    ldr q9, [x3, #432]
    mul v5.4s, v5.4s, v8.4s
    ldr q8, [x3, #416]
    mls v25.4s, v24.4s, v16.4s
    mls v5.4s, v4.4s, v16.4s
    sub v24.4s, v23.4s, v25.4s
    add v23.4s, v23.4s, v25.4s
    trn2 v25.4s, v20.4s, v26.4s
    trn1 v20.4s, v20.4s, v26.4s
    sub v4.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    trn2 v5.4s, v0.4s, v6.4s
    sqdmulh v26.4s, v25.4s, v15.4s
    ldr q15, [x3, #944]
    trn1 v0.4s, v0.4s, v6.4s
    mul v25.4s, v25.4s, v14.4s
    ldr q14, [x3, #928]
    sqdmulh v6.4s, v5.4s, v11.4s
    ldr q11, [x3, #464]
    mul v5.4s, v5.4s, v10.4s
    ldr q10, [x3, #448]
    add x3, x3, #960
    mls v25.4s, v26.4s, v16.4s
    mls v5.4s, v6.4s, v16.4s
    sub v26.4s, v20.4s, v25.4s
    add v20.4s, v20.4s, v25.4s
    trn2 v25.4s, v27.4s, v21.4s
    trn1 v27.4s, v27.4s, v21.4s
    sub v6.4s, v0.4s, v5.4s
    add v0.4s, v0.4s, v5.4s
    sqdmulh v21.4s, v25.4s, v31.4s
    trn2 v5.4s, v7.4s, v1.4s
    mul v25.4s, v25.4s, v30.4s
    trn1 v7.4s, v7.4s, v1.4s
    sqdmulh v1.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v25.4s, v21.4s, v16.4s
    mls v5.4s, v1.4s, v16.4s
    sub v21.4s, v27.4s, v25.4s
    add v27.4s, v27.4s, v25.4s
    trn2 v25.4s, v29.4s, v22.4s
    trn1 v29.4s, v29.4s, v22.4s
    sub v1.4s, v7.4s, v5.4s
    add v7.4s, v7.4s, v5.4s
    trn2 v5.4s, v28.4s, v2.4s
    sqdmulh v22.4s, v25.4s, v13.4s
    trn1 v28.4s, v28.4s, v2.4s
    mul v25.4s, v25.4s, v12.4s
    sqdmulh v2.4s, v5.4s, v9.4s
    mul v5.4s, v5.4s, v8.4s
    mls v25.4s, v22.4s, v16.4s
    mls v5.4s, v2.4s, v16.4s
    sub v22.4s, v29.4s, v25.4s
    add v29.4s, v29.4s, v25.4s
    trn2 v25.4s, v23.4s, v24.4s
    trn1 v23.4s, v23.4s, v24.4s
    sub v2.4s, v28.4s, v5.4s
    add v28.4s, v28.4s, v5.4s
    trn2 v5.4s, v3.4s, v4.4s
    sqdmulh v24.4s, v25.4s, v15.4s
    trn1 v3.4s, v3.4s, v4.4s
    mul v25.4s, v25.4s, v14.4s
    sqdmulh v4.4s, v5.4s, v11.4s
    mul v5.4s, v5.4s, v10.4s
    mls v25.4s, v24.4s, v16.4s
    mls v5.4s, v4.4s, v16.4s
    sub v24.4s, v23.4s, v25.4s
    add v23.4s, v23.4s, v25.4s
    zip1 v25.4s, v20.4s, v26.4s
    zip2 v26.4s, v20.4s, v26.4s
    zip1 v20.4s, v27.4s, v21.4s
    sub v4.4s, v3.4s, v5.4s
    zip2 v21.4s, v27.4s, v21.4s
    zip1 v27.4s, v29.4s, v22.4s
    add v3.4s, v3.4s, v5.4s
    zip2 v22.4s, v29.4s, v22.4s
    add v21.4s, v21.4s, v17.4s
    zip1 v29.4s, v23.4s, v24.4s
    zip2 v24.4s, v23.4s, v24.4s
    add v20.4s, v20.4s, v17.4s
    add v29.4s, v29.4s, v17.4s
    add v25.4s, v25.4s, v17.4s
    add v26.4s, v26.4s, v17.4s
    zip1 v5.4s, v0.4s, v6.4s
    zip2 v6.4s, v0.4s, v6.4s
    str q29, [x2, #224]
    add v5.4s, v5.4s, v17.4s
    str q26, [x2, #144]
    add v6.4s, v6.4s, v17.4s
    str q25, [x2, #128]
    str q5, [x2, #0]
    zip1 v0.4s, v7.4s, v1.4s
    str q6, [x2, #16]
    zip2 v1.4s, v7.4s, v1.4s
    zip1 v7.4s, v28.4s, v2.4s
    add v0.4s, v0.4s, v17.4s
    add v1.4s, v1.4s, v17.4s
    zip2 v2.4s, v28.4s, v2.4s
    zip1 v28.4s, v3.4s, v4.4s
    add v7.4s, v7.4s, v17.4s
    str q1, [x2, #48]
    add v2.4s, v2.4s, v17.4s
    str q0, [x2, #32]
    zip2 v4.4s, v3.4s, v4.4s
    str q2, [x2, #80]
    add v24.4s, v24.4s, v17.4s
    str q21, [x2, #176]
    add v4.4s, v4.4s, v17.4s
    str q24, [x2, #240]
    add v28.4s, v28.4s, v17.4s
    str q7, [x2, #64]
    add v27.4s, v27.4s, v17.4s
    str q28, [x2, #96]
    add v22.4s, v22.4s, v17.4s
    str q27, [x2, #192]
    str q22, [x2, #208]
    str q20, [x2, #160]
    str q4, [x2, #112]
    add x2, x2, #256
    cbnz x10, 21b
    ldp d8, d9, [sp, #0]
    ldp d10, d11, [sp, #16]
    ldp d12, d13, [sp, #32]
    ldp d14, d15, [sp, #48]
    add sp, sp, #64
    ret
.globl mb_invA_cur
.p2align 6
mb_invA_cur:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v31.4s, w9
    add x1, x3, #0
    movz x11, #8
20:
    ldr q0, [x0, #0]
    ldr q1, [x0, #16]
    ldr q2, [x0, #32]
    ldr q3, [x0, #48]
    ldr q4, [x0, #64]
    ldr q5, [x0, #80]
    ldr q6, [x0, #96]
    ldr q7, [x0, #112]
    ldr q20, [x1, #0]
    ldr q21, [x1, #16]
    uzp1 v16.4s, v0.4s, v1.4s
    uzp2 v17.4s, v0.4s, v1.4s
    sub v18.4s, v16.4s, v17.4s
    add v16.4s, v16.4s, v17.4s
    sqdmulh v19.4s, v18.4s, v21.4s
    mul v18.4s, v18.4s, v20.4s
    mls v18.4s, v19.4s, v31.4s
    zip1 v0.4s, v16.4s, v18.4s
    zip2 v1.4s, v16.4s, v18.4s
    ldr q20, [x1, #32]
    ldr q21, [x1, #48]
    uzp1 v16.4s, v2.4s, v3.4s
    uzp2 v17.4s, v2.4s, v3.4s
    sub v18.4s, v16.4s, v17.4s
    add v16.4s, v16.4s, v17.4s
    sqdmulh v19.4s, v18.4s, v21.4s
    mul v18.4s, v18.4s, v20.4s
    mls v18.4s, v19.4s, v31.4s
    zip1 v2.4s, v16.4s, v18.4s
    zip2 v3.4s, v16.4s, v18.4s
    ldr q20, [x1, #64]
    ldr q21, [x1, #80]
    uzp1 v16.4s, v4.4s, v5.4s
    uzp2 v17.4s, v4.4s, v5.4s
    sub v18.4s, v16.4s, v17.4s
    add v16.4s, v16.4s, v17.4s
    sqdmulh v19.4s, v18.4s, v21.4s
    mul v18.4s, v18.4s, v20.4s
    mls v18.4s, v19.4s, v31.4s
    zip1 v4.4s, v16.4s, v18.4s
    zip2 v5.4s, v16.4s, v18.4s
    ldr q20, [x1, #96]
    ldr q21, [x1, #112]
    uzp1 v16.4s, v6.4s, v7.4s
    uzp2 v17.4s, v6.4s, v7.4s
    sub v18.4s, v16.4s, v17.4s
    add v16.4s, v16.4s, v17.4s
    sqdmulh v19.4s, v18.4s, v21.4s
    mul v18.4s, v18.4s, v20.4s
    mls v18.4s, v19.4s, v31.4s
    zip1 v6.4s, v16.4s, v18.4s
    zip2 v7.4s, v16.4s, v18.4s
    ldr q20, [x1, #128]
    ldr q21, [x1, #144]
    trn1 v16.2d, v0.2d, v1.2d
    trn2 v17.2d, v0.2d, v1.2d
    sub v18.4s, v16.4s, v17.4s
    add v16.4s, v16.4s, v17.4s
    sqdmulh v19.4s, v18.4s, v21.4s
    mul v18.4s, v18.4s, v20.4s
    mls v18.4s, v19.4s, v31.4s
    trn1 v0.2d, v16.2d, v18.2d
    trn2 v1.2d, v16.2d, v18.2d
    ldr q20, [x1, #160]
    ldr q21, [x1, #176]
    trn1 v16.2d, v2.2d, v3.2d
    trn2 v17.2d, v2.2d, v3.2d
    sub v18.4s, v16.4s, v17.4s
    add v16.4s, v16.4s, v17.4s
    sqdmulh v19.4s, v18.4s, v21.4s
    mul v18.4s, v18.4s, v20.4s
    mls v18.4s, v19.4s, v31.4s
    trn1 v2.2d, v16.2d, v18.2d
    trn2 v3.2d, v16.2d, v18.2d
    ldr q20, [x1, #192]
    ldr q21, [x1, #208]
    trn1 v16.2d, v4.2d, v5.2d
    trn2 v17.2d, v4.2d, v5.2d
    sub v18.4s, v16.4s, v17.4s
    add v16.4s, v16.4s, v17.4s
    sqdmulh v19.4s, v18.4s, v21.4s
    mul v18.4s, v18.4s, v20.4s
    mls v18.4s, v19.4s, v31.4s
    trn1 v4.2d, v16.2d, v18.2d
    trn2 v5.2d, v16.2d, v18.2d
    ldr q20, [x1, #224]
    ldr q21, [x1, #240]
    trn1 v16.2d, v6.2d, v7.2d
    trn2 v17.2d, v6.2d, v7.2d
    sub v18.4s, v16.4s, v17.4s
    add v16.4s, v16.4s, v17.4s
    sqdmulh v19.4s, v18.4s, v21.4s
    mul v18.4s, v18.4s, v20.4s
    mls v18.4s, v19.4s, v31.4s
    trn1 v6.2d, v16.2d, v18.2d
    trn2 v7.2d, v16.2d, v18.2d
    ldr q20, [x1, #256]
    ldr q21, [x1, #272]
    sub v24.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    sqdmulh v16.4s, v24.4s, v21.4s
    mul v24.4s, v24.4s, v20.4s
    mls v24.4s, v16.4s, v31.4s
    ldr q20, [x1, #288]
    ldr q21, [x1, #304]
    sub v1.4s, v2.4s, v3.4s
    add v2.4s, v2.4s, v3.4s
    sqdmulh v16.4s, v1.4s, v21.4s
    mul v1.4s, v1.4s, v20.4s
    mls v1.4s, v16.4s, v31.4s
    ldr q20, [x1, #320]
    ldr q21, [x1, #336]
    sub v3.4s, v4.4s, v5.4s
    add v4.4s, v4.4s, v5.4s
    sqdmulh v16.4s, v3.4s, v21.4s
    mul v3.4s, v3.4s, v20.4s
    mls v3.4s, v16.4s, v31.4s
    ldr q20, [x1, #352]
    ldr q21, [x1, #368]
    sub v5.4s, v6.4s, v7.4s
    add v6.4s, v6.4s, v7.4s
    sqdmulh v16.4s, v5.4s, v21.4s
    mul v5.4s, v5.4s, v20.4s
    mls v5.4s, v16.4s, v31.4s
    ldr q20, [x1, #384]
    ldr q21, [x1, #400]
    sub v7.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sub v25.4s, v24.4s, v1.4s
    add v24.4s, v24.4s, v1.4s
    sqdmulh v16.4s, v7.4s, v21.4s
    sqdmulh v17.4s, v25.4s, v21.4s
    mul v7.4s, v7.4s, v20.4s
    mul v25.4s, v25.4s, v20.4s
    mls v7.4s, v16.4s, v31.4s
    mls v25.4s, v17.4s, v31.4s
    ldr q20, [x1, #416]
    ldr q21, [x1, #432]
    sub v2.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    sub v1.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    sqdmulh v16.4s, v2.4s, v21.4s
    sqdmulh v17.4s, v1.4s, v21.4s
    mul v2.4s, v2.4s, v20.4s
    mul v1.4s, v1.4s, v20.4s
    mls v2.4s, v16.4s, v31.4s
    mls v1.4s, v17.4s, v31.4s
    ldr q20, [x1, #448]
    ldr q21, [x1, #464]
    sub v6.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sub v5.4s, v24.4s, v3.4s
    add v24.4s, v24.4s, v3.4s
    sub v26.4s, v7.4s, v2.4s
    add v7.4s, v7.4s, v2.4s
    sub v27.4s, v25.4s, v1.4s
    add v25.4s, v25.4s, v1.4s
    sqdmulh v16.4s, v6.4s, v21.4s
    sqdmulh v17.4s, v5.4s, v21.4s
    sqdmulh v18.4s, v26.4s, v21.4s
    sqdmulh v19.4s, v27.4s, v21.4s
    mul v6.4s, v6.4s, v20.4s
    mul v5.4s, v5.4s, v20.4s
    mul v26.4s, v26.4s, v20.4s
    mul v27.4s, v27.4s, v20.4s
    mls v6.4s, v16.4s, v31.4s
    mls v5.4s, v17.4s, v31.4s
    mls v26.4s, v18.4s, v31.4s
    mls v27.4s, v19.4s, v31.4s
    str q0, [x0, #0]
    str q24, [x0, #16]
    str q7, [x0, #32]
    str q25, [x0, #48]
    str q6, [x0, #64]
    str q5, [x0, #80]
    str q26, [x0, #96]
    str q27, [x0, #112]
    add x0, x0, #128
    add x1, x1, #480
    sub x11, x11, #1
    cbnz x11, 20b
    ret
.globl mb_invA_1reg
.p2align 6
mb_invA_1reg:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v31.4s, w9
    add x1, x3, #0
    movz x11, #8
20:
    ldr q0, [x0, #0]
    ldr q1, [x0, #16]
    ldr q2, [x0, #32]
    ldr q3, [x0, #48]
    ldr q4, [x0, #64]
    ldr q5, [x0, #80]
    ldr q6, [x0, #96]
    ldr q7, [x0, #112]
    ldr q18, [x1, #0]
    ldr q19, [x1, #16]
    uzp2 v28.4s, v0.4s, v1.4s
    uzp1 v0.4s, v0.4s, v1.4s
    sub v1.4s, v0.4s, v28.4s
    add v0.4s, v0.4s, v28.4s
    sqdmulh v28.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v28.4s, v31.4s
    trn2 v28.4s, v0.4s, v1.4s
    trn1 v0.4s, v0.4s, v1.4s
    ldr q18, [x1, #32]
    ldr q19, [x1, #48]
    uzp2 v1.4s, v2.4s, v3.4s
    uzp1 v2.4s, v2.4s, v3.4s
    sub v3.4s, v2.4s, v1.4s
    add v2.4s, v2.4s, v1.4s
    sqdmulh v1.4s, v3.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mls v3.4s, v1.4s, v31.4s
    trn2 v1.4s, v2.4s, v3.4s
    trn1 v2.4s, v2.4s, v3.4s
    ldr q18, [x1, #64]
    ldr q19, [x1, #80]
    uzp2 v3.4s, v4.4s, v5.4s
    uzp1 v4.4s, v4.4s, v5.4s
    sub v5.4s, v4.4s, v3.4s
    add v4.4s, v4.4s, v3.4s
    sqdmulh v3.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v3.4s, v31.4s
    trn2 v3.4s, v4.4s, v5.4s
    trn1 v4.4s, v4.4s, v5.4s
    ldr q18, [x1, #96]
    ldr q19, [x1, #112]
    uzp2 v5.4s, v6.4s, v7.4s
    uzp1 v6.4s, v6.4s, v7.4s
    sub v7.4s, v6.4s, v5.4s
    add v6.4s, v6.4s, v5.4s
    sqdmulh v5.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v5.4s, v31.4s
    trn2 v5.4s, v6.4s, v7.4s
    trn1 v6.4s, v6.4s, v7.4s
    ldr q18, [x1, #128]
    ldr q19, [x1, #144]
    sub v7.4s, v0.4s, v28.4s
    add v0.4s, v0.4s, v28.4s
    sqdmulh v28.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v28.4s, v31.4s
    trn2 v28.2d, v0.2d, v7.2d
    trn1 v0.2d, v0.2d, v7.2d
    ldr q18, [x1, #160]
    ldr q19, [x1, #176]
    sub v7.4s, v2.4s, v1.4s
    add v2.4s, v2.4s, v1.4s
    sqdmulh v1.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v1.4s, v31.4s
    trn2 v1.2d, v2.2d, v7.2d
    trn1 v2.2d, v2.2d, v7.2d
    ldr q18, [x1, #192]
    ldr q19, [x1, #208]
    sub v7.4s, v4.4s, v3.4s
    add v4.4s, v4.4s, v3.4s
    sqdmulh v3.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v3.4s, v31.4s
    trn2 v3.2d, v4.2d, v7.2d
    trn1 v4.2d, v4.2d, v7.2d
    ldr q18, [x1, #224]
    ldr q19, [x1, #240]
    sub v7.4s, v6.4s, v5.4s
    add v6.4s, v6.4s, v5.4s
    sqdmulh v5.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v5.4s, v31.4s
    trn2 v5.2d, v6.2d, v7.2d
    trn1 v6.2d, v6.2d, v7.2d
    ldr q18, [x1, #256]
    ldr q19, [x1, #272]
    sub v7.4s, v0.4s, v28.4s
    add v0.4s, v0.4s, v28.4s
    sqdmulh v28.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v28.4s, v31.4s
    ldr q18, [x1, #288]
    ldr q19, [x1, #304]
    sub v28.4s, v2.4s, v1.4s
    add v2.4s, v2.4s, v1.4s
    sqdmulh v1.4s, v28.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    mls v28.4s, v1.4s, v31.4s
    ldr q18, [x1, #320]
    ldr q19, [x1, #336]
    sub v1.4s, v4.4s, v3.4s
    add v4.4s, v4.4s, v3.4s
    sqdmulh v3.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v3.4s, v31.4s
    ldr q18, [x1, #352]
    ldr q19, [x1, #368]
    sub v3.4s, v6.4s, v5.4s
    add v6.4s, v6.4s, v5.4s
    sqdmulh v5.4s, v3.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mls v3.4s, v5.4s, v31.4s
    ldr q18, [x1, #384]
    ldr q19, [x1, #400]
    sub v5.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sqdmulh v2.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v2.4s, v31.4s
    sub v2.4s, v7.4s, v28.4s
    add v7.4s, v7.4s, v28.4s
    sqdmulh v28.4s, v2.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mls v2.4s, v28.4s, v31.4s
    ldr q18, [x1, #416]
    ldr q19, [x1, #432]
    sub v28.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    mls v28.4s, v6.4s, v31.4s
    sub v6.4s, v1.4s, v3.4s
    add v1.4s, v1.4s, v3.4s
    sqdmulh v3.4s, v6.4s, v19.4s
    mul v6.4s, v6.4s, v18.4s
    mls v6.4s, v3.4s, v31.4s
    ldr q18, [x1, #448]
    ldr q19, [x1, #464]
    sub v3.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sqdmulh v4.4s, v3.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mls v3.4s, v4.4s, v31.4s
    sub v4.4s, v7.4s, v1.4s
    add v7.4s, v7.4s, v1.4s
    sqdmulh v1.4s, v4.4s, v19.4s
    mul v4.4s, v4.4s, v18.4s
    mls v4.4s, v1.4s, v31.4s
    sub v1.4s, v5.4s, v28.4s
    add v5.4s, v5.4s, v28.4s
    sqdmulh v28.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v28.4s, v31.4s
    sub v28.4s, v2.4s, v6.4s
    add v2.4s, v2.4s, v6.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    mls v28.4s, v6.4s, v31.4s
    str q0, [x0, #0]
    str q7, [x0, #16]
    str q5, [x0, #32]
    str q2, [x0, #48]
    str q3, [x0, #64]
    str q4, [x0, #80]
    str q1, [x0, #96]
    str q28, [x0, #112]
    add x0, x0, #128
    add x1, x1, #480
    sub x11, x11, #1
    cbnz x11, 20b
    ret
.globl mb_invA_1reg_sched
.p2align 6
mb_invA_1reg_sched:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v31.4s, w9
    add x1, x3, #0
    movz x11, #8
20:
    ldr q0, [x0, #0]
    ldr q1, [x0, #16]
    sub x11, x11, #1
    ldr q18, [x1, #0]
    ldr q19, [x1, #16]
    ldr q2, [x0, #32]
    ldr q3, [x0, #48]
    ldr q4, [x0, #64]
    ldr q5, [x0, #80]
    ldr q6, [x0, #96]
    ldr q7, [x0, #112]
    uzp2 v28.4s, v0.4s, v1.4s
    uzp1 v0.4s, v0.4s, v1.4s
    sub v1.4s, v0.4s, v28.4s
    add v0.4s, v0.4s, v28.4s
    sqdmulh v28.4s, v1.4s, v19.4s
    ldr q19, [x1, #48]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x1, #32]
    mls v1.4s, v28.4s, v31.4s
    trn2 v28.4s, v0.4s, v1.4s
    trn1 v0.4s, v0.4s, v1.4s
    uzp2 v1.4s, v2.4s, v3.4s
    uzp1 v2.4s, v2.4s, v3.4s
    sub v3.4s, v2.4s, v1.4s
    add v2.4s, v2.4s, v1.4s
    sqdmulh v1.4s, v3.4s, v19.4s
    ldr q19, [x1, #80]
    mul v3.4s, v3.4s, v18.4s
    ldr q18, [x1, #64]
    mls v3.4s, v1.4s, v31.4s
    trn2 v1.4s, v2.4s, v3.4s
    trn1 v2.4s, v2.4s, v3.4s
    uzp2 v3.4s, v4.4s, v5.4s
    uzp1 v4.4s, v4.4s, v5.4s
    sub v5.4s, v4.4s, v3.4s
    add v4.4s, v4.4s, v3.4s
    sqdmulh v3.4s, v5.4s, v19.4s
    ldr q19, [x1, #112]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x1, #96]
    mls v5.4s, v3.4s, v31.4s
    trn2 v3.4s, v4.4s, v5.4s
    trn1 v4.4s, v4.4s, v5.4s
    uzp2 v5.4s, v6.4s, v7.4s
    uzp1 v6.4s, v6.4s, v7.4s
    sub v7.4s, v6.4s, v5.4s
    add v6.4s, v6.4s, v5.4s
    sqdmulh v5.4s, v7.4s, v19.4s
    ldr q19, [x1, #144]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #128]
    mls v7.4s, v5.4s, v31.4s
    trn2 v5.4s, v6.4s, v7.4s
    trn1 v6.4s, v6.4s, v7.4s
    sub v7.4s, v0.4s, v28.4s
    add v0.4s, v0.4s, v28.4s
    sqdmulh v28.4s, v7.4s, v19.4s
    ldr q19, [x1, #176]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #160]
    mls v7.4s, v28.4s, v31.4s
    trn2 v28.2d, v0.2d, v7.2d
    trn1 v0.2d, v0.2d, v7.2d
    sub v7.4s, v2.4s, v1.4s
    add v2.4s, v2.4s, v1.4s
    sqdmulh v1.4s, v7.4s, v19.4s
    ldr q19, [x1, #208]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #192]
    mls v7.4s, v1.4s, v31.4s
    trn2 v1.2d, v2.2d, v7.2d
    trn1 v2.2d, v2.2d, v7.2d
    sub v7.4s, v4.4s, v3.4s
    add v4.4s, v4.4s, v3.4s
    sqdmulh v3.4s, v7.4s, v19.4s
    ldr q19, [x1, #240]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #224]
    mls v7.4s, v3.4s, v31.4s
    trn2 v3.2d, v4.2d, v7.2d
    trn1 v4.2d, v4.2d, v7.2d
    sub v7.4s, v6.4s, v5.4s
    add v6.4s, v6.4s, v5.4s
    sqdmulh v5.4s, v7.4s, v19.4s
    ldr q19, [x1, #272]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #256]
    mls v7.4s, v5.4s, v31.4s
    trn2 v5.2d, v6.2d, v7.2d
    trn1 v6.2d, v6.2d, v7.2d
    sub v7.4s, v0.4s, v28.4s
    add v0.4s, v0.4s, v28.4s
    sqdmulh v28.4s, v7.4s, v19.4s
    ldr q19, [x1, #304]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #288]
    mls v7.4s, v28.4s, v31.4s
    sub v28.4s, v2.4s, v1.4s
    add v2.4s, v2.4s, v1.4s
    sqdmulh v1.4s, v28.4s, v19.4s
    ldr q19, [x1, #336]
    mul v28.4s, v28.4s, v18.4s
    ldr q18, [x1, #320]
    mls v28.4s, v1.4s, v31.4s
    sub v1.4s, v4.4s, v3.4s
    add v4.4s, v4.4s, v3.4s
    sqdmulh v3.4s, v1.4s, v19.4s
    ldr q19, [x1, #368]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x1, #352]
    mls v1.4s, v3.4s, v31.4s
    sub v3.4s, v6.4s, v5.4s
    add v6.4s, v6.4s, v5.4s
    sqdmulh v5.4s, v3.4s, v19.4s
    ldr q19, [x1, #400]
    mul v3.4s, v3.4s, v18.4s
    ldr q18, [x1, #384]
    mls v3.4s, v5.4s, v31.4s
    sub v5.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sqdmulh v2.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v2.4s, v31.4s
    sub v2.4s, v7.4s, v28.4s
    add v7.4s, v7.4s, v28.4s
    sqdmulh v28.4s, v2.4s, v19.4s
    ldr q19, [x1, #432]
    mul v2.4s, v2.4s, v18.4s
    ldr q18, [x1, #416]
    mls v2.4s, v28.4s, v31.4s
    sub v28.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    mls v28.4s, v6.4s, v31.4s
    sub v6.4s, v1.4s, v3.4s
    add v1.4s, v1.4s, v3.4s
    sqdmulh v3.4s, v6.4s, v19.4s
    ldr q19, [x1, #464]
    mul v6.4s, v6.4s, v18.4s
    ldr q18, [x1, #448]
    add x1, x1, #480
    mls v6.4s, v3.4s, v31.4s
    sub v3.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sqdmulh v4.4s, v3.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    str q0, [x0, #0]
    mls v3.4s, v4.4s, v31.4s
    sub v4.4s, v7.4s, v1.4s
    add v7.4s, v7.4s, v1.4s
    sqdmulh v1.4s, v4.4s, v19.4s
    mul v4.4s, v4.4s, v18.4s
    str q7, [x0, #16]
    str q3, [x0, #64]
    mls v4.4s, v1.4s, v31.4s
    sub v1.4s, v5.4s, v28.4s
    add v5.4s, v5.4s, v28.4s
    sqdmulh v28.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    str q5, [x0, #32]
    str q4, [x0, #80]
    mls v1.4s, v28.4s, v31.4s
    sub v28.4s, v2.4s, v6.4s
    add v2.4s, v2.4s, v6.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    str q2, [x0, #48]
    str q1, [x0, #96]
    mls v28.4s, v6.4s, v31.4s
    str q28, [x0, #112]
    add x0, x0, #128
    cbnz x11, 20b
    ret
.globl mb_invA_w2
.p2align 6
mb_invA_w2:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v31.4s, w9
    add x1, x3, #0
    movz x11, #4
20:
    ldr q0, [x0, #0]
    ldr q20, [x0, #128]
    ldr q1, [x0, #16]
    ldr q21, [x0, #144]
    ldr q2, [x0, #32]
    ldr q22, [x0, #160]
    ldr q3, [x0, #48]
    ldr q23, [x0, #176]
    ldr q4, [x0, #64]
    ldr q24, [x0, #192]
    ldr q5, [x0, #80]
    ldr q25, [x0, #208]
    ldr q6, [x0, #96]
    ldr q26, [x0, #224]
    ldr q7, [x0, #112]
    ldr q27, [x0, #240]
    ldr q18, [x1, #0]
    ldr q16, [x1, #480]
    ldr q19, [x1, #16]
    ldr q17, [x1, #496]
    uzp2 v28.4s, v0.4s, v1.4s
    uzp2 v29.4s, v20.4s, v21.4s
    uzp1 v0.4s, v0.4s, v1.4s
    uzp1 v20.4s, v20.4s, v21.4s
    sub v1.4s, v0.4s, v28.4s
    sub v21.4s, v20.4s, v29.4s
    add v0.4s, v0.4s, v28.4s
    add v20.4s, v20.4s, v29.4s
    sqdmulh v28.4s, v1.4s, v19.4s
    sqdmulh v29.4s, v21.4s, v17.4s
    mul v1.4s, v1.4s, v18.4s
    mul v21.4s, v21.4s, v16.4s
    mls v1.4s, v28.4s, v31.4s
    mls v21.4s, v29.4s, v31.4s
    trn2 v28.4s, v0.4s, v1.4s
    trn2 v29.4s, v20.4s, v21.4s
    trn1 v0.4s, v0.4s, v1.4s
    trn1 v20.4s, v20.4s, v21.4s
    ldr q18, [x1, #32]
    ldr q16, [x1, #512]
    ldr q19, [x1, #48]
    ldr q17, [x1, #528]
    uzp2 v1.4s, v2.4s, v3.4s
    uzp2 v21.4s, v22.4s, v23.4s
    uzp1 v2.4s, v2.4s, v3.4s
    uzp1 v22.4s, v22.4s, v23.4s
    sub v3.4s, v2.4s, v1.4s
    sub v23.4s, v22.4s, v21.4s
    add v2.4s, v2.4s, v1.4s
    add v22.4s, v22.4s, v21.4s
    sqdmulh v1.4s, v3.4s, v19.4s
    sqdmulh v21.4s, v23.4s, v17.4s
    mul v3.4s, v3.4s, v18.4s
    mul v23.4s, v23.4s, v16.4s
    mls v3.4s, v1.4s, v31.4s
    mls v23.4s, v21.4s, v31.4s
    trn2 v1.4s, v2.4s, v3.4s
    trn2 v21.4s, v22.4s, v23.4s
    trn1 v2.4s, v2.4s, v3.4s
    trn1 v22.4s, v22.4s, v23.4s
    ldr q18, [x1, #64]
    ldr q16, [x1, #544]
    ldr q19, [x1, #80]
    ldr q17, [x1, #560]
    uzp2 v3.4s, v4.4s, v5.4s
    uzp2 v23.4s, v24.4s, v25.4s
    uzp1 v4.4s, v4.4s, v5.4s
    uzp1 v24.4s, v24.4s, v25.4s
    sub v5.4s, v4.4s, v3.4s
    sub v25.4s, v24.4s, v23.4s
    add v4.4s, v4.4s, v3.4s
    add v24.4s, v24.4s, v23.4s
    sqdmulh v3.4s, v5.4s, v19.4s
    sqdmulh v23.4s, v25.4s, v17.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v16.4s
    mls v5.4s, v3.4s, v31.4s
    mls v25.4s, v23.4s, v31.4s
    trn2 v3.4s, v4.4s, v5.4s
    trn2 v23.4s, v24.4s, v25.4s
    trn1 v4.4s, v4.4s, v5.4s
    trn1 v24.4s, v24.4s, v25.4s
    ldr q18, [x1, #96]
    ldr q16, [x1, #576]
    ldr q19, [x1, #112]
    ldr q17, [x1, #592]
    uzp2 v5.4s, v6.4s, v7.4s
    uzp2 v25.4s, v26.4s, v27.4s
    uzp1 v6.4s, v6.4s, v7.4s
    uzp1 v26.4s, v26.4s, v27.4s
    sub v7.4s, v6.4s, v5.4s
    sub v27.4s, v26.4s, v25.4s
    add v6.4s, v6.4s, v5.4s
    add v26.4s, v26.4s, v25.4s
    sqdmulh v5.4s, v7.4s, v19.4s
    sqdmulh v25.4s, v27.4s, v17.4s
    mul v7.4s, v7.4s, v18.4s
    mul v27.4s, v27.4s, v16.4s
    mls v7.4s, v5.4s, v31.4s
    mls v27.4s, v25.4s, v31.4s
    trn2 v5.4s, v6.4s, v7.4s
    trn2 v25.4s, v26.4s, v27.4s
    trn1 v6.4s, v6.4s, v7.4s
    trn1 v26.4s, v26.4s, v27.4s
    ldr q18, [x1, #128]
    ldr q16, [x1, #608]
    ldr q19, [x1, #144]
    ldr q17, [x1, #624]
    sub v7.4s, v0.4s, v28.4s
    sub v27.4s, v20.4s, v29.4s
    add v0.4s, v0.4s, v28.4s
    add v20.4s, v20.4s, v29.4s
    sqdmulh v28.4s, v7.4s, v19.4s
    sqdmulh v29.4s, v27.4s, v17.4s
    mul v7.4s, v7.4s, v18.4s
    mul v27.4s, v27.4s, v16.4s
    mls v7.4s, v28.4s, v31.4s
    mls v27.4s, v29.4s, v31.4s
    trn2 v28.2d, v0.2d, v7.2d
    trn2 v29.2d, v20.2d, v27.2d
    trn1 v0.2d, v0.2d, v7.2d
    trn1 v20.2d, v20.2d, v27.2d
    ldr q18, [x1, #160]
    ldr q16, [x1, #640]
    ldr q19, [x1, #176]
    ldr q17, [x1, #656]
    sub v7.4s, v2.4s, v1.4s
    sub v27.4s, v22.4s, v21.4s
    add v2.4s, v2.4s, v1.4s
    add v22.4s, v22.4s, v21.4s
    sqdmulh v1.4s, v7.4s, v19.4s
    sqdmulh v21.4s, v27.4s, v17.4s
    mul v7.4s, v7.4s, v18.4s
    mul v27.4s, v27.4s, v16.4s
    mls v7.4s, v1.4s, v31.4s
    mls v27.4s, v21.4s, v31.4s
    trn2 v1.2d, v2.2d, v7.2d
    trn2 v21.2d, v22.2d, v27.2d
    trn1 v2.2d, v2.2d, v7.2d
    trn1 v22.2d, v22.2d, v27.2d
    ldr q18, [x1, #192]
    ldr q16, [x1, #672]
    ldr q19, [x1, #208]
    ldr q17, [x1, #688]
    sub v7.4s, v4.4s, v3.4s
    sub v27.4s, v24.4s, v23.4s
    add v4.4s, v4.4s, v3.4s
    add v24.4s, v24.4s, v23.4s
    sqdmulh v3.4s, v7.4s, v19.4s
    sqdmulh v23.4s, v27.4s, v17.4s
    mul v7.4s, v7.4s, v18.4s
    mul v27.4s, v27.4s, v16.4s
    mls v7.4s, v3.4s, v31.4s
    mls v27.4s, v23.4s, v31.4s
    trn2 v3.2d, v4.2d, v7.2d
    trn2 v23.2d, v24.2d, v27.2d
    trn1 v4.2d, v4.2d, v7.2d
    trn1 v24.2d, v24.2d, v27.2d
    ldr q18, [x1, #224]
    ldr q16, [x1, #704]
    ldr q19, [x1, #240]
    ldr q17, [x1, #720]
    sub v7.4s, v6.4s, v5.4s
    sub v27.4s, v26.4s, v25.4s
    add v6.4s, v6.4s, v5.4s
    add v26.4s, v26.4s, v25.4s
    sqdmulh v5.4s, v7.4s, v19.4s
    sqdmulh v25.4s, v27.4s, v17.4s
    mul v7.4s, v7.4s, v18.4s
    mul v27.4s, v27.4s, v16.4s
    mls v7.4s, v5.4s, v31.4s
    mls v27.4s, v25.4s, v31.4s
    trn2 v5.2d, v6.2d, v7.2d
    trn2 v25.2d, v26.2d, v27.2d
    trn1 v6.2d, v6.2d, v7.2d
    trn1 v26.2d, v26.2d, v27.2d
    ldr q18, [x1, #256]
    ldr q16, [x1, #736]
    ldr q19, [x1, #272]
    ldr q17, [x1, #752]
    sub v7.4s, v0.4s, v28.4s
    sub v27.4s, v20.4s, v29.4s
    add v0.4s, v0.4s, v28.4s
    add v20.4s, v20.4s, v29.4s
    sqdmulh v28.4s, v7.4s, v19.4s
    sqdmulh v29.4s, v27.4s, v17.4s
    mul v7.4s, v7.4s, v18.4s
    mul v27.4s, v27.4s, v16.4s
    mls v7.4s, v28.4s, v31.4s
    mls v27.4s, v29.4s, v31.4s
    ldr q18, [x1, #288]
    ldr q16, [x1, #768]
    ldr q19, [x1, #304]
    ldr q17, [x1, #784]
    sub v28.4s, v2.4s, v1.4s
    sub v29.4s, v22.4s, v21.4s
    add v2.4s, v2.4s, v1.4s
    add v22.4s, v22.4s, v21.4s
    sqdmulh v1.4s, v28.4s, v19.4s
    sqdmulh v21.4s, v29.4s, v17.4s
    mul v28.4s, v28.4s, v18.4s
    mul v29.4s, v29.4s, v16.4s
    mls v28.4s, v1.4s, v31.4s
    mls v29.4s, v21.4s, v31.4s
    ldr q18, [x1, #320]
    ldr q16, [x1, #800]
    ldr q19, [x1, #336]
    ldr q17, [x1, #816]
    sub v1.4s, v4.4s, v3.4s
    sub v21.4s, v24.4s, v23.4s
    add v4.4s, v4.4s, v3.4s
    add v24.4s, v24.4s, v23.4s
    sqdmulh v3.4s, v1.4s, v19.4s
    sqdmulh v23.4s, v21.4s, v17.4s
    mul v1.4s, v1.4s, v18.4s
    mul v21.4s, v21.4s, v16.4s
    mls v1.4s, v3.4s, v31.4s
    mls v21.4s, v23.4s, v31.4s
    ldr q18, [x1, #352]
    ldr q16, [x1, #832]
    ldr q19, [x1, #368]
    ldr q17, [x1, #848]
    sub v3.4s, v6.4s, v5.4s
    sub v23.4s, v26.4s, v25.4s
    add v6.4s, v6.4s, v5.4s
    add v26.4s, v26.4s, v25.4s
    sqdmulh v5.4s, v3.4s, v19.4s
    sqdmulh v25.4s, v23.4s, v17.4s
    mul v3.4s, v3.4s, v18.4s
    mul v23.4s, v23.4s, v16.4s
    mls v3.4s, v5.4s, v31.4s
    mls v23.4s, v25.4s, v31.4s
    ldr q18, [x1, #384]
    ldr q16, [x1, #864]
    ldr q19, [x1, #400]
    ldr q17, [x1, #880]
    sub v5.4s, v0.4s, v2.4s
    sub v25.4s, v20.4s, v22.4s
    add v0.4s, v0.4s, v2.4s
    add v20.4s, v20.4s, v22.4s
    sqdmulh v2.4s, v5.4s, v19.4s
    sqdmulh v22.4s, v25.4s, v17.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v16.4s
    mls v5.4s, v2.4s, v31.4s
    mls v25.4s, v22.4s, v31.4s
    sub v2.4s, v7.4s, v28.4s
    sub v22.4s, v27.4s, v29.4s
    add v7.4s, v7.4s, v28.4s
    add v27.4s, v27.4s, v29.4s
    sqdmulh v28.4s, v2.4s, v19.4s
    sqdmulh v29.4s, v22.4s, v17.4s
    mul v2.4s, v2.4s, v18.4s
    mul v22.4s, v22.4s, v16.4s
    mls v2.4s, v28.4s, v31.4s
    mls v22.4s, v29.4s, v31.4s
    ldr q18, [x1, #416]
    ldr q16, [x1, #896]
    ldr q19, [x1, #432]
    ldr q17, [x1, #912]
    sub v28.4s, v4.4s, v6.4s
    sub v29.4s, v24.4s, v26.4s
    add v4.4s, v4.4s, v6.4s
    add v24.4s, v24.4s, v26.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    sqdmulh v26.4s, v29.4s, v17.4s
    mul v28.4s, v28.4s, v18.4s
    mul v29.4s, v29.4s, v16.4s
    mls v28.4s, v6.4s, v31.4s
    mls v29.4s, v26.4s, v31.4s
    sub v6.4s, v1.4s, v3.4s
    sub v26.4s, v21.4s, v23.4s
    add v1.4s, v1.4s, v3.4s
    add v21.4s, v21.4s, v23.4s
    sqdmulh v3.4s, v6.4s, v19.4s
    sqdmulh v23.4s, v26.4s, v17.4s
    mul v6.4s, v6.4s, v18.4s
    mul v26.4s, v26.4s, v16.4s
    mls v6.4s, v3.4s, v31.4s
    mls v26.4s, v23.4s, v31.4s
    ldr q18, [x1, #448]
    ldr q16, [x1, #928]
    ldr q19, [x1, #464]
    ldr q17, [x1, #944]
    sub v3.4s, v0.4s, v4.4s
    sub v23.4s, v20.4s, v24.4s
    add v0.4s, v0.4s, v4.4s
    add v20.4s, v20.4s, v24.4s
    sqdmulh v4.4s, v3.4s, v19.4s
    sqdmulh v24.4s, v23.4s, v17.4s
    mul v3.4s, v3.4s, v18.4s
    mul v23.4s, v23.4s, v16.4s
    mls v3.4s, v4.4s, v31.4s
    mls v23.4s, v24.4s, v31.4s
    sub v4.4s, v7.4s, v1.4s
    sub v24.4s, v27.4s, v21.4s
    add v7.4s, v7.4s, v1.4s
    add v27.4s, v27.4s, v21.4s
    sqdmulh v1.4s, v4.4s, v19.4s
    sqdmulh v21.4s, v24.4s, v17.4s
    mul v4.4s, v4.4s, v18.4s
    mul v24.4s, v24.4s, v16.4s
    mls v4.4s, v1.4s, v31.4s
    mls v24.4s, v21.4s, v31.4s
    sub v1.4s, v5.4s, v28.4s
    sub v21.4s, v25.4s, v29.4s
    add v5.4s, v5.4s, v28.4s
    add v25.4s, v25.4s, v29.4s
    sqdmulh v28.4s, v1.4s, v19.4s
    sqdmulh v29.4s, v21.4s, v17.4s
    mul v1.4s, v1.4s, v18.4s
    mul v21.4s, v21.4s, v16.4s
    mls v1.4s, v28.4s, v31.4s
    mls v21.4s, v29.4s, v31.4s
    sub v28.4s, v2.4s, v6.4s
    sub v29.4s, v22.4s, v26.4s
    add v2.4s, v2.4s, v6.4s
    add v22.4s, v22.4s, v26.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    sqdmulh v26.4s, v29.4s, v17.4s
    mul v28.4s, v28.4s, v18.4s
    mul v29.4s, v29.4s, v16.4s
    mls v28.4s, v6.4s, v31.4s
    mls v29.4s, v26.4s, v31.4s
    str q0, [x0, #0]
    str q20, [x0, #128]
    str q7, [x0, #16]
    str q27, [x0, #144]
    str q5, [x0, #32]
    str q25, [x0, #160]
    str q2, [x0, #48]
    str q22, [x0, #176]
    str q3, [x0, #64]
    str q23, [x0, #192]
    str q4, [x0, #80]
    str q24, [x0, #208]
    str q1, [x0, #96]
    str q21, [x0, #224]
    str q28, [x0, #112]
    str q29, [x0, #240]
    add x0, x0, #256
    add x1, x1, #960
    sub x11, x11, #1
    cbnz x11, 20b
    ret
.globl mb_invA_w2_sched
.p2align 6
mb_invA_w2_sched:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v31.4s, w9
    add x1, x3, #0
    movz x11, #4
20:
    ldr q0, [x0, #0]
    ldr q20, [x0, #128]
    sub x11, x11, #1
    ldr q1, [x0, #16]
    ldr q21, [x0, #144]
    ldr q18, [x1, #0]
    ldr q16, [x1, #480]
    ldr q19, [x1, #16]
    ldr q17, [x1, #496]
    ldr q2, [x0, #32]
    ldr q22, [x0, #160]
    ldr q3, [x0, #48]
    ldr q23, [x0, #176]
    ldr q4, [x0, #64]
    ldr q24, [x0, #192]
    uzp2 v28.4s, v0.4s, v1.4s
    uzp2 v29.4s, v20.4s, v21.4s
    ldr q5, [x0, #80]
    ldr q25, [x0, #208]
    uzp1 v0.4s, v0.4s, v1.4s
    uzp1 v20.4s, v20.4s, v21.4s
    ldr q6, [x0, #96]
    ldr q26, [x0, #224]
    ldr q7, [x0, #112]
    ldr q27, [x0, #240]
    sub v1.4s, v0.4s, v28.4s
    sub v21.4s, v20.4s, v29.4s
    add v0.4s, v0.4s, v28.4s
    add v20.4s, v20.4s, v29.4s
    sqdmulh v28.4s, v1.4s, v19.4s
    ldr q19, [x1, #48]
    sqdmulh v29.4s, v21.4s, v17.4s
    ldr q17, [x1, #528]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x1, #32]
    mul v21.4s, v21.4s, v16.4s
    ldr q16, [x1, #512]
    mls v1.4s, v28.4s, v31.4s
    mls v21.4s, v29.4s, v31.4s
    trn2 v28.4s, v0.4s, v1.4s
    trn1 v0.4s, v0.4s, v1.4s
    trn2 v29.4s, v20.4s, v21.4s
    trn1 v20.4s, v20.4s, v21.4s
    uzp2 v1.4s, v2.4s, v3.4s
    uzp2 v21.4s, v22.4s, v23.4s
    uzp1 v2.4s, v2.4s, v3.4s
    uzp1 v22.4s, v22.4s, v23.4s
    sub v3.4s, v2.4s, v1.4s
    sub v23.4s, v22.4s, v21.4s
    add v2.4s, v2.4s, v1.4s
    add v22.4s, v22.4s, v21.4s
    sqdmulh v1.4s, v3.4s, v19.4s
    ldr q19, [x1, #80]
    sqdmulh v21.4s, v23.4s, v17.4s
    ldr q17, [x1, #560]
    mul v3.4s, v3.4s, v18.4s
    ldr q18, [x1, #64]
    mul v23.4s, v23.4s, v16.4s
    ldr q16, [x1, #544]
    mls v3.4s, v1.4s, v31.4s
    mls v23.4s, v21.4s, v31.4s
    trn2 v1.4s, v2.4s, v3.4s
    trn1 v2.4s, v2.4s, v3.4s
    trn2 v21.4s, v22.4s, v23.4s
    trn1 v22.4s, v22.4s, v23.4s
    uzp2 v3.4s, v4.4s, v5.4s
    uzp2 v23.4s, v24.4s, v25.4s
    uzp1 v4.4s, v4.4s, v5.4s
    uzp1 v24.4s, v24.4s, v25.4s
    sub v5.4s, v4.4s, v3.4s
    sub v25.4s, v24.4s, v23.4s
    add v4.4s, v4.4s, v3.4s
    add v24.4s, v24.4s, v23.4s
    sqdmulh v3.4s, v5.4s, v19.4s
    ldr q19, [x1, #112]
    sqdmulh v23.4s, v25.4s, v17.4s
    ldr q17, [x1, #592]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x1, #96]
    mul v25.4s, v25.4s, v16.4s
    ldr q16, [x1, #576]
    mls v5.4s, v3.4s, v31.4s
    mls v25.4s, v23.4s, v31.4s
    trn2 v3.4s, v4.4s, v5.4s
    trn1 v4.4s, v4.4s, v5.4s
    trn2 v23.4s, v24.4s, v25.4s
    trn1 v24.4s, v24.4s, v25.4s
    uzp2 v5.4s, v6.4s, v7.4s
    uzp2 v25.4s, v26.4s, v27.4s
    uzp1 v6.4s, v6.4s, v7.4s
    uzp1 v26.4s, v26.4s, v27.4s
    sub v7.4s, v6.4s, v5.4s
    sub v27.4s, v26.4s, v25.4s
    add v6.4s, v6.4s, v5.4s
    add v26.4s, v26.4s, v25.4s
    sqdmulh v5.4s, v7.4s, v19.4s
    ldr q19, [x1, #144]
    sqdmulh v25.4s, v27.4s, v17.4s
    ldr q17, [x1, #624]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #128]
    mul v27.4s, v27.4s, v16.4s
    ldr q16, [x1, #608]
    mls v7.4s, v5.4s, v31.4s
    mls v27.4s, v25.4s, v31.4s
    trn2 v5.4s, v6.4s, v7.4s
    trn1 v6.4s, v6.4s, v7.4s
    trn2 v25.4s, v26.4s, v27.4s
    trn1 v26.4s, v26.4s, v27.4s
    sub v7.4s, v0.4s, v28.4s
    sub v27.4s, v20.4s, v29.4s
    add v0.4s, v0.4s, v28.4s
    add v20.4s, v20.4s, v29.4s
    sqdmulh v28.4s, v7.4s, v19.4s
    ldr q19, [x1, #176]
    sqdmulh v29.4s, v27.4s, v17.4s
    ldr q17, [x1, #656]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #160]
    mul v27.4s, v27.4s, v16.4s
    ldr q16, [x1, #640]
    mls v7.4s, v28.4s, v31.4s
    mls v27.4s, v29.4s, v31.4s
    trn2 v28.2d, v0.2d, v7.2d
    trn1 v0.2d, v0.2d, v7.2d
    trn2 v29.2d, v20.2d, v27.2d
    trn1 v20.2d, v20.2d, v27.2d
    sub v7.4s, v2.4s, v1.4s
    sub v27.4s, v22.4s, v21.4s
    add v2.4s, v2.4s, v1.4s
    add v22.4s, v22.4s, v21.4s
    sqdmulh v1.4s, v7.4s, v19.4s
    ldr q19, [x1, #208]
    sqdmulh v21.4s, v27.4s, v17.4s
    ldr q17, [x1, #688]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #192]
    mul v27.4s, v27.4s, v16.4s
    ldr q16, [x1, #672]
    mls v7.4s, v1.4s, v31.4s
    mls v27.4s, v21.4s, v31.4s
    trn2 v1.2d, v2.2d, v7.2d
    trn1 v2.2d, v2.2d, v7.2d
    trn2 v21.2d, v22.2d, v27.2d
    trn1 v22.2d, v22.2d, v27.2d
    sub v7.4s, v4.4s, v3.4s
    sub v27.4s, v24.4s, v23.4s
    add v4.4s, v4.4s, v3.4s
    add v24.4s, v24.4s, v23.4s
    sqdmulh v3.4s, v7.4s, v19.4s
    ldr q19, [x1, #240]
    sqdmulh v23.4s, v27.4s, v17.4s
    ldr q17, [x1, #720]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #224]
    mul v27.4s, v27.4s, v16.4s
    ldr q16, [x1, #704]
    mls v7.4s, v3.4s, v31.4s
    mls v27.4s, v23.4s, v31.4s
    trn2 v3.2d, v4.2d, v7.2d
    trn1 v4.2d, v4.2d, v7.2d
    trn2 v23.2d, v24.2d, v27.2d
    trn1 v24.2d, v24.2d, v27.2d
    sub v7.4s, v6.4s, v5.4s
    sub v27.4s, v26.4s, v25.4s
    add v6.4s, v6.4s, v5.4s
    add v26.4s, v26.4s, v25.4s
    sqdmulh v5.4s, v7.4s, v19.4s
    ldr q19, [x1, #272]
    sqdmulh v25.4s, v27.4s, v17.4s
    ldr q17, [x1, #752]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #256]
    mul v27.4s, v27.4s, v16.4s
    ldr q16, [x1, #736]
    mls v7.4s, v5.4s, v31.4s
    mls v27.4s, v25.4s, v31.4s
    trn2 v5.2d, v6.2d, v7.2d
    trn1 v6.2d, v6.2d, v7.2d
    trn2 v25.2d, v26.2d, v27.2d
    trn1 v26.2d, v26.2d, v27.2d
    sub v7.4s, v0.4s, v28.4s
    sub v27.4s, v20.4s, v29.4s
    add v0.4s, v0.4s, v28.4s
    add v20.4s, v20.4s, v29.4s
    sqdmulh v28.4s, v7.4s, v19.4s
    ldr q19, [x1, #304]
    sqdmulh v29.4s, v27.4s, v17.4s
    ldr q17, [x1, #784]
    mul v7.4s, v7.4s, v18.4s
    ldr q18, [x1, #288]
    mul v27.4s, v27.4s, v16.4s
    ldr q16, [x1, #768]
    mls v7.4s, v28.4s, v31.4s
    sub v28.4s, v2.4s, v1.4s
    mls v27.4s, v29.4s, v31.4s
    sub v29.4s, v22.4s, v21.4s
    add v2.4s, v2.4s, v1.4s
    add v22.4s, v22.4s, v21.4s
    sqdmulh v1.4s, v28.4s, v19.4s
    ldr q19, [x1, #336]
    sqdmulh v21.4s, v29.4s, v17.4s
    ldr q17, [x1, #816]
    mul v28.4s, v28.4s, v18.4s
    ldr q18, [x1, #320]
    mul v29.4s, v29.4s, v16.4s
    ldr q16, [x1, #800]
    mls v28.4s, v1.4s, v31.4s
    sub v1.4s, v4.4s, v3.4s
    mls v29.4s, v21.4s, v31.4s
    sub v21.4s, v24.4s, v23.4s
    add v4.4s, v4.4s, v3.4s
    add v24.4s, v24.4s, v23.4s
    sqdmulh v3.4s, v1.4s, v19.4s
    ldr q19, [x1, #368]
    sqdmulh v23.4s, v21.4s, v17.4s
    ldr q17, [x1, #848]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x1, #352]
    mul v21.4s, v21.4s, v16.4s
    ldr q16, [x1, #832]
    mls v1.4s, v3.4s, v31.4s
    sub v3.4s, v6.4s, v5.4s
    mls v21.4s, v23.4s, v31.4s
    sub v23.4s, v26.4s, v25.4s
    add v6.4s, v6.4s, v5.4s
    add v26.4s, v26.4s, v25.4s
    sqdmulh v5.4s, v3.4s, v19.4s
    ldr q19, [x1, #400]
    sqdmulh v25.4s, v23.4s, v17.4s
    ldr q17, [x1, #880]
    mul v3.4s, v3.4s, v18.4s
    ldr q18, [x1, #384]
    mul v23.4s, v23.4s, v16.4s
    ldr q16, [x1, #864]
    mls v3.4s, v5.4s, v31.4s
    sub v5.4s, v0.4s, v2.4s
    mls v23.4s, v25.4s, v31.4s
    sub v25.4s, v20.4s, v22.4s
    add v0.4s, v0.4s, v2.4s
    add v20.4s, v20.4s, v22.4s
    sqdmulh v2.4s, v5.4s, v19.4s
    sqdmulh v22.4s, v25.4s, v17.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v16.4s
    mls v5.4s, v2.4s, v31.4s
    sub v2.4s, v7.4s, v28.4s
    mls v25.4s, v22.4s, v31.4s
    sub v22.4s, v27.4s, v29.4s
    add v7.4s, v7.4s, v28.4s
    add v27.4s, v27.4s, v29.4s
    sqdmulh v28.4s, v2.4s, v19.4s
    ldr q19, [x1, #432]
    sqdmulh v29.4s, v22.4s, v17.4s
    ldr q17, [x1, #912]
    mul v2.4s, v2.4s, v18.4s
    ldr q18, [x1, #416]
    mul v22.4s, v22.4s, v16.4s
    ldr q16, [x1, #896]
    mls v2.4s, v28.4s, v31.4s
    sub v28.4s, v4.4s, v6.4s
    mls v22.4s, v29.4s, v31.4s
    sub v29.4s, v24.4s, v26.4s
    add v4.4s, v4.4s, v6.4s
    add v24.4s, v24.4s, v26.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    sqdmulh v26.4s, v29.4s, v17.4s
    mul v28.4s, v28.4s, v18.4s
    mul v29.4s, v29.4s, v16.4s
    mls v28.4s, v6.4s, v31.4s
    sub v6.4s, v1.4s, v3.4s
    mls v29.4s, v26.4s, v31.4s
    sub v26.4s, v21.4s, v23.4s
    add v1.4s, v1.4s, v3.4s
    add v21.4s, v21.4s, v23.4s
    sqdmulh v3.4s, v6.4s, v19.4s
    ldr q19, [x1, #464]
    sqdmulh v23.4s, v26.4s, v17.4s
    ldr q17, [x1, #944]
    mul v6.4s, v6.4s, v18.4s
    ldr q18, [x1, #448]
    mul v26.4s, v26.4s, v16.4s
    ldr q16, [x1, #928]
    add x1, x1, #960
    mls v6.4s, v3.4s, v31.4s
    sub v3.4s, v0.4s, v4.4s
    mls v26.4s, v23.4s, v31.4s
    sub v23.4s, v20.4s, v24.4s
    add v0.4s, v0.4s, v4.4s
    add v20.4s, v20.4s, v24.4s
    sqdmulh v4.4s, v3.4s, v19.4s
    sqdmulh v24.4s, v23.4s, v17.4s
    str q0, [x0, #0]
    mul v3.4s, v3.4s, v18.4s
    str q20, [x0, #128]
    mul v23.4s, v23.4s, v16.4s
    mls v3.4s, v4.4s, v31.4s
    sub v4.4s, v7.4s, v1.4s
    mls v23.4s, v24.4s, v31.4s
    sub v24.4s, v27.4s, v21.4s
    add v7.4s, v7.4s, v1.4s
    add v27.4s, v27.4s, v21.4s
    sqdmulh v1.4s, v4.4s, v19.4s
    sqdmulh v21.4s, v24.4s, v17.4s
    str q7, [x0, #16]
    mul v4.4s, v4.4s, v18.4s
    str q27, [x0, #144]
    mul v24.4s, v24.4s, v16.4s
    str q3, [x0, #64]
    str q23, [x0, #192]
    mls v4.4s, v1.4s, v31.4s
    sub v1.4s, v5.4s, v28.4s
    mls v24.4s, v21.4s, v31.4s
    sub v21.4s, v25.4s, v29.4s
    add v5.4s, v5.4s, v28.4s
    add v25.4s, v25.4s, v29.4s
    sqdmulh v28.4s, v1.4s, v19.4s
    sqdmulh v29.4s, v21.4s, v17.4s
    str q5, [x0, #32]
    mul v1.4s, v1.4s, v18.4s
    str q25, [x0, #160]
    mul v21.4s, v21.4s, v16.4s
    str q4, [x0, #80]
    str q24, [x0, #208]
    mls v1.4s, v28.4s, v31.4s
    sub v28.4s, v2.4s, v6.4s
    mls v21.4s, v29.4s, v31.4s
    sub v29.4s, v22.4s, v26.4s
    add v2.4s, v2.4s, v6.4s
    add v22.4s, v22.4s, v26.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    sqdmulh v26.4s, v29.4s, v17.4s
    str q2, [x0, #48]
    mul v28.4s, v28.4s, v18.4s
    str q22, [x0, #176]
    mul v29.4s, v29.4s, v16.4s
    str q1, [x0, #96]
    str q21, [x0, #224]
    mls v28.4s, v6.4s, v31.4s
    mls v29.4s, v26.4s, v31.4s
    str q28, [x0, #112]
    str q29, [x0, #240]
    add x0, x0, #256
    cbnz x11, 20b
    ret
.globl mb_invB_cur
.p2align 6
mb_invB_cur:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v31.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    ldr q22, [x1, #0]
    ldr q23, [x1, #16]
    ldr q28, [x1, #32]
    ldr q29, [x1, #48]
    ldr q30, [x1, #64]
    movz x12, #8
21:
    ldr q0, [x2, #0]
    ldr q1, [x2, #128]
    ldr q2, [x2, #256]
    ldr q3, [x2, #384]
    ldr q4, [x2, #512]
    ldr q5, [x2, #640]
    ldr q6, [x2, #768]
    ldr q7, [x2, #896]
    dup v20.4s, v22.s[0]
    dup v21.4s, v28.s[0]
    sub v24.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    sqdmulh v16.4s, v24.4s, v21.4s
    mul v24.4s, v24.4s, v20.4s
    mls v24.4s, v16.4s, v31.4s
    dup v20.4s, v22.s[1]
    dup v21.4s, v28.s[1]
    sub v1.4s, v2.4s, v3.4s
    add v2.4s, v2.4s, v3.4s
    sqdmulh v16.4s, v1.4s, v21.4s
    mul v1.4s, v1.4s, v20.4s
    mls v1.4s, v16.4s, v31.4s
    dup v20.4s, v22.s[2]
    dup v21.4s, v28.s[2]
    sub v3.4s, v4.4s, v5.4s
    add v4.4s, v4.4s, v5.4s
    sqdmulh v16.4s, v3.4s, v21.4s
    mul v3.4s, v3.4s, v20.4s
    mls v3.4s, v16.4s, v31.4s
    dup v20.4s, v22.s[3]
    dup v21.4s, v28.s[3]
    sub v5.4s, v6.4s, v7.4s
    add v6.4s, v6.4s, v7.4s
    sqdmulh v16.4s, v5.4s, v21.4s
    mul v5.4s, v5.4s, v20.4s
    mls v5.4s, v16.4s, v31.4s
    dup v20.4s, v23.s[0]
    dup v21.4s, v29.s[0]
    sub v7.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sub v25.4s, v24.4s, v1.4s
    add v24.4s, v24.4s, v1.4s
    sqdmulh v16.4s, v7.4s, v21.4s
    sqdmulh v17.4s, v25.4s, v21.4s
    mul v7.4s, v7.4s, v20.4s
    mul v25.4s, v25.4s, v20.4s
    mls v7.4s, v16.4s, v31.4s
    mls v25.4s, v17.4s, v31.4s
    dup v20.4s, v23.s[1]
    dup v21.4s, v29.s[1]
    sub v2.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    sub v1.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    sqdmulh v16.4s, v2.4s, v21.4s
    sqdmulh v17.4s, v1.4s, v21.4s
    mul v2.4s, v2.4s, v20.4s
    mul v1.4s, v1.4s, v20.4s
    mls v2.4s, v16.4s, v31.4s
    mls v1.4s, v17.4s, v31.4s
    dup v20.4s, v30.s[2]
    dup v21.4s, v30.s[3]
    sub v6.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sub v5.4s, v24.4s, v3.4s
    add v24.4s, v24.4s, v3.4s
    sub v26.4s, v7.4s, v2.4s
    add v7.4s, v7.4s, v2.4s
    sub v27.4s, v25.4s, v1.4s
    add v25.4s, v25.4s, v1.4s
    sqdmulh v16.4s, v6.4s, v21.4s
    sqdmulh v17.4s, v5.4s, v21.4s
    sqdmulh v18.4s, v26.4s, v21.4s
    sqdmulh v19.4s, v27.4s, v21.4s
    mul v6.4s, v6.4s, v20.4s
    mul v5.4s, v5.4s, v20.4s
    mul v26.4s, v26.4s, v20.4s
    mul v27.4s, v27.4s, v20.4s
    mls v6.4s, v16.4s, v31.4s
    mls v5.4s, v17.4s, v31.4s
    mls v26.4s, v18.4s, v31.4s
    mls v27.4s, v19.4s, v31.4s
    dup v20.4s, v30.s[0]
    dup v21.4s, v30.s[1]
    sqdmulh v16.4s, v0.4s, v21.4s
    sqdmulh v17.4s, v24.4s, v21.4s
    sqdmulh v18.4s, v7.4s, v21.4s
    sqdmulh v19.4s, v25.4s, v21.4s
    mul v0.4s, v0.4s, v20.4s
    mul v24.4s, v24.4s, v20.4s
    mul v7.4s, v7.4s, v20.4s
    mul v25.4s, v25.4s, v20.4s
    mls v0.4s, v16.4s, v31.4s
    mls v24.4s, v17.4s, v31.4s
    mls v7.4s, v18.4s, v31.4s
    mls v25.4s, v19.4s, v31.4s
    sshr v16.4s, v0.4s, #31
    sshr v17.4s, v24.4s, #31
    sshr v18.4s, v7.4s, #31
    sshr v19.4s, v25.4s, #31
    and v16.16b, v16.16b, v31.16b
    and v17.16b, v17.16b, v31.16b
    and v18.16b, v18.16b, v31.16b
    and v19.16b, v19.16b, v31.16b
    add v0.4s, v0.4s, v16.4s
    add v24.4s, v24.4s, v17.4s
    add v7.4s, v7.4s, v18.4s
    add v25.4s, v25.4s, v19.4s
    sub v16.4s, v0.4s, v31.4s
    sub v17.4s, v24.4s, v31.4s
    sub v18.4s, v7.4s, v31.4s
    sub v19.4s, v25.4s, v31.4s
    umin v0.4s, v0.4s, v16.4s
    umin v24.4s, v24.4s, v17.4s
    umin v7.4s, v7.4s, v18.4s
    umin v25.4s, v25.4s, v19.4s
    str q0, [x2, #0]
    str q24, [x2, #128]
    str q7, [x2, #256]
    str q25, [x2, #384]
    sshr v16.4s, v6.4s, #31
    sshr v17.4s, v5.4s, #31
    sshr v18.4s, v26.4s, #31
    sshr v19.4s, v27.4s, #31
    and v16.16b, v16.16b, v31.16b
    and v17.16b, v17.16b, v31.16b
    and v18.16b, v18.16b, v31.16b
    and v19.16b, v19.16b, v31.16b
    add v6.4s, v6.4s, v16.4s
    add v5.4s, v5.4s, v17.4s
    add v26.4s, v26.4s, v18.4s
    add v27.4s, v27.4s, v19.4s
    sub v16.4s, v6.4s, v31.4s
    sub v17.4s, v5.4s, v31.4s
    sub v18.4s, v26.4s, v31.4s
    sub v19.4s, v27.4s, v31.4s
    umin v6.4s, v6.4s, v16.4s
    umin v5.4s, v5.4s, v17.4s
    umin v26.4s, v26.4s, v18.4s
    umin v27.4s, v27.4s, v19.4s
    str q6, [x2, #512]
    str q5, [x2, #640]
    str q26, [x2, #768]
    str q27, [x2, #896]
    add x2, x2, #16
    sub x12, x12, #1
    cbnz x12, 21b
    ret
.globl mb_invB_1reg
.p2align 6
mb_invB_1reg:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v31.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    movz x12, #8
21:
    ldr q0, [x2, #0]
    ldr q1, [x2, #128]
    ldr q2, [x2, #256]
    ldr q3, [x2, #384]
    ldr q4, [x2, #512]
    ldr q5, [x2, #640]
    ldr q6, [x2, #768]
    ldr q7, [x2, #896]
    ldr q18, [x1, #0]
    ldr q19, [x1, #16]
    sub v28.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    sqdmulh v1.4s, v28.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    mls v28.4s, v1.4s, v31.4s
    ldr q18, [x1, #32]
    ldr q19, [x1, #48]
    sub v1.4s, v2.4s, v3.4s
    add v2.4s, v2.4s, v3.4s
    sqdmulh v3.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v3.4s, v31.4s
    ldr q18, [x1, #64]
    ldr q19, [x1, #80]
    sub v3.4s, v4.4s, v5.4s
    add v4.4s, v4.4s, v5.4s
    sqdmulh v5.4s, v3.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mls v3.4s, v5.4s, v31.4s
    ldr q18, [x1, #96]
    ldr q19, [x1, #112]
    sub v5.4s, v6.4s, v7.4s
    add v6.4s, v6.4s, v7.4s
    sqdmulh v7.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v7.4s, v31.4s
    ldr q18, [x1, #128]
    ldr q19, [x1, #144]
    sub v7.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sqdmulh v2.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v2.4s, v31.4s
    sub v2.4s, v28.4s, v1.4s
    add v28.4s, v28.4s, v1.4s
    sqdmulh v1.4s, v2.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mls v2.4s, v1.4s, v31.4s
    ldr q18, [x1, #160]
    ldr q19, [x1, #176]
    sub v1.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    sqdmulh v6.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v6.4s, v31.4s
    sub v6.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    mul v6.4s, v6.4s, v18.4s
    mls v6.4s, v5.4s, v31.4s
    ldr q18, [x1, #192]
    ldr q19, [x1, #208]
    sub v5.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v31.4s
    sub v4.4s, v28.4s, v3.4s
    add v28.4s, v28.4s, v3.4s
    sqdmulh v3.4s, v4.4s, v19.4s
    mul v4.4s, v4.4s, v18.4s
    mls v4.4s, v3.4s, v31.4s
    sub v3.4s, v7.4s, v1.4s
    add v7.4s, v7.4s, v1.4s
    sqdmulh v1.4s, v3.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mls v3.4s, v1.4s, v31.4s
    sub v1.4s, v2.4s, v6.4s
    add v2.4s, v2.4s, v6.4s
    sqdmulh v6.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v6.4s, v31.4s
    ldr q18, [x1, #224]
    ldr q19, [x1, #240]
    sqdmulh v6.4s, v0.4s, v19.4s
    mul v0.4s, v0.4s, v18.4s
    mls v0.4s, v6.4s, v31.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    mls v28.4s, v6.4s, v31.4s
    sqdmulh v6.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v6.4s, v31.4s
    sqdmulh v6.4s, v2.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mls v2.4s, v6.4s, v31.4s
    add v6.4s, v0.4s, v31.4s
    umin v0.4s, v0.4s, v6.4s
    sub v6.4s, v0.4s, v31.4s
    umin v0.4s, v0.4s, v6.4s
    str q0, [x2, #0]
    add v6.4s, v28.4s, v31.4s
    umin v28.4s, v28.4s, v6.4s
    sub v6.4s, v28.4s, v31.4s
    umin v28.4s, v28.4s, v6.4s
    str q28, [x2, #128]
    add v6.4s, v7.4s, v31.4s
    umin v7.4s, v7.4s, v6.4s
    sub v6.4s, v7.4s, v31.4s
    umin v7.4s, v7.4s, v6.4s
    str q7, [x2, #256]
    add v6.4s, v2.4s, v31.4s
    umin v2.4s, v2.4s, v6.4s
    sub v6.4s, v2.4s, v31.4s
    umin v2.4s, v2.4s, v6.4s
    str q2, [x2, #384]
    add v6.4s, v5.4s, v31.4s
    umin v5.4s, v5.4s, v6.4s
    sub v6.4s, v5.4s, v31.4s
    umin v5.4s, v5.4s, v6.4s
    str q5, [x2, #512]
    add v6.4s, v4.4s, v31.4s
    umin v4.4s, v4.4s, v6.4s
    sub v6.4s, v4.4s, v31.4s
    umin v4.4s, v4.4s, v6.4s
    str q4, [x2, #640]
    add v6.4s, v3.4s, v31.4s
    umin v3.4s, v3.4s, v6.4s
    sub v6.4s, v3.4s, v31.4s
    umin v3.4s, v3.4s, v6.4s
    str q3, [x2, #768]
    add v6.4s, v1.4s, v31.4s
    umin v1.4s, v1.4s, v6.4s
    sub v6.4s, v1.4s, v31.4s
    umin v1.4s, v1.4s, v6.4s
    str q1, [x2, #896]
    add x2, x2, #16
    sub x12, x12, #1
    cbnz x12, 21b
    ret
.globl mb_invB_1reg_sched
.p2align 6
mb_invB_1reg_sched:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v31.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    movz x12, #8
21:
    ldr q0, [x2, #0]
    ldr q1, [x2, #128]
    sub x12, x12, #1
    ldr q18, [x1, #0]
    ldr q19, [x1, #16]
    ldr q2, [x2, #256]
    ldr q3, [x2, #384]
    ldr q4, [x2, #512]
    ldr q5, [x2, #640]
    ldr q6, [x2, #768]
    ldr q7, [x2, #896]
    sub v28.4s, v0.4s, v1.4s
    add v0.4s, v0.4s, v1.4s
    sqdmulh v1.4s, v28.4s, v19.4s
    ldr q19, [x1, #48]
    mul v28.4s, v28.4s, v18.4s
    ldr q18, [x1, #32]
    mls v28.4s, v1.4s, v31.4s
    sub v1.4s, v2.4s, v3.4s
    add v2.4s, v2.4s, v3.4s
    sqdmulh v3.4s, v1.4s, v19.4s
    ldr q19, [x1, #80]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x1, #64]
    mls v1.4s, v3.4s, v31.4s
    sub v3.4s, v4.4s, v5.4s
    add v4.4s, v4.4s, v5.4s
    sqdmulh v5.4s, v3.4s, v19.4s
    ldr q19, [x1, #112]
    mul v3.4s, v3.4s, v18.4s
    ldr q18, [x1, #96]
    mls v3.4s, v5.4s, v31.4s
    sub v5.4s, v6.4s, v7.4s
    add v6.4s, v6.4s, v7.4s
    sqdmulh v7.4s, v5.4s, v19.4s
    ldr q19, [x1, #144]
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x1, #128]
    mls v5.4s, v7.4s, v31.4s
    sub v7.4s, v0.4s, v2.4s
    add v0.4s, v0.4s, v2.4s
    sqdmulh v2.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v2.4s, v31.4s
    sub v2.4s, v28.4s, v1.4s
    add v28.4s, v28.4s, v1.4s
    sqdmulh v1.4s, v2.4s, v19.4s
    ldr q19, [x1, #176]
    mul v2.4s, v2.4s, v18.4s
    ldr q18, [x1, #160]
    mls v2.4s, v1.4s, v31.4s
    sub v1.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    sqdmulh v6.4s, v1.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mls v1.4s, v6.4s, v31.4s
    sub v6.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    ldr q19, [x1, #208]
    mul v6.4s, v6.4s, v18.4s
    ldr q18, [x1, #192]
    mls v6.4s, v5.4s, v31.4s
    sub v5.4s, v0.4s, v4.4s
    add v0.4s, v0.4s, v4.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v5.4s, v4.4s, v31.4s
    sub v4.4s, v28.4s, v3.4s
    add v28.4s, v28.4s, v3.4s
    sqdmulh v3.4s, v4.4s, v19.4s
    mul v4.4s, v4.4s, v18.4s
    mls v4.4s, v3.4s, v31.4s
    sub v3.4s, v7.4s, v1.4s
    add v7.4s, v7.4s, v1.4s
    sqdmulh v1.4s, v3.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mls v3.4s, v1.4s, v31.4s
    sub v1.4s, v2.4s, v6.4s
    add v2.4s, v2.4s, v6.4s
    sqdmulh v6.4s, v1.4s, v19.4s
    ldr q19, [x1, #240]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x1, #224]
    mls v1.4s, v6.4s, v31.4s
    sqdmulh v6.4s, v0.4s, v19.4s
    mul v0.4s, v0.4s, v18.4s
    mls v0.4s, v6.4s, v31.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    mls v28.4s, v6.4s, v31.4s
    sqdmulh v6.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v7.4s, v6.4s, v31.4s
    sqdmulh v6.4s, v2.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mls v2.4s, v6.4s, v31.4s
    add v6.4s, v0.4s, v31.4s
    umin v0.4s, v0.4s, v6.4s
    sub v6.4s, v0.4s, v31.4s
    umin v0.4s, v0.4s, v6.4s
    add v6.4s, v28.4s, v31.4s
    umin v28.4s, v28.4s, v6.4s
    str q0, [x2, #0]
    sub v6.4s, v28.4s, v31.4s
    umin v28.4s, v28.4s, v6.4s
    add v6.4s, v7.4s, v31.4s
    umin v7.4s, v7.4s, v6.4s
    str q28, [x2, #128]
    sub v6.4s, v7.4s, v31.4s
    umin v7.4s, v7.4s, v6.4s
    add v6.4s, v2.4s, v31.4s
    umin v2.4s, v2.4s, v6.4s
    str q7, [x2, #256]
    sub v6.4s, v2.4s, v31.4s
    umin v2.4s, v2.4s, v6.4s
    add v6.4s, v5.4s, v31.4s
    umin v5.4s, v5.4s, v6.4s
    str q2, [x2, #384]
    sub v6.4s, v5.4s, v31.4s
    umin v5.4s, v5.4s, v6.4s
    add v6.4s, v4.4s, v31.4s
    umin v4.4s, v4.4s, v6.4s
    str q5, [x2, #512]
    sub v6.4s, v4.4s, v31.4s
    umin v4.4s, v4.4s, v6.4s
    add v6.4s, v3.4s, v31.4s
    umin v3.4s, v3.4s, v6.4s
    str q4, [x2, #640]
    sub v6.4s, v3.4s, v31.4s
    umin v3.4s, v3.4s, v6.4s
    add v6.4s, v1.4s, v31.4s
    umin v1.4s, v1.4s, v6.4s
    str q3, [x2, #768]
    sub v6.4s, v1.4s, v31.4s
    umin v1.4s, v1.4s, v6.4s
    str q1, [x2, #896]
    add x2, x2, #16
    cbnz x12, 21b
    ret
.globl mb_invB_w2
.p2align 6
mb_invB_w2:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v31.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    movz x12, #4
21:
    ldr q0, [x2, #0]
    ldr q20, [x2, #16]
    ldr q1, [x2, #128]
    ldr q21, [x2, #144]
    ldr q2, [x2, #256]
    ldr q22, [x2, #272]
    ldr q3, [x2, #384]
    ldr q23, [x2, #400]
    ldr q4, [x2, #512]
    ldr q24, [x2, #528]
    ldr q5, [x2, #640]
    ldr q25, [x2, #656]
    ldr q6, [x2, #768]
    ldr q26, [x2, #784]
    ldr q7, [x2, #896]
    ldr q27, [x2, #912]
    ldr q18, [x1, #0]
    ldr q19, [x1, #16]
    sub v28.4s, v0.4s, v1.4s
    sub v29.4s, v20.4s, v21.4s
    add v0.4s, v0.4s, v1.4s
    add v20.4s, v20.4s, v21.4s
    sqdmulh v1.4s, v28.4s, v19.4s
    sqdmulh v21.4s, v29.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    mul v29.4s, v29.4s, v18.4s
    mls v28.4s, v1.4s, v31.4s
    mls v29.4s, v21.4s, v31.4s
    ldr q18, [x1, #32]
    ldr q19, [x1, #48]
    sub v1.4s, v2.4s, v3.4s
    sub v21.4s, v22.4s, v23.4s
    add v2.4s, v2.4s, v3.4s
    add v22.4s, v22.4s, v23.4s
    sqdmulh v3.4s, v1.4s, v19.4s
    sqdmulh v23.4s, v21.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mul v21.4s, v21.4s, v18.4s
    mls v1.4s, v3.4s, v31.4s
    mls v21.4s, v23.4s, v31.4s
    ldr q18, [x1, #64]
    ldr q19, [x1, #80]
    sub v3.4s, v4.4s, v5.4s
    sub v23.4s, v24.4s, v25.4s
    add v4.4s, v4.4s, v5.4s
    add v24.4s, v24.4s, v25.4s
    sqdmulh v5.4s, v3.4s, v19.4s
    sqdmulh v25.4s, v23.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mul v23.4s, v23.4s, v18.4s
    mls v3.4s, v5.4s, v31.4s
    mls v23.4s, v25.4s, v31.4s
    ldr q18, [x1, #96]
    ldr q19, [x1, #112]
    sub v5.4s, v6.4s, v7.4s
    sub v25.4s, v26.4s, v27.4s
    add v6.4s, v6.4s, v7.4s
    add v26.4s, v26.4s, v27.4s
    sqdmulh v7.4s, v5.4s, v19.4s
    sqdmulh v27.4s, v25.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v18.4s
    mls v5.4s, v7.4s, v31.4s
    mls v25.4s, v27.4s, v31.4s
    ldr q18, [x1, #128]
    ldr q19, [x1, #144]
    sub v7.4s, v0.4s, v2.4s
    sub v27.4s, v20.4s, v22.4s
    add v0.4s, v0.4s, v2.4s
    add v20.4s, v20.4s, v22.4s
    sqdmulh v2.4s, v7.4s, v19.4s
    sqdmulh v22.4s, v27.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mul v27.4s, v27.4s, v18.4s
    mls v7.4s, v2.4s, v31.4s
    mls v27.4s, v22.4s, v31.4s
    sub v2.4s, v28.4s, v1.4s
    sub v22.4s, v29.4s, v21.4s
    add v28.4s, v28.4s, v1.4s
    add v29.4s, v29.4s, v21.4s
    sqdmulh v1.4s, v2.4s, v19.4s
    sqdmulh v21.4s, v22.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    mls v2.4s, v1.4s, v31.4s
    mls v22.4s, v21.4s, v31.4s
    ldr q18, [x1, #160]
    ldr q19, [x1, #176]
    sub v1.4s, v4.4s, v6.4s
    sub v21.4s, v24.4s, v26.4s
    add v4.4s, v4.4s, v6.4s
    add v24.4s, v24.4s, v26.4s
    sqdmulh v6.4s, v1.4s, v19.4s
    sqdmulh v26.4s, v21.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mul v21.4s, v21.4s, v18.4s
    mls v1.4s, v6.4s, v31.4s
    mls v21.4s, v26.4s, v31.4s
    sub v6.4s, v3.4s, v5.4s
    sub v26.4s, v23.4s, v25.4s
    add v3.4s, v3.4s, v5.4s
    add v23.4s, v23.4s, v25.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    sqdmulh v25.4s, v26.4s, v19.4s
    mul v6.4s, v6.4s, v18.4s
    mul v26.4s, v26.4s, v18.4s
    mls v6.4s, v5.4s, v31.4s
    mls v26.4s, v25.4s, v31.4s
    ldr q18, [x1, #192]
    ldr q19, [x1, #208]
    sub v5.4s, v0.4s, v4.4s
    sub v25.4s, v20.4s, v24.4s
    add v0.4s, v0.4s, v4.4s
    add v20.4s, v20.4s, v24.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    sqdmulh v24.4s, v25.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mul v25.4s, v25.4s, v18.4s
    mls v5.4s, v4.4s, v31.4s
    mls v25.4s, v24.4s, v31.4s
    sub v4.4s, v28.4s, v3.4s
    sub v24.4s, v29.4s, v23.4s
    add v28.4s, v28.4s, v3.4s
    add v29.4s, v29.4s, v23.4s
    sqdmulh v3.4s, v4.4s, v19.4s
    sqdmulh v23.4s, v24.4s, v19.4s
    mul v4.4s, v4.4s, v18.4s
    mul v24.4s, v24.4s, v18.4s
    mls v4.4s, v3.4s, v31.4s
    mls v24.4s, v23.4s, v31.4s
    sub v3.4s, v7.4s, v1.4s
    sub v23.4s, v27.4s, v21.4s
    add v7.4s, v7.4s, v1.4s
    add v27.4s, v27.4s, v21.4s
    sqdmulh v1.4s, v3.4s, v19.4s
    sqdmulh v21.4s, v23.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mul v23.4s, v23.4s, v18.4s
    mls v3.4s, v1.4s, v31.4s
    mls v23.4s, v21.4s, v31.4s
    sub v1.4s, v2.4s, v6.4s
    sub v21.4s, v22.4s, v26.4s
    add v2.4s, v2.4s, v6.4s
    add v22.4s, v22.4s, v26.4s
    sqdmulh v6.4s, v1.4s, v19.4s
    sqdmulh v26.4s, v21.4s, v19.4s
    mul v1.4s, v1.4s, v18.4s
    mul v21.4s, v21.4s, v18.4s
    mls v1.4s, v6.4s, v31.4s
    mls v21.4s, v26.4s, v31.4s
    ldr q18, [x1, #224]
    ldr q19, [x1, #240]
    sqdmulh v6.4s, v0.4s, v19.4s
    sqdmulh v26.4s, v20.4s, v19.4s
    mul v0.4s, v0.4s, v18.4s
    mul v20.4s, v20.4s, v18.4s
    mls v0.4s, v6.4s, v31.4s
    mls v20.4s, v26.4s, v31.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    sqdmulh v26.4s, v29.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    mul v29.4s, v29.4s, v18.4s
    mls v28.4s, v6.4s, v31.4s
    mls v29.4s, v26.4s, v31.4s
    sqdmulh v6.4s, v7.4s, v19.4s
    sqdmulh v26.4s, v27.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mul v27.4s, v27.4s, v18.4s
    mls v7.4s, v6.4s, v31.4s
    mls v27.4s, v26.4s, v31.4s
    sqdmulh v6.4s, v2.4s, v19.4s
    sqdmulh v26.4s, v22.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mul v22.4s, v22.4s, v18.4s
    mls v2.4s, v6.4s, v31.4s
    mls v22.4s, v26.4s, v31.4s
    add v6.4s, v0.4s, v31.4s
    add v26.4s, v20.4s, v31.4s
    umin v0.4s, v0.4s, v6.4s
    umin v20.4s, v20.4s, v26.4s
    sub v6.4s, v0.4s, v31.4s
    sub v26.4s, v20.4s, v31.4s
    umin v0.4s, v0.4s, v6.4s
    umin v20.4s, v20.4s, v26.4s
    str q0, [x2, #0]
    str q20, [x2, #16]
    add v6.4s, v28.4s, v31.4s
    add v26.4s, v29.4s, v31.4s
    umin v28.4s, v28.4s, v6.4s
    umin v29.4s, v29.4s, v26.4s
    sub v6.4s, v28.4s, v31.4s
    sub v26.4s, v29.4s, v31.4s
    umin v28.4s, v28.4s, v6.4s
    umin v29.4s, v29.4s, v26.4s
    str q28, [x2, #128]
    str q29, [x2, #144]
    add v6.4s, v7.4s, v31.4s
    add v26.4s, v27.4s, v31.4s
    umin v7.4s, v7.4s, v6.4s
    umin v27.4s, v27.4s, v26.4s
    sub v6.4s, v7.4s, v31.4s
    sub v26.4s, v27.4s, v31.4s
    umin v7.4s, v7.4s, v6.4s
    umin v27.4s, v27.4s, v26.4s
    str q7, [x2, #256]
    str q27, [x2, #272]
    add v6.4s, v2.4s, v31.4s
    add v26.4s, v22.4s, v31.4s
    umin v2.4s, v2.4s, v6.4s
    umin v22.4s, v22.4s, v26.4s
    sub v6.4s, v2.4s, v31.4s
    sub v26.4s, v22.4s, v31.4s
    umin v2.4s, v2.4s, v6.4s
    umin v22.4s, v22.4s, v26.4s
    str q2, [x2, #384]
    str q22, [x2, #400]
    add v6.4s, v5.4s, v31.4s
    add v26.4s, v25.4s, v31.4s
    umin v5.4s, v5.4s, v6.4s
    umin v25.4s, v25.4s, v26.4s
    sub v6.4s, v5.4s, v31.4s
    sub v26.4s, v25.4s, v31.4s
    umin v5.4s, v5.4s, v6.4s
    umin v25.4s, v25.4s, v26.4s
    str q5, [x2, #512]
    str q25, [x2, #528]
    add v6.4s, v4.4s, v31.4s
    add v26.4s, v24.4s, v31.4s
    umin v4.4s, v4.4s, v6.4s
    umin v24.4s, v24.4s, v26.4s
    sub v6.4s, v4.4s, v31.4s
    sub v26.4s, v24.4s, v31.4s
    umin v4.4s, v4.4s, v6.4s
    umin v24.4s, v24.4s, v26.4s
    str q4, [x2, #640]
    str q24, [x2, #656]
    add v6.4s, v3.4s, v31.4s
    add v26.4s, v23.4s, v31.4s
    umin v3.4s, v3.4s, v6.4s
    umin v23.4s, v23.4s, v26.4s
    sub v6.4s, v3.4s, v31.4s
    sub v26.4s, v23.4s, v31.4s
    umin v3.4s, v3.4s, v6.4s
    umin v23.4s, v23.4s, v26.4s
    str q3, [x2, #768]
    str q23, [x2, #784]
    add v6.4s, v1.4s, v31.4s
    add v26.4s, v21.4s, v31.4s
    umin v1.4s, v1.4s, v6.4s
    umin v21.4s, v21.4s, v26.4s
    sub v6.4s, v1.4s, v31.4s
    sub v26.4s, v21.4s, v31.4s
    umin v1.4s, v1.4s, v6.4s
    umin v21.4s, v21.4s, v26.4s
    str q1, [x2, #896]
    str q21, [x2, #912]
    add x2, x2, #32
    sub x12, x12, #1
    cbnz x12, 21b
    ret
.globl mb_invB_w2_sched
.p2align 6
mb_invB_w2_sched:
    movz w9, #57345
    movk w9, #127, lsl #16
    dup v31.4s, w9
    add x2, x0, #0
    add x1, x3, #0
    movz x12, #4
21:
    ldr q21, [x2, #144]
    ldr q1, [x2, #128]
    sub x12, x12, #1
    ldr q20, [x2, #16]
    ldr q0, [x2, #0]
    ldr q22, [x2, #272]
    ldr q2, [x2, #256]
    ldr q19, [x1, #16]
    ldr q23, [x2, #400]
    ldr q4, [x2, #512]
    ldr q5, [x2, #640]
    ldr q18, [x1, #0]
    ldr q24, [x2, #528]
    ldr q3, [x2, #384]
    ldr q25, [x2, #656]
    sub v29.4s, v20.4s, v21.4s
    sub v28.4s, v0.4s, v1.4s
    ldr q27, [x2, #912]
    ldr q7, [x2, #896]
    add v0.4s, v0.4s, v1.4s
    add v20.4s, v20.4s, v21.4s
    ldr q6, [x2, #768]
    ldr q26, [x2, #784]
    sqdmulh v1.4s, v28.4s, v19.4s
    sqdmulh v21.4s, v29.4s, v19.4s
    ldr q19, [x1, #48]
    mul v28.4s, v28.4s, v18.4s
    mul v29.4s, v29.4s, v18.4s
    ldr q18, [x1, #32]
    mls v28.4s, v1.4s, v31.4s
    sub v1.4s, v2.4s, v3.4s
    mls v29.4s, v21.4s, v31.4s
    sub v21.4s, v22.4s, v23.4s
    add v22.4s, v22.4s, v23.4s
    add v2.4s, v2.4s, v3.4s
    sqdmulh v23.4s, v21.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    sqdmulh v3.4s, v1.4s, v19.4s
    ldr q19, [x1, #80]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x1, #64]
    mls v21.4s, v23.4s, v31.4s
    sub v23.4s, v24.4s, v25.4s
    add v24.4s, v24.4s, v25.4s
    mls v1.4s, v3.4s, v31.4s
    sub v3.4s, v4.4s, v5.4s
    sqdmulh v25.4s, v23.4s, v19.4s
    add v4.4s, v4.4s, v5.4s
    mul v23.4s, v23.4s, v18.4s
    sqdmulh v5.4s, v3.4s, v19.4s
    ldr q19, [x1, #112]
    mul v3.4s, v3.4s, v18.4s
    ldr q18, [x1, #96]
    mls v23.4s, v25.4s, v31.4s
    sub v25.4s, v26.4s, v27.4s
    add v26.4s, v26.4s, v27.4s
    mls v3.4s, v5.4s, v31.4s
    sub v5.4s, v6.4s, v7.4s
    add v6.4s, v6.4s, v7.4s
    sqdmulh v27.4s, v25.4s, v19.4s
    sqdmulh v7.4s, v5.4s, v19.4s
    ldr q19, [x1, #144]
    mul v25.4s, v25.4s, v18.4s
    mul v5.4s, v5.4s, v18.4s
    ldr q18, [x1, #128]
    mls v25.4s, v27.4s, v31.4s
    sub v27.4s, v20.4s, v22.4s
    add v20.4s, v20.4s, v22.4s
    mls v5.4s, v7.4s, v31.4s
    sqdmulh v22.4s, v27.4s, v19.4s
    sub v7.4s, v0.4s, v2.4s
    mul v27.4s, v27.4s, v18.4s
    add v0.4s, v0.4s, v2.4s
    sqdmulh v2.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v27.4s, v22.4s, v31.4s
    sub v22.4s, v29.4s, v21.4s
    add v29.4s, v29.4s, v21.4s
    sqdmulh v21.4s, v22.4s, v19.4s
    mul v22.4s, v22.4s, v18.4s
    mls v7.4s, v2.4s, v31.4s
    sub v2.4s, v28.4s, v1.4s
    add v28.4s, v28.4s, v1.4s
    sqdmulh v1.4s, v2.4s, v19.4s
    ldr q19, [x1, #176]
    mul v2.4s, v2.4s, v18.4s
    ldr q18, [x1, #160]
    mls v22.4s, v21.4s, v31.4s
    sub v21.4s, v24.4s, v26.4s
    add v24.4s, v24.4s, v26.4s
    mls v2.4s, v1.4s, v31.4s
    sub v1.4s, v4.4s, v6.4s
    add v4.4s, v4.4s, v6.4s
    sqdmulh v26.4s, v21.4s, v19.4s
    sqdmulh v6.4s, v1.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mul v1.4s, v1.4s, v18.4s
    mls v21.4s, v26.4s, v31.4s
    sub v26.4s, v23.4s, v25.4s
    mls v1.4s, v6.4s, v31.4s
    add v23.4s, v23.4s, v25.4s
    sub v6.4s, v3.4s, v5.4s
    add v3.4s, v3.4s, v5.4s
    sqdmulh v25.4s, v26.4s, v19.4s
    mul v26.4s, v26.4s, v18.4s
    sqdmulh v5.4s, v6.4s, v19.4s
    ldr q19, [x1, #208]
    mul v6.4s, v6.4s, v18.4s
    ldr q18, [x1, #192]
    mls v26.4s, v25.4s, v31.4s
    sub v25.4s, v20.4s, v24.4s
    add v20.4s, v20.4s, v24.4s
    mls v6.4s, v5.4s, v31.4s
    sub v5.4s, v0.4s, v4.4s
    sqdmulh v24.4s, v25.4s, v19.4s
    add v0.4s, v0.4s, v4.4s
    mul v25.4s, v25.4s, v18.4s
    sqdmulh v4.4s, v5.4s, v19.4s
    mul v5.4s, v5.4s, v18.4s
    mls v25.4s, v24.4s, v31.4s
    sub v24.4s, v29.4s, v23.4s
    add v29.4s, v29.4s, v23.4s
    sqdmulh v23.4s, v24.4s, v19.4s
    mul v24.4s, v24.4s, v18.4s
    mls v5.4s, v4.4s, v31.4s
    sub v4.4s, v28.4s, v3.4s
    add v28.4s, v28.4s, v3.4s
    sqdmulh v3.4s, v4.4s, v19.4s
    mul v4.4s, v4.4s, v18.4s
    mls v24.4s, v23.4s, v31.4s
    sub v23.4s, v27.4s, v21.4s
    add v27.4s, v27.4s, v21.4s
    sqdmulh v21.4s, v23.4s, v19.4s
    mls v4.4s, v3.4s, v31.4s
    sub v3.4s, v7.4s, v1.4s
    mul v23.4s, v23.4s, v18.4s
    add v7.4s, v7.4s, v1.4s
    sqdmulh v1.4s, v3.4s, v19.4s
    mul v3.4s, v3.4s, v18.4s
    mls v23.4s, v21.4s, v31.4s
    sub v21.4s, v22.4s, v26.4s
    add v22.4s, v22.4s, v26.4s
    sqdmulh v26.4s, v21.4s, v19.4s
    mul v21.4s, v21.4s, v18.4s
    mls v3.4s, v1.4s, v31.4s
    sub v1.4s, v2.4s, v6.4s
    add v2.4s, v2.4s, v6.4s
    sqdmulh v6.4s, v1.4s, v19.4s
    ldr q19, [x1, #240]
    mul v1.4s, v1.4s, v18.4s
    ldr q18, [x1, #224]
    mls v21.4s, v26.4s, v31.4s
    mls v1.4s, v6.4s, v31.4s
    sqdmulh v26.4s, v20.4s, v19.4s
    mul v20.4s, v20.4s, v18.4s
    sqdmulh v6.4s, v0.4s, v19.4s
    mul v0.4s, v0.4s, v18.4s
    mls v20.4s, v26.4s, v31.4s
    sqdmulh v26.4s, v29.4s, v19.4s
    mul v29.4s, v29.4s, v18.4s
    mls v0.4s, v6.4s, v31.4s
    sqdmulh v6.4s, v28.4s, v19.4s
    mul v28.4s, v28.4s, v18.4s
    mls v29.4s, v26.4s, v31.4s
    sqdmulh v26.4s, v27.4s, v19.4s
    mul v27.4s, v27.4s, v18.4s
    mls v28.4s, v6.4s, v31.4s
    sqdmulh v6.4s, v7.4s, v19.4s
    mul v7.4s, v7.4s, v18.4s
    mls v27.4s, v26.4s, v31.4s
    sqdmulh v26.4s, v22.4s, v19.4s
    mul v22.4s, v22.4s, v18.4s
    mls v7.4s, v6.4s, v31.4s
    sqdmulh v6.4s, v2.4s, v19.4s
    mul v2.4s, v2.4s, v18.4s
    mls v22.4s, v26.4s, v31.4s
    add v26.4s, v20.4s, v31.4s
    umin v20.4s, v20.4s, v26.4s
    mls v2.4s, v6.4s, v31.4s
    add v6.4s, v0.4s, v31.4s
    sub v26.4s, v20.4s, v31.4s
    umin v0.4s, v0.4s, v6.4s
    umin v20.4s, v20.4s, v26.4s
    add v26.4s, v29.4s, v31.4s
    sub v6.4s, v0.4s, v31.4s
    umin v29.4s, v29.4s, v26.4s
    str q20, [x2, #16]
    umin v0.4s, v0.4s, v6.4s
    add v6.4s, v28.4s, v31.4s
    sub v26.4s, v29.4s, v31.4s
    umin v28.4s, v28.4s, v6.4s
    str q0, [x2, #0]
    umin v29.4s, v29.4s, v26.4s
    add v26.4s, v27.4s, v31.4s
    sub v6.4s, v28.4s, v31.4s
    umin v27.4s, v27.4s, v26.4s
    str q29, [x2, #144]
    umin v28.4s, v28.4s, v6.4s
    add v6.4s, v7.4s, v31.4s
    sub v26.4s, v27.4s, v31.4s
    umin v7.4s, v7.4s, v6.4s
    str q28, [x2, #128]
    umin v27.4s, v27.4s, v26.4s
    add v26.4s, v22.4s, v31.4s
    sub v6.4s, v7.4s, v31.4s
    umin v22.4s, v22.4s, v26.4s
    str q27, [x2, #272]
    umin v7.4s, v7.4s, v6.4s
    add v6.4s, v2.4s, v31.4s
    sub v26.4s, v22.4s, v31.4s
    umin v2.4s, v2.4s, v6.4s
    str q7, [x2, #256]
    umin v22.4s, v22.4s, v26.4s
    add v26.4s, v25.4s, v31.4s
    sub v6.4s, v2.4s, v31.4s
    umin v25.4s, v25.4s, v26.4s
    str q22, [x2, #400]
    umin v2.4s, v2.4s, v6.4s
    add v6.4s, v5.4s, v31.4s
    sub v26.4s, v25.4s, v31.4s
    umin v5.4s, v5.4s, v6.4s
    str q2, [x2, #384]
    umin v25.4s, v25.4s, v26.4s
    add v26.4s, v24.4s, v31.4s
    sub v6.4s, v5.4s, v31.4s
    umin v24.4s, v24.4s, v26.4s
    str q25, [x2, #528]
    umin v5.4s, v5.4s, v6.4s
    add v6.4s, v4.4s, v31.4s
    sub v26.4s, v24.4s, v31.4s
    umin v4.4s, v4.4s, v6.4s
    str q5, [x2, #512]
    umin v24.4s, v24.4s, v26.4s
    add v26.4s, v23.4s, v31.4s
    sub v6.4s, v4.4s, v31.4s
    umin v23.4s, v23.4s, v26.4s
    str q24, [x2, #656]
    umin v4.4s, v4.4s, v6.4s
    add v6.4s, v3.4s, v31.4s
    sub v26.4s, v23.4s, v31.4s
    umin v3.4s, v3.4s, v6.4s
    str q4, [x2, #640]
    umin v23.4s, v23.4s, v26.4s
    add v26.4s, v21.4s, v31.4s
    sub v6.4s, v3.4s, v31.4s
    umin v21.4s, v21.4s, v26.4s
    str q23, [x2, #784]
    umin v3.4s, v3.4s, v6.4s
    add v6.4s, v1.4s, v31.4s
    sub v26.4s, v21.4s, v31.4s
    umin v1.4s, v1.4s, v6.4s
    str q3, [x2, #768]
    umin v21.4s, v21.4s, v26.4s
    sub v6.4s, v1.4s, v31.4s
    str q21, [x2, #912]
    umin v1.4s, v1.4s, v6.4s
    str q1, [x2, #896]
    add x2, x2, #32
    cbnz x12, 21b
    ret
.globl mb_parse_cur
.p2align 6
mb_parse_cur:
    mov x3, x0
    mov x2, x1
    mov x4, #256
    mov x5, #280
    movz x9, #57345
    movk x9, #127, lsl #16
    movz x6, #256, lsl #0
    movk x6, #65282, lsl #16
    movk x6, #1027, lsl #32
    movk x6, #65285, lsl #48
    movz x7, #1798, lsl #0
    movk x7, #65288, lsl #16
    movk x7, #2569, lsl #32
    movk x7, #65291, lsl #48
    dup v3.2d, x6
    mov v3.d[1], x7
    movz x10, #65535, lsl #0
    movk x10, #127, lsl #16
    dup v4.4s, w10
    dup v5.4s, w9
    movz x12, #1, lsl #0
    movk x12, #1, lsl #32
    movz x17, #4, lsl #0
    movz x0, #0, lsl #0
    movz x17, #16, lsl #0
    subs x16, x4, x17
    csel x16, x5, x0, hs
    subs x16, x16, x17
    csel x16, x17, x0, hs
    cbz x16, 20f
21:
    dup v20.2d, x12
    add x6, x2, #0
    ldr q0, [x6, #0]
    tbl v16.16b, {v0.16b}, v3.16b
    and v16.16b, v16.16b, v4.16b
    sub v2.4s, v16.4s, v5.4s
    ushr v2.4s, v2.4s, #31
    and v20.16b, v20.16b, v2.16b
    add x6, x2, #12
    ldr q0, [x6, #0]
    tbl v17.16b, {v0.16b}, v3.16b
    and v17.16b, v17.16b, v4.16b
    sub v2.4s, v17.4s, v5.4s
    ushr v2.4s, v2.4s, #31
    and v20.16b, v20.16b, v2.16b
    add x6, x2, #24
    ldr q0, [x6, #0]
    tbl v18.16b, {v0.16b}, v3.16b
    and v18.16b, v18.16b, v4.16b
    sub v2.4s, v18.4s, v5.4s
    ushr v2.4s, v2.4s, #31
    and v20.16b, v20.16b, v2.16b
    add x6, x2, #36
    ldr q0, [x6, #0]
    tbl v19.16b, {v0.16b}, v3.16b
    and v19.16b, v19.16b, v4.16b
    sub v2.4s, v19.4s, v5.4s
    ushr v2.4s, v2.4s, #31
    and v20.16b, v20.16b, v2.16b
    umov x6, v20.d[0]
    umov x7, v20.d[1]
    and x6, x6, x7
    eor x6, x6, x12
    cbz x6, 22f
    umov w11, v16.s[0]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v16.s[1]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v16.s[2]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v16.s[3]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v17.s[0]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v17.s[1]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v17.s[2]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v17.s[3]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v18.s[0]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v18.s[1]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v18.s[2]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v18.s[3]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v19.s[0]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v19.s[1]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v19.s[2]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v19.s[3]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    b 23f
22:
    str q16, [x3, #0]
    str q17, [x3, #16]
    str q18, [x3, #32]
    str q19, [x3, #48]
    add x3, x3, #64
    sub x4, x4, #16
23:
    add x2, x2, #48
    sub x5, x5, #16
    subs x16, x4, x17
    csel x16, x5, x0, hs
    subs x16, x16, x17
    csel x16, x17, x0, hs
    cbnz x16, 21b
20:
    movz x6, #256, lsl #0
    movk x6, #65282, lsl #16
    movk x6, #1027, lsl #32
    movk x6, #65285, lsl #48
    movz x7, #1798, lsl #0
    movk x7, #65288, lsl #16
    movk x7, #2569, lsl #32
    movk x7, #65291, lsl #48
    dup v3.2d, x6
    mov v3.d[1], x7
    movz x10, #65535, lsl #0
    movk x10, #127, lsl #16
    dup v4.4s, w10
    dup v5.4s, w9
    movz x12, #1, lsl #0
    movk x12, #1, lsl #32
    movz x17, #4, lsl #0
    movz x0, #0, lsl #0
    subs x16, x4, x17
    csel x16, x5, x0, hs
    cbz x16, 24f
25:
    ldr q0, [x2, #0]
    tbl v1.16b, {v0.16b}, v3.16b
    and v1.16b, v1.16b, v4.16b
    sub v2.4s, v1.4s, v5.4s
    ushr v2.4s, v2.4s, #31
    umov x6, v2.d[0]
    umov x7, v2.d[1]
    and x6, x6, x7
    eor x6, x6, x12
    cbz x6, 26f
    umov w11, v1.s[0]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v1.s[1]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v1.s[2]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    umov w11, v1.s[3]
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    b 27f
26:
    str q1, [x3, #0]
    add x3, x3, #16
    sub x4, x4, #4
27:
    add x2, x2, #12
    sub x5, x5, #4
    subs x16, x4, x17
    csel x16, x5, x0, hs
    cbnz x16, 25b
24:
    mul x16, x4, x5
    cbz x16, 28f
29:
    ldr w11, [x2, #0]
    and x11, x11, x10
    add x2, x2, #3
    sub x5, x5, #1
    sub x13, x11, x9
    lsr x14, x13, #63
    str w11, [x3, #0]
    lsl x15, x14, #2
    add x3, x3, x15
    sub x4, x4, x14
    mul x16, x4, x5
    cbnz x16, 29b
28:
    ret
.globl mb_parse_new
.p2align 6
mb_parse_new:
    mov x3, x0
    mov x2, x1
    mov x4, #256
    mov x5, #280
    movz x9, #57345
    movk x9, #127, lsl #16
    adr x6, 90f
    ldp q24, q25, [x6]
    ldp q26, q27, [x6, #32]
    ldp q28, q29, [x6, #64]
    ldr q30, [x6, #96]
    dup v5.4s, w9
    movz x17, #16
    movz x0, #0
21:
    ldp q0, q1, [x2]
    ldr q2, [x2, #32]
    and v0.16b, v0.16b, v28.16b
    and v1.16b, v1.16b, v29.16b
    and v2.16b, v2.16b, v30.16b
    tbl v16.16b, {v0.16b}, v24.16b
    tbl v17.16b, {v0.16b, v1.16b}, v25.16b
    tbl v18.16b, {v1.16b, v2.16b}, v26.16b
    tbl v19.16b, {v2.16b}, v27.16b
    cmhs v20.4s, v16.4s, v5.4s
    cmhs v21.4s, v17.4s, v5.4s
    cmhs v22.4s, v18.4s, v5.4s
    cmhs v23.4s, v19.4s, v5.4s
    orr v20.16b, v20.16b, v21.16b
    orr v22.16b, v22.16b, v23.16b
    orr v20.16b, v20.16b, v22.16b
    umov x6, v20.d[0]
    umov x7, v20.d[1]
    orr x6, x6, x7
    cbnz x6, 28f
    stp q16, q17, [x3]
    stp q18, q19, [x3, #32]
    add x3, x3, #64
    sub x4, x4, #16
    add x2, x2, #48
    sub x5, x5, #16
    subs x16, x4, x17
    csel x16, x5, x0, hs
    subs x16, x16, x17
    csel x16, x17, x0, hs
    cbnz x16, 21b
28:
    ret
    .p2align 4
90:
    .byte 0,1,2,255,3,4,5,255,6,7,8,255,9,10,11,255
    .byte 12,13,14,255,15,16,17,255,18,19,20,255,21,22,23,255
    .byte 8,9,10,255,11,12,13,255,14,15,16,255,17,18,19,255
    .byte 4,5,6,255,7,8,9,255,10,11,12,255,13,14,15,255
    .byte 255,255,127,255,255,127,255,255,127,255,255,127,255,255,127,255
    .byte 255,127,255,255,127,255,255,127,255,255,127,255,255,127,255,255
    .byte 127,255,255,127,255,255,127,255,255,127,255,255,127,255,255,127
.globl mb_sumwin_cur
.p2align 6
mb_sumwin_cur:
    mov x2, x3
    mov x1, x1
    mov x3, #49
    mov x4, #11
    mov x5, #539
    dup v24.4s, w5
    movi v25.2d, #0
    movz x10, #4, lsl #0
20:
    movi v16.2d, #0
    movi v20.2d, #0
    movi v17.2d, #0
    movi v21.2d, #0
    movi v18.2d, #0
    movi v22.2d, #0
    movi v19.2d, #0
    movi v23.2d, #0
    add x8, x3, #0
21:
    movi v0.2d, #0
    movi v1.2d, #0
    movi v2.2d, #0
    movi v3.2d, #0
    subs x9, x8, x4
    csel x7, x4, x8, hs
    sub x8, x8, x7
22:
    ldr w6, [x1, #0]
    add x1, x1, #4
    add x6, x6, x2
    ldp q4, q5, [x6, #0]
    ldp q6, q7, [x6, #32]
    add v0.8h, v0.8h, v4.8h
    add v1.8h, v1.8h, v5.8h
    add v2.8h, v2.8h, v6.8h
    add v3.8h, v3.8h, v7.8h
    sub x7, x7, #1
    cbnz x7, 22b
    add v16.8h, v16.8h, v0.8h
    ushr v0.8h, v0.8h, #8
    add v20.8h, v20.8h, v0.8h
    add v17.8h, v17.8h, v1.8h
    ushr v1.8h, v1.8h, #8
    add v21.8h, v21.8h, v1.8h
    add v18.8h, v18.8h, v2.8h
    ushr v2.8h, v2.8h, #8
    add v22.8h, v22.8h, v2.8h
    add v19.8h, v19.8h, v3.8h
    ushr v3.8h, v3.8h, #8
    add v23.8h, v23.8h, v3.8h
    cbnz x8, 21b
    shl v0.8h, v20.8h, #8
    sub v0.8h, v16.8h, v0.8h
    zip1 v1.8h, v0.8h, v20.8h
    zip2 v2.8h, v0.8h, v20.8h
    zip1 v3.8h, v1.8h, v25.8h
    zip2 v4.8h, v1.8h, v25.8h
    zip1 v5.8h, v2.8h, v25.8h
    zip2 v6.8h, v2.8h, v25.8h
    sub v3.4s, v3.4s, v24.4s
    sub v4.4s, v4.4s, v24.4s
    sub v5.4s, v5.4s, v24.4s
    sub v6.4s, v6.4s, v24.4s
    stp q3, q4, [x0, #0]
    stp q5, q6, [x0, #32]
    shl v0.8h, v21.8h, #8
    sub v0.8h, v17.8h, v0.8h
    zip1 v1.8h, v0.8h, v21.8h
    zip2 v2.8h, v0.8h, v21.8h
    zip1 v3.8h, v1.8h, v25.8h
    zip2 v4.8h, v1.8h, v25.8h
    zip1 v5.8h, v2.8h, v25.8h
    zip2 v6.8h, v2.8h, v25.8h
    sub v3.4s, v3.4s, v24.4s
    sub v4.4s, v4.4s, v24.4s
    sub v5.4s, v5.4s, v24.4s
    sub v6.4s, v6.4s, v24.4s
    stp q3, q4, [x0, #64]
    stp q5, q6, [x0, #96]
    shl v0.8h, v22.8h, #8
    sub v0.8h, v18.8h, v0.8h
    zip1 v1.8h, v0.8h, v22.8h
    zip2 v2.8h, v0.8h, v22.8h
    zip1 v3.8h, v1.8h, v25.8h
    zip2 v4.8h, v1.8h, v25.8h
    zip1 v5.8h, v2.8h, v25.8h
    zip2 v6.8h, v2.8h, v25.8h
    sub v3.4s, v3.4s, v24.4s
    sub v4.4s, v4.4s, v24.4s
    sub v5.4s, v5.4s, v24.4s
    sub v6.4s, v6.4s, v24.4s
    stp q3, q4, [x0, #128]
    stp q5, q6, [x0, #160]
    shl v0.8h, v23.8h, #8
    sub v0.8h, v19.8h, v0.8h
    zip1 v1.8h, v0.8h, v23.8h
    zip2 v2.8h, v0.8h, v23.8h
    zip1 v3.8h, v1.8h, v25.8h
    zip2 v4.8h, v1.8h, v25.8h
    zip1 v5.8h, v2.8h, v25.8h
    zip2 v6.8h, v2.8h, v25.8h
    sub v3.4s, v3.4s, v24.4s
    sub v4.4s, v4.4s, v24.4s
    sub v5.4s, v5.4s, v24.4s
    sub v6.4s, v6.4s, v24.4s
    stp q3, q4, [x0, #192]
    stp q5, q6, [x0, #224]
    lsl x6, x3, #2
    sub x1, x1, x6
    add x2, x2, #64
    add x0, x0, #256
    sub x10, x10, #1
    cbnz x10, 20b
    ret
.section .rodata
.p2align 6
.globl mb_fwd
mb_fwd:
.word 7778734,7778734,7778734,7778734,1993302250,1993302250,1993302250,1993302250
.word 5010068,5010068,5010068,5010068,1283830996,1283830996,1283830996,1283830996
.word 4317364,4317364,4317364,4317364,1106325448,1106325448,1106325448,1106325448
.word 3602218,3602218,3602218,3602218,923069132,923069132,923069132,923069132
.word 3182878,3182878,3182878,3182878,815613168,815613168,815613168,815613168
.word 2740543,2740543,2740543,2740543,702264729,702264729,702264729,702264729
.word 4793971,4793971,4793971,4793971,1228456093,1228456093,1228456093,1228456093
.word 3073009,3073009,1277625,1277625,787459213,787459213,327391679,327391679
.word 5744944,5744944,3852015,3852015,1472143128,1472143128,987079667,987079667
.word 4183372,4183372,5157610,5157610,1071989969,1071989969,1321638665,1321638665
.word 5258977,5258977,8106357,8106357,1347613980,1347613980,2077255714,2077255714
.word 1753,6444997,5720892,6924527,449206,1651531859,1465979798,1774411524
.word 2660408,6600190,8321269,2772600,681730118,1691300098,2132326960,710479342
.word 1182243,87208,636927,4415111,302950021,22347068,163212679,1131373137
.word 4423672,6084020,5095502,4663471,1133566895,1559031425,1305723476,1195015440
.word 3542485,3542485,3542485,3542485,907762538,907762538,907762538,907762538
.word 2663378,2663378,2663378,2663378,682491181,682491181,682491181,682491181
.word 6705802,6705802,6705802,6705802,1718363196,1718363196,1718363196,1718363196
.word 5269599,5269599,5269599,5269599,1350335870,1350335870,1350335870,1350335870
.word 2101410,2101410,2101410,2101410,538486761,538486761,538486761,538486761
.word 3704823,3704823,3704823,3704823,949361685,949361685,949361685,949361685
.word 1159875,1159875,1159875,1159875,297218216,297218216,297218216,297218216
.word 2508980,2508980,2028118,2028118,642926661,642926661,519705671,519705671
.word 1937570,1937570,4564692,4564692,496502726,496502726,1169703300,1169703300
.word 2811291,2811291,5396636,5396636,720393919,720393919,1382889128,1382889128
.word 7270901,7270901,4158088,4158088,1863169935,1863169935,1065510939,1065510939
.word 8352605,822541,1009365,5926272,2140356817,210776307,258649997,1518608467
.word 6400920,1596822,4423473,4620952,1640237118,409185978,1133515901,1184119937
.word 6695264,4969849,2678278,4611469,1715662831,1273524868,686309310,1181689917
.word 4829411,635956,8129971,5925040,1237537601,162963860,2083306806,1518292766
.word 2682288,2682288,2682288,2682288,687336873,687336873,687336873,687336873
.word 4855975,4855975,4855975,4855975,1244344631,1244344631,1244344631,1244344631
.word 7946292,7946292,7946292,7946292,2036239023,2036239023,2036239023,2036239023
.word 394148,394148,394148,394148,101000509,101000509,101000509,101000509
.word 928749,928749,928749,928749,237992129,237992129,237992129,237992129
.word 1095468,1095468,1095468,1095468,280713909,280713909,280713909,280713909
.word 4874037,4874037,4874037,4874037,1248973023,1248973023,1248973023,1248973023
.word 1528066,1528066,482649,482649,391567239,391567239,123678909,123678909
.word 1148858,1148858,5418153,5418153,294395108,294395108,1388402864,1388402864
.word 7814814,7814814,169688,169688,2002547758,2002547758,43482586,43482586
.word 2462444,2462444,5046034,5046034,631001801,631001801,1293047291,1293047291
.word 4234153,6607829,2192938,6653329,1085002611,1693257594,561940831,1704916978
.word 2387513,4768667,8111961,5199961,611800716,1221971938,2078691740,1332491118
.word 3747250,2296099,1239911,4541938,960233613,588375859,317727458,1163872583
.word 3195676,2642980,1254190,8368000,818892658,677264190,321386455,2144301789
.word 2129892,2129892,2129892,2129892,545785280,545785280,545785280,545785280
.word 676590,676590,676590,676590,173376332,173376332,173376332,173376332
.word 7044481,7044481,7044481,7044481,1805149762,1805149762,1805149762,1805149762
.word 2071829,2071829,2071829,2071829,530906624,530906624,530906624,530906624
.word 4361428,4361428,4361428,4361428,1117616857,1117616857,1117616857,1117616857
.word 3241972,3241972,3241972,3241972,830756018,830756018,830756018,830756018
.word 2156050,2156050,2156050,2156050,552488273,552488273,552488273,552488273
.word 4213992,4213992,4892034,4892034,1079836350,1079836350,1253584758,1253584758
.word 1987814,1987814,5183169,5183169,509377762,509377762,1328188164,1328188164
.word 1736313,1736313,235407,235407,444930577,444930577,60323094,60323094
.word 5130263,5130263,3258457,3258457,1314630990,1314630990,834980302,834980302
.word 2998219,141835,8291116,2513018,768294259,36345249,2124600247,643961399
.word 7025525,613238,7070156,6161950,1800292283,157142368,1811728986,1579001004
.word 7921677,6458423,4040196,4908348,2029931424,1654972274,1035301088,1257765224
.word 2039144,6500539,7561656,6201452,522531085,1665764508,1937675966,1589123400
.word 3764867,3764867,3764867,3764867,964747973,964747973,964747973,964747973
.word 5152541,5152541,5152541,5152541,1320339732,1320339732,1320339732,1320339732
.word 1714295,1714295,1714295,1714295,439288460,439288460,439288460,439288460
.word 3415069,3415069,3415069,3415069,875112161,875112161,875112161,875112161
.word 1759347,1759347,1759347,1759347,450833044,450833044,450833044,450833044
.word 7562881,7562881,7562881,7562881,1937989873,1937989873,1937989873,1937989873
.word 4805951,4805951,4805951,4805951,1231525971,1231525971,1231525971,1231525971
.word 5801164,5801164,1787943,1787943,1486549515,1486549515,458160776,458160776
.word 5989328,5989328,6125690,6125690,1534766580,1534766580,1569709372,1569709372
.word 3482206,3482206,4197502,4197502,892316032,892316032,1075610784,1075610784
.word 7080401,7080401,6018354,6018354,1814354270,1814354270,1542204499,1542204499
.word 6757063,2105286,6006015,6346610,1731498838,539479987,1539042627,1626320169
.word 586241,7200804,527981,5637006,150224381,1845207564,135295244,1444483992
.word 6903432,1994046,2491325,6987258,1769005925,510974713,638402563,1790486356
.word 507927,7192532,7655613,6545891,130156402,1843087862,1961752468,1677385968
.word 7375178,7375178,7375178,7375178,1889890939,1889890939,1889890939,1889890939
.word 2453983,2453983,2453983,2453983,628833668,628833668,628833668,628833668
.word 1460718,1460718,1460718,1460718,374309299,374309299,374309299,374309299
.word 3756790,3756790,3756790,3756790,962678240,962678240,962678240,962678240
.word 6444618,6444618,6444618,6444618,1651434740,1651434740,1651434740,1651434740
.word 6663429,6663429,6663429,6663429,1707505105,1707505105,1707505105,1707505105
.word 4430364,4430364,4430364,4430364,1135281722,1135281722,1135281722,1135281722
.word 7062739,7062739,2461387,2461387,1809828378,1809828378,630730944,630730944
.word 3035980,3035980,621164,621164,777970524,777970524,159173407,159173407
.word 3901472,3901472,7153756,7153756,999753034,999753034,1833151504,1833151504
.word 2925816,2925816,3374250,3374250,749740975,749740975,864652283,864652283
.word 5346675,8041997,2647994,3009748,1370086611,2060763450,678549028,771248568
.word 5767564,4148469,749577,4357667,1477939508,1063046068,192079266,1116653100
.word 3980599,2569011,6764887,1723229,1020029344,658309618,1733503740,441577799
.word 1665318,2028038,1163598,5011144,426738093,519685171,298172236,1284106721
.word 557458,557458,557458,557458,142848731,142848731,142848731,142848731
.word 7737789,7737789,7737789,7737789,1982810085,1982810085,1982810085,1982810085
.word 4795319,4795319,4795319,4795319,1228801518,1228801518,1228801518,1228801518
.word 5483103,5483103,5483103,5483103,1405046316,1405046316,1405046316,1405046316
.word 3192354,3192354,3192354,3192354,818041395,818041395,818041395,818041395
.word 556856,556856,556856,556856,142694469,142694469,142694469,142694469
.word 3870317,3870317,3870317,3870317,991769558,991769558,991769558,991769558
.word 1356448,1356448,5604662,5604662,347590090,347590090,1436195835,1436195835
.word 2683270,2683270,5601629,5601629,687588511,687588511,1435418628,1435418628
.word 4912752,4912752,2312838,2312838,1258893750,1258893750,592665231,592665231
.word 7727142,7727142,7921254,7921254,1980081789,1980081789,2029823031,2029823031
.word 3994671,8368538,7009900,3020393,1023635297,2144439651,1796288373,773976352
.word 3363542,214880,545376,7609976,861908356,55063045,139752716,1950057977
.word 3105558,7277073,508145,7826699,795799901,1864751512,130212264,2005593292
.word 860144,3430436,140244,6866265,220412083,879049958,35937554,1759481874
.word 7159240,7159240,7159240,7159240,1834556780,1834556780,1834556780,1834556780
.word 2815639,2815639,2815639,2815639,721508095,721508095,721508095,721508095
.word 2283733,2283733,2283733,2283733,585207069,585207069,585207069,585207069
.word 2917338,2917338,2917338,2917338,747568486,747568486,747568486,747568486
.word 1853806,1853806,1853806,1853806,475038183,475038183,475038183,475038183
.word 3345963,3345963,3345963,3345963,857403734,857403734,857403734,857403734
.word 1858416,1858416,1858416,1858416,476219497,476219497,476219497,476219497
.word 348812,348812,8052569,8052569,89383149,89383149,2063472527,2063472527
.word 1011223,1011223,6026202,6026202,259126109,259126109,1544215550,1544215550
.word 4561790,4561790,6458164,6458164,1168959662,1168959662,1654905905,1654905905
.word 6143691,6143691,1744507,1744507,1574322132,1574322132,447030291,447030291
.word 6195333,3123762,2358373,6187330,1587555405,800464680,604333585,1585504635
.word 5365997,6663603,2926054,7987710,1375037878,1707549693,749801963,2046852395
.word 8077412,3531229,4405932,4606686,2069838551,904878186,1129021016,1180464272
.word 1900052,7598542,1054478,7648983,486888731,1947128012,270210212,1960053529
.word 4808194,1232100740,3765607,964937598,3761513,963888510,5178923,1327100126
.word 5496691,1408528243,5234739,1341402987,5178987,1327116526,7778734,1993302250
.word 4808194,4808194,4808194,4808194,1232100740,1232100740,1232100740,1232100740
.word 3765607,3765607,3765607,3765607,964937598,964937598,964937598,964937598
.word 3761513,3761513,3761513,3761513,963888510,963888510,963888510,963888510
.word 5178923,5178923,5178923,5178923,1327100126,1327100126,1327100126,1327100126
.word 5496691,5496691,5496691,5496691,1408528243,1408528243,1408528243,1408528243
.word 5234739,5234739,5234739,5234739,1341402987,1341402987,1341402987,1341402987
.word 5178987,5178987,5178987,5178987,1327116526,1327116526,1327116526,1327116526
.p2align 6
.globl mb_inv
mb_inv:
.word 731434,7325939,781875,6480365,187430118,1877273435,200355635,1660594916
.word 3773731,3974485,4849188,303005,967019375,1018462631,1242605461,77645096
.word 392707,5454363,1716814,3014420,100631252,1397681684,439933954,772445769
.word 2193087,6022044,5256655,2185084,561979012,1543150062,1347018967,559928242
.word 6635910,6635910,2236726,2236726,1700453356,1700453356,573161515,573161515
.word 1922253,1922253,3818627,3818627,492577742,492577742,978523985,978523985
.word 2354215,2354215,7369194,7369194,603268097,603268097,1888357538,1888357538
.word 327848,327848,8031605,8031605,84011120,84011120,2058100498,2058100498
.word 6522001,6522001,6522001,6522001,1671264150,1671264150,1671264150,1671264150
.word 5034454,5034454,5034454,5034454,1290079913,1290079913,1290079913,1290079913
.word 6526611,6526611,6526611,6526611,1672445464,1672445464,1672445464,1672445464
.word 5463079,5463079,5463079,5463079,1399915161,1399915161,1399915161,1399915161
.word 6096684,6096684,6096684,6096684,1562276578,1562276578,1562276578,1562276578
.word 5564778,5564778,5564778,5564778,1425975552,1425975552,1425975552,1425975552
.word 1221177,1221177,1221177,1221177,312926867,312926867,312926867,312926867
.word 1514152,8240173,4949981,7520273,388001773,2111546093,1268433689,1927071564
.word 553718,7872272,1103344,5274859,141890355,2017271383,282732135,1351683746
.word 770441,7835041,8165537,5016875,197425670,2007730931,2092420602,1285575291
.word 5360024,1370517,11879,4385746,1373507295,351195274,3043996,1123848350
.word 459163,459163,653275,653275,117660616,117660616,167401858,167401858
.word 6067579,6067579,3467665,3467665,1554818416,1554818416,888589897,888589897
.word 2778788,2778788,5697147,5697147,712065019,712065019,1459895136,1459895136
.word 2775755,2775755,7023969,7023969,711287812,711287812,1799893557,1799893557
.word 4510100,4510100,4510100,4510100,1155714089,1155714089,1155714089,1155714089
.word 7823561,7823561,7823561,7823561,2004789178,2004789178,2004789178,2004789178
.word 5188063,5188063,5188063,5188063,1329442252,1329442252,1329442252,1329442252
.word 2897314,2897314,2897314,2897314,742437331,742437331,742437331,742437331
.word 3585098,3585098,3585098,3585098,918682129,918682129,918682129,918682129
.word 642628,642628,642628,642628,164673562,164673562,164673562,164673562
.word 7822959,7822959,7822959,7822959,2004634916,2004634916,2004634916,2004634916
.word 3369273,7216819,6352379,6715099,863376926,1849311411,1627798476,1720745554
.word 6657188,1615530,5811406,4399818,1705905848,413979907,1489174029,1127454303
.word 4022750,7630840,4231948,2612853,1030830547,1955404381,1084437579,669544139
.word 5370669,5732423,338420,3033742,1376235079,1468934619,86720197,777397036
.word 5006167,5006167,5454601,5454601,1282831364,1282831364,1397742672,1397742672
.word 1226661,1226661,4478945,4478945,314332143,314332143,1147730613,1147730613
.word 7759253,7759253,5344437,5344437,1988310240,1988310240,1369513123,1369513123
.word 5919030,5919030,1317678,1317678,1516752703,1516752703,337655269,337655269
.word 3950053,3950053,3950053,3950053,1012201925,1012201925,1012201925,1012201925
.word 1716988,1716988,1716988,1716988,439978542,439978542,439978542,439978542
.word 1935799,1935799,1935799,1935799,496048907,496048907,496048907,496048907
.word 4623627,4623627,4623627,4623627,1184805407,1184805407,1184805407,1184805407
.word 6919699,6919699,6919699,6919699,1773174348,1773174348,1773174348,1773174348
.word 5926434,5926434,5926434,5926434,1518649979,1518649979,1518649979,1518649979
.word 1005239,1005239,1005239,1005239,257592708,257592708,257592708,257592708
.word 1834526,724804,1187885,7872490,470097679,185731179,304395785,2017327245
.word 1393159,5889092,6386371,1476985,356997291,1509081084,1636508934,378477722
.word 2743411,7852436,1179613,7794176,702999655,2012188403,302276083,1997259266
.word 2033807,2374402,6275131,1623354,521163478,608441020,1608003660,415984809
.word 2362063,2362063,1300016,1300016,605279148,605279148,333129377,333129377
.word 4182915,4182915,4898211,4898211,1071872863,1071872863,1255167615,1255167615
.word 2254727,2254727,2391089,2391089,577774275,577774275,612717067,612717067
.word 6592474,6592474,2579253,2579253,1689322871,1689322871,660934132,660934132
.word 3574466,3574466,3574466,3574466,915957676,915957676,915957676,915957676
.word 817536,817536,817536,817536,209493774,209493774,209493774,209493774
.word 6621070,6621070,6621070,6621070,1696650603,1696650603,1696650603,1696650603
.word 4965348,4965348,4965348,4965348,1272371486,1272371486,1272371486,1272371486
.word 6666122,6666122,6666122,6666122,1708195187,1708195187,1708195187,1708195187
.word 3227876,3227876,3227876,3227876,827143915,827143915,827143915,827143915
.word 4615550,4615550,4615550,4615550,1182735674,1182735674,1182735674,1182735674
.word 2178965,818761,1879878,6341273,558360247,209807681,481719139,1624952562
.word 3472069,4340221,1921994,458740,889718423,1112182559,492511373,117552223
.word 2218467,1310261,7767179,1354892,568482643,335754661,1990341279,347191364
.word 5867399,89301,8238582,5382198,1503522248,22883400,2111138398,1379189388
.word 5121960,5121960,3250154,3250154,1312503345,1312503345,832852657,832852657
.word 8145010,8145010,6644104,6644104,2087160553,2087160553,1702553070,1702553070
.word 3197248,3197248,6392603,6392603,819295483,819295483,1638105885,1638105885
.word 3488383,3488383,4166425,4166425,893898889,893898889,1067647297,1067647297
.word 6224367,6224367,6224367,6224367,1594995374,1594995374,1594995374,1594995374
.word 5138445,5138445,5138445,5138445,1316727629,1316727629,1316727629,1316727629
.word 4018989,4018989,4018989,4018989,1029866790,1029866790,1029866790,1029866790
.word 6308588,6308588,6308588,6308588,1616577023,1616577023,1616577023,1616577023
.word 1335936,1335936,1335936,1335936,342333885,342333885,342333885,342333885
.word 7703827,7703827,7703827,7703827,1974107315,1974107315,1974107315,1974107315
.word 6250525,6250525,6250525,6250525,1601698367,1601698367,1601698367,1601698367
.word 12417,7126227,5737437,5184741,3181858,1826097192,1470219457,1328590989
.word 3838479,7140506,6084318,4633167,983611064,1829756189,1559107788,1187250034
.word 3180456,268456,3611750,5992904,814992529,68791907,925511709,1535682931
.word 1727088,6187479,1772588,4146264,442566669,1585542816,454226053,1062481036
.word 3334383,3334383,5917973,5917973,854436356,854436356,1516481846,1516481846
.word 8210729,8210729,565603,565603,2104001061,2104001061,144935889,144935889
.word 2962264,2962264,7231559,7231559,759080783,759080783,1853088539,1853088539
.word 7897768,7897768,6852351,6852351,2023804738,2023804738,1755916408,1755916408
.word 3506380,3506380,3506380,3506380,898510624,898510624,898510624,898510624
.word 7284949,7284949,7284949,7284949,1866769738,1866769738,1866769738,1866769738
.word 7451668,7451668,7451668,7451668,1909491518,1909491518,1909491518,1909491518
.word 7986269,7986269,7986269,7986269,2046483138,2046483138,2046483138,2046483138
.word 434125,434125,434125,434125,111244624,111244624,111244624,111244624
.word 3524442,3524442,3524442,3524442,903139016,903139016,903139016,903139016
.word 5698129,5698129,5698129,5698129,1460146774,1460146774,1460146774,1460146774
.word 2455377,250446,7744461,3551006,629190881,64176841,1984519787,909946046
.word 3768948,5702139,3410568,1685153,965793730,1461174337,873958779,431820816
.word 3759465,3956944,6783595,1979497,963363710,1013967746,1738297669,507246529
.word 2454145,7371052,7557876,27812,628875180,1888833650,1936707340,7126830
.word 4222329,4222329,1109516,1109516,1081972708,1081972708,284313712,284313712
.word 2983781,2983781,5569126,5569126,764594519,764594519,1427089728,1427089728
.word 3815725,3815725,6442847,6442847,977780347,977780347,1650980921,1650980921
.word 6352299,6352299,5871437,5871437,1627777976,1627777976,1504556986,1504556986
.word 7220542,7220542,7220542,7220542,1850265431,1850265431,1850265431,1850265431
.word 4675594,4675594,4675594,4675594,1198121962,1198121962,1198121962,1198121962
.word 6279007,6279007,6279007,6279007,1608996886,1608996886,1608996886,1608996886
.word 3110818,3110818,3110818,3110818,797147777,797147777,797147777,797147777
.word 1674615,1674615,1674615,1674615,429120451,429120451,429120451,429120451
.word 5717039,5717039,5717039,5717039,1464992466,1464992466,1464992466,1464992466
.word 4837932,4837932,4837932,4837932,1239721109,1239721109,1239721109,1239721109
.word 3716946,3284915,2296397,3956745,952468207,841760171,588452222,1013916752
.word 3965306,7743490,8293209,7198174,1016110510,1984270968,2125136579,1844533626
.word 5607817,59148,1780227,5720009,1437004305,15156687,456183549,1465753529
.word 1455890,2659525,1935420,8378664,373072123,681503849,495951788,2147034441
.word 274060,274060,3121440,3121440,70227933,70227933,799869667,799869667
.word 3222807,3222807,4197045,4197045,825844982,825844982,1075493678,1075493678
.word 4528402,4528402,2635473,2635473,1160403980,1160403980,675340519,675340519
.word 7102792,7102792,5307408,5307408,1820091968,1820091968,1360024434,1360024434
.word 3586446,3586446,3586446,3586446,919027554,919027554,919027554,919027554
.word 5639874,5639874,5639874,5639874,1445218918,1445218918,1445218918,1445218918
.word 5197539,5197539,5197539,5197539,1331870479,1331870479,1331870479,1331870479
.word 4778199,4778199,4778199,4778199,1224414515,1224414515,1224414515,1224414515
.word 4063053,4063053,4063053,4063053,1041158199,1041158199,1041158199,1041158199
.word 3370349,3370349,3370349,3370349,863652651,863652651,863652651,863652651
.word 601683,601683,601683,601683,154181397,154181397,154181397,154181397
.word 3201430,3145678,2883726,3201494,4618904,4614810,3572223,8380416
.word 820367121,806080660,738955404,820383521,1183595137,1182546049,915382907,2147483391
.word 16382,4197891,8085692,2071960303,3201430,3201430,3201430,3201430
.word 820367121,820367121,820367121,820367121,3145678,3145678,3145678,3145678
.word 806080660,806080660,806080660,806080660,2883726,2883726,2883726,2883726
.word 738955404,738955404,738955404,738955404,3201494,3201494,3201494,3201494
.word 820383521,820383521,820383521,820383521,4618904,4618904,4618904,4618904
.word 1183595137,1183595137,1183595137,1183595137,4614810,4614810,4614810,4614810
.word 1182546049,1182546049,1182546049,1182546049,8085692,8085692,8085692,8085692
.word 2071960303,2071960303,2071960303,2071960303,16382,16382,16382,16382
.word 4197891,4197891,4197891,4197891
.text
