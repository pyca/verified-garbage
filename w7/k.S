#ifdef __APPLE__
#define LA(r) adrp r, _VG_P521_COMB@PAGE %% add r, r, _VG_P521_COMB@PAGEOFF
#else
#define LA(r) adrp r, VG_P521_COMB ; add r, r, :lo12:VG_P521_COMB
#endif
.text
.globl cmult
.p2align 4
cmult:
movn x28, #0, lsl #0
lsr x28, x28, #6
ldr x16, [x0, #1296]
movz x17, #1, lsl #0
and x16, x16, x17
str x16, [x0, #1512]
add x27, x0, #1296
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1368
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
subs x10, x10, x1
sbcs x11, x11, x2
sbcs x12, x12, x3
sbcs x13, x13, x4
sbcs x14, x14, x5
sbcs x15, x15, x6
sbcs x19, x19, x7
sbcs x20, x20, x8
sbcs x21, x21, x9
movz x17, #1, lsl #0
and x16, x1, x17
subs x16, x16, x17
csel x1, x1, x10, hs
csel x2, x2, x11, hs
csel x3, x3, x12, hs
csel x4, x4, x13, hs
csel x5, x5, x14, hs
csel x6, x6, x15, hs
csel x7, x7, x19, hs
csel x8, x8, x20, hs
csel x9, x9, x21, hs
extr x9, x9, x8, #63
extr x8, x8, x7, #63
extr x7, x7, x6, #63
extr x6, x6, x5, #63
extr x5, x5, x4, #63
extr x4, x4, x3, #63
extr x3, x3, x2, #63
extr x2, x2, x1, #63
lsl x1, x1, #1
add x27, x0, #1440
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
movz x16, #76, lsl #0
mov v30.d[0], x16
bl vg_p521_comb_point
add x27, x0, #936
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #288
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
movz x16, #0, lsl #0
movz x17, #1, lsl #0
str x17, [x0, #432]
str x16, [x0, #440]
str x16, [x0, #448]
str x16, [x0, #456]
str x16, [x0, #464]
str x16, [x0, #472]
str x16, [x0, #480]
str x16, [x0, #488]
str x16, [x0, #496]
movz x16, #0, lsl #0
movz x17, #1, lsl #0
str x17, [x0, #504]
str x16, [x0, #512]
str x16, [x0, #520]
str x16, [x0, #528]
str x16, [x0, #536]
str x16, [x0, #544]
str x16, [x0, #552]
str x16, [x0, #560]
str x16, [x0, #568]
add x27, x0, #432
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #1008
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #360
bl vg_p521_mul58
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
bl vg_p521_comb_point
ldr x10, [x0, #1520]
lsr x16, x10, #7
movz x17, #0, lsl #0
sub x17, x17, x16
eor x11, x10, x17
movz x17, #255, lsl #0
and x11, x11, x17
add x11, x11, #1
lsr x11, x11, #1
sub x11, x11, #1
lsr x16, x11, #63
movz x17, #0, lsl #0
sub x16, x17, x16
str x16, [x0, #1528]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
.L0b:
add x27, x0, #1440
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movz x17, #255, lsl #0
and x10, x1, x17
str x10, [x0, #1520]
extr x1, x2, x1, #7
extr x2, x3, x2, #7
extr x3, x4, x3, #7
extr x4, x5, x4, #7
extr x5, x6, x5, #7
extr x6, x7, x6, #7
extr x7, x8, x7, #7
extr x8, x9, x8, #7
lsr x9, x9, #7
add x27, x0, #1440
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
lsr x16, x10, #7
movz x17, #0, lsl #0
sub x17, x17, x16
eor x11, x10, x17
movz x17, #255, lsl #0
and x11, x11, x17
add x11, x11, #1
lsr x11, x11, #1
sub x11, x11, #1
umov x16, v30.d[0]
sub x17, x16, #2
lsr x17, x17, #63
add x16, x16, x17
movz x17, #76, lsl #0
sub x16, x17, x16
movz x17, #9216, lsl #0
mul x16, x16, x17
LA(x17)
add x16, x16, x17
movz x17, #1, lsl #0
dup v24.2d, x11
dup v20.2d, x17
movi v19.2d, #0
cmeq v18.2d, v19.2d, v24.2d
mov v19.16b, v20.16b
ldr q0, [x16, #0]
and v0.16b, v0.16b, v18.16b
ldr q1, [x16, #16]
and v1.16b, v1.16b, v18.16b
ldr q2, [x16, #32]
and v2.16b, v2.16b, v18.16b
ldr q3, [x16, #48]
and v3.16b, v3.16b, v18.16b
ldr q4, [x16, #64]
and v4.16b, v4.16b, v18.16b
ldr q5, [x16, #80]
and v5.16b, v5.16b, v18.16b
ldr q6, [x16, #96]
and v6.16b, v6.16b, v18.16b
ldr q7, [x16, #112]
and v7.16b, v7.16b, v18.16b
ldr q16, [x16, #128]
and v16.16b, v16.16b, v18.16b
add x16, x16, #144
mov v29.d[1], x16
add x27, x0, #432
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #936
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #576
bl vg_p521_mul58_select
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #1008
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #648
bl vg_p521_mul58_select
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #296]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #304]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #312]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #320]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #328]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #336]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #344]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #352]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #720
bl vg_p521_sqr58
add x27, x0, #720
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #296]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #304]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #312]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #320]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #328]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #336]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #344]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #352]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #792
bl vg_p521_mul58_select
add x27, x0, #720
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1080
bl vg_p521_mul58_select
add x27, x0, #720
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1296
bl vg_p521_mul58_select
add x27, x0, #792
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #504
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1368
bl vg_p521_mul58_select
add x27, x0, #792
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #720
bl vg_p521_mul58_select
add x27, x0, #792
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1080
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
lsl x10, x10, #1
lsl x11, x11, #1
lsl x12, x12, #1
lsl x13, x13, #1
lsl x14, x14, #1
lsl x15, x15, #1
lsl x19, x19, #1
lsl x20, x20, #1
lsl x21, x21, #1
movn x22, #15, lsl #0
movk x22, #8191, lsl #48
movn x23, #7, lsl #0
movk x23, #8191, lsl #48
sub x16, x22, x1
sub x16, x16, x10
str x16, [x0, #864]
sub x16, x23, x2
sub x16, x16, x11
str x16, [x0, #872]
sub x16, x23, x3
sub x16, x16, x12
str x16, [x0, #880]
sub x16, x23, x4
sub x16, x16, x13
str x16, [x0, #888]
sub x16, x23, x5
sub x16, x16, x14
str x16, [x0, #896]
sub x16, x23, x6
sub x16, x16, x15
str x16, [x0, #904]
sub x16, x23, x7
sub x16, x16, x19
str x16, [x0, #912]
sub x16, x23, x8
sub x16, x16, x20
str x16, [x0, #920]
sub x16, x23, x9
sub x16, x16, x21
str x16, [x0, #928]
add x27, x0, #648
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #360]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #368]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #376]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #384]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #392]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #400]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #408]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #416]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #424]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #1152
bl vg_p521_sqr58_add
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #15, lsl #0
movk x22, #8191, lsl #48
movn x23, #7, lsl #0
movk x23, #8191, lsl #48
sub x16, x22, x1
str x16, [x0, #864]
sub x16, x23, x2
str x16, [x0, #872]
sub x16, x23, x3
str x16, [x0, #880]
sub x16, x23, x4
str x16, [x0, #888]
sub x16, x23, x5
str x16, [x0, #896]
sub x16, x23, x6
str x16, [x0, #904]
sub x16, x23, x7
str x16, [x0, #912]
sub x16, x23, x8
str x16, [x0, #920]
sub x16, x23, x9
str x16, [x0, #928]
add x27, x0, #1080
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #1152]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #1160]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #1168]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #1176]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #1184]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #1192]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #1200]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #1208]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #1216]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #648
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #360]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #368]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #376]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #384]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #392]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #400]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #408]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #416]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #424]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #1224
bl vg_p521_mul58_add
ldr x16, [x0, #1528]
dup v18.2d, x16
add x16, x0, #288
add x17, x0, #1152
ldr q21, [x16, #0]
ldr q17, [x17, #0]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #0]
ldr q21, [x16, #16]
ldr q17, [x17, #16]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #16]
ldr q21, [x16, #32]
ldr q17, [x17, #32]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #32]
ldr q21, [x16, #48]
ldr q17, [x17, #48]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #48]
ldr q21, [x16, #64]
ldr q17, [x17, #64]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #64]
ldr q21, [x16, #80]
ldr q17, [x17, #80]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #80]
ldr q21, [x16, #96]
ldr q17, [x17, #96]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #96]
ldr q21, [x16, #112]
ldr q17, [x17, #112]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #112]
ldr q21, [x16, #128]
ldr q17, [x17, #128]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #128]
ldr q21, [x16, #144]
ldr q17, [x17, #144]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #144]
ldr q21, [x16, #160]
ldr q17, [x17, #160]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #160]
ldr q21, [x16, #176]
ldr q17, [x17, #176]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #176]
ldr q21, [x16, #192]
ldr q17, [x17, #192]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #192]
ldr q21, [x16, #208]
ldr q17, [x17, #208]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #208]
ldr q21, [x16, #224]
ldr q17, [x17, #224]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #224]
ldr q21, [x16, #240]
ldr q17, [x17, #240]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #240]
ldr q21, [x16, #256]
ldr q17, [x17, #256]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #256]
ldr q21, [x16, #272]
ldr q17, [x17, #272]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #272]
ldr x10, [x0, #1520]
lsr x16, x10, #7
movz x17, #0, lsl #0
sub x17, x17, x16
eor x11, x10, x17
movz x17, #255, lsl #0
and x11, x11, x17
add x11, x11, #1
lsr x11, x11, #1
sub x11, x11, #1
lsr x16, x11, #63
movz x17, #0, lsl #0
sub x16, x17, x16
str x16, [x0, #1528]
add x16, x0, #936
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
str q6, [x16, #96]
str q7, [x16, #112]
str q16, [x16, #128]
add x27, x0, #936
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #9
lsr x16, x16, #7
extr x1, x2, x1, #55
and x1, x1, x28
extr x2, x3, x2, #49
and x2, x2, x28
extr x3, x4, x3, #43
and x3, x3, x28
extr x4, x5, x4, #37
and x4, x4, x28
extr x5, x6, x5, #31
and x5, x5, x28
extr x6, x7, x6, #25
and x6, x6, x28
extr x7, x8, x7, #19
and x7, x7, x28
extr x8, x9, x8, #13
and x8, x8, x28
lsr x9, x9, #7
add x9, x9, x16
add x27, x0, #936
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #1008
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #9
lsr x16, x16, #7
extr x1, x2, x1, #55
and x1, x1, x28
extr x2, x3, x2, #49
and x2, x2, x28
extr x3, x4, x3, #43
and x3, x3, x28
extr x4, x5, x4, #37
and x4, x4, x28
extr x5, x6, x5, #31
and x5, x5, x28
extr x6, x7, x6, #25
and x6, x6, x28
extr x7, x8, x7, #19
and x7, x7, x28
extr x8, x9, x8, #13
and x8, x8, x28
lsr x9, x9, #7
add x9, x9, x16
add x27, x0, #1008
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
ldr x16, [x0, #1520]
lsr x16, x16, #7
movz x17, #1, lsl #0
sub x16, x17, x16
lsl x10, x16, #3
add x27, x0, #1008
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
movz x17, #8, lsl #0
subs x16, x10, x17
sub x16, x22, x1
csel x1, x1, x16, hs
sub x16, x23, x2
csel x2, x2, x16, hs
sub x16, x23, x3
csel x3, x3, x16, hs
sub x16, x23, x4
csel x4, x4, x16, hs
sub x16, x23, x5
csel x5, x5, x16, hs
sub x16, x23, x6
csel x6, x6, x16, hs
sub x16, x23, x7
csel x7, x7, x16, hs
sub x16, x23, x8
csel x8, x8, x16, hs
sub x16, x23, x9
csel x9, x9, x16, hs
add x27, x0, #1008
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, .L0b
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1008
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
ldr x16, [x0, #1512]
lsl x10, x16, #3
add x27, x0, #1008
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
movz x17, #8, lsl #0
subs x16, x10, x17
sub x16, x22, x1
csel x1, x1, x16, hs
sub x16, x23, x2
csel x2, x2, x16, hs
sub x16, x23, x3
csel x3, x3, x16, hs
sub x16, x23, x4
csel x4, x4, x16, hs
sub x16, x23, x5
csel x5, x5, x16, hs
sub x16, x23, x6
csel x6, x6, x16, hs
sub x16, x23, x7
csel x7, x7, x16, hs
sub x16, x23, x8
csel x8, x8, x16, hs
sub x16, x23, x9
csel x9, x9, x16, hs
add x27, x0, #1008
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #576
bl vg_p521_mul58
add x27, x0, #432
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #1008
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #648
bl vg_p521_mul58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #720
bl vg_p521_mul58
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1584
lsl x16, x1, #55
str x16, [x27, #0]
lsr x16, x1, #9
str x16, [x27, #8]
lsl x16, x3, #43
str x16, [x27, #16]
lsr x16, x3, #21
str x16, [x27, #24]
lsl x16, x5, #31
str x16, [x27, #32]
lsr x16, x5, #33
str x16, [x27, #40]
lsl x16, x7, #19
str x16, [x27, #48]
lsr x16, x7, #45
str x16, [x27, #56]
lsl x16, x9, #62
lsr x16, x16, #55
str x16, [x27, #64]
lsr x16, x9, #2
str x16, [x27, #72]
lsl x16, x2, #49
str x16, [x27, #80]
lsr x16, x2, #15
str x16, [x27, #88]
lsl x16, x4, #37
str x16, [x27, #96]
lsr x16, x4, #27
str x16, [x27, #104]
lsl x16, x6, #25
str x16, [x27, #112]
lsr x16, x6, #39
str x16, [x27, #120]
lsl x16, x8, #13
str x16, [x27, #128]
lsr x16, x8, #51
str x16, [x27, #136]
add x27, x0, #648
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1728
lsl x16, x1, #55
str x16, [x27, #0]
lsr x16, x1, #9
str x16, [x27, #8]
lsl x16, x3, #43
str x16, [x27, #16]
lsr x16, x3, #21
str x16, [x27, #24]
lsl x16, x5, #31
str x16, [x27, #32]
lsr x16, x5, #33
str x16, [x27, #40]
lsl x16, x7, #19
str x16, [x27, #48]
lsr x16, x7, #45
str x16, [x27, #56]
lsl x16, x9, #62
lsr x16, x16, #55
str x16, [x27, #64]
lsr x16, x9, #2
str x16, [x27, #72]
lsl x16, x2, #49
str x16, [x27, #80]
lsr x16, x2, #15
str x16, [x27, #88]
lsl x16, x4, #37
str x16, [x27, #96]
lsr x16, x4, #27
str x16, [x27, #104]
lsl x16, x6, #25
str x16, [x27, #112]
lsr x16, x6, #39
str x16, [x27, #120]
lsl x16, x8, #13
str x16, [x27, #128]
lsr x16, x8, #51
str x16, [x27, #136]
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1872
lsl x16, x1, #55
str x16, [x27, #0]
lsr x16, x1, #9
str x16, [x27, #8]
lsl x16, x3, #43
str x16, [x27, #16]
lsr x16, x3, #21
str x16, [x27, #24]
lsl x16, x5, #31
str x16, [x27, #32]
lsr x16, x5, #33
str x16, [x27, #40]
lsl x16, x7, #19
str x16, [x27, #48]
lsr x16, x7, #45
str x16, [x27, #56]
lsl x16, x9, #62
lsr x16, x16, #55
str x16, [x27, #64]
lsr x16, x9, #2
str x16, [x27, #72]
lsl x16, x2, #49
str x16, [x27, #80]
lsr x16, x2, #15
str x16, [x27, #88]
lsl x16, x4, #37
str x16, [x27, #96]
lsr x16, x4, #27
str x16, [x27, #104]
lsl x16, x6, #25
str x16, [x27, #112]
lsr x16, x6, #39
str x16, [x27, #120]
lsl x16, x8, #13
str x16, [x27, #128]
lsr x16, x8, #51
str x16, [x27, #136]
b goret
.globl cpoint
.p2align 4
cpoint:
movn x28, #0, lsl #0
lsr x28, x28, #6
movz x16, #75, lsl #0
mov v30.d[0], x16
bl vg_p521_comb_point
b goret
.globl cmadd
.p2align 4
cmadd:
movn x28, #0, lsl #0
lsr x28, x28, #6
LA(x16)
mov v29.d[1], x16
add x27, x0, #432
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #936
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #576
bl vg_p521_mul58_select
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #1008
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #648
bl vg_p521_mul58_select
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #296]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #304]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #312]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #320]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #328]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #336]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #344]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #352]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #720
bl vg_p521_sqr58
add x27, x0, #720
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #296]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #304]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #312]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #320]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #328]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #336]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #344]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #352]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #792
bl vg_p521_mul58_select
add x27, x0, #720
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1080
bl vg_p521_mul58_select
add x27, x0, #720
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1296
bl vg_p521_mul58_select
add x27, x0, #792
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #504
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1368
bl vg_p521_mul58_select
add x27, x0, #792
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #720
bl vg_p521_mul58_select
add x27, x0, #792
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1080
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
lsl x10, x10, #1
lsl x11, x11, #1
lsl x12, x12, #1
lsl x13, x13, #1
lsl x14, x14, #1
lsl x15, x15, #1
lsl x19, x19, #1
lsl x20, x20, #1
lsl x21, x21, #1
movn x22, #15, lsl #0
movk x22, #8191, lsl #48
movn x23, #7, lsl #0
movk x23, #8191, lsl #48
sub x16, x22, x1
sub x16, x16, x10
str x16, [x0, #864]
sub x16, x23, x2
sub x16, x16, x11
str x16, [x0, #872]
sub x16, x23, x3
sub x16, x16, x12
str x16, [x0, #880]
sub x16, x23, x4
sub x16, x16, x13
str x16, [x0, #888]
sub x16, x23, x5
sub x16, x16, x14
str x16, [x0, #896]
sub x16, x23, x6
sub x16, x16, x15
str x16, [x0, #904]
sub x16, x23, x7
sub x16, x16, x19
str x16, [x0, #912]
sub x16, x23, x8
sub x16, x16, x20
str x16, [x0, #920]
sub x16, x23, x9
sub x16, x16, x21
str x16, [x0, #928]
add x27, x0, #648
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #360]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #368]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #376]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #384]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #392]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #400]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #408]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #416]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #424]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #1152
bl vg_p521_sqr58_add
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #15, lsl #0
movk x22, #8191, lsl #48
movn x23, #7, lsl #0
movk x23, #8191, lsl #48
sub x16, x22, x1
str x16, [x0, #864]
sub x16, x23, x2
str x16, [x0, #872]
sub x16, x23, x3
str x16, [x0, #880]
sub x16, x23, x4
str x16, [x0, #888]
sub x16, x23, x5
str x16, [x0, #896]
sub x16, x23, x6
str x16, [x0, #904]
sub x16, x23, x7
str x16, [x0, #912]
sub x16, x23, x8
str x16, [x0, #920]
sub x16, x23, x9
str x16, [x0, #928]
add x27, x0, #1080
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #1152]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #1160]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #1168]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #1176]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #1184]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #1192]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #1200]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #1208]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #1216]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #648
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #360]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #368]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #376]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #384]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #392]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #400]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #408]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #416]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #424]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #1224
bl vg_p521_mul58_add
b goret
.globl ctake
.p2align 4
ctake:
movn x28, #0, lsl #0
lsr x28, x28, #6
ldr x16, [x0, #1528]
dup v18.2d, x16
add x16, x0, #288
add x17, x0, #1152
ldr q21, [x16, #0]
ldr q17, [x17, #0]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #0]
ldr q21, [x16, #16]
ldr q17, [x17, #16]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #16]
ldr q21, [x16, #32]
ldr q17, [x17, #32]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #32]
ldr q21, [x16, #48]
ldr q17, [x17, #48]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #48]
ldr q21, [x16, #64]
ldr q17, [x17, #64]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #64]
ldr q21, [x16, #80]
ldr q17, [x17, #80]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #80]
ldr q21, [x16, #96]
ldr q17, [x17, #96]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #96]
ldr q21, [x16, #112]
ldr q17, [x17, #112]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #112]
ldr q21, [x16, #128]
ldr q17, [x17, #128]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #128]
ldr q21, [x16, #144]
ldr q17, [x17, #144]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #144]
ldr q21, [x16, #160]
ldr q17, [x17, #160]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #160]
ldr q21, [x16, #176]
ldr q17, [x17, #176]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #176]
ldr q21, [x16, #192]
ldr q17, [x17, #192]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #192]
ldr q21, [x16, #208]
ldr q17, [x17, #208]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #208]
ldr q21, [x16, #224]
ldr q17, [x17, #224]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #224]
ldr q21, [x16, #240]
ldr q17, [x17, #240]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #240]
ldr q21, [x16, #256]
ldr q17, [x17, #256]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #256]
ldr q21, [x16, #272]
ldr q17, [x17, #272]
bif v21.16b, v17.16b, v18.16b
str q21, [x16, #272]
b goret
.p2align 4
vg_p521_comb_point:
add x27, x0, #1440
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movz x17, #255, lsl #0
and x10, x1, x17
str x10, [x0, #1520]
extr x1, x2, x1, #7
extr x2, x3, x2, #7
extr x3, x4, x3, #7
extr x4, x5, x4, #7
extr x5, x6, x5, #7
extr x6, x7, x6, #7
extr x7, x8, x7, #7
extr x8, x9, x8, #7
lsr x9, x9, #7
add x27, x0, #1440
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
lsr x16, x10, #7
movz x17, #0, lsl #0
sub x17, x17, x16
eor x11, x10, x17
movz x17, #255, lsl #0
and x11, x11, x17
add x11, x11, #1
lsr x11, x11, #1
sub x11, x11, #1
umov x16, v30.d[0]
sub x17, x16, #2
lsr x17, x17, #63
add x16, x16, x17
movz x17, #76, lsl #0
sub x16, x17, x16
movz x17, #9216, lsl #0
mul x16, x16, x17
LA(x17)
add x16, x16, x17
movz x17, #1, lsl #0
dup v24.2d, x11
dup v20.2d, x17
movi v19.2d, #0
cmeq v18.2d, v19.2d, v24.2d
mov v19.16b, v20.16b
ldr q0, [x16, #0]
and v0.16b, v0.16b, v18.16b
ldr q1, [x16, #16]
and v1.16b, v1.16b, v18.16b
ldr q2, [x16, #32]
and v2.16b, v2.16b, v18.16b
ldr q3, [x16, #48]
and v3.16b, v3.16b, v18.16b
ldr q4, [x16, #64]
and v4.16b, v4.16b, v18.16b
ldr q5, [x16, #80]
and v5.16b, v5.16b, v18.16b
ldr q6, [x16, #96]
and v6.16b, v6.16b, v18.16b
ldr q7, [x16, #112]
and v7.16b, v7.16b, v18.16b
ldr q16, [x16, #128]
and v16.16b, v16.16b, v18.16b
add x16, x16, #144
mov v29.d[1], x16
mov v29.d[0], x30
umov x30, v29.d[1]
movz x17, #7, lsl #0
.L1b:
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x30, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x30, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x30, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x30, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x30, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x30, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x30, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x30, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x30, #128]
bit v16.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x30, #144]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x30, #160]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x30, #176]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x30, #192]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x30, #208]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x30, #224]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x30, #240]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x30, #256]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x30, #272]
bit v16.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x30, #288]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x30, #304]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x30, #320]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x30, #336]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x30, #352]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x30, #368]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x30, #384]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x30, #400]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x30, #416]
bit v16.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x30, #432]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x30, #448]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x30, #464]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x30, #480]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x30, #496]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x30, #512]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x30, #528]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x30, #544]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x30, #560]
bit v16.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x30, #576]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x30, #592]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x30, #608]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x30, #624]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x30, #640]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x30, #656]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x30, #672]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x30, #688]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x30, #704]
bit v16.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x30, #720]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x30, #736]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x30, #752]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x30, #768]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x30, #784]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x30, #800]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x30, #816]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x30, #832]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x30, #848]
bit v16.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x30, #864]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x30, #880]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x30, #896]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x30, #912]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x30, #928]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x30, #944]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x30, #960]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x30, #976]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x30, #992]
bit v16.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x30, #1008]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x30, #1024]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x30, #1040]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x30, #1056]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x30, #1072]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x30, #1088]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x30, #1104]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x30, #1120]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x30, #1136]
bit v16.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x30, #1152]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x30, #1168]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x30, #1184]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x30, #1200]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x30, #1216]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x30, #1232]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x30, #1248]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x30, #1264]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x30, #1280]
bit v16.16b, v17.16b, v18.16b
add x30, x30, #1296
sub x17, x17, #1
cbnz x17, .L1b
umov x30, v29.d[0]
add x16, x0, #936
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
str q6, [x16, #96]
str q7, [x16, #112]
str q16, [x16, #128]
add x27, x0, #936
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #9
lsr x16, x16, #7
extr x1, x2, x1, #55
and x1, x1, x28
extr x2, x3, x2, #49
and x2, x2, x28
extr x3, x4, x3, #43
and x3, x3, x28
extr x4, x5, x4, #37
and x4, x4, x28
extr x5, x6, x5, #31
and x5, x5, x28
extr x6, x7, x6, #25
and x6, x6, x28
extr x7, x8, x7, #19
and x7, x7, x28
extr x8, x9, x8, #13
and x8, x8, x28
lsr x9, x9, #7
add x9, x9, x16
add x27, x0, #936
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #1008
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #9
lsr x16, x16, #7
extr x1, x2, x1, #55
and x1, x1, x28
extr x2, x3, x2, #49
and x2, x2, x28
extr x3, x4, x3, #43
and x3, x3, x28
extr x4, x5, x4, #37
and x4, x4, x28
extr x5, x6, x5, #31
and x5, x5, x28
extr x6, x7, x6, #25
and x6, x6, x28
extr x7, x8, x7, #19
and x7, x7, x28
extr x8, x9, x8, #13
and x8, x8, x28
lsr x9, x9, #7
add x9, x9, x16
add x27, x0, #1008
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
ldr x16, [x0, #1520]
lsr x16, x16, #7
movz x17, #1, lsl #0
sub x16, x17, x16
lsl x10, x16, #3
add x27, x0, #1008
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
movz x17, #8, lsl #0
subs x16, x10, x17
sub x16, x22, x1
csel x1, x1, x16, hs
sub x16, x23, x2
csel x2, x2, x16, hs
sub x16, x23, x3
csel x3, x3, x16, hs
sub x16, x23, x4
csel x4, x4, x16, hs
sub x16, x23, x5
csel x5, x5, x16, hs
sub x16, x23, x6
csel x6, x6, x16, hs
sub x16, x23, x7
csel x7, x7, x16, hs
sub x16, x23, x8
csel x8, x8, x16, hs
sub x16, x23, x9
csel x9, x9, x16, hs
add x27, x0, #1008
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
ret
.p2align 4
vg_p521_mul58:
mul x25, x1, x10
umulh x26, x1, x10
stp x25, x26, [x0, #0]
mul x16, x2, x11
umulh x17, x2, x11
stp x16, x17, [x0, #16]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x3, x12
umulh x17, x3, x12
stp x16, x17, [x0, #32]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x4, x13
umulh x17, x4, x13
stp x16, x17, [x0, #48]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x5, x14
umulh x17, x5, x14
stp x16, x17, [x0, #64]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x6, x15
umulh x17, x6, x15
stp x16, x17, [x0, #80]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x7, x19
umulh x17, x7, x19
stp x16, x17, [x0, #96]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x8, x20
umulh x17, x8, x20
stp x16, x17, [x0, #112]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x9, x21
umulh x17, x9, x21
stp x16, x17, [x0, #128]
adds x25, x25, x16
adc x26, x26, x17
adds x25, x25, x25
adc x26, x26, x26
ldp x16, x17, [x0, #0]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #144]
ldp x16, x17, [x0, #16]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #160]
ldp x16, x17, [x0, #32]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #176]
ldp x16, x17, [x0, #48]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #192]
ldp x16, x17, [x0, #64]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #208]
ldp x16, x17, [x0, #80]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #224]
ldp x16, x17, [x0, #96]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #240]
ldp x16, x17, [x0, #112]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #256]
ldp x16, x17, [x0, #128]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #272]
ldp x22, x23, [x0, #0]
add x16, x2, x9
add x17, x11, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x8
add x17, x12, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x7
add x17, x13, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x6
add x17, x14, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
ldp x16, x17, [x0, #144]
subs x22, x22, x16
sbc x23, x23, x17
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #0]
lsr x26, x23, #58
ldp x22, x23, [x0, #80]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x3, x9
add x17, x12, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x8
add x17, x13, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x7
add x17, x14, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x2
add x17, x10, x11
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #160]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #8]
lsr x26, x23, #58
ldp x22, x23, [x0, #16]
add x16, x4, x9
add x17, x13, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x8
add x17, x14, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x6, x7
add x17, x15, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x3
add x17, x10, x12
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #176]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #16]
lsr x26, x23, #58
ldp x22, x23, [x0, #96]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x5, x9
add x17, x14, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x6, x8
add x17, x15, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x4
add x17, x10, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x3
add x17, x11, x12
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #192]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #24]
lsr x26, x23, #58
ldp x22, x23, [x0, #32]
add x16, x6, x9
add x17, x15, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x7, x8
add x17, x19, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x5
add x17, x10, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x4
add x17, x11, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #208]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #32]
lsr x26, x23, #58
ldp x22, x23, [x0, #112]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x7, x9
add x17, x19, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x6
add x17, x10, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x5
add x17, x11, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x4
add x17, x12, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #224]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #40]
lsr x26, x23, #58
ldp x22, x23, [x0, #48]
add x16, x8, x9
add x17, x20, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x7
add x17, x10, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x6
add x17, x11, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x5
add x17, x12, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #240]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #48]
lsr x26, x23, #58
ldp x22, x23, [x0, #128]
extr x23, x23, x22, #63
lsl x22, x22, #1
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x8
add x17, x10, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x7
add x17, x11, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x6
add x17, x12, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x5
add x17, x13, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #256]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #56]
lsr x26, x23, #58
ldp x22, x23, [x0, #64]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x9
add x17, x10, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x8
add x17, x11, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x7
add x17, x12, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x6
add x17, x13, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #272]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #64]
lsr x26, x23, #58
ldp x16, x17, [x27, #0]
extr x26, x26, x25, #57
lsl x25, x25, #1
and x25, x25, x28
add x16, x16, x25
add x17, x17, x26
stp x16, x17, [x27, #0]
ret
.p2align 4
vg_p521_mul58_select:
mov v29.d[0], x30
umov x30, v29.d[1]
mul x25, x1, x10
cmeq v18.2d, v19.2d, v24.2d
umulh x26, x1, x10
stp x25, x26, [x0, #0]
add v19.2d, v19.2d, v20.2d
mul x16, x2, x11
umulh x17, x2, x11
ldr q17, [x30, #0]
stp x16, x17, [x0, #16]
adds x25, x25, x16
bit v0.16b, v17.16b, v18.16b
adc x26, x26, x17
mul x16, x3, x12
umulh x17, x3, x12
ldr q17, [x30, #16]
stp x16, x17, [x0, #32]
adds x25, x25, x16
bit v1.16b, v17.16b, v18.16b
adc x26, x26, x17
mul x16, x4, x13
ldr q17, [x30, #32]
umulh x17, x4, x13
stp x16, x17, [x0, #48]
adds x25, x25, x16
bit v2.16b, v17.16b, v18.16b
adc x26, x26, x17
mul x16, x5, x14
ldr q17, [x30, #48]
umulh x17, x5, x14
stp x16, x17, [x0, #64]
bit v3.16b, v17.16b, v18.16b
adds x25, x25, x16
adc x26, x26, x17
mul x16, x6, x15
ldr q17, [x30, #64]
umulh x17, x6, x15
stp x16, x17, [x0, #80]
bit v4.16b, v17.16b, v18.16b
adds x25, x25, x16
adc x26, x26, x17
ldr q17, [x30, #80]
mul x16, x7, x19
umulh x17, x7, x19
stp x16, x17, [x0, #96]
bit v5.16b, v17.16b, v18.16b
adds x25, x25, x16
adc x26, x26, x17
ldr q17, [x30, #96]
mul x16, x8, x20
umulh x17, x8, x20
bit v6.16b, v17.16b, v18.16b
stp x16, x17, [x0, #112]
adds x25, x25, x16
adc x26, x26, x17
ldr q17, [x30, #112]
mul x16, x9, x21
umulh x17, x9, x21
bit v7.16b, v17.16b, v18.16b
stp x16, x17, [x0, #128]
adds x25, x25, x16
ldr q17, [x30, #128]
adc x26, x26, x17
adds x25, x25, x25
adc x26, x26, x26
bit v16.16b, v17.16b, v18.16b
ldp x16, x17, [x0, #0]
subs x25, x25, x16
cmeq v18.2d, v19.2d, v24.2d
sbc x26, x26, x17
stp x25, x26, [x0, #144]
add v19.2d, v19.2d, v20.2d
ldp x16, x17, [x0, #16]
subs x25, x25, x16
sbc x26, x26, x17
ldr q17, [x30, #144]
stp x25, x26, [x0, #160]
ldp x16, x17, [x0, #32]
bit v0.16b, v17.16b, v18.16b
subs x25, x25, x16
sbc x26, x26, x17
ldr q17, [x30, #160]
stp x25, x26, [x0, #176]
ldp x16, x17, [x0, #48]
subs x25, x25, x16
bit v1.16b, v17.16b, v18.16b
sbc x26, x26, x17
stp x25, x26, [x0, #192]
ldr q17, [x30, #176]
ldp x16, x17, [x0, #64]
subs x25, x25, x16
bit v2.16b, v17.16b, v18.16b
sbc x26, x26, x17
stp x25, x26, [x0, #208]
ldp x16, x17, [x0, #80]
ldr q17, [x30, #192]
subs x25, x25, x16
sbc x26, x26, x17
bit v3.16b, v17.16b, v18.16b
stp x25, x26, [x0, #224]
ldp x16, x17, [x0, #96]
ldr q17, [x30, #208]
subs x25, x25, x16
sbc x26, x26, x17
bit v4.16b, v17.16b, v18.16b
stp x25, x26, [x0, #240]
ldp x16, x17, [x0, #112]
subs x25, x25, x16
ldr q17, [x30, #224]
sbc x26, x26, x17
stp x25, x26, [x0, #256]
bit v5.16b, v17.16b, v18.16b
ldp x16, x17, [x0, #128]
subs x25, x25, x16
ldr q17, [x30, #240]
sbc x26, x26, x17
stp x25, x26, [x0, #272]
ldp x22, x23, [x0, #0]
bit v6.16b, v17.16b, v18.16b
add x16, x2, x9
add x17, x11, x21
ldr q17, [x30, #256]
mul x24, x16, x17
umulh x17, x16, x17
bit v7.16b, v17.16b, v18.16b
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x8
ldr q17, [x30, #272]
add x17, x12, x20
mul x24, x16, x17
bit v16.16b, v17.16b, v18.16b
umulh x17, x16, x17
adds x22, x22, x24
cmeq v18.2d, v19.2d, v24.2d
adc x23, x23, x17
add x16, x4, x7
add x17, x13, x19
add v19.2d, v19.2d, v20.2d
mul x24, x16, x17
umulh x17, x16, x17
ldr q17, [x30, #288]
adds x22, x22, x24
adc x23, x23, x17
bit v0.16b, v17.16b, v18.16b
add x16, x5, x6
add x17, x14, x15
mul x24, x16, x17
ldr q17, [x30, #304]
umulh x17, x16, x17
adds x22, x22, x24
bit v1.16b, v17.16b, v18.16b
adc x23, x23, x17
extr x23, x23, x22, #63
ldr q17, [x30, #320]
lsl x22, x22, #1
ldp x16, x17, [x0, #144]
subs x22, x22, x16
bit v2.16b, v17.16b, v18.16b
sbc x23, x23, x17
and x16, x22, x28
ldr q17, [x30, #336]
extr x25, x23, x22, #58
str x16, [x27, #0]
bit v3.16b, v17.16b, v18.16b
lsr x26, x23, #58
ldp x22, x23, [x0, #80]
extr x23, x23, x22, #63
ldr q17, [x30, #352]
lsl x22, x22, #1
add x16, x3, x9
bit v4.16b, v17.16b, v18.16b
add x17, x12, x21
mul x24, x16, x17
ldr q17, [x30, #368]
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
bit v5.16b, v17.16b, v18.16b
add x16, x4, x8
add x17, x13, x20
ldr q17, [x30, #384]
mul x24, x16, x17
umulh x17, x16, x17
bit v6.16b, v17.16b, v18.16b
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x7
ldr q17, [x30, #400]
add x17, x14, x19
mul x24, x16, x17
bit v7.16b, v17.16b, v18.16b
umulh x17, x16, x17
adds x22, x22, x24
ldr q17, [x30, #416]
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
bit v16.16b, v17.16b, v18.16b
add x16, x1, x2
add x17, x10, x11
cmeq v18.2d, v19.2d, v24.2d
mul x24, x16, x17
umulh x17, x16, x17
add v19.2d, v19.2d, v20.2d
adds x22, x22, x24
adc x23, x23, x17
ldr q17, [x30, #432]
ldp x16, x17, [x0, #160]
subs x22, x22, x16
sbc x23, x23, x17
bit v0.16b, v17.16b, v18.16b
adds x22, x22, x25
adc x23, x23, x26
ldr q17, [x30, #448]
and x16, x22, x28
extr x25, x23, x22, #58
bit v1.16b, v17.16b, v18.16b
str x16, [x27, #8]
lsr x26, x23, #58
ldp x22, x23, [x0, #16]
ldr q17, [x30, #464]
add x16, x4, x9
add x17, x13, x21
bit v2.16b, v17.16b, v18.16b
mul x24, x16, x17
umulh x17, x16, x17
ldr q17, [x30, #480]
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x8
bit v3.16b, v17.16b, v18.16b
add x17, x14, x20
mul x24, x16, x17
ldr q17, [x30, #496]
umulh x17, x16, x17
adds x22, x22, x24
bit v4.16b, v17.16b, v18.16b
adc x23, x23, x17
add x16, x6, x7
add x17, x15, x19
ldr q17, [x30, #512]
mul x24, x16, x17
umulh x17, x16, x17
bit v5.16b, v17.16b, v18.16b
adds x22, x22, x24
adc x23, x23, x17
ldr q17, [x30, #528]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x3
bit v6.16b, v17.16b, v18.16b
add x17, x10, x12
mul x24, x16, x17
ldr q17, [x30, #544]
umulh x17, x16, x17
adds x22, x22, x24
bit v7.16b, v17.16b, v18.16b
adc x23, x23, x17
ldp x16, x17, [x0, #176]
subs x22, x22, x16
ldr q17, [x30, #560]
sbc x23, x23, x17
adds x22, x22, x25
bit v16.16b, v17.16b, v18.16b
adc x23, x23, x26
and x16, x22, x28
cmeq v18.2d, v19.2d, v24.2d
extr x25, x23, x22, #58
str x16, [x27, #16]
lsr x26, x23, #58
add v19.2d, v19.2d, v20.2d
ldp x22, x23, [x0, #96]
extr x23, x23, x22, #63
ldr q17, [x30, #576]
lsl x22, x22, #1
add x16, x5, x9
bit v0.16b, v17.16b, v18.16b
add x17, x14, x21
mul x24, x16, x17
umulh x17, x16, x17
ldr q17, [x30, #592]
adds x22, x22, x24
adc x23, x23, x17
bit v1.16b, v17.16b, v18.16b
add x16, x6, x8
add x17, x15, x20
ldr q17, [x30, #608]
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
bit v2.16b, v17.16b, v18.16b
adc x23, x23, x17
extr x23, x23, x22, #63
ldr q17, [x30, #624]
lsl x22, x22, #1
add x16, x1, x4
bit v3.16b, v17.16b, v18.16b
add x17, x10, x13
mul x24, x16, x17
umulh x17, x16, x17
ldr q17, [x30, #640]
adds x22, x22, x24
adc x23, x23, x17
bit v4.16b, v17.16b, v18.16b
add x16, x2, x3
add x17, x11, x12
ldr q17, [x30, #656]
mul x24, x16, x17
umulh x17, x16, x17
bit v5.16b, v17.16b, v18.16b
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #192]
ldr q17, [x30, #672]
subs x22, x22, x16
sbc x23, x23, x17
bit v6.16b, v17.16b, v18.16b
adds x22, x22, x25
adc x23, x23, x26
ldr q17, [x30, #688]
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #24]
bit v7.16b, v17.16b, v18.16b
lsr x26, x23, #58
ldp x22, x23, [x0, #32]
ldr q17, [x30, #704]
add x16, x6, x9
add x17, x15, x21
bit v16.16b, v17.16b, v18.16b
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
cmeq v18.2d, v19.2d, v24.2d
adc x23, x23, x17
add x16, x7, x8
add v19.2d, v19.2d, v20.2d
add x17, x19, x20
mul x24, x16, x17
ldr q17, [x30, #720]
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
bit v0.16b, v17.16b, v18.16b
extr x23, x23, x22, #63
lsl x22, x22, #1
ldr q17, [x30, #736]
add x16, x1, x5
add x17, x10, x14
bit v1.16b, v17.16b, v18.16b
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
ldr q17, [x30, #752]
adc x23, x23, x17
add x16, x2, x4
bit v2.16b, v17.16b, v18.16b
add x17, x11, x13
mul x24, x16, x17
ldr q17, [x30, #768]
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
bit v3.16b, v17.16b, v18.16b
ldp x16, x17, [x0, #208]
subs x22, x22, x16
ldr q17, [x30, #784]
sbc x23, x23, x17
adds x22, x22, x25
bit v4.16b, v17.16b, v18.16b
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
ldr q17, [x30, #800]
str x16, [x27, #32]
lsr x26, x23, #58
bit v5.16b, v17.16b, v18.16b
ldp x22, x23, [x0, #112]
extr x23, x23, x22, #63
ldr q17, [x30, #816]
lsl x22, x22, #1
add x16, x7, x9
add x17, x19, x21
bit v6.16b, v17.16b, v18.16b
mul x24, x16, x17
umulh x17, x16, x17
ldr q17, [x30, #832]
adds x22, x22, x24
adc x23, x23, x17
bit v7.16b, v17.16b, v18.16b
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x6
ldr q17, [x30, #848]
add x17, x10, x15
mul x24, x16, x17
bit v16.16b, v17.16b, v18.16b
umulh x17, x16, x17
adds x22, x22, x24
cmeq v18.2d, v19.2d, v24.2d
adc x23, x23, x17
add x16, x2, x5
add v19.2d, v19.2d, v20.2d
add x17, x11, x14
mul x24, x16, x17
umulh x17, x16, x17
ldr q17, [x30, #864]
adds x22, x22, x24
adc x23, x23, x17
bit v0.16b, v17.16b, v18.16b
add x16, x3, x4
add x17, x12, x13
ldr q17, [x30, #880]
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
bit v1.16b, v17.16b, v18.16b
adc x23, x23, x17
ldp x16, x17, [x0, #224]
ldr q17, [x30, #896]
subs x22, x22, x16
sbc x23, x23, x17
bit v2.16b, v17.16b, v18.16b
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
ldr q17, [x30, #912]
extr x25, x23, x22, #58
str x16, [x27, #40]
bit v3.16b, v17.16b, v18.16b
lsr x26, x23, #58
ldp x22, x23, [x0, #48]
ldr q17, [x30, #928]
add x16, x8, x9
add x17, x20, x21
mul x24, x16, x17
bit v4.16b, v17.16b, v18.16b
umulh x17, x16, x17
adds x22, x22, x24
ldr q17, [x30, #944]
adc x23, x23, x17
extr x23, x23, x22, #63
bit v5.16b, v17.16b, v18.16b
lsl x22, x22, #1
add x16, x1, x7
add x17, x10, x19
ldr q17, [x30, #960]
mul x24, x16, x17
umulh x17, x16, x17
bit v6.16b, v17.16b, v18.16b
adds x22, x22, x24
adc x23, x23, x17
ldr q17, [x30, #976]
add x16, x2, x6
add x17, x11, x15
mul x24, x16, x17
bit v7.16b, v17.16b, v18.16b
umulh x17, x16, x17
adds x22, x22, x24
ldr q17, [x30, #992]
adc x23, x23, x17
add x16, x3, x5
bit v16.16b, v17.16b, v18.16b
add x17, x12, x14
mul x24, x16, x17
umulh x17, x16, x17
cmeq v18.2d, v19.2d, v24.2d
adds x22, x22, x24
adc x23, x23, x17
add v19.2d, v19.2d, v20.2d
ldp x16, x17, [x0, #240]
subs x22, x22, x16
ldr q17, [x30, #1008]
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
bit v0.16b, v17.16b, v18.16b
and x16, x22, x28
extr x25, x23, x22, #58
ldr q17, [x30, #1024]
str x16, [x27, #48]
lsr x26, x23, #58
bit v1.16b, v17.16b, v18.16b
ldp x22, x23, [x0, #128]
extr x23, x23, x22, #63
lsl x22, x22, #1
ldr q17, [x30, #1040]
extr x23, x23, x22, #63
lsl x22, x22, #1
bit v2.16b, v17.16b, v18.16b
add x16, x1, x8
add x17, x10, x20
ldr q17, [x30, #1056]
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
bit v3.16b, v17.16b, v18.16b
adc x23, x23, x17
add x16, x2, x7
ldr q17, [x30, #1072]
add x17, x11, x19
mul x24, x16, x17
bit v4.16b, v17.16b, v18.16b
umulh x17, x16, x17
adds x22, x22, x24
ldr q17, [x30, #1088]
adc x23, x23, x17
add x16, x3, x6
add x17, x12, x15
bit v5.16b, v17.16b, v18.16b
mul x24, x16, x17
umulh x17, x16, x17
ldr q17, [x30, #1104]
adds x22, x22, x24
adc x23, x23, x17
bit v6.16b, v17.16b, v18.16b
add x16, x4, x5
add x17, x13, x14
mul x24, x16, x17
ldr q17, [x30, #1120]
umulh x17, x16, x17
adds x22, x22, x24
bit v7.16b, v17.16b, v18.16b
adc x23, x23, x17
ldp x16, x17, [x0, #256]
ldr q17, [x30, #1136]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
bit v16.16b, v17.16b, v18.16b
adc x23, x23, x26
and x16, x22, x28
cmeq v18.2d, v19.2d, v24.2d
extr x25, x23, x22, #58
str x16, [x27, #56]
add v19.2d, v19.2d, v20.2d
lsr x26, x23, #58
ldp x22, x23, [x0, #64]
extr x23, x23, x22, #63
ldr q17, [x30, #1152]
lsl x22, x22, #1
add x16, x1, x9
bit v0.16b, v17.16b, v18.16b
add x17, x10, x21
mul x24, x16, x17
ldr q17, [x30, #1168]
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
bit v1.16b, v17.16b, v18.16b
add x16, x2, x8
add x17, x11, x20
ldr q17, [x30, #1184]
mul x24, x16, x17
umulh x17, x16, x17
bit v2.16b, v17.16b, v18.16b
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x7
ldr q17, [x30, #1200]
add x17, x12, x19
mul x24, x16, x17
bit v3.16b, v17.16b, v18.16b
umulh x17, x16, x17
adds x22, x22, x24
ldr q17, [x30, #1216]
adc x23, x23, x17
add x16, x4, x6
add x17, x13, x15
bit v4.16b, v17.16b, v18.16b
mul x24, x16, x17
umulh x17, x16, x17
ldr q17, [x30, #1232]
adds x22, x22, x24
adc x23, x23, x17
bit v5.16b, v17.16b, v18.16b
ldp x16, x17, [x0, #272]
subs x22, x22, x16
sbc x23, x23, x17
ldr q17, [x30, #1248]
adds x22, x22, x25
adc x23, x23, x26
bit v6.16b, v17.16b, v18.16b
and x16, x22, x28
extr x25, x23, x22, #58
ldr q17, [x30, #1264]
str x16, [x27, #64]
lsr x26, x23, #58
ldp x16, x17, [x27, #0]
bit v7.16b, v17.16b, v18.16b
extr x26, x26, x25, #57
lsl x25, x25, #1
ldr q17, [x30, #1280]
and x25, x25, x28
add x16, x16, x25
bit v16.16b, v17.16b, v18.16b
add x17, x17, x26
stp x16, x17, [x27, #0]
add x30, x30, #1296
mov v29.d[1], x30
umov x30, v29.d[0]
ret
.p2align 4
vg_p521_sqr58:
add x10, x1, x1
add x11, x2, x2
add x12, x3, x3
add x13, x4, x4
add x14, x5, x5
add x15, x6, x6
add x19, x7, x7
add x20, x8, x8
add x21, x9, x9
mul x22, x11, x21
umulh x23, x11, x21
mul x24, x12, x20
umulh x17, x12, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x19
umulh x17, x13, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x15
umulh x17, x14, x15
adds x22, x22, x24
adc x23, x23, x17
mul x24, x1, x1
umulh x17, x1, x1
adds x22, x22, x24
adc x23, x23, x17
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #0]
lsr x26, x23, #58
mul x22, x10, x2
umulh x23, x10, x2
mul x24, x12, x21
umulh x17, x12, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x20
umulh x17, x13, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x19
umulh x17, x14, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x6
umulh x17, x15, x6
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #8]
lsr x26, x23, #58
mul x22, x10, x3
umulh x23, x10, x3
mul x24, x13, x21
umulh x17, x13, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x20
umulh x17, x14, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x19
umulh x17, x15, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x2, x2
umulh x17, x2, x2
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #16]
lsr x26, x23, #58
mul x22, x10, x4
umulh x23, x10, x4
mul x24, x11, x3
umulh x17, x11, x3
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x21
umulh x17, x14, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x20
umulh x17, x15, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x7
umulh x17, x19, x7
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #24]
lsr x26, x23, #58
mul x22, x10, x5
umulh x23, x10, x5
mul x24, x11, x4
umulh x17, x11, x4
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x21
umulh x17, x15, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x20
umulh x17, x19, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x3, x3
umulh x17, x3, x3
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #32]
lsr x26, x23, #58
mul x22, x10, x6
umulh x23, x10, x6
mul x24, x11, x5
umulh x17, x11, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x4
umulh x17, x12, x4
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x21
umulh x17, x19, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x20, x8
umulh x17, x20, x8
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #40]
lsr x26, x23, #58
mul x22, x10, x7
umulh x23, x10, x7
mul x24, x11, x6
umulh x17, x11, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x5
umulh x17, x12, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x20, x21
umulh x17, x20, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x4, x4
umulh x17, x4, x4
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #48]
lsr x26, x23, #58
mul x22, x10, x8
umulh x23, x10, x8
mul x24, x11, x7
umulh x17, x11, x7
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x6
umulh x17, x12, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x5
umulh x17, x13, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x21, x9
umulh x17, x21, x9
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #56]
lsr x26, x23, #58
mul x22, x10, x9
umulh x23, x10, x9
mul x24, x11, x8
umulh x17, x11, x8
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x7
umulh x17, x12, x7
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x6
umulh x17, x13, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x5, x5
umulh x17, x5, x5
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #64]
lsr x26, x23, #58
ldp x16, x17, [x27, #0]
extr x26, x26, x25, #57
lsl x25, x25, #1
and x25, x25, x28
add x16, x16, x25
add x17, x17, x26
stp x16, x17, [x27, #0]
ret
.p2align 4
vg_p521_sqr58_add:
add x10, x1, x1
add x11, x2, x2
add x12, x3, x3
add x13, x4, x4
add x14, x5, x5
add x15, x6, x6
add x19, x7, x7
add x20, x8, x8
add x21, x9, x9
mul x22, x11, x21
umulh x23, x11, x21
mul x24, x12, x20
umulh x17, x12, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x19
umulh x17, x13, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x15
umulh x17, x14, x15
adds x22, x22, x24
adc x23, x23, x17
mul x24, x1, x1
umulh x17, x1, x1
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #864]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #0]
lsr x26, x23, #58
mul x22, x10, x2
umulh x23, x10, x2
mul x24, x12, x21
umulh x17, x12, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x20
umulh x17, x13, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x19
umulh x17, x14, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x6
umulh x17, x15, x6
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #872]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #8]
lsr x26, x23, #58
mul x22, x10, x3
umulh x23, x10, x3
mul x24, x13, x21
umulh x17, x13, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x20
umulh x17, x14, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x19
umulh x17, x15, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x2, x2
umulh x17, x2, x2
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #880]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #16]
lsr x26, x23, #58
mul x22, x10, x4
umulh x23, x10, x4
mul x24, x11, x3
umulh x17, x11, x3
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x21
umulh x17, x14, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x20
umulh x17, x15, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x7
umulh x17, x19, x7
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #888]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #24]
lsr x26, x23, #58
mul x22, x10, x5
umulh x23, x10, x5
mul x24, x11, x4
umulh x17, x11, x4
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x21
umulh x17, x15, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x20
umulh x17, x19, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x3, x3
umulh x17, x3, x3
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #896]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #32]
lsr x26, x23, #58
mul x22, x10, x6
umulh x23, x10, x6
mul x24, x11, x5
umulh x17, x11, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x4
umulh x17, x12, x4
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x21
umulh x17, x19, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x20, x8
umulh x17, x20, x8
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #904]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #40]
lsr x26, x23, #58
mul x22, x10, x7
umulh x23, x10, x7
mul x24, x11, x6
umulh x17, x11, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x5
umulh x17, x12, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x20, x21
umulh x17, x20, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x4, x4
umulh x17, x4, x4
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #912]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #48]
lsr x26, x23, #58
mul x22, x10, x8
umulh x23, x10, x8
mul x24, x11, x7
umulh x17, x11, x7
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x6
umulh x17, x12, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x5
umulh x17, x13, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x21, x9
umulh x17, x21, x9
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #920]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #56]
lsr x26, x23, #58
mul x22, x10, x9
umulh x23, x10, x9
mul x24, x11, x8
umulh x17, x11, x8
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x7
umulh x17, x12, x7
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x6
umulh x17, x13, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x5, x5
umulh x17, x5, x5
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #928]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #64]
lsr x26, x23, #58
ldp x16, x17, [x27, #0]
extr x26, x26, x25, #57
lsl x25, x25, #1
and x25, x25, x28
add x16, x16, x25
add x17, x17, x26
stp x16, x17, [x27, #0]
ret
.p2align 4
vg_p521_mul58_add:
mul x25, x1, x10
umulh x26, x1, x10
stp x25, x26, [x0, #0]
mul x16, x2, x11
umulh x17, x2, x11
stp x16, x17, [x0, #16]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x3, x12
umulh x17, x3, x12
stp x16, x17, [x0, #32]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x4, x13
umulh x17, x4, x13
stp x16, x17, [x0, #48]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x5, x14
umulh x17, x5, x14
stp x16, x17, [x0, #64]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x6, x15
umulh x17, x6, x15
stp x16, x17, [x0, #80]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x7, x19
umulh x17, x7, x19
stp x16, x17, [x0, #96]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x8, x20
umulh x17, x8, x20
stp x16, x17, [x0, #112]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x9, x21
umulh x17, x9, x21
stp x16, x17, [x0, #128]
adds x25, x25, x16
adc x26, x26, x17
adds x25, x25, x25
adc x26, x26, x26
ldp x16, x17, [x0, #0]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #144]
ldp x16, x17, [x0, #16]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #160]
ldp x16, x17, [x0, #32]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #176]
ldp x16, x17, [x0, #48]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #192]
ldp x16, x17, [x0, #64]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #208]
ldp x16, x17, [x0, #80]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #224]
ldp x16, x17, [x0, #96]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #240]
ldp x16, x17, [x0, #112]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #256]
ldp x16, x17, [x0, #128]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #272]
ldp x22, x23, [x0, #0]
add x16, x2, x9
add x17, x11, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x8
add x17, x12, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x7
add x17, x13, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x6
add x17, x14, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
ldp x16, x17, [x0, #144]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #864]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #0]
lsr x26, x23, #58
ldp x22, x23, [x0, #80]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x3, x9
add x17, x12, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x8
add x17, x13, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x7
add x17, x14, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x2
add x17, x10, x11
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #160]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #872]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #8]
lsr x26, x23, #58
ldp x22, x23, [x0, #16]
add x16, x4, x9
add x17, x13, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x8
add x17, x14, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x6, x7
add x17, x15, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x3
add x17, x10, x12
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #176]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #880]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #16]
lsr x26, x23, #58
ldp x22, x23, [x0, #96]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x5, x9
add x17, x14, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x6, x8
add x17, x15, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x4
add x17, x10, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x3
add x17, x11, x12
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #192]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #888]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #24]
lsr x26, x23, #58
ldp x22, x23, [x0, #32]
add x16, x6, x9
add x17, x15, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x7, x8
add x17, x19, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x5
add x17, x10, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x4
add x17, x11, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #208]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #896]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #32]
lsr x26, x23, #58
ldp x22, x23, [x0, #112]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x7, x9
add x17, x19, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x6
add x17, x10, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x5
add x17, x11, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x4
add x17, x12, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #224]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #904]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #40]
lsr x26, x23, #58
ldp x22, x23, [x0, #48]
add x16, x8, x9
add x17, x20, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x7
add x17, x10, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x6
add x17, x11, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x5
add x17, x12, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #240]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #912]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #48]
lsr x26, x23, #58
ldp x22, x23, [x0, #128]
extr x23, x23, x22, #63
lsl x22, x22, #1
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x8
add x17, x10, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x7
add x17, x11, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x6
add x17, x12, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x5
add x17, x13, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #256]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #920]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #56]
lsr x26, x23, #58
ldp x22, x23, [x0, #64]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x9
add x17, x10, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x8
add x17, x11, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x7
add x17, x12, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x6
add x17, x13, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #272]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #928]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, x28
extr x25, x23, x22, #58
str x16, [x27, #64]
lsr x26, x23, #58
ldp x16, x17, [x27, #0]
extr x26, x26, x25, #57
lsl x25, x25, #1
and x25, x25, x28
add x16, x16, x25
add x17, x17, x26
stp x16, x17, [x27, #0]
ret
.globl go
.globl _go
.p2align 4
_go:
go: stp x29,x30,[sp,#-112]!
 stp x19,x20,[sp,#16]
 stp x21,x22,[sp,#32]
 stp x23,x24,[sp,#48]
 stp x25,x26,[sp,#64]
 stp x27,x28,[sp,#80]
 mov x9,x0
 mov x0,x1
 cmp x9,#1
 b.lo cmult
 b.eq cpoint
 cmp x9,#3
 b.lo cmadd
 b ctake
goret: ldp x19,x20,[sp,#16]
 ldp x21,x22,[sp,#32]
 ldp x23,x24,[sp,#48]
 ldp x25,x26,[sp,#64]
 ldp x27,x28,[sp,#80]
 ldp x29,x30,[sp],#112
 ret
