#ifdef __APPLE__
#define N(x) _##x
#define ADR(r) adrp r, _VG_P384_COMB@PAGE %% add r, r, _VG_P384_COMB@PAGEOFF
#else
#define N(x) x
#define ADR(r) adrp r, VG_P384_COMB ; add r, r, :lo12:VG_P384_COMB
#endif
.text
.p2align 4
.global N(comb)
N(comb):
mov v27.d[0], x30
movz x7, #0, lsl #0
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #528
ldp x1, x2, [x26, #0]
ldp x8, x9, [x26, #16]
ldp x10, x16, [x26, #32]
subs x14, x1, x17
sbcs x15, x2, x22
sbcs x21, x8, x23
sbcs x4, x9, x11
sbcs x5, x10, x12
sbcs x6, x16, x13
movz x3, #1, lsl #0
and x2, x17, x3
sub x3, x3, x2
str x3, [x0, #784]
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x14, x17, hs
csel x22, x15, x22, hs
csel x23, x21, x23, hs
csel x11, x4, x11, hs
csel x12, x5, x12, hs
csel x13, x6, x13, hs
extr x24, x7, x13, #63
extr x16, x13, x12, #63
extr x10, x12, x11, #63
extr x9, x11, x23, #63
extr x8, x23, x22, #63
extr x2, x22, x17, #63
lsl x1, x17, #1
add x28, x0, #672
stp x1, x2, [x28, #0]
stp x8, x9, [x28, #16]
stp x10, x16, [x28, #32]
str x24, [x0, #720]
movz x16, #56, lsl #0
mov v30.d[0], x16
bl N(vg_p384_comb_point)
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #0
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #48
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
movz x1, #1, lsl #0
movz x2, #0, lsl #0
add x28, x0, #96
stp x1, x2, [x28, #0]
stp x2, x2, [x28, #16]
stp x2, x2, [x28, #32]
stp x1, x2, [x28, #48]
stp x2, x2, [x28, #64]
stp x2, x2, [x28, #80]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
bl N(vg_p384_comb_point)
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
1:
add x26, x0, #672
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
ldr x6, [x0, #720]
movz x2, #255, lsl #0
and x3, x17, x2
str x3, [x0, #768]
extr x17, x22, x17, #7
extr x22, x23, x22, #7
extr x23, x11, x23, #7
extr x11, x12, x11, #7
extr x12, x13, x12, #7
extr x13, x6, x13, #7
lsr x6, x6, #7
str x6, [x0, #720]
add x28, x0, #672
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
umov x16, v30.d[0]
sub x2, x16, #2
lsr x2, x2, #63
add x16, x16, x2
movz x2, #56, lsl #0
sub x16, x2, x16
movz x2, #6144, lsl #0
mul x16, x16, x2
ADR(x2)
add x16, x16, x2
movz x2, #1, lsl #0
dup v24.2d, x1
dup v20.2d, x2
movi v19.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #96]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #144]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #160]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #176]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #192]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #208]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #224]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #240]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #256]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #272]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #288]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #304]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #320]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #336]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #352]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #368]
bit v5.16b, v17.16b, v18.16b
add x16, x16, #384
mov v29.d[1], x16
add x28, x0, #576
add x26, x0, #480
add x27, x0, #96
bl N(vg_p384_plain_mul_select)
add x28, x0, #624
add x26, x0, #528
add x27, x0, #144
bl N(vg_p384_plain_mul_select)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sub)
add x28, x0, #624
add x26, x0, #48
add x27, x0, #624
bl N(vg_p384_plain_sub)
add x28, x0, #288
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sqr)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #240
add x26, x0, #0
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #288
add x26, x0, #96
add x27, x0, #288
bl N(vg_p384_plain_mul_select)
add x28, x0, #336
add x26, x0, #144
add x27, x0, #576
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #192
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_sqr_add)
add x28, x0, #192
add x26, x0, #192
add x27, x0, #576
bl N(vg_p384_plain_add)
add x28, x0, #240
add x26, x0, #192
add x27, x0, #240
bl N(vg_p384_plain_add)
add x28, x0, #384
add x26, x0, #48
add x27, x0, #576
bl N(vg_p384_plain_mul_wide)
add x28, x0, #240
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_mul_add)
ldr x2, [x0, #776]
dup v18.2d, x2
add x1, x0, #192
ldr q21, [x0, #0]
ldr q17, [x1, #0]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #0]
ldr q21, [x0, #16]
ldr q17, [x1, #16]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #16]
ldr q21, [x0, #32]
ldr q17, [x1, #32]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #32]
ldr q21, [x0, #48]
ldr q17, [x1, #48]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #48]
ldr q21, [x0, #64]
ldr q17, [x1, #64]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #64]
ldr q21, [x0, #80]
ldr q17, [x1, #80]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #80]
ldr q21, [x0, #96]
ldr q17, [x1, #96]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #96]
ldr q21, [x0, #112]
ldr q17, [x1, #112]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #112]
ldr q21, [x0, #128]
ldr q17, [x1, #128]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #128]
ldr q21, [x0, #144]
ldr q17, [x1, #144]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #144]
ldr q21, [x0, #160]
ldr q17, [x1, #160]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #160]
ldr q21, [x0, #176]
ldr q17, [x1, #176]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #176]
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
ldr x3, [x0, #768]
lsr x3, x3, #7
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 1b
add x26, x0, #48
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ldr x3, [x0, #784]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x28, x0, #0
add x26, x0, #0
add x27, x0, #144
bl N(vg_p384_plain_mul)
add x28, x0, #48
add x26, x0, #528
add x27, x0, #96
bl N(vg_p384_plain_mul)
add x28, x0, #96
add x26, x0, #96
add x27, x0, #144
bl N(vg_p384_plain_mul)
umov x30, v27.d[0]
ret
.p2align 4
.global N(comb0)
N(comb0):
mov v27.d[0], x30
movz x7, #0, lsl #0
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #528
ldp x1, x2, [x26, #0]
ldp x8, x9, [x26, #16]
ldp x10, x16, [x26, #32]
subs x14, x1, x17
sbcs x15, x2, x22
sbcs x21, x8, x23
sbcs x4, x9, x11
sbcs x5, x10, x12
sbcs x6, x16, x13
movz x3, #1, lsl #0
and x2, x17, x3
sub x3, x3, x2
str x3, [x0, #784]
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x14, x17, hs
csel x22, x15, x22, hs
csel x23, x21, x23, hs
csel x11, x4, x11, hs
csel x12, x5, x12, hs
csel x13, x6, x13, hs
extr x24, x7, x13, #63
extr x16, x13, x12, #63
extr x10, x12, x11, #63
extr x9, x11, x23, #63
extr x8, x23, x22, #63
extr x2, x22, x17, #63
lsl x1, x17, #1
add x28, x0, #672
stp x1, x2, [x28, #0]
stp x8, x9, [x28, #16]
stp x10, x16, [x28, #32]
str x24, [x0, #720]
movz x16, #56, lsl #0
mov v30.d[0], x16
bl N(vg_p384_comb_point)
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #0
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #48
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
movz x1, #1, lsl #0
movz x2, #0, lsl #0
add x28, x0, #96
stp x1, x2, [x28, #0]
stp x2, x2, [x28, #16]
stp x2, x2, [x28, #32]
stp x1, x2, [x28, #48]
stp x2, x2, [x28, #64]
stp x2, x2, [x28, #80]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
bl N(vg_p384_comb_point)
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
2:
add x26, x0, #672
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
ldr x6, [x0, #720]
movz x2, #255, lsl #0
and x3, x17, x2
str x3, [x0, #768]
extr x17, x22, x17, #7
extr x22, x23, x22, #7
extr x23, x11, x23, #7
extr x11, x12, x11, #7
extr x12, x13, x12, #7
extr x13, x6, x13, #7
lsr x6, x6, #7
str x6, [x0, #720]
add x28, x0, #672
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
umov x16, v30.d[0]
sub x2, x16, #2
lsr x2, x2, #63
add x16, x16, x2
movz x2, #56, lsl #0
sub x16, x2, x16
movz x2, #6144, lsl #0
mul x16, x16, x2
ADR(x2)
add x16, x16, x2
movz x2, #1, lsl #0
dup v24.2d, x1
dup v20.2d, x2
movi v19.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #96]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #144]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #160]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #176]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #192]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #208]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #224]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #240]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #256]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #272]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #288]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #304]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #320]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #336]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #352]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #368]
bit v5.16b, v17.16b, v18.16b
add x16, x16, #384
mov v29.d[1], x16
add x28, x0, #576
add x26, x0, #480
add x27, x0, #96
bl N(vg_p384_plain_mul_select)
add x28, x0, #624
add x26, x0, #528
add x27, x0, #144
bl N(vg_p384_plain_mul_select)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sub)
add x28, x0, #624
add x26, x0, #48
add x27, x0, #624
bl N(vg_p384_plain_sub)
add x28, x0, #288
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sqr)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #240
add x26, x0, #0
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #192
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_sqr_add)
add x28, x0, #192
add x26, x0, #192
add x27, x0, #576
bl N(vg_p384_plain_add)
add x28, x0, #240
add x26, x0, #192
add x27, x0, #240
bl N(vg_p384_plain_add)
add x28, x0, #288
add x26, x0, #96
add x27, x0, #288
bl N(vg_p384_plain_mul_select)
add x28, x0, #336
add x26, x0, #144
add x27, x0, #576
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #384
add x26, x0, #48
add x27, x0, #576
bl N(vg_p384_plain_mul_wide)
add x28, x0, #240
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_mul_add)
ldr x2, [x0, #776]
dup v18.2d, x2
add x1, x0, #192
ldr q21, [x0, #0]
ldr q17, [x1, #0]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #0]
ldr q21, [x0, #16]
ldr q17, [x1, #16]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #16]
ldr q21, [x0, #32]
ldr q17, [x1, #32]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #32]
ldr q21, [x0, #48]
ldr q17, [x1, #48]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #48]
ldr q21, [x0, #64]
ldr q17, [x1, #64]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #64]
ldr q21, [x0, #80]
ldr q17, [x1, #80]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #80]
ldr q21, [x0, #96]
ldr q17, [x1, #96]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #96]
ldr q21, [x0, #112]
ldr q17, [x1, #112]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #112]
ldr q21, [x0, #128]
ldr q17, [x1, #128]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #128]
ldr q21, [x0, #144]
ldr q17, [x1, #144]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #144]
ldr q21, [x0, #160]
ldr q17, [x1, #160]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #160]
ldr q21, [x0, #176]
ldr q17, [x1, #176]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #176]
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
ldr x3, [x0, #768]
lsr x3, x3, #7
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 2b
add x26, x0, #48
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ldr x3, [x0, #784]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x28, x0, #0
add x26, x0, #0
add x27, x0, #144
bl N(vg_p384_plain_mul)
add x28, x0, #48
add x26, x0, #528
add x27, x0, #96
bl N(vg_p384_plain_mul)
add x28, x0, #96
add x26, x0, #96
add x27, x0, #144
bl N(vg_p384_plain_mul)
umov x30, v27.d[0]
ret
.p2align 4
.global N(comb1)
N(comb1):
mov v27.d[0], x30
movz x7, #0, lsl #0
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #528
ldp x1, x2, [x26, #0]
ldp x8, x9, [x26, #16]
ldp x10, x16, [x26, #32]
subs x14, x1, x17
sbcs x15, x2, x22
sbcs x21, x8, x23
sbcs x4, x9, x11
sbcs x5, x10, x12
sbcs x6, x16, x13
movz x3, #1, lsl #0
and x2, x17, x3
sub x3, x3, x2
str x3, [x0, #784]
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x14, x17, hs
csel x22, x15, x22, hs
csel x23, x21, x23, hs
csel x11, x4, x11, hs
csel x12, x5, x12, hs
csel x13, x6, x13, hs
extr x24, x7, x13, #63
extr x16, x13, x12, #63
extr x10, x12, x11, #63
extr x9, x11, x23, #63
extr x8, x23, x22, #63
extr x2, x22, x17, #63
lsl x1, x17, #1
add x28, x0, #672
stp x1, x2, [x28, #0]
stp x8, x9, [x28, #16]
stp x10, x16, [x28, #32]
str x24, [x0, #720]
movz x16, #56, lsl #0
mov v30.d[0], x16
bl N(vg_p384_comb_point)
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #0
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #48
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
movz x1, #1, lsl #0
movz x2, #0, lsl #0
add x28, x0, #96
stp x1, x2, [x28, #0]
stp x2, x2, [x28, #16]
stp x2, x2, [x28, #32]
stp x1, x2, [x28, #48]
stp x2, x2, [x28, #64]
stp x2, x2, [x28, #80]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
bl N(vg_p384_comb_point)
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
3:
add x26, x0, #672
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
ldr x6, [x0, #720]
movz x2, #255, lsl #0
and x3, x17, x2
str x3, [x0, #768]
extr x17, x22, x17, #7
extr x22, x23, x22, #7
extr x23, x11, x23, #7
extr x11, x12, x11, #7
extr x12, x13, x12, #7
extr x13, x6, x13, #7
lsr x6, x6, #7
str x6, [x0, #720]
add x28, x0, #672
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
umov x16, v30.d[0]
sub x2, x16, #2
lsr x2, x2, #63
add x16, x16, x2
movz x2, #56, lsl #0
sub x16, x2, x16
movz x2, #6144, lsl #0
mul x16, x16, x2
ADR(x2)
add x16, x16, x2
movz x2, #1, lsl #0
dup v24.2d, x1
dup v20.2d, x2
movi v19.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #96]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #144]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #160]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #176]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #192]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #208]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #224]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #240]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #256]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #272]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #288]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #304]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #320]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #336]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #352]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #368]
bit v5.16b, v17.16b, v18.16b
add x16, x16, #384
mov v29.d[1], x16
add x28, x0, #576
add x26, x0, #480
add x27, x0, #96
bl N(vg_p384_plain_mul_select)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sub)
add x28, x0, #288
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sqr)
add x28, x0, #624
add x26, x0, #528
add x27, x0, #144
bl N(vg_p384_plain_mul_select)
add x28, x0, #624
add x26, x0, #48
add x27, x0, #624
bl N(vg_p384_plain_sub)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #240
add x26, x0, #0
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #192
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_sqr_add)
add x28, x0, #192
add x26, x0, #192
add x27, x0, #576
bl N(vg_p384_plain_add)
add x28, x0, #240
add x26, x0, #192
add x27, x0, #240
bl N(vg_p384_plain_add)
add x28, x0, #384
add x26, x0, #48
add x27, x0, #576
bl N(vg_p384_plain_mul_wide)
add x28, x0, #240
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_mul_add)
add x28, x0, #288
add x26, x0, #96
add x27, x0, #288
bl N(vg_p384_plain_mul_select)
add x28, x0, #336
add x26, x0, #144
add x27, x0, #576
bl N(vg_p384_plain_mul_neg_select)
ldr x2, [x0, #776]
dup v18.2d, x2
add x1, x0, #192
ldr q21, [x0, #0]
ldr q17, [x1, #0]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #0]
ldr q21, [x0, #16]
ldr q17, [x1, #16]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #16]
ldr q21, [x0, #32]
ldr q17, [x1, #32]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #32]
ldr q21, [x0, #48]
ldr q17, [x1, #48]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #48]
ldr q21, [x0, #64]
ldr q17, [x1, #64]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #64]
ldr q21, [x0, #80]
ldr q17, [x1, #80]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #80]
ldr q21, [x0, #96]
ldr q17, [x1, #96]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #96]
ldr q21, [x0, #112]
ldr q17, [x1, #112]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #112]
ldr q21, [x0, #128]
ldr q17, [x1, #128]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #128]
ldr q21, [x0, #144]
ldr q17, [x1, #144]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #144]
ldr q21, [x0, #160]
ldr q17, [x1, #160]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #160]
ldr q21, [x0, #176]
ldr q17, [x1, #176]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #176]
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
ldr x3, [x0, #768]
lsr x3, x3, #7
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 3b
add x26, x0, #48
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ldr x3, [x0, #784]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x28, x0, #0
add x26, x0, #0
add x27, x0, #144
bl N(vg_p384_plain_mul)
add x28, x0, #48
add x26, x0, #528
add x27, x0, #96
bl N(vg_p384_plain_mul)
add x28, x0, #96
add x26, x0, #96
add x27, x0, #144
bl N(vg_p384_plain_mul)
umov x30, v27.d[0]
ret
.p2align 4
.global N(comb2)
N(comb2):
mov v27.d[0], x30
movz x7, #0, lsl #0
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #528
ldp x1, x2, [x26, #0]
ldp x8, x9, [x26, #16]
ldp x10, x16, [x26, #32]
subs x14, x1, x17
sbcs x15, x2, x22
sbcs x21, x8, x23
sbcs x4, x9, x11
sbcs x5, x10, x12
sbcs x6, x16, x13
movz x3, #1, lsl #0
and x2, x17, x3
sub x3, x3, x2
str x3, [x0, #784]
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x14, x17, hs
csel x22, x15, x22, hs
csel x23, x21, x23, hs
csel x11, x4, x11, hs
csel x12, x5, x12, hs
csel x13, x6, x13, hs
extr x24, x7, x13, #63
extr x16, x13, x12, #63
extr x10, x12, x11, #63
extr x9, x11, x23, #63
extr x8, x23, x22, #63
extr x2, x22, x17, #63
lsl x1, x17, #1
add x28, x0, #672
stp x1, x2, [x28, #0]
stp x8, x9, [x28, #16]
stp x10, x16, [x28, #32]
str x24, [x0, #720]
movz x16, #56, lsl #0
mov v30.d[0], x16
bl N(vg_p384_comb_point)
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #0
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #48
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
movz x1, #1, lsl #0
movz x2, #0, lsl #0
add x28, x0, #96
stp x1, x2, [x28, #0]
stp x2, x2, [x28, #16]
stp x2, x2, [x28, #32]
stp x1, x2, [x28, #48]
stp x2, x2, [x28, #64]
stp x2, x2, [x28, #80]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
bl N(vg_p384_comb_point)
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
4:
add x26, x0, #672
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
ldr x6, [x0, #720]
movz x2, #255, lsl #0
and x3, x17, x2
str x3, [x0, #768]
extr x17, x22, x17, #7
extr x22, x23, x22, #7
extr x23, x11, x23, #7
extr x11, x12, x11, #7
extr x12, x13, x12, #7
extr x13, x6, x13, #7
lsr x6, x6, #7
str x6, [x0, #720]
add x28, x0, #672
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
umov x16, v30.d[0]
sub x2, x16, #2
lsr x2, x2, #63
add x16, x16, x2
movz x2, #56, lsl #0
sub x16, x2, x16
movz x2, #6144, lsl #0
mul x16, x16, x2
ADR(x2)
add x16, x16, x2
movz x2, #1, lsl #0
dup v24.2d, x1
dup v20.2d, x2
movi v19.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #96]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #144]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #160]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #176]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #192]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #208]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #224]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #240]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #256]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #272]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #288]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #304]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #320]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #336]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #352]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #368]
bit v5.16b, v17.16b, v18.16b
add x16, x16, #384
mov v29.d[1], x16
add x28, x0, #576
add x26, x0, #480
add x27, x0, #96
bl N(vg_p384_plain_mul_select)
add x28, x0, #624
add x26, x0, #528
add x27, x0, #144
bl N(vg_p384_plain_mul_select)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sub)
add x28, x0, #624
add x26, x0, #48
add x27, x0, #624
bl N(vg_p384_plain_sub)
add x28, x0, #288
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sqr)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #240
add x26, x0, #0
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #192
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_sqr_add)
add x28, x0, #192
add x26, x0, #192
add x27, x0, #576
bl N(vg_p384_plain_add)
add x28, x0, #240
add x26, x0, #192
add x27, x0, #240
bl N(vg_p384_plain_add)
add x28, x0, #384
add x26, x0, #48
add x27, x0, #576
bl N(vg_p384_plain_mul_wide)
add x28, x0, #240
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_mul_add)
add x28, x0, #288
add x26, x0, #96
add x27, x0, #288
bl N(vg_p384_plain_mul_select)
add x28, x0, #336
add x26, x0, #144
add x27, x0, #576
bl N(vg_p384_plain_mul_neg_select)
ldr x2, [x0, #776]
dup v18.2d, x2
add x1, x0, #192
ldr q21, [x0, #0]
ldr q17, [x1, #0]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #0]
ldr q21, [x0, #16]
ldr q17, [x1, #16]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #16]
ldr q21, [x0, #32]
ldr q17, [x1, #32]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #32]
ldr q21, [x0, #48]
ldr q17, [x1, #48]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #48]
ldr q21, [x0, #64]
ldr q17, [x1, #64]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #64]
ldr q21, [x0, #80]
ldr q17, [x1, #80]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #80]
ldr q21, [x0, #96]
ldr q17, [x1, #96]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #96]
ldr q21, [x0, #112]
ldr q17, [x1, #112]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #112]
ldr q21, [x0, #128]
ldr q17, [x1, #128]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #128]
ldr q21, [x0, #144]
ldr q17, [x1, #144]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #144]
ldr q21, [x0, #160]
ldr q17, [x1, #160]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #160]
ldr q21, [x0, #176]
ldr q17, [x1, #176]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #176]
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
ldr x3, [x0, #768]
lsr x3, x3, #7
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 4b
add x26, x0, #48
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ldr x3, [x0, #784]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x28, x0, #0
add x26, x0, #0
add x27, x0, #144
bl N(vg_p384_plain_mul)
add x28, x0, #48
add x26, x0, #528
add x27, x0, #96
bl N(vg_p384_plain_mul)
add x28, x0, #96
add x26, x0, #96
add x27, x0, #144
bl N(vg_p384_plain_mul)
umov x30, v27.d[0]
ret
.p2align 4
.global N(comb3)
N(comb3):
mov v27.d[0], x30
movz x7, #0, lsl #0
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #528
ldp x1, x2, [x26, #0]
ldp x8, x9, [x26, #16]
ldp x10, x16, [x26, #32]
subs x14, x1, x17
sbcs x15, x2, x22
sbcs x21, x8, x23
sbcs x4, x9, x11
sbcs x5, x10, x12
sbcs x6, x16, x13
movz x3, #1, lsl #0
and x2, x17, x3
sub x3, x3, x2
str x3, [x0, #784]
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x14, x17, hs
csel x22, x15, x22, hs
csel x23, x21, x23, hs
csel x11, x4, x11, hs
csel x12, x5, x12, hs
csel x13, x6, x13, hs
extr x24, x7, x13, #63
extr x16, x13, x12, #63
extr x10, x12, x11, #63
extr x9, x11, x23, #63
extr x8, x23, x22, #63
extr x2, x22, x17, #63
lsl x1, x17, #1
add x28, x0, #672
stp x1, x2, [x28, #0]
stp x8, x9, [x28, #16]
stp x10, x16, [x28, #32]
str x24, [x0, #720]
movz x16, #56, lsl #0
mov v30.d[0], x16
bl N(vg_p384_comb_point)
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #0
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #48
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
movz x1, #1, lsl #0
movz x2, #0, lsl #0
add x28, x0, #96
stp x1, x2, [x28, #0]
stp x2, x2, [x28, #16]
stp x2, x2, [x28, #32]
stp x1, x2, [x28, #48]
stp x2, x2, [x28, #64]
stp x2, x2, [x28, #80]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
bl N(vg_p384_comb_point)
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
5:
add x26, x0, #672
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
ldr x6, [x0, #720]
movz x2, #255, lsl #0
and x3, x17, x2
str x3, [x0, #768]
extr x17, x22, x17, #7
extr x22, x23, x22, #7
extr x23, x11, x23, #7
extr x11, x12, x11, #7
extr x12, x13, x12, #7
extr x13, x6, x13, #7
lsr x6, x6, #7
str x6, [x0, #720]
add x28, x0, #672
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
umov x16, v30.d[0]
sub x2, x16, #2
lsr x2, x2, #63
add x16, x16, x2
movz x2, #56, lsl #0
sub x16, x2, x16
movz x2, #6144, lsl #0
mul x16, x16, x2
ADR(x2)
add x16, x16, x2
movz x2, #1, lsl #0
dup v24.2d, x1
dup v20.2d, x2
movi v19.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #96]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #144]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #160]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #176]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #192]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #208]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #224]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #240]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #256]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #272]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #288]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #304]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #320]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #336]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #352]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #368]
bit v5.16b, v17.16b, v18.16b
add x16, x16, #384
mov v29.d[1], x16
add x28, x0, #576
add x26, x0, #480
add x27, x0, #96
bl N(vg_p384_plain_mul_select)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sub)
add x28, x0, #288
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sqr)
add x28, x0, #624
add x26, x0, #528
add x27, x0, #144
bl N(vg_p384_plain_mul_select)
add x28, x0, #624
add x26, x0, #48
add x27, x0, #624
bl N(vg_p384_plain_sub)
add x28, x0, #240
add x26, x0, #0
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #192
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_sqr_add)
add x28, x0, #288
add x26, x0, #96
add x27, x0, #288
bl N(vg_p384_plain_mul_select)
add x28, x0, #192
add x26, x0, #192
add x27, x0, #576
bl N(vg_p384_plain_add)
add x28, x0, #240
add x26, x0, #192
add x27, x0, #240
bl N(vg_p384_plain_add)
add x28, x0, #384
add x26, x0, #48
add x27, x0, #576
bl N(vg_p384_plain_mul_wide)
add x28, x0, #336
add x26, x0, #144
add x27, x0, #576
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #240
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_mul_add)
ldr x2, [x0, #776]
dup v18.2d, x2
add x1, x0, #192
ldr q21, [x0, #0]
ldr q17, [x1, #0]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #0]
ldr q21, [x0, #16]
ldr q17, [x1, #16]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #16]
ldr q21, [x0, #32]
ldr q17, [x1, #32]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #32]
ldr q21, [x0, #48]
ldr q17, [x1, #48]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #48]
ldr q21, [x0, #64]
ldr q17, [x1, #64]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #64]
ldr q21, [x0, #80]
ldr q17, [x1, #80]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #80]
ldr q21, [x0, #96]
ldr q17, [x1, #96]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #96]
ldr q21, [x0, #112]
ldr q17, [x1, #112]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #112]
ldr q21, [x0, #128]
ldr q17, [x1, #128]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #128]
ldr q21, [x0, #144]
ldr q17, [x1, #144]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #144]
ldr q21, [x0, #160]
ldr q17, [x1, #160]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #160]
ldr q21, [x0, #176]
ldr q17, [x1, #176]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #176]
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
ldr x3, [x0, #768]
lsr x3, x3, #7
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 5b
add x26, x0, #48
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ldr x3, [x0, #784]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x28, x0, #0
add x26, x0, #0
add x27, x0, #144
bl N(vg_p384_plain_mul)
add x28, x0, #48
add x26, x0, #528
add x27, x0, #96
bl N(vg_p384_plain_mul)
add x28, x0, #96
add x26, x0, #96
add x27, x0, #144
bl N(vg_p384_plain_mul)
umov x30, v27.d[0]
ret
.p2align 4
.global N(comb4)
N(comb4):
mov v27.d[0], x30
movz x7, #0, lsl #0
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #528
ldp x1, x2, [x26, #0]
ldp x8, x9, [x26, #16]
ldp x10, x16, [x26, #32]
subs x14, x1, x17
sbcs x15, x2, x22
sbcs x21, x8, x23
sbcs x4, x9, x11
sbcs x5, x10, x12
sbcs x6, x16, x13
movz x3, #1, lsl #0
and x2, x17, x3
sub x3, x3, x2
str x3, [x0, #784]
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x14, x17, hs
csel x22, x15, x22, hs
csel x23, x21, x23, hs
csel x11, x4, x11, hs
csel x12, x5, x12, hs
csel x13, x6, x13, hs
extr x24, x7, x13, #63
extr x16, x13, x12, #63
extr x10, x12, x11, #63
extr x9, x11, x23, #63
extr x8, x23, x22, #63
extr x2, x22, x17, #63
lsl x1, x17, #1
add x28, x0, #672
stp x1, x2, [x28, #0]
stp x8, x9, [x28, #16]
stp x10, x16, [x28, #32]
str x24, [x0, #720]
movz x16, #56, lsl #0
mov v30.d[0], x16
bl N(vg_p384_comb_point)
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #0
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #48
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
movz x1, #1, lsl #0
movz x2, #0, lsl #0
add x28, x0, #96
stp x1, x2, [x28, #0]
stp x2, x2, [x28, #16]
stp x2, x2, [x28, #32]
stp x1, x2, [x28, #48]
stp x2, x2, [x28, #64]
stp x2, x2, [x28, #80]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
bl N(vg_p384_comb_point)
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
6:
add x26, x0, #672
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
ldr x6, [x0, #720]
movz x2, #255, lsl #0
and x3, x17, x2
str x3, [x0, #768]
extr x17, x22, x17, #7
extr x22, x23, x22, #7
extr x23, x11, x23, #7
extr x11, x12, x11, #7
extr x12, x13, x12, #7
extr x13, x6, x13, #7
lsr x6, x6, #7
str x6, [x0, #720]
add x28, x0, #672
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
umov x16, v30.d[0]
sub x2, x16, #2
lsr x2, x2, #63
add x16, x16, x2
movz x2, #56, lsl #0
sub x16, x2, x16
movz x2, #6144, lsl #0
mul x16, x16, x2
ADR(x2)
add x16, x16, x2
movz x2, #1, lsl #0
dup v24.2d, x1
dup v20.2d, x2
movi v19.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #96]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #144]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #160]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #176]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #192]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #208]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #224]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #240]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #256]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #272]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #288]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #304]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #320]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #336]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #352]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #368]
bit v5.16b, v17.16b, v18.16b
add x16, x16, #384
mov v29.d[1], x16
add x28, x0, #576
add x26, x0, #480
add x27, x0, #96
bl N(vg_p384_plain_mul_select)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sub)
add x28, x0, #288
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sqr)
add x28, x0, #624
add x26, x0, #528
add x27, x0, #144
bl N(vg_p384_plain_mul_select)
add x28, x0, #624
add x26, x0, #48
add x27, x0, #624
bl N(vg_p384_plain_sub)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #240
add x26, x0, #0
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #288
add x26, x0, #96
add x27, x0, #288
bl N(vg_p384_plain_mul_select)
add x28, x0, #336
add x26, x0, #144
add x27, x0, #576
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #192
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_sqr_add)
add x28, x0, #192
add x26, x0, #192
add x27, x0, #576
bl N(vg_p384_plain_add)
add x28, x0, #240
add x26, x0, #192
add x27, x0, #240
bl N(vg_p384_plain_add)
add x28, x0, #384
add x26, x0, #48
add x27, x0, #576
bl N(vg_p384_plain_mul_wide)
add x28, x0, #240
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_mul_add)
ldr x2, [x0, #776]
dup v18.2d, x2
add x1, x0, #192
ldr q21, [x0, #0]
ldr q17, [x1, #0]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #0]
ldr q21, [x0, #16]
ldr q17, [x1, #16]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #16]
ldr q21, [x0, #32]
ldr q17, [x1, #32]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #32]
ldr q21, [x0, #48]
ldr q17, [x1, #48]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #48]
ldr q21, [x0, #64]
ldr q17, [x1, #64]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #64]
ldr q21, [x0, #80]
ldr q17, [x1, #80]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #80]
ldr q21, [x0, #96]
ldr q17, [x1, #96]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #96]
ldr q21, [x0, #112]
ldr q17, [x1, #112]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #112]
ldr q21, [x0, #128]
ldr q17, [x1, #128]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #128]
ldr q21, [x0, #144]
ldr q17, [x1, #144]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #144]
ldr q21, [x0, #160]
ldr q17, [x1, #160]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #160]
ldr q21, [x0, #176]
ldr q17, [x1, #176]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #176]
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
ldr x3, [x0, #768]
lsr x3, x3, #7
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 6b
add x26, x0, #48
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ldr x3, [x0, #784]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x28, x0, #0
add x26, x0, #0
add x27, x0, #144
bl N(vg_p384_plain_mul)
add x28, x0, #48
add x26, x0, #528
add x27, x0, #96
bl N(vg_p384_plain_mul)
add x28, x0, #96
add x26, x0, #96
add x27, x0, #144
bl N(vg_p384_plain_mul)
umov x30, v27.d[0]
ret
.p2align 4
.global N(comb5)
N(comb5):
mov v27.d[0], x30
movz x7, #0, lsl #0
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #528
ldp x1, x2, [x26, #0]
ldp x8, x9, [x26, #16]
ldp x10, x16, [x26, #32]
subs x14, x1, x17
sbcs x15, x2, x22
sbcs x21, x8, x23
sbcs x4, x9, x11
sbcs x5, x10, x12
sbcs x6, x16, x13
movz x3, #1, lsl #0
and x2, x17, x3
sub x3, x3, x2
str x3, [x0, #784]
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x14, x17, hs
csel x22, x15, x22, hs
csel x23, x21, x23, hs
csel x11, x4, x11, hs
csel x12, x5, x12, hs
csel x13, x6, x13, hs
extr x24, x7, x13, #63
extr x16, x13, x12, #63
extr x10, x12, x11, #63
extr x9, x11, x23, #63
extr x8, x23, x22, #63
extr x2, x22, x17, #63
lsl x1, x17, #1
add x28, x0, #672
stp x1, x2, [x28, #0]
stp x8, x9, [x28, #16]
stp x10, x16, [x28, #32]
str x24, [x0, #720]
movz x16, #56, lsl #0
mov v30.d[0], x16
bl N(vg_p384_comb_point)
add x26, x0, #480
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #0
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #48
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
movz x1, #1, lsl #0
movz x2, #0, lsl #0
add x28, x0, #96
stp x1, x2, [x28, #0]
stp x2, x2, [x28, #16]
stp x2, x2, [x28, #32]
stp x1, x2, [x28, #48]
stp x2, x2, [x28, #64]
stp x2, x2, [x28, #80]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
bl N(vg_p384_comb_point)
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
7:
add x26, x0, #672
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
ldr x6, [x0, #720]
movz x2, #255, lsl #0
and x3, x17, x2
str x3, [x0, #768]
extr x17, x22, x17, #7
extr x22, x23, x22, #7
extr x23, x11, x23, #7
extr x11, x12, x11, #7
extr x12, x13, x12, #7
extr x13, x6, x13, #7
lsr x6, x6, #7
str x6, [x0, #720]
add x28, x0, #672
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
umov x16, v30.d[0]
sub x2, x16, #2
lsr x2, x2, #63
add x16, x16, x2
movz x2, #56, lsl #0
sub x16, x2, x16
movz x2, #6144, lsl #0
mul x16, x16, x2
ADR(x2)
add x16, x16, x2
movz x2, #1, lsl #0
dup v24.2d, x1
dup v20.2d, x2
movi v19.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #96]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #144]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #160]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #176]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #192]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #208]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #224]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #240]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #256]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #272]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #288]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #304]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #320]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #336]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #352]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #368]
bit v5.16b, v17.16b, v18.16b
add x16, x16, #384
mov v29.d[1], x16
add x28, x0, #624
add x26, x0, #528
add x27, x0, #144
bl N(vg_p384_plain_mul_select)
add x28, x0, #576
add x26, x0, #480
add x27, x0, #96
bl N(vg_p384_plain_mul_select)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sub)
add x28, x0, #288
add x26, x0, #576
add x27, x0, #0
bl N(vg_p384_plain_sqr)
add x28, x0, #624
add x26, x0, #48
add x27, x0, #624
bl N(vg_p384_plain_sub)
add x28, x0, #240
add x26, x0, #0
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #576
add x26, x0, #576
add x27, x0, #288
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #192
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_sqr_add)
add x28, x0, #288
add x26, x0, #96
add x27, x0, #288
bl N(vg_p384_plain_mul_select)
add x28, x0, #384
add x26, x0, #48
add x27, x0, #576
bl N(vg_p384_plain_mul_wide)
add x28, x0, #192
add x26, x0, #192
add x27, x0, #576
bl N(vg_p384_plain_add)
add x28, x0, #240
add x26, x0, #192
add x27, x0, #240
bl N(vg_p384_plain_add)
add x28, x0, #336
add x26, x0, #144
add x27, x0, #576
bl N(vg_p384_plain_mul_neg_select)
add x28, x0, #240
add x26, x0, #624
add x27, x0, #240
bl N(vg_p384_plain_mul_add)
ldr x2, [x0, #776]
dup v18.2d, x2
add x1, x0, #192
ldr q21, [x0, #0]
ldr q17, [x1, #0]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #0]
ldr q21, [x0, #16]
ldr q17, [x1, #16]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #16]
ldr q21, [x0, #32]
ldr q17, [x1, #32]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #32]
ldr q21, [x0, #48]
ldr q17, [x1, #48]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #48]
ldr q21, [x0, #64]
ldr q17, [x1, #64]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #64]
ldr q21, [x0, #80]
ldr q17, [x1, #80]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #80]
ldr q21, [x0, #96]
ldr q17, [x1, #96]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #96]
ldr q21, [x0, #112]
ldr q17, [x1, #112]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #112]
ldr q21, [x0, #128]
ldr q17, [x1, #128]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #128]
ldr q21, [x0, #144]
ldr q17, [x1, #144]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #144]
ldr q21, [x0, #160]
ldr q17, [x1, #160]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #160]
ldr q21, [x0, #176]
ldr q17, [x1, #176]
bif v21.16b, v17.16b, v18.16b
str q21, [x0, #176]
ldr x3, [x0, #768]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
lsr x2, x1, #63
movz x1, #0, lsl #0
sub x2, x1, x2
str x2, [x0, #776]
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
ldr x3, [x0, #768]
lsr x3, x3, #7
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 7b
add x26, x0, #48
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ldr x3, [x0, #784]
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
add x28, x0, #0
add x26, x0, #0
add x27, x0, #144
bl N(vg_p384_plain_mul)
add x28, x0, #48
add x26, x0, #528
add x27, x0, #96
bl N(vg_p384_plain_mul)
add x28, x0, #96
add x26, x0, #96
add x27, x0, #144
bl N(vg_p384_plain_mul)
umov x30, v27.d[0]
ret
.p2align 4
.global N(vg_p384_comb_point)
N(vg_p384_comb_point):
add x26, x0, #672
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
ldr x6, [x0, #720]
movz x2, #255, lsl #0
and x3, x17, x2
str x3, [x0, #768]
extr x17, x22, x17, #7
extr x22, x23, x22, #7
extr x23, x11, x23, #7
extr x11, x12, x11, #7
extr x12, x13, x12, #7
extr x13, x6, x13, #7
lsr x6, x6, #7
str x6, [x0, #720]
add x28, x0, #672
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
lsr x2, x3, #7
movz x1, #0, lsl #0
sub x2, x1, x2
eor x1, x3, x2
movz x2, #255, lsl #0
and x1, x1, x2
add x1, x1, #1
lsr x1, x1, #1
sub x1, x1, #1
umov x16, v30.d[0]
sub x2, x16, #2
lsr x2, x2, #63
add x16, x16, x2
movz x2, #56, lsl #0
sub x16, x2, x16
movz x2, #6144, lsl #0
mul x16, x16, x2
ADR(x2)
add x16, x16, x2
movz x2, #1, lsl #0
dup v24.2d, x1
dup v20.2d, x2
movi v19.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #96]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #144]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #160]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #176]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #192]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #208]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #224]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #240]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #256]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #272]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #288]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #304]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #320]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #336]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #352]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #368]
bit v5.16b, v17.16b, v18.16b
add x16, x16, #384
mov v29.d[1], x16
movz x2, #6, lsl #0
8:
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #96]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #144]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #160]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #176]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #192]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #208]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #224]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #240]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #256]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #272]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #288]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #304]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #320]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #336]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #352]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #368]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #384]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #400]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #416]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #432]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #448]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #464]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #480]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #496]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #512]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #528]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #544]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #560]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #576]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #592]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #608]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #624]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #640]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #656]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #672]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #688]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #704]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #720]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #736]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #752]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #768]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #784]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #800]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #816]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #832]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #848]
bit v5.16b, v17.16b, v18.16b
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #864]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #880]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #896]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #912]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #928]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #944]
bit v5.16b, v17.16b, v18.16b
add x16, x16, #960
sub x2, x2, #1
cbnz x2, 8b
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
ldr x3, [x0, #768]
lsr x3, x3, #7
add x26, x0, #528
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x14, x17
sbcs x2, x15, x22
sbcs x8, x21, x23
sbcs x9, x24, x11
sbcs x10, x24, x12
sbcs x16, x24, x13
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
add x28, x0, #528
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ret
.p2align 4
.global N(vg_p384_plain_mul_select)
N(vg_p384_plain_mul_select):
mov v29.d[0], x30
umov x30, v29.d[1]
movz x7, #0, lsl #0
cmeq v18.2d, v19.2d, v24.2d
ldp x8, x9, [x27, #0]
add v19.2d, v19.2d, v20.2d
ldp x10, x16, [x27, #16]
ldp x24, x25, [x27, #32]
ldr q17, [x30, #0]
ldr x1, [x26, #0]
bit v0.16b, v17.16b, v18.16b
mul x17, x1, x8
mul x22, x1, x9
ldr q17, [x30, #16]
mul x23, x1, x10
mul x11, x1, x16
bit v1.16b, v17.16b, v18.16b
mul x12, x1, x24
ldr q17, [x30, #32]
mul x13, x1, x25
umulh x2, x1, x8
bit v2.16b, v17.16b, v18.16b
adds x22, x22, x2
umulh x2, x1, x9
ldr q17, [x30, #48]
adcs x23, x23, x2
bit v3.16b, v17.16b, v18.16b
umulh x2, x1, x10
adcs x11, x11, x2
ldr q17, [x30, #64]
umulh x2, x1, x16
adcs x12, x12, x2
bit v4.16b, v17.16b, v18.16b
umulh x2, x1, x24
ldr q17, [x30, #80]
adcs x13, x13, x2
umulh x2, x1, x25
bit v5.16b, v17.16b, v18.16b
adc x14, x2, x7
ldr x1, [x26, #8]
cmeq v18.2d, v19.2d, v24.2d
mul x2, x1, x8
add v19.2d, v19.2d, v20.2d
adds x22, x22, x2
mul x2, x1, x9
ldr q17, [x30, #96]
adcs x23, x23, x2
mul x2, x1, x10
bit v0.16b, v17.16b, v18.16b
adcs x11, x11, x2
ldr q17, [x30, #112]
mul x2, x1, x16
adcs x12, x12, x2
bit v1.16b, v17.16b, v18.16b
mul x2, x1, x24
adcs x13, x13, x2
ldr q17, [x30, #128]
mul x2, x1, x25
bit v2.16b, v17.16b, v18.16b
adcs x14, x14, x2
adc x15, x7, x7
ldr q17, [x30, #144]
umulh x2, x1, x8
bit v3.16b, v17.16b, v18.16b
adds x23, x23, x2
umulh x2, x1, x9
ldr q17, [x30, #160]
adcs x11, x11, x2
umulh x2, x1, x10
bit v4.16b, v17.16b, v18.16b
adcs x12, x12, x2
ldr q17, [x30, #176]
umulh x2, x1, x16
adcs x13, x13, x2
bit v5.16b, v17.16b, v18.16b
umulh x2, x1, x24
adcs x14, x14, x2
cmeq v18.2d, v19.2d, v24.2d
umulh x2, x1, x25
add v19.2d, v19.2d, v20.2d
adc x15, x15, x2
ldr x1, [x26, #16]
ldr q17, [x30, #192]
mul x2, x1, x8
adds x23, x23, x2
bit v0.16b, v17.16b, v18.16b
mul x2, x1, x9
ldr q17, [x30, #208]
adcs x11, x11, x2
mul x2, x1, x10
bit v1.16b, v17.16b, v18.16b
adcs x12, x12, x2
mul x2, x1, x16
ldr q17, [x30, #224]
adcs x13, x13, x2
bit v2.16b, v17.16b, v18.16b
mul x2, x1, x24
adcs x14, x14, x2
ldr q17, [x30, #240]
mul x2, x1, x25
adcs x15, x15, x2
bit v3.16b, v17.16b, v18.16b
adc x21, x7, x7
ldr q17, [x30, #256]
umulh x2, x1, x8
adds x11, x11, x2
bit v4.16b, v17.16b, v18.16b
umulh x2, x1, x9
adcs x12, x12, x2
ldr q17, [x30, #272]
umulh x2, x1, x10
bit v5.16b, v17.16b, v18.16b
adcs x13, x13, x2
umulh x2, x1, x16
cmeq v18.2d, v19.2d, v24.2d
adcs x14, x14, x2
add v19.2d, v19.2d, v20.2d
umulh x2, x1, x24
adcs x15, x15, x2
ldr q17, [x30, #288]
umulh x2, x1, x25
adc x21, x21, x2
bit v0.16b, v17.16b, v18.16b
ldr x1, [x26, #24]
ldr q17, [x30, #304]
mul x2, x1, x8
adds x11, x11, x2
bit v1.16b, v17.16b, v18.16b
mul x2, x1, x9
adcs x12, x12, x2
ldr q17, [x30, #320]
mul x2, x1, x10
bit v2.16b, v17.16b, v18.16b
adcs x13, x13, x2
mul x2, x1, x16
ldr q17, [x30, #336]
adcs x14, x14, x2
mul x2, x1, x24
bit v3.16b, v17.16b, v18.16b
adcs x15, x15, x2
ldr q17, [x30, #352]
mul x2, x1, x25
adcs x21, x21, x2
bit v4.16b, v17.16b, v18.16b
adc x4, x7, x7
umulh x2, x1, x8
ldr q17, [x30, #368]
adds x12, x12, x2
bit v5.16b, v17.16b, v18.16b
umulh x2, x1, x9
adcs x13, x13, x2
cmeq v18.2d, v19.2d, v24.2d
umulh x2, x1, x10
adcs x14, x14, x2
add v19.2d, v19.2d, v20.2d
umulh x2, x1, x16
ldr q17, [x30, #384]
adcs x15, x15, x2
umulh x2, x1, x24
bit v0.16b, v17.16b, v18.16b
adcs x21, x21, x2
umulh x2, x1, x25
ldr q17, [x30, #400]
adc x4, x4, x2
bit v1.16b, v17.16b, v18.16b
ldr x1, [x26, #32]
mul x2, x1, x8
ldr q17, [x30, #416]
adds x12, x12, x2
bit v2.16b, v17.16b, v18.16b
mul x2, x1, x9
adcs x13, x13, x2
ldr q17, [x30, #432]
mul x2, x1, x10
adcs x14, x14, x2
bit v3.16b, v17.16b, v18.16b
mul x2, x1, x16
ldr q17, [x30, #448]
adcs x15, x15, x2
mul x2, x1, x24
bit v4.16b, v17.16b, v18.16b
adcs x21, x21, x2
mul x2, x1, x25
ldr q17, [x30, #464]
adcs x4, x4, x2
bit v5.16b, v17.16b, v18.16b
adc x5, x7, x7
umulh x2, x1, x8
cmeq v18.2d, v19.2d, v24.2d
adds x13, x13, x2
umulh x2, x1, x9
add v19.2d, v19.2d, v20.2d
adcs x14, x14, x2
ldr q17, [x30, #480]
umulh x2, x1, x10
adcs x15, x15, x2
bit v0.16b, v17.16b, v18.16b
umulh x2, x1, x16
adcs x21, x21, x2
ldr q17, [x30, #496]
umulh x2, x1, x24
bit v1.16b, v17.16b, v18.16b
adcs x4, x4, x2
umulh x2, x1, x25
ldr q17, [x30, #512]
adc x5, x5, x2
ldr x1, [x26, #40]
bit v2.16b, v17.16b, v18.16b
mul x2, x1, x8
ldr q17, [x30, #528]
adds x13, x13, x2
mul x2, x1, x9
bit v3.16b, v17.16b, v18.16b
adcs x14, x14, x2
mul x2, x1, x10
ldr q17, [x30, #544]
adcs x15, x15, x2
bit v4.16b, v17.16b, v18.16b
mul x2, x1, x16
adcs x21, x21, x2
ldr q17, [x30, #560]
mul x2, x1, x24
bit v5.16b, v17.16b, v18.16b
adcs x4, x4, x2
mul x2, x1, x25
cmeq v18.2d, v19.2d, v24.2d
adcs x5, x5, x2
adc x6, x7, x7
add v19.2d, v19.2d, v20.2d
umulh x2, x1, x8
ldr q17, [x30, #576]
adds x14, x14, x2
umulh x2, x1, x9
bit v0.16b, v17.16b, v18.16b
adcs x15, x15, x2
umulh x2, x1, x10
ldr q17, [x30, #592]
adcs x21, x21, x2
bit v1.16b, v17.16b, v18.16b
umulh x2, x1, x16
adcs x4, x4, x2
ldr q17, [x30, #608]
umulh x2, x1, x24
adcs x5, x5, x2
bit v2.16b, v17.16b, v18.16b
umulh x2, x1, x25
ldr q17, [x30, #624]
adc x6, x6, x2
extr x24, x7, x6, #32
bit v3.16b, v17.16b, v18.16b
extr x16, x6, x5, #32
extr x10, x5, x4, #32
ldr q17, [x30, #640]
extr x9, x4, x21, #32
bit v4.16b, v17.16b, v18.16b
extr x8, x21, x15, #32
extr x2, x15, x14, #32
ldr q17, [x30, #656]
lsl x1, x14, #32
adds x17, x17, x14
bit v5.16b, v17.16b, v18.16b
adcs x22, x22, x15
cmeq v18.2d, v19.2d, v24.2d
adcs x23, x23, x21
adcs x11, x11, x4
add v19.2d, v19.2d, v20.2d
adcs x12, x12, x5
adcs x13, x13, x6
ldr q17, [x30, #672]
adc x25, x7, x7
bit v0.16b, v17.16b, v18.16b
adds x14, x2, x14
adcs x15, x8, x15
ldr q17, [x30, #688]
adcs x21, x9, x21
bit v1.16b, v17.16b, v18.16b
adcs x4, x10, x4
adcs x5, x16, x5
ldr q17, [x30, #704]
adcs x6, x24, x6
adc x3, x7, x7
bit v2.16b, v17.16b, v18.16b
adds x22, x22, x1
ldr q17, [x30, #720]
adcs x23, x23, x14
adcs x11, x11, x15
bit v3.16b, v17.16b, v18.16b
adcs x12, x12, x21
adcs x13, x13, x4
ldr q17, [x30, #736]
adcs x25, x25, x5
bit v4.16b, v17.16b, v18.16b
adcs x6, x6, x7
adcs x3, x3, x7
ldr q17, [x30, #752]
subs x17, x17, x1
sbcs x22, x22, x2
bit v5.16b, v17.16b, v18.16b
sbcs x23, x23, x8
cmeq v18.2d, v19.2d, v24.2d
sbcs x11, x11, x9
sbcs x12, x12, x10
add v19.2d, v19.2d, v20.2d
sbcs x13, x13, x16
sbcs x25, x25, x24
ldr q17, [x30, #768]
sbcs x6, x6, x7
bit v0.16b, v17.16b, v18.16b
sbcs x3, x3, x7
extr x8, x3, x6, #32
ldr q17, [x30, #784]
extr x2, x6, x25, #32
lsl x1, x25, #32
bit v1.16b, v17.16b, v18.16b
adds x9, x6, x1
ldr q17, [x30, #800]
adcs x10, x25, x2
adcs x16, x6, x8
bit v2.16b, v17.16b, v18.16b
adcs x24, x3, x7
sub x8, x8, x3
ldr q17, [x30, #816]
subs x25, x25, x1
bit v3.16b, v17.16b, v18.16b
sbcs x9, x9, x2
sbcs x10, x10, x8
ldr q17, [x30, #832]
sbcs x16, x16, x7
bit v4.16b, v17.16b, v18.16b
sbcs x24, x24, x7
adds x17, x17, x25
ldr q17, [x30, #848]
adcs x22, x22, x9
adcs x23, x23, x10
bit v5.16b, v17.16b, v18.16b
adcs x11, x11, x16
cmeq v18.2d, v19.2d, v24.2d
adcs x12, x12, x24
adcs x13, x13, x7
add v19.2d, v19.2d, v20.2d
adc x6, x7, x7
movn x24, #0, lsl #0
ldr q17, [x30, #864]
lsr x14, x24, #32
bit v0.16b, v17.16b, v18.16b
lsl x15, x24, #32
add x21, x24, x24
ldr q17, [x30, #880]
subs x1, x17, x14
sbcs x2, x22, x15
bit v1.16b, v17.16b, v18.16b
sbcs x8, x23, x21
ldr q17, [x30, #896]
sbcs x9, x11, x24
sbcs x10, x12, x24
bit v2.16b, v17.16b, v18.16b
sbcs x16, x13, x24
sbcs x6, x6, x7
ldr q17, [x30, #912]
csel x17, x1, x17, hs
bit v3.16b, v17.16b, v18.16b
csel x22, x2, x22, hs
csel x23, x8, x23, hs
ldr q17, [x30, #928]
csel x11, x9, x11, hs
csel x12, x10, x12, hs
bit v4.16b, v17.16b, v18.16b
csel x13, x16, x13, hs
ldr q17, [x30, #944]
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
bit v5.16b, v17.16b, v18.16b
stp x12, x13, [x28, #32]
add x30, x30, #960
mov v29.d[1], x30
umov x30, v29.d[0]
ret
.p2align 4
.global N(vg_p384_plain_sub)
N(vg_p384_plain_sub):
movz x7, #0, lsl #0
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
ldp x1, x2, [x27, #0]
ldp x8, x9, [x27, #16]
ldp x10, x16, [x27, #32]
subs x17, x17, x1
sbcs x22, x22, x2
sbcs x23, x23, x8
sbcs x11, x11, x9
sbcs x12, x12, x10
sbcs x13, x13, x16
sbc x24, x7, x7
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x24
adcs x12, x12, x24
adcs x13, x13, x24
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ret
.p2align 4
.global N(vg_p384_plain_sqr)
N(vg_p384_plain_sqr):
movz x7, #0, lsl #0
ldp x8, x9, [x26, #0]
ldp x10, x16, [x26, #16]
ldp x24, x25, [x26, #32]
mul x22, x8, x9
mul x23, x8, x10
mul x11, x8, x16
mul x12, x8, x24
mul x13, x8, x25
umulh x2, x8, x9
adds x23, x23, x2
umulh x2, x8, x10
adcs x11, x11, x2
umulh x2, x8, x16
adcs x12, x12, x2
umulh x2, x8, x24
adcs x13, x13, x2
umulh x2, x8, x25
adc x14, x2, x7
mul x2, x9, x10
adds x11, x11, x2
mul x2, x9, x16
adcs x12, x12, x2
mul x2, x9, x24
adcs x13, x13, x2
mul x2, x9, x25
adcs x14, x14, x2
adc x15, x7, x7
umulh x2, x9, x10
adds x12, x12, x2
umulh x2, x9, x16
adcs x13, x13, x2
umulh x2, x9, x24
adcs x14, x14, x2
umulh x2, x9, x25
adc x15, x15, x2
mul x2, x10, x16
adds x13, x13, x2
mul x2, x10, x24
adcs x14, x14, x2
mul x2, x10, x25
adcs x15, x15, x2
adc x21, x7, x7
umulh x2, x10, x16
adds x14, x14, x2
umulh x2, x10, x24
adcs x15, x15, x2
umulh x2, x10, x25
adc x21, x21, x2
mul x2, x16, x24
adds x15, x15, x2
mul x2, x16, x25
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x16, x24
adds x21, x21, x2
umulh x2, x16, x25
adc x4, x4, x2
mul x2, x24, x25
adds x4, x4, x2
umulh x2, x24, x25
adc x5, x2, x7
adds x22, x22, x22
adcs x23, x23, x23
adcs x11, x11, x11
adcs x12, x12, x12
adcs x13, x13, x13
adcs x14, x14, x14
adcs x15, x15, x15
adcs x21, x21, x21
adcs x4, x4, x4
adcs x5, x5, x5
adc x6, x7, x7
mul x17, x8, x8
umulh x2, x8, x8
adds x22, x22, x2
mul x2, x9, x9
adcs x23, x23, x2
umulh x2, x9, x9
adcs x11, x11, x2
mul x2, x10, x10
adcs x12, x12, x2
umulh x2, x10, x10
adcs x13, x13, x2
mul x2, x16, x16
adcs x14, x14, x2
umulh x2, x16, x16
adcs x15, x15, x2
mul x2, x24, x24
adcs x21, x21, x2
umulh x2, x24, x24
adcs x4, x4, x2
mul x2, x25, x25
adcs x5, x5, x2
umulh x2, x25, x25
adc x6, x6, x2
extr x24, x7, x6, #32
extr x16, x6, x5, #32
extr x10, x5, x4, #32
extr x9, x4, x21, #32
extr x8, x21, x15, #32
extr x2, x15, x14, #32
lsl x1, x14, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adc x25, x7, x7
adds x14, x2, x14
adcs x15, x8, x15
adcs x21, x9, x21
adcs x4, x10, x4
adcs x5, x16, x5
adcs x6, x24, x6
adc x3, x7, x7
adds x22, x22, x1
adcs x23, x23, x14
adcs x11, x11, x15
adcs x12, x12, x21
adcs x13, x13, x4
adcs x25, x25, x5
adcs x6, x6, x7
adcs x3, x3, x7
subs x17, x17, x1
sbcs x22, x22, x2
sbcs x23, x23, x8
sbcs x11, x11, x9
sbcs x12, x12, x10
sbcs x13, x13, x16
sbcs x25, x25, x24
sbcs x6, x6, x7
sbcs x3, x3, x7
extr x8, x3, x6, #32
extr x2, x6, x25, #32
lsl x1, x25, #32
adds x9, x6, x1
adcs x10, x25, x2
adcs x16, x6, x8
adcs x24, x3, x7
sub x8, x8, x3
subs x25, x25, x1
sbcs x9, x9, x2
sbcs x10, x10, x8
sbcs x16, x16, x7
sbcs x24, x24, x7
adds x17, x17, x25
adcs x22, x22, x9
adcs x23, x23, x10
adcs x11, x11, x16
adcs x12, x12, x24
adcs x13, x13, x7
adc x6, x7, x7
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x17, x14
sbcs x2, x22, x15
sbcs x8, x23, x21
sbcs x9, x11, x24
sbcs x10, x12, x24
sbcs x16, x13, x24
sbcs x6, x6, x7
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ret
.p2align 4
.global N(vg_p384_plain_mul_neg_select)
N(vg_p384_plain_mul_neg_select):
mov v29.d[0], x30
umov x30, v29.d[1]
movz x7, #0, lsl #0
cmeq v18.2d, v19.2d, v24.2d
ldp x8, x9, [x27, #0]
add v19.2d, v19.2d, v20.2d
ldp x10, x16, [x27, #16]
ldp x24, x25, [x27, #32]
ldr q17, [x30, #0]
ldr x1, [x26, #0]
mul x17, x1, x8
bit v0.16b, v17.16b, v18.16b
mul x22, x1, x9
ldr q17, [x30, #16]
mul x23, x1, x10
mul x11, x1, x16
bit v1.16b, v17.16b, v18.16b
mul x12, x1, x24
mul x13, x1, x25
ldr q17, [x30, #32]
umulh x2, x1, x8
bit v2.16b, v17.16b, v18.16b
adds x22, x22, x2
umulh x2, x1, x9
ldr q17, [x30, #48]
adcs x23, x23, x2
umulh x2, x1, x10
bit v3.16b, v17.16b, v18.16b
adcs x11, x11, x2
ldr q17, [x30, #64]
umulh x2, x1, x16
adcs x12, x12, x2
bit v4.16b, v17.16b, v18.16b
umulh x2, x1, x24
adcs x13, x13, x2
ldr q17, [x30, #80]
umulh x2, x1, x25
bit v5.16b, v17.16b, v18.16b
adc x14, x2, x7
ldr x1, [x26, #8]
cmeq v18.2d, v19.2d, v24.2d
mul x2, x1, x8
adds x22, x22, x2
add v19.2d, v19.2d, v20.2d
mul x2, x1, x9
ldr q17, [x30, #96]
adcs x23, x23, x2
mul x2, x1, x10
bit v0.16b, v17.16b, v18.16b
adcs x11, x11, x2
mul x2, x1, x16
ldr q17, [x30, #112]
adcs x12, x12, x2
bit v1.16b, v17.16b, v18.16b
mul x2, x1, x24
adcs x13, x13, x2
ldr q17, [x30, #128]
mul x2, x1, x25
adcs x14, x14, x2
bit v2.16b, v17.16b, v18.16b
adc x15, x7, x7
ldr q17, [x30, #144]
umulh x2, x1, x8
adds x23, x23, x2
bit v3.16b, v17.16b, v18.16b
umulh x2, x1, x9
adcs x11, x11, x2
ldr q17, [x30, #160]
umulh x2, x1, x10
bit v4.16b, v17.16b, v18.16b
adcs x12, x12, x2
umulh x2, x1, x16
ldr q17, [x30, #176]
adcs x13, x13, x2
umulh x2, x1, x24
bit v5.16b, v17.16b, v18.16b
adcs x14, x14, x2
cmeq v18.2d, v19.2d, v24.2d
umulh x2, x1, x25
adc x15, x15, x2
add v19.2d, v19.2d, v20.2d
ldr x1, [x26, #16]
mul x2, x1, x8
ldr q17, [x30, #192]
adds x23, x23, x2
bit v0.16b, v17.16b, v18.16b
mul x2, x1, x9
adcs x11, x11, x2
ldr q17, [x30, #208]
mul x2, x1, x10
adcs x12, x12, x2
bit v1.16b, v17.16b, v18.16b
mul x2, x1, x16
ldr q17, [x30, #224]
adcs x13, x13, x2
mul x2, x1, x24
bit v2.16b, v17.16b, v18.16b
adcs x14, x14, x2
mul x2, x1, x25
ldr q17, [x30, #240]
adcs x15, x15, x2
bit v3.16b, v17.16b, v18.16b
adc x21, x7, x7
umulh x2, x1, x8
ldr q17, [x30, #256]
adds x11, x11, x2
umulh x2, x1, x9
bit v4.16b, v17.16b, v18.16b
adcs x12, x12, x2
ldr q17, [x30, #272]
umulh x2, x1, x10
adcs x13, x13, x2
bit v5.16b, v17.16b, v18.16b
umulh x2, x1, x16
adcs x14, x14, x2
cmeq v18.2d, v19.2d, v24.2d
umulh x2, x1, x24
add v19.2d, v19.2d, v20.2d
adcs x15, x15, x2
umulh x2, x1, x25
ldr q17, [x30, #288]
adc x21, x21, x2
ldr x1, [x26, #24]
bit v0.16b, v17.16b, v18.16b
mul x2, x1, x8
ldr q17, [x30, #304]
adds x11, x11, x2
mul x2, x1, x9
bit v1.16b, v17.16b, v18.16b
adcs x12, x12, x2
mul x2, x1, x10
ldr q17, [x30, #320]
adcs x13, x13, x2
bit v2.16b, v17.16b, v18.16b
mul x2, x1, x16
adcs x14, x14, x2
ldr q17, [x30, #336]
mul x2, x1, x24
adcs x15, x15, x2
bit v3.16b, v17.16b, v18.16b
mul x2, x1, x25
ldr q17, [x30, #352]
adcs x21, x21, x2
adc x4, x7, x7
bit v4.16b, v17.16b, v18.16b
umulh x2, x1, x8
adds x12, x12, x2
ldr q17, [x30, #368]
umulh x2, x1, x9
bit v5.16b, v17.16b, v18.16b
adcs x13, x13, x2
umulh x2, x1, x10
cmeq v18.2d, v19.2d, v24.2d
adcs x14, x14, x2
umulh x2, x1, x16
add v19.2d, v19.2d, v20.2d
adcs x15, x15, x2
ldr q17, [x30, #384]
umulh x2, x1, x24
adcs x21, x21, x2
bit v0.16b, v17.16b, v18.16b
umulh x2, x1, x25
adc x4, x4, x2
ldr q17, [x30, #400]
ldr x1, [x26, #32]
bit v1.16b, v17.16b, v18.16b
mul x2, x1, x8
adds x12, x12, x2
ldr q17, [x30, #416]
mul x2, x1, x9
adcs x13, x13, x2
bit v2.16b, v17.16b, v18.16b
mul x2, x1, x10
ldr q17, [x30, #432]
adcs x14, x14, x2
mul x2, x1, x16
bit v3.16b, v17.16b, v18.16b
adcs x15, x15, x2
mul x2, x1, x24
ldr q17, [x30, #448]
adcs x21, x21, x2
bit v4.16b, v17.16b, v18.16b
mul x2, x1, x25
adcs x4, x4, x2
ldr q17, [x30, #464]
adc x5, x7, x7
umulh x2, x1, x8
bit v5.16b, v17.16b, v18.16b
adds x13, x13, x2
umulh x2, x1, x9
cmeq v18.2d, v19.2d, v24.2d
adcs x14, x14, x2
add v19.2d, v19.2d, v20.2d
umulh x2, x1, x10
adcs x15, x15, x2
ldr q17, [x30, #480]
umulh x2, x1, x16
adcs x21, x21, x2
bit v0.16b, v17.16b, v18.16b
umulh x2, x1, x24
ldr q17, [x30, #496]
adcs x4, x4, x2
umulh x2, x1, x25
bit v1.16b, v17.16b, v18.16b
adc x5, x5, x2
ldr x1, [x26, #40]
ldr q17, [x30, #512]
mul x2, x1, x8
bit v2.16b, v17.16b, v18.16b
adds x13, x13, x2
mul x2, x1, x9
ldr q17, [x30, #528]
adcs x14, x14, x2
mul x2, x1, x10
bit v3.16b, v17.16b, v18.16b
adcs x15, x15, x2
ldr q17, [x30, #544]
mul x2, x1, x16
adcs x21, x21, x2
bit v4.16b, v17.16b, v18.16b
mul x2, x1, x24
adcs x4, x4, x2
ldr q17, [x30, #560]
mul x2, x1, x25
bit v5.16b, v17.16b, v18.16b
adcs x5, x5, x2
adc x6, x7, x7
cmeq v18.2d, v19.2d, v24.2d
umulh x2, x1, x8
adds x14, x14, x2
add v19.2d, v19.2d, v20.2d
umulh x2, x1, x9
ldr q17, [x30, #576]
adcs x15, x15, x2
umulh x2, x1, x10
bit v0.16b, v17.16b, v18.16b
adcs x21, x21, x2
umulh x2, x1, x16
ldr q17, [x30, #592]
adcs x4, x4, x2
bit v1.16b, v17.16b, v18.16b
umulh x2, x1, x24
adcs x5, x5, x2
ldr q17, [x30, #608]
umulh x2, x1, x25
adc x6, x6, x2
bit v2.16b, v17.16b, v18.16b
extr x24, x7, x6, #32
ldr q17, [x30, #624]
extr x16, x6, x5, #32
extr x10, x5, x4, #32
bit v3.16b, v17.16b, v18.16b
extr x9, x4, x21, #32
extr x8, x21, x15, #32
ldr q17, [x30, #640]
extr x2, x15, x14, #32
bit v4.16b, v17.16b, v18.16b
lsl x1, x14, #32
adds x17, x17, x14
ldr q17, [x30, #656]
adcs x22, x22, x15
adcs x23, x23, x21
bit v5.16b, v17.16b, v18.16b
adcs x11, x11, x4
cmeq v18.2d, v19.2d, v24.2d
adcs x12, x12, x5
adcs x13, x13, x6
add v19.2d, v19.2d, v20.2d
adc x25, x7, x7
adds x14, x2, x14
ldr q17, [x30, #672]
adcs x15, x8, x15
bit v0.16b, v17.16b, v18.16b
adcs x21, x9, x21
adcs x4, x10, x4
ldr q17, [x30, #688]
adcs x5, x16, x5
adcs x6, x24, x6
bit v1.16b, v17.16b, v18.16b
adc x3, x7, x7
ldr q17, [x30, #704]
adds x22, x22, x1
adcs x23, x23, x14
bit v2.16b, v17.16b, v18.16b
adcs x11, x11, x15
adcs x12, x12, x21
ldr q17, [x30, #720]
adcs x13, x13, x4
bit v3.16b, v17.16b, v18.16b
adcs x25, x25, x5
adcs x6, x6, x7
ldr q17, [x30, #736]
adcs x3, x3, x7
subs x17, x17, x1
bit v4.16b, v17.16b, v18.16b
sbcs x22, x22, x2
ldr q17, [x30, #752]
sbcs x23, x23, x8
sbcs x11, x11, x9
bit v5.16b, v17.16b, v18.16b
sbcs x12, x12, x10
sbcs x13, x13, x16
cmeq v18.2d, v19.2d, v24.2d
sbcs x25, x25, x24
add v19.2d, v19.2d, v20.2d
sbcs x6, x6, x7
sbcs x3, x3, x7
ldr q17, [x30, #768]
extr x8, x3, x6, #32
extr x2, x6, x25, #32
bit v0.16b, v17.16b, v18.16b
lsl x1, x25, #32
ldr q17, [x30, #784]
adds x9, x6, x1
adcs x10, x25, x2
bit v1.16b, v17.16b, v18.16b
adcs x16, x6, x8
adcs x24, x3, x7
ldr q17, [x30, #800]
sub x8, x8, x3
bit v2.16b, v17.16b, v18.16b
subs x25, x25, x1
sbcs x9, x9, x2
ldr q17, [x30, #816]
sbcs x10, x10, x8
sbcs x16, x16, x7
bit v3.16b, v17.16b, v18.16b
sbcs x24, x24, x7
ldr q17, [x30, #832]
adds x17, x17, x25
adcs x22, x22, x9
bit v4.16b, v17.16b, v18.16b
adcs x23, x23, x10
adcs x11, x11, x16
ldr q17, [x30, #848]
adcs x12, x12, x24
bit v5.16b, v17.16b, v18.16b
adcs x13, x13, x7
adc x6, x7, x7
cmeq v18.2d, v19.2d, v24.2d
movn x24, #0, lsl #0
lsr x14, x24, #32
add v19.2d, v19.2d, v20.2d
lsl x15, x24, #32
ldr q17, [x30, #864]
add x21, x24, x24
subs x17, x14, x17
bit v0.16b, v17.16b, v18.16b
sbcs x22, x15, x22
sbcs x23, x21, x23
ldr q17, [x30, #880]
sbcs x11, x24, x11
bit v1.16b, v17.16b, v18.16b
sbcs x12, x24, x12
sbcs x13, x24, x13
ldr q17, [x30, #896]
sbc x24, x7, x6
lsr x14, x24, #32
bit v2.16b, v17.16b, v18.16b
lsl x15, x24, #32
ldr q17, [x30, #912]
add x21, x24, x24
adds x17, x17, x14
bit v3.16b, v17.16b, v18.16b
adcs x22, x22, x15
adcs x23, x23, x21
ldr q17, [x30, #928]
adcs x11, x11, x24
bit v4.16b, v17.16b, v18.16b
adcs x12, x12, x24
adcs x13, x13, x24
ldr q17, [x30, #944]
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
bit v5.16b, v17.16b, v18.16b
stp x12, x13, [x28, #32]
add x30, x30, #960
mov v29.d[1], x30
umov x30, v29.d[0]
ret
.p2align 4
.global N(vg_p384_plain_sqr_add)
N(vg_p384_plain_sqr_add):
movz x7, #0, lsl #0
ldp x8, x9, [x26, #0]
ldp x10, x16, [x26, #16]
ldp x24, x25, [x26, #32]
mul x22, x8, x9
mul x23, x8, x10
mul x11, x8, x16
mul x12, x8, x24
mul x13, x8, x25
umulh x2, x8, x9
adds x23, x23, x2
umulh x2, x8, x10
adcs x11, x11, x2
umulh x2, x8, x16
adcs x12, x12, x2
umulh x2, x8, x24
adcs x13, x13, x2
umulh x2, x8, x25
adc x14, x2, x7
mul x2, x9, x10
adds x11, x11, x2
mul x2, x9, x16
adcs x12, x12, x2
mul x2, x9, x24
adcs x13, x13, x2
mul x2, x9, x25
adcs x14, x14, x2
adc x15, x7, x7
umulh x2, x9, x10
adds x12, x12, x2
umulh x2, x9, x16
adcs x13, x13, x2
umulh x2, x9, x24
adcs x14, x14, x2
umulh x2, x9, x25
adc x15, x15, x2
mul x2, x10, x16
adds x13, x13, x2
mul x2, x10, x24
adcs x14, x14, x2
mul x2, x10, x25
adcs x15, x15, x2
adc x21, x7, x7
umulh x2, x10, x16
adds x14, x14, x2
umulh x2, x10, x24
adcs x15, x15, x2
umulh x2, x10, x25
adc x21, x21, x2
mul x2, x16, x24
adds x15, x15, x2
mul x2, x16, x25
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x16, x24
adds x21, x21, x2
umulh x2, x16, x25
adc x4, x4, x2
mul x2, x24, x25
adds x4, x4, x2
umulh x2, x24, x25
adc x5, x2, x7
adds x22, x22, x22
adcs x23, x23, x23
adcs x11, x11, x11
adcs x12, x12, x12
adcs x13, x13, x13
adcs x14, x14, x14
adcs x15, x15, x15
adcs x21, x21, x21
adcs x4, x4, x4
adcs x5, x5, x5
adc x6, x7, x7
mul x17, x8, x8
umulh x2, x8, x8
adds x22, x22, x2
mul x2, x9, x9
adcs x23, x23, x2
umulh x2, x9, x9
adcs x11, x11, x2
mul x2, x10, x10
adcs x12, x12, x2
umulh x2, x10, x10
adcs x13, x13, x2
mul x2, x16, x16
adcs x14, x14, x2
umulh x2, x16, x16
adcs x15, x15, x2
mul x2, x24, x24
adcs x21, x21, x2
umulh x2, x24, x24
adcs x4, x4, x2
mul x2, x25, x25
adcs x5, x5, x2
umulh x2, x25, x25
adc x6, x6, x2
extr x24, x7, x6, #32
extr x16, x6, x5, #32
extr x10, x5, x4, #32
extr x9, x4, x21, #32
extr x8, x21, x15, #32
extr x2, x15, x14, #32
lsl x1, x14, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adc x25, x7, x7
adds x14, x2, x14
adcs x15, x8, x15
adcs x21, x9, x21
adcs x4, x10, x4
adcs x5, x16, x5
adcs x6, x24, x6
adc x3, x7, x7
adds x22, x22, x1
adcs x23, x23, x14
adcs x11, x11, x15
adcs x12, x12, x21
adcs x13, x13, x4
adcs x25, x25, x5
adcs x6, x6, x7
adcs x3, x3, x7
subs x17, x17, x1
sbcs x22, x22, x2
sbcs x23, x23, x8
sbcs x11, x11, x9
sbcs x12, x12, x10
sbcs x13, x13, x16
sbcs x25, x25, x24
sbcs x6, x6, x7
sbcs x3, x3, x7
ldp x1, x2, [x27, #0]
ldp x8, x9, [x27, #16]
ldp x10, x16, [x27, #32]
adds x1, x1, x1
adcs x2, x2, x2
adcs x8, x8, x8
adcs x9, x9, x9
adcs x10, x10, x10
adcs x16, x16, x16
adc x24, x7, x7
adds x17, x17, x1
adcs x22, x22, x2
adcs x23, x23, x8
adcs x11, x11, x9
adcs x12, x12, x10
adcs x13, x13, x16
adcs x25, x25, x24
adcs x6, x6, x7
adcs x3, x3, x7
extr x8, x3, x6, #32
extr x2, x6, x25, #32
lsl x1, x25, #32
adds x9, x6, x1
adcs x10, x25, x2
adcs x16, x6, x8
adcs x24, x3, x7
sub x8, x8, x3
subs x25, x25, x1
sbcs x9, x9, x2
sbcs x10, x10, x8
sbcs x16, x16, x7
sbcs x24, x24, x7
adds x17, x17, x25
adcs x22, x22, x9
adcs x23, x23, x10
adcs x11, x11, x16
adcs x12, x12, x24
adcs x13, x13, x7
adc x6, x7, x7
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x17, x14
sbcs x2, x22, x15
sbcs x8, x23, x21
sbcs x9, x11, x24
sbcs x10, x12, x24
sbcs x16, x13, x24
sbcs x6, x6, x7
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ret
.p2align 4
.global N(vg_p384_plain_add)
N(vg_p384_plain_add):
movz x7, #0, lsl #0
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
ldp x1, x2, [x27, #0]
ldp x8, x9, [x27, #16]
ldp x10, x16, [x27, #32]
adds x17, x17, x1
adcs x22, x22, x2
adcs x23, x23, x8
adcs x11, x11, x9
adcs x12, x12, x10
adcs x13, x13, x16
adc x6, x7, x7
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x17, x14
sbcs x2, x22, x15
sbcs x8, x23, x21
sbcs x9, x11, x24
sbcs x10, x12, x24
sbcs x16, x13, x24
sbcs x6, x6, x7
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ret
.p2align 4
.global N(vg_p384_plain_mul_wide)
N(vg_p384_plain_mul_wide):
movz x7, #0, lsl #0
ldp x8, x9, [x27, #0]
ldp x10, x16, [x27, #16]
ldp x24, x25, [x27, #32]
ldr x1, [x26, #0]
mul x17, x1, x8
mul x22, x1, x9
mul x23, x1, x10
mul x11, x1, x16
mul x12, x1, x24
mul x13, x1, x25
umulh x2, x1, x8
adds x22, x22, x2
umulh x2, x1, x9
adcs x23, x23, x2
umulh x2, x1, x10
adcs x11, x11, x2
umulh x2, x1, x16
adcs x12, x12, x2
umulh x2, x1, x24
adcs x13, x13, x2
umulh x2, x1, x25
adc x14, x2, x7
ldr x1, [x26, #8]
mul x2, x1, x8
adds x22, x22, x2
mul x2, x1, x9
adcs x23, x23, x2
mul x2, x1, x10
adcs x11, x11, x2
mul x2, x1, x16
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
mul x2, x1, x25
adcs x14, x14, x2
adc x15, x7, x7
umulh x2, x1, x8
adds x23, x23, x2
umulh x2, x1, x9
adcs x11, x11, x2
umulh x2, x1, x10
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
umulh x2, x1, x24
adcs x14, x14, x2
umulh x2, x1, x25
adc x15, x15, x2
ldr x1, [x26, #16]
mul x2, x1, x8
adds x23, x23, x2
mul x2, x1, x9
adcs x11, x11, x2
mul x2, x1, x10
adcs x12, x12, x2
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x24
adcs x14, x14, x2
mul x2, x1, x25
adcs x15, x15, x2
adc x21, x7, x7
umulh x2, x1, x8
adds x11, x11, x2
umulh x2, x1, x9
adcs x12, x12, x2
umulh x2, x1, x10
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
umulh x2, x1, x24
adcs x15, x15, x2
umulh x2, x1, x25
adc x21, x21, x2
ldr x1, [x26, #24]
mul x2, x1, x8
adds x11, x11, x2
mul x2, x1, x9
adcs x12, x12, x2
mul x2, x1, x10
adcs x13, x13, x2
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x24
adcs x15, x15, x2
mul x2, x1, x25
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x1, x8
adds x12, x12, x2
umulh x2, x1, x9
adcs x13, x13, x2
umulh x2, x1, x10
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x24
adcs x21, x21, x2
umulh x2, x1, x25
adc x4, x4, x2
ldr x1, [x26, #32]
mul x2, x1, x8
adds x12, x12, x2
mul x2, x1, x9
adcs x13, x13, x2
mul x2, x1, x10
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
adcs x4, x4, x2
adc x5, x7, x7
umulh x2, x1, x8
adds x13, x13, x2
umulh x2, x1, x9
adcs x14, x14, x2
umulh x2, x1, x10
adcs x15, x15, x2
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x24
adcs x4, x4, x2
umulh x2, x1, x25
adc x5, x5, x2
ldr x1, [x26, #40]
mul x2, x1, x8
adds x13, x13, x2
mul x2, x1, x9
adcs x14, x14, x2
mul x2, x1, x10
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
mul x2, x1, x24
adcs x4, x4, x2
mul x2, x1, x25
adcs x5, x5, x2
adc x6, x7, x7
umulh x2, x1, x8
adds x14, x14, x2
umulh x2, x1, x9
adcs x15, x15, x2
umulh x2, x1, x10
adcs x21, x21, x2
umulh x2, x1, x16
adcs x4, x4, x2
umulh x2, x1, x24
adcs x5, x5, x2
umulh x2, x1, x25
adc x6, x6, x2
stp x17, x22, [x0, #384]
stp x23, x11, [x0, #400]
stp x12, x13, [x0, #416]
stp x14, x15, [x0, #432]
stp x21, x4, [x0, #448]
stp x5, x6, [x0, #464]
ret
.p2align 4
.global N(vg_p384_plain_mul_add)
N(vg_p384_plain_mul_add):
movz x7, #0, lsl #0
ldp x8, x9, [x27, #0]
ldp x10, x16, [x27, #16]
ldp x24, x25, [x27, #32]
ldr x1, [x26, #0]
mul x17, x1, x8
mul x22, x1, x9
mul x23, x1, x10
mul x11, x1, x16
mul x12, x1, x24
mul x13, x1, x25
umulh x2, x1, x8
adds x22, x22, x2
umulh x2, x1, x9
adcs x23, x23, x2
umulh x2, x1, x10
adcs x11, x11, x2
umulh x2, x1, x16
adcs x12, x12, x2
umulh x2, x1, x24
adcs x13, x13, x2
umulh x2, x1, x25
adc x14, x2, x7
ldr x1, [x26, #8]
mul x2, x1, x8
adds x22, x22, x2
mul x2, x1, x9
adcs x23, x23, x2
mul x2, x1, x10
adcs x11, x11, x2
mul x2, x1, x16
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
mul x2, x1, x25
adcs x14, x14, x2
adc x15, x7, x7
umulh x2, x1, x8
adds x23, x23, x2
umulh x2, x1, x9
adcs x11, x11, x2
umulh x2, x1, x10
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
umulh x2, x1, x24
adcs x14, x14, x2
umulh x2, x1, x25
adc x15, x15, x2
ldr x1, [x26, #16]
mul x2, x1, x8
adds x23, x23, x2
mul x2, x1, x9
adcs x11, x11, x2
mul x2, x1, x10
adcs x12, x12, x2
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x24
adcs x14, x14, x2
mul x2, x1, x25
adcs x15, x15, x2
adc x21, x7, x7
umulh x2, x1, x8
adds x11, x11, x2
umulh x2, x1, x9
adcs x12, x12, x2
umulh x2, x1, x10
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
umulh x2, x1, x24
adcs x15, x15, x2
umulh x2, x1, x25
adc x21, x21, x2
ldr x1, [x26, #24]
mul x2, x1, x8
adds x11, x11, x2
mul x2, x1, x9
adcs x12, x12, x2
mul x2, x1, x10
adcs x13, x13, x2
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x24
adcs x15, x15, x2
mul x2, x1, x25
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x1, x8
adds x12, x12, x2
umulh x2, x1, x9
adcs x13, x13, x2
umulh x2, x1, x10
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x24
adcs x21, x21, x2
umulh x2, x1, x25
adc x4, x4, x2
ldr x1, [x26, #32]
mul x2, x1, x8
adds x12, x12, x2
mul x2, x1, x9
adcs x13, x13, x2
mul x2, x1, x10
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
adcs x4, x4, x2
adc x5, x7, x7
umulh x2, x1, x8
adds x13, x13, x2
umulh x2, x1, x9
adcs x14, x14, x2
umulh x2, x1, x10
adcs x15, x15, x2
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x24
adcs x4, x4, x2
umulh x2, x1, x25
adc x5, x5, x2
ldr x1, [x26, #40]
mul x2, x1, x8
adds x13, x13, x2
mul x2, x1, x9
adcs x14, x14, x2
mul x2, x1, x10
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
mul x2, x1, x24
adcs x4, x4, x2
mul x2, x1, x25
adcs x5, x5, x2
adc x6, x7, x7
umulh x2, x1, x8
adds x14, x14, x2
umulh x2, x1, x9
adcs x15, x15, x2
umulh x2, x1, x10
adcs x21, x21, x2
umulh x2, x1, x16
adcs x4, x4, x2
umulh x2, x1, x24
adcs x5, x5, x2
umulh x2, x1, x25
adc x6, x6, x2
ldp x1, x2, [x0, #384]
ldp x8, x9, [x0, #400]
ldp x10, x16, [x0, #416]
adds x17, x17, x1
adcs x22, x22, x2
adcs x23, x23, x8
adcs x11, x11, x9
adcs x12, x12, x10
adcs x13, x13, x16
ldp x1, x2, [x0, #432]
ldp x8, x9, [x0, #448]
ldp x10, x16, [x0, #464]
adcs x14, x14, x1
adcs x15, x15, x2
adcs x21, x21, x8
adcs x4, x4, x9
adcs x5, x5, x10
adcs x6, x6, x16
adc x20, x7, x7
extr x24, x20, x6, #32
extr x16, x6, x5, #32
extr x10, x5, x4, #32
extr x9, x4, x21, #32
extr x8, x21, x15, #32
extr x2, x15, x14, #32
lsl x1, x14, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adc x25, x20, x7
adds x14, x2, x14
adcs x15, x8, x15
adcs x21, x9, x21
adcs x4, x10, x4
adcs x5, x16, x5
adcs x6, x24, x6
adc x3, x20, x7
adds x22, x22, x1
adcs x23, x23, x14
adcs x11, x11, x15
adcs x12, x12, x21
adcs x13, x13, x4
adcs x25, x25, x5
adcs x6, x6, x7
adcs x3, x3, x7
subs x17, x17, x1
sbcs x22, x22, x2
sbcs x23, x23, x8
sbcs x11, x11, x9
sbcs x12, x12, x10
sbcs x13, x13, x16
sbcs x25, x25, x24
sbcs x6, x6, x7
sbcs x3, x3, x7
extr x8, x3, x6, #32
extr x2, x6, x25, #32
lsl x1, x25, #32
adds x9, x6, x1
adcs x10, x25, x2
adcs x16, x6, x8
adcs x24, x3, x7
sub x8, x8, x3
subs x25, x25, x1
sbcs x9, x9, x2
sbcs x10, x10, x8
sbcs x16, x16, x7
sbcs x24, x24, x7
adds x17, x17, x25
adcs x22, x22, x9
adcs x23, x23, x10
adcs x11, x11, x16
adcs x12, x12, x24
adcs x13, x13, x7
adc x6, x7, x7
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x17, x14
sbcs x2, x22, x15
sbcs x8, x23, x21
sbcs x9, x11, x24
sbcs x10, x12, x24
sbcs x16, x13, x24
sbcs x6, x6, x7
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ret
.p2align 4
.global N(vg_p384_plain_mul)
N(vg_p384_plain_mul):
movz x7, #0, lsl #0
ldp x8, x9, [x27, #0]
ldp x10, x16, [x27, #16]
ldp x24, x25, [x27, #32]
ldr x1, [x26, #0]
mul x17, x1, x8
mul x22, x1, x9
mul x23, x1, x10
mul x11, x1, x16
mul x12, x1, x24
mul x13, x1, x25
umulh x2, x1, x8
adds x22, x22, x2
umulh x2, x1, x9
adcs x23, x23, x2
umulh x2, x1, x10
adcs x11, x11, x2
umulh x2, x1, x16
adcs x12, x12, x2
umulh x2, x1, x24
adcs x13, x13, x2
umulh x2, x1, x25
adc x14, x2, x7
ldr x1, [x26, #8]
mul x2, x1, x8
adds x22, x22, x2
mul x2, x1, x9
adcs x23, x23, x2
mul x2, x1, x10
adcs x11, x11, x2
mul x2, x1, x16
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
mul x2, x1, x25
adcs x14, x14, x2
adc x15, x7, x7
umulh x2, x1, x8
adds x23, x23, x2
umulh x2, x1, x9
adcs x11, x11, x2
umulh x2, x1, x10
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
umulh x2, x1, x24
adcs x14, x14, x2
umulh x2, x1, x25
adc x15, x15, x2
ldr x1, [x26, #16]
mul x2, x1, x8
adds x23, x23, x2
mul x2, x1, x9
adcs x11, x11, x2
mul x2, x1, x10
adcs x12, x12, x2
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x24
adcs x14, x14, x2
mul x2, x1, x25
adcs x15, x15, x2
adc x21, x7, x7
umulh x2, x1, x8
adds x11, x11, x2
umulh x2, x1, x9
adcs x12, x12, x2
umulh x2, x1, x10
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
umulh x2, x1, x24
adcs x15, x15, x2
umulh x2, x1, x25
adc x21, x21, x2
ldr x1, [x26, #24]
mul x2, x1, x8
adds x11, x11, x2
mul x2, x1, x9
adcs x12, x12, x2
mul x2, x1, x10
adcs x13, x13, x2
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x24
adcs x15, x15, x2
mul x2, x1, x25
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x1, x8
adds x12, x12, x2
umulh x2, x1, x9
adcs x13, x13, x2
umulh x2, x1, x10
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x24
adcs x21, x21, x2
umulh x2, x1, x25
adc x4, x4, x2
ldr x1, [x26, #32]
mul x2, x1, x8
adds x12, x12, x2
mul x2, x1, x9
adcs x13, x13, x2
mul x2, x1, x10
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
adcs x4, x4, x2
adc x5, x7, x7
umulh x2, x1, x8
adds x13, x13, x2
umulh x2, x1, x9
adcs x14, x14, x2
umulh x2, x1, x10
adcs x15, x15, x2
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x24
adcs x4, x4, x2
umulh x2, x1, x25
adc x5, x5, x2
ldr x1, [x26, #40]
mul x2, x1, x8
adds x13, x13, x2
mul x2, x1, x9
adcs x14, x14, x2
mul x2, x1, x10
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
mul x2, x1, x24
adcs x4, x4, x2
mul x2, x1, x25
adcs x5, x5, x2
adc x6, x7, x7
umulh x2, x1, x8
adds x14, x14, x2
umulh x2, x1, x9
adcs x15, x15, x2
umulh x2, x1, x10
adcs x21, x21, x2
umulh x2, x1, x16
adcs x4, x4, x2
umulh x2, x1, x24
adcs x5, x5, x2
umulh x2, x1, x25
adc x6, x6, x2
extr x24, x7, x6, #32
extr x16, x6, x5, #32
extr x10, x5, x4, #32
extr x9, x4, x21, #32
extr x8, x21, x15, #32
extr x2, x15, x14, #32
lsl x1, x14, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adc x25, x7, x7
adds x14, x2, x14
adcs x15, x8, x15
adcs x21, x9, x21
adcs x4, x10, x4
adcs x5, x16, x5
adcs x6, x24, x6
adc x3, x7, x7
adds x22, x22, x1
adcs x23, x23, x14
adcs x11, x11, x15
adcs x12, x12, x21
adcs x13, x13, x4
adcs x25, x25, x5
adcs x6, x6, x7
adcs x3, x3, x7
subs x17, x17, x1
sbcs x22, x22, x2
sbcs x23, x23, x8
sbcs x11, x11, x9
sbcs x12, x12, x10
sbcs x13, x13, x16
sbcs x25, x25, x24
sbcs x6, x6, x7
sbcs x3, x3, x7
extr x8, x3, x6, #32
extr x2, x6, x25, #32
lsl x1, x25, #32
adds x9, x6, x1
adcs x10, x25, x2
adcs x16, x6, x8
adcs x24, x3, x7
sub x8, x8, x3
subs x25, x25, x1
sbcs x9, x9, x2
sbcs x10, x10, x8
sbcs x16, x16, x7
sbcs x24, x24, x7
adds x17, x17, x25
adcs x22, x22, x9
adcs x23, x23, x10
adcs x11, x11, x16
adcs x12, x12, x24
adcs x13, x13, x7
adc x6, x7, x7
movn x24, #0, lsl #0
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x1, x17, x14
sbcs x2, x22, x15
sbcs x8, x23, x21
sbcs x9, x11, x24
sbcs x10, x12, x24
sbcs x16, x13, x24
sbcs x6, x6, x7
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x28, #0]
stp x23, x11, [x28, #16]
stp x12, x13, [x28, #32]
ret
.p2align 4
.global N(vg_p384_comb)
N(vg_p384_comb):
mov v27.d[0], x30
movz x7, #0, lsl #0
str x7, [x0, #2608]
movz x19, #0, lsl #0
movz x16, #7, lsl #0
mul x16, x19, x16
add x16, x0, x16
movz x2, #0, lsl #0
add x2, x2, x2
ldrb w4, [x16, #2230]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2229]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2228]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2227]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2226]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2225]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2224]
add x2, x2, x4
movz x7, #0, lsl #0
ldrb w4, [x16, #2230]
sub x3, x7, x4
eor x2, x2, x3
sub x2, x2, x3
movz x9, #128, lsl #0
and x3, x3, x9
add x2, x2, x3
bl N(vg_p384_comb_select)
movz x7, #0, lsl #0
ldr x8, [x0, #208]
ldr x9, [x0, #216]
ldr x10, [x0, #224]
ldr x11, [x0, #232]
ldr x12, [x0, #240]
ldr x13, [x0, #248]
ldr x2, [x0, #1072]
subs x8, x8, x2
ldr x2, [x0, #1080]
sbcs x9, x9, x2
ldr x2, [x0, #1088]
sbcs x10, x10, x2
ldr x2, [x0, #1096]
sbcs x11, x11, x2
ldr x2, [x0, #1104]
sbcs x12, x12, x2
ldr x2, [x0, #1112]
sbcs x13, x13, x2
sbc x17, x7, x7
ldr x2, [x0, #64]
and x2, x2, x17
adds x8, x8, x2
ldr x2, [x0, #72]
and x2, x2, x17
adcs x9, x9, x2
ldr x2, [x0, #80]
and x2, x2, x17
adcs x10, x10, x2
ldr x2, [x0, #88]
and x2, x2, x17
adcs x11, x11, x2
ldr x2, [x0, #96]
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #104]
and x2, x2, x17
adcs x13, x13, x2
str x8, [x0, #1504]
str x9, [x0, #1512]
str x10, [x0, #1520]
str x11, [x0, #1528]
str x12, [x0, #1536]
str x13, [x0, #1544]
movz x16, #7, lsl #0
mul x16, x19, x16
add x16, x0, x16
movz x7, #0, lsl #0
ldrb w4, [x16, #2230]
sub x3, x7, x4
ldr x1, [x0, #1072]
ldr x2, [x0, #1504]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1072]
ldr x1, [x0, #1080]
ldr x2, [x0, #1512]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1080]
ldr x1, [x0, #1088]
ldr x2, [x0, #1520]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1088]
ldr x1, [x0, #1096]
ldr x2, [x0, #1528]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1096]
ldr x1, [x0, #1104]
ldr x2, [x0, #1536]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1104]
ldr x1, [x0, #1112]
ldr x2, [x0, #1544]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1112]
ldr x1, [x0, #1024]
str x1, [x0, #736]
ldr x1, [x0, #1032]
str x1, [x0, #744]
ldr x1, [x0, #1040]
str x1, [x0, #752]
ldr x1, [x0, #1048]
str x1, [x0, #760]
ldr x1, [x0, #1056]
str x1, [x0, #768]
ldr x1, [x0, #1064]
str x1, [x0, #776]
ldr x1, [x0, #1072]
str x1, [x0, #784]
ldr x1, [x0, #1080]
str x1, [x0, #792]
ldr x1, [x0, #1088]
str x1, [x0, #800]
ldr x1, [x0, #1096]
str x1, [x0, #808]
ldr x1, [x0, #1104]
str x1, [x0, #816]
ldr x1, [x0, #1112]
str x1, [x0, #824]
ldr x1, [x0, #1120]
str x1, [x0, #832]
ldr x1, [x0, #1128]
str x1, [x0, #840]
ldr x1, [x0, #1136]
str x1, [x0, #848]
ldr x1, [x0, #1144]
str x1, [x0, #856]
ldr x1, [x0, #1152]
str x1, [x0, #864]
ldr x1, [x0, #1160]
str x1, [x0, #872]
movz x19, #1, lsl #0
movz x16, #7, lsl #0
mul x16, x19, x16
add x16, x0, x16
movz x2, #0, lsl #0
add x2, x2, x2
ldrb w4, [x16, #2230]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2229]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2228]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2227]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2226]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2225]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2224]
add x2, x2, x4
ldrb w4, [x16, #2223]
add x2, x2, x4
movz x7, #0, lsl #0
ldrb w4, [x16, #2230]
sub x3, x7, x4
eor x2, x2, x3
sub x2, x2, x3
movz x9, #128, lsl #0
and x3, x3, x9
add x2, x2, x3
bl N(vg_p384_comb_select)
movz x7, #0, lsl #0
ldr x8, [x0, #208]
ldr x9, [x0, #216]
ldr x10, [x0, #224]
ldr x11, [x0, #232]
ldr x12, [x0, #240]
ldr x13, [x0, #248]
ldr x2, [x0, #1072]
subs x8, x8, x2
ldr x2, [x0, #1080]
sbcs x9, x9, x2
ldr x2, [x0, #1088]
sbcs x10, x10, x2
ldr x2, [x0, #1096]
sbcs x11, x11, x2
ldr x2, [x0, #1104]
sbcs x12, x12, x2
ldr x2, [x0, #1112]
sbcs x13, x13, x2
sbc x17, x7, x7
ldr x2, [x0, #64]
and x2, x2, x17
adds x8, x8, x2
ldr x2, [x0, #72]
and x2, x2, x17
adcs x9, x9, x2
ldr x2, [x0, #80]
and x2, x2, x17
adcs x10, x10, x2
ldr x2, [x0, #88]
and x2, x2, x17
adcs x11, x11, x2
ldr x2, [x0, #96]
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #104]
and x2, x2, x17
adcs x13, x13, x2
str x8, [x0, #1504]
str x9, [x0, #1512]
str x10, [x0, #1520]
str x11, [x0, #1528]
str x12, [x0, #1536]
str x13, [x0, #1544]
movz x16, #7, lsl #0
mul x16, x19, x16
add x16, x0, x16
movz x7, #0, lsl #0
ldrb w4, [x16, #2230]
sub x3, x7, x4
ldr x1, [x0, #1072]
ldr x2, [x0, #1504]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1072]
ldr x1, [x0, #1080]
ldr x2, [x0, #1512]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1080]
ldr x1, [x0, #1088]
ldr x2, [x0, #1520]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1088]
ldr x1, [x0, #1096]
ldr x2, [x0, #1528]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1096]
ldr x1, [x0, #1104]
ldr x2, [x0, #1536]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1104]
ldr x1, [x0, #1112]
ldr x2, [x0, #1544]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1112]
21:
add x19, x19, #1
movz x16, #7, lsl #0
mul x16, x19, x16
add x16, x0, x16
movz x2, #0, lsl #0
add x2, x2, x2
ldrb w4, [x16, #2230]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2229]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2228]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2227]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2226]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2225]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2224]
add x2, x2, x4
ldrb w4, [x16, #2223]
add x2, x2, x4
movz x7, #0, lsl #0
ldrb w4, [x16, #2230]
sub x3, x7, x4
eor x2, x2, x3
sub x2, x2, x3
movz x9, #128, lsl #0
and x3, x3, x9
add x2, x2, x3
sub x19, x19, #1
ADR(x30)
movz x17, #6144, lsl #0
add x5, x19, #1
mul x17, x5, x17
add x30, x30, x17
movz x5, #1, lsl #0
dup v19.2d, x2
dup v28.2d, x5
add v18.2d, v28.2d, v28.2d
movz x7, #0, lsl #0
movi v17.2d, #0
ldr x8, [x0, #832]
ldr x9, [x0, #840]
sub v17.2d, v17.2d, v28.2d
ldr x10, [x0, #848]
ldr x16, [x0, #856]
ldr x24, [x0, #864]
movi v30.2d, #0
ldr x25, [x0, #872]
mul x22, x8, x9
mul x23, x8, x10
movi v0.2d, #0
mul x11, x8, x16
mul x12, x8, x24
mul x13, x8, x25
movi v1.2d, #0
umulh x2, x8, x9
adds x23, x23, x2
umulh x2, x8, x10
movi v2.2d, #0
adcs x11, x11, x2
umulh x2, x8, x16
movi v4.2d, #0
adcs x12, x12, x2
umulh x2, x8, x24
adcs x13, x13, x2
movi v5.2d, #0
umulh x2, x8, x25
adc x14, x2, x7
mul x2, x9, x10
movi v6.2d, #0
adds x11, x11, x2
mul x2, x9, x16
adcs x12, x12, x2
add v17.2d, v17.2d, v18.2d
mul x2, x9, x24
adcs x13, x13, x2
mul x2, x9, x25
cmeq v16.2d, v17.2d, v19.2d
adcs x14, x14, x2
adc x15, x7, x7
umulh x2, x9, x10
ldr q20, [x30, #0]
adds x12, x12, x2
umulh x2, x9, x16
ldr q21, [x30, #16]
adcs x13, x13, x2
umulh x2, x9, x24
adcs x14, x14, x2
ldr q22, [x30, #32]
umulh x2, x9, x25
adc x15, x15, x2
mul x2, x10, x16
bit v0.16b, v20.16b, v16.16b
adds x13, x13, x2
mul x2, x10, x24
adcs x14, x14, x2
bit v1.16b, v21.16b, v16.16b
mul x2, x10, x25
adcs x15, x15, x2
adc x21, x7, x7
bit v2.16b, v22.16b, v16.16b
umulh x2, x10, x16
adds x14, x14, x2
add v30.2d, v30.2d, v18.2d
umulh x2, x10, x24
adcs x15, x15, x2
umulh x2, x10, x25
cmeq v31.2d, v30.2d, v19.2d
adc x21, x21, x2
mul x2, x16, x24
adds x15, x15, x2
ldr q24, [x30, #96]
mul x2, x16, x25
adcs x21, x21, x2
adc x4, x7, x7
ldr q25, [x30, #112]
umulh x2, x16, x24
adds x21, x21, x2
umulh x2, x16, x25
ldr q26, [x30, #128]
adc x4, x4, x2
mul x2, x24, x25
adds x4, x4, x2
bit v4.16b, v24.16b, v31.16b
umulh x2, x24, x25
adc x5, x2, x7
bit v5.16b, v25.16b, v31.16b
adds x22, x22, x22
adcs x23, x23, x23
adcs x11, x11, x11
bit v6.16b, v26.16b, v31.16b
adcs x12, x12, x12
adcs x13, x13, x13
adcs x14, x14, x14
add v17.2d, v17.2d, v18.2d
adcs x15, x15, x15
adcs x21, x21, x21
adcs x4, x4, x4
cmeq v16.2d, v17.2d, v19.2d
adcs x5, x5, x5
adc x6, x7, x7
mul x17, x8, x8
ldr q20, [x30, #192]
umulh x2, x8, x8
adds x22, x22, x2
ldr q21, [x30, #208]
mul x2, x9, x9
adcs x23, x23, x2
umulh x2, x9, x9
ldr q22, [x30, #224]
adcs x11, x11, x2
mul x2, x10, x10
adcs x12, x12, x2
bit v0.16b, v20.16b, v16.16b
umulh x2, x10, x10
adcs x13, x13, x2
mul x2, x16, x16
bit v1.16b, v21.16b, v16.16b
adcs x14, x14, x2
umulh x2, x16, x16
adcs x15, x15, x2
bit v2.16b, v22.16b, v16.16b
mul x2, x24, x24
adcs x21, x21, x2
umulh x2, x24, x24
add v30.2d, v30.2d, v18.2d
adcs x4, x4, x2
mul x2, x25, x25
cmeq v31.2d, v30.2d, v19.2d
adcs x5, x5, x2
umulh x2, x25, x25
adc x6, x6, x2
ldr q24, [x30, #288]
lsl x8, x17, #32
extr x1, x22, x17, #32
adds x8, x17, x8
ldr q25, [x30, #304]
adc x1, x22, x1
add x9, x1, x17
lsl x17, x8, #32
ldr q26, [x30, #320]
extr x1, x9, x8, #32
lsr x2, x9, #32
adds x3, x9, x17
bit v4.16b, v24.16b, v31.16b
adcs x16, x8, x1
adcs x24, x9, x2
adc x25, x7, x7
bit v5.16b, v25.16b, v31.16b
subs x17, x8, x17
sbcs x3, x3, x1
bit v6.16b, v26.16b, v31.16b
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
add v17.2d, v17.2d, v18.2d
subs x23, x23, x16
sbcs x11, x11, x24
sbcs x12, x12, x25
cmeq v16.2d, v17.2d, v19.2d
sbcs x13, x13, x7
sbcs x8, x8, x7
sbc x9, x9, x7
ldr q20, [x30, #384]
lsl x10, x23, #32
extr x1, x11, x23, #32
adds x10, x23, x10
ldr q21, [x30, #400]
adc x1, x11, x1
add x22, x1, x23
ldr q22, [x30, #416]
lsl x23, x10, #32
extr x1, x22, x10, #32
lsr x2, x22, #32
bit v0.16b, v20.16b, v16.16b
adds x3, x22, x23
adcs x16, x10, x1
adcs x24, x22, x2
bit v1.16b, v21.16b, v16.16b
adc x25, x7, x7
subs x23, x10, x23
sbcs x3, x3, x1
bit v2.16b, v22.16b, v16.16b
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
add v30.2d, v30.2d, v18.2d
subs x12, x12, x16
sbcs x13, x13, x24
sbcs x8, x8, x25
cmeq v31.2d, v30.2d, v19.2d
sbcs x9, x9, x7
sbcs x10, x10, x7
ldr q24, [x30, #480]
sbc x22, x22, x7
lsl x11, x12, #32
extr x1, x13, x12, #32
ldr q25, [x30, #496]
adds x11, x12, x11
adc x1, x13, x1
add x12, x1, x12
ldr q26, [x30, #512]
lsl x13, x11, #32
extr x1, x12, x11, #32
lsr x2, x12, #32
bit v4.16b, v24.16b, v31.16b
adds x3, x12, x13
adcs x16, x11, x1
adcs x24, x12, x2
bit v5.16b, v25.16b, v31.16b
adc x25, x7, x7
subs x13, x11, x13
bit v6.16b, v26.16b, v31.16b
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
add v17.2d, v17.2d, v18.2d
sbc x25, x25, x7
subs x8, x8, x16
sbcs x9, x9, x24
cmeq v16.2d, v17.2d, v19.2d
sbcs x10, x10, x25
sbcs x22, x22, x7
sbcs x11, x11, x7
ldr q20, [x30, #576]
sbc x12, x12, x7
adds x8, x8, x14
adcs x9, x9, x15
ldr q21, [x30, #592]
adcs x10, x10, x21
adcs x22, x22, x4
adcs x11, x11, x5
ldr q22, [x30, #608]
adcs x12, x12, x6
adc x13, x7, x7
bit v0.16b, v20.16b, v16.16b
ldr x2, [x0, #64]
subs x1, x8, x2
ldr x2, [x0, #72]
bit v1.16b, v21.16b, v16.16b
sbcs x3, x9, x2
ldr x2, [x0, #80]
sbcs x4, x10, x2
bit v2.16b, v22.16b, v16.16b
ldr x2, [x0, #88]
sbcs x5, x22, x2
ldr x2, [x0, #96]
add v30.2d, v30.2d, v18.2d
sbcs x6, x11, x2
ldr x2, [x0, #104]
sbcs x16, x12, x2
cmeq v31.2d, v30.2d, v19.2d
sbcs x2, x13, x7
csel x8, x1, x8, hs
csel x9, x3, x9, hs
ldr q24, [x30, #672]
csel x10, x4, x10, hs
csel x22, x5, x22, hs
ldr q25, [x30, #688]
csel x11, x6, x11, hs
csel x12, x16, x12, hs
str x8, [x0, #1168]
ldr q26, [x30, #704]
str x9, [x0, #1176]
str x10, [x0, #1184]
str x22, [x0, #1192]
bit v4.16b, v24.16b, v31.16b
str x11, [x0, #1200]
str x12, [x0, #1208]
movz x7, #0, lsl #0
bit v5.16b, v25.16b, v31.16b
ldr x8, [x0, #1168]
ldr x9, [x0, #1176]
ldr x10, [x0, #1184]
bit v6.16b, v26.16b, v31.16b
ldr x16, [x0, #1192]
ldr x24, [x0, #1200]
add v17.2d, v17.2d, v18.2d
ldr x25, [x0, #1208]
ldr x1, [x0, #1024]
mul x17, x1, x8
cmeq v16.2d, v17.2d, v19.2d
mul x22, x1, x9
mul x23, x1, x10
mul x11, x1, x16
ldr q20, [x30, #768]
mul x12, x1, x24
mul x13, x1, x25
umulh x2, x1, x8
ldr q21, [x30, #784]
adds x22, x22, x2
umulh x2, x1, x9
adcs x23, x23, x2
ldr q22, [x30, #800]
umulh x2, x1, x10
adcs x11, x11, x2
umulh x2, x1, x16
bit v0.16b, v20.16b, v16.16b
adcs x12, x12, x2
umulh x2, x1, x24
bit v1.16b, v21.16b, v16.16b
adcs x13, x13, x2
umulh x2, x1, x25
adc x14, x2, x7
bit v2.16b, v22.16b, v16.16b
ldr x1, [x0, #1032]
mul x2, x1, x8
adds x22, x22, x2
add v30.2d, v30.2d, v18.2d
mul x2, x1, x9
adcs x23, x23, x2
mul x2, x1, x10
cmeq v31.2d, v30.2d, v19.2d
adcs x11, x11, x2
mul x2, x1, x16
adcs x12, x12, x2
ldr q24, [x30, #864]
mul x2, x1, x24
adcs x13, x13, x2
ldr q25, [x30, #880]
mul x2, x1, x25
adcs x14, x14, x2
adc x15, x7, x7
ldr q26, [x30, #896]
umulh x2, x1, x8
adds x23, x23, x2
umulh x2, x1, x9
bit v4.16b, v24.16b, v31.16b
adcs x11, x11, x2
umulh x2, x1, x10
adcs x12, x12, x2
bit v5.16b, v25.16b, v31.16b
umulh x2, x1, x16
adcs x13, x13, x2
umulh x2, x1, x24
bit v6.16b, v26.16b, v31.16b
adcs x14, x14, x2
umulh x2, x1, x25
adc x15, x15, x2
add v17.2d, v17.2d, v18.2d
ldr x1, [x0, #1040]
mul x2, x1, x8
cmeq v16.2d, v17.2d, v19.2d
adds x23, x23, x2
mul x2, x1, x9
adcs x11, x11, x2
ldr q20, [x30, #960]
mul x2, x1, x10
adcs x12, x12, x2
mul x2, x1, x16
ldr q21, [x30, #976]
adcs x13, x13, x2
mul x2, x1, x24
adcs x14, x14, x2
ldr q22, [x30, #992]
mul x2, x1, x25
adcs x15, x15, x2
adc x21, x7, x7
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x8
adds x11, x11, x2
umulh x2, x1, x9
bit v1.16b, v21.16b, v16.16b
adcs x12, x12, x2
umulh x2, x1, x10
bit v2.16b, v22.16b, v16.16b
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
add v30.2d, v30.2d, v18.2d
umulh x2, x1, x24
adcs x15, x15, x2
umulh x2, x1, x25
cmeq v31.2d, v30.2d, v19.2d
adc x21, x21, x2
ldr x1, [x0, #1048]
mul x2, x1, x8
ldr q24, [x30, #1056]
adds x11, x11, x2
mul x2, x1, x9
adcs x12, x12, x2
ldr q25, [x30, #1072]
mul x2, x1, x10
adcs x13, x13, x2
ldr q26, [x30, #1088]
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x24
bit v4.16b, v24.16b, v31.16b
adcs x15, x15, x2
mul x2, x1, x25
adcs x21, x21, x2
bit v5.16b, v25.16b, v31.16b
adc x4, x7, x7
umulh x2, x1, x8
adds x12, x12, x2
bit v6.16b, v26.16b, v31.16b
umulh x2, x1, x9
adcs x13, x13, x2
umulh x2, x1, x10
add v17.2d, v17.2d, v18.2d
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
cmeq v16.2d, v17.2d, v19.2d
umulh x2, x1, x24
adcs x21, x21, x2
ldr q20, [x30, #1152]
umulh x2, x1, x25
adc x4, x4, x2
ldr x1, [x0, #1056]
ldr q21, [x30, #1168]
mul x2, x1, x8
adds x12, x12, x2
mul x2, x1, x9
ldr q22, [x30, #1184]
adcs x13, x13, x2
mul x2, x1, x10
adcs x14, x14, x2
bit v0.16b, v20.16b, v16.16b
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x24
bit v1.16b, v21.16b, v16.16b
adcs x21, x21, x2
mul x2, x1, x25
bit v2.16b, v22.16b, v16.16b
adcs x4, x4, x2
adc x5, x7, x7
umulh x2, x1, x8
add v30.2d, v30.2d, v18.2d
adds x13, x13, x2
umulh x2, x1, x9
adcs x14, x14, x2
cmeq v31.2d, v30.2d, v19.2d
umulh x2, x1, x10
adcs x15, x15, x2
umulh x2, x1, x16
ldr q24, [x30, #1248]
adcs x21, x21, x2
umulh x2, x1, x24
adcs x4, x4, x2
ldr q25, [x30, #1264]
umulh x2, x1, x25
adc x5, x5, x2
ldr x1, [x0, #1064]
ldr q26, [x30, #1280]
mul x2, x1, x8
adds x13, x13, x2
bit v4.16b, v24.16b, v31.16b
mul x2, x1, x9
adcs x14, x14, x2
mul x2, x1, x10
bit v5.16b, v25.16b, v31.16b
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
bit v6.16b, v26.16b, v31.16b
mul x2, x1, x24
adcs x4, x4, x2
mul x2, x1, x25
add v17.2d, v17.2d, v18.2d
adcs x5, x5, x2
adc x6, x7, x7
umulh x2, x1, x8
cmeq v16.2d, v17.2d, v19.2d
adds x14, x14, x2
umulh x2, x1, x9
ldr q20, [x30, #1344]
adcs x15, x15, x2
umulh x2, x1, x10
adcs x21, x21, x2
ldr q21, [x30, #1360]
umulh x2, x1, x16
adcs x4, x4, x2
umulh x2, x1, x24
ldr q22, [x30, #1376]
adcs x5, x5, x2
umulh x2, x1, x25
adc x6, x6, x2
bit v0.16b, v20.16b, v16.16b
lsl x8, x17, #32
extr x1, x22, x17, #32
adds x8, x17, x8
bit v1.16b, v21.16b, v16.16b
adc x1, x22, x1
add x9, x1, x17
lsl x17, x8, #32
bit v2.16b, v22.16b, v16.16b
extr x1, x9, x8, #32
lsr x2, x9, #32
add v30.2d, v30.2d, v18.2d
adds x3, x9, x17
adcs x16, x8, x1
adcs x24, x9, x2
cmeq v31.2d, v30.2d, v19.2d
adc x25, x7, x7
subs x17, x8, x17
sbcs x3, x3, x1
ldr q24, [x30, #1440]
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
ldr q25, [x30, #1456]
subs x23, x23, x16
sbcs x11, x11, x24
sbcs x12, x12, x25
ldr q26, [x30, #1472]
sbcs x13, x13, x7
sbcs x8, x8, x7
sbc x9, x9, x7
bit v4.16b, v24.16b, v31.16b
lsl x10, x23, #32
extr x1, x11, x23, #32
bit v5.16b, v25.16b, v31.16b
adds x10, x23, x10
adc x1, x11, x1
add x22, x1, x23
bit v6.16b, v26.16b, v31.16b
lsl x23, x10, #32
extr x1, x22, x10, #32
lsr x2, x22, #32
add v17.2d, v17.2d, v18.2d
adds x3, x22, x23
adcs x16, x10, x1
adcs x24, x22, x2
cmeq v16.2d, v17.2d, v19.2d
adc x25, x7, x7
subs x23, x10, x23
sbcs x3, x3, x1
ldr q20, [x30, #1536]
sbcs x16, x16, x2
sbcs x24, x24, x7
ldr q21, [x30, #1552]
sbc x25, x25, x7
subs x12, x12, x16
sbcs x13, x13, x24
ldr q22, [x30, #1568]
sbcs x8, x8, x25
sbcs x9, x9, x7
sbcs x10, x10, x7
bit v0.16b, v20.16b, v16.16b
sbc x22, x22, x7
lsl x11, x12, #32
extr x1, x13, x12, #32
bit v1.16b, v21.16b, v16.16b
adds x11, x12, x11
adc x1, x13, x1
add x12, x1, x12
bit v2.16b, v22.16b, v16.16b
lsl x13, x11, #32
extr x1, x12, x11, #32
lsr x2, x12, #32
add v30.2d, v30.2d, v18.2d
adds x3, x12, x13
adcs x16, x11, x1
cmeq v31.2d, v30.2d, v19.2d
adcs x24, x12, x2
adc x25, x7, x7
subs x13, x11, x13
ldr q24, [x30, #1632]
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
ldr q25, [x30, #1648]
sbc x25, x25, x7
subs x8, x8, x16
sbcs x9, x9, x24
ldr q26, [x30, #1664]
sbcs x10, x10, x25
sbcs x22, x22, x7
sbcs x11, x11, x7
bit v4.16b, v24.16b, v31.16b
sbc x12, x12, x7
adds x8, x8, x14
bit v5.16b, v25.16b, v31.16b
adcs x9, x9, x15
adcs x10, x10, x21
adcs x22, x22, x4
bit v6.16b, v26.16b, v31.16b
adcs x11, x11, x5
adcs x12, x12, x6
adc x13, x7, x7
add v17.2d, v17.2d, v18.2d
ldr x2, [x0, #64]
subs x1, x8, x2
ldr x2, [x0, #72]
cmeq v16.2d, v17.2d, v19.2d
sbcs x3, x9, x2
ldr x2, [x0, #80]
sbcs x4, x10, x2
ldr q20, [x30, #1728]
ldr x2, [x0, #88]
sbcs x5, x22, x2
ldr x2, [x0, #96]
ldr q21, [x30, #1744]
sbcs x6, x11, x2
ldr x2, [x0, #104]
ldr q22, [x30, #1760]
sbcs x16, x12, x2
sbcs x2, x13, x7
csel x8, x1, x8, hs
bit v0.16b, v20.16b, v16.16b
csel x9, x3, x9, hs
csel x10, x4, x10, hs
csel x22, x5, x22, hs
bit v1.16b, v21.16b, v16.16b
csel x11, x6, x11, hs
csel x12, x16, x12, hs
str x8, [x0, #1216]
bit v2.16b, v22.16b, v16.16b
str x9, [x0, #1224]
str x10, [x0, #1232]
str x22, [x0, #1240]
add v30.2d, v30.2d, v18.2d
str x11, [x0, #1248]
str x12, [x0, #1256]
movz x7, #0, lsl #0
cmeq v31.2d, v30.2d, v19.2d
ldr x8, [x0, #1168]
ldr x9, [x0, #1176]
ldr q24, [x30, #1824]
ldr x10, [x0, #1184]
ldr x16, [x0, #1192]
ldr x24, [x0, #1200]
ldr q25, [x30, #1840]
ldr x25, [x0, #1208]
ldr x1, [x0, #832]
mul x17, x1, x8
ldr q26, [x30, #1856]
mul x22, x1, x9
mul x23, x1, x10
mul x11, x1, x16
bit v4.16b, v24.16b, v31.16b
mul x12, x1, x24
mul x13, x1, x25
umulh x2, x1, x8
bit v5.16b, v25.16b, v31.16b
adds x22, x22, x2
umulh x2, x1, x9
bit v6.16b, v26.16b, v31.16b
adcs x23, x23, x2
umulh x2, x1, x10
adcs x11, x11, x2
add v17.2d, v17.2d, v18.2d
umulh x2, x1, x16
adcs x12, x12, x2
umulh x2, x1, x24
cmeq v16.2d, v17.2d, v19.2d
adcs x13, x13, x2
umulh x2, x1, x25
adc x14, x2, x7
ldr q20, [x30, #1920]
ldr x1, [x0, #840]
mul x2, x1, x8
adds x22, x22, x2
ldr q21, [x30, #1936]
mul x2, x1, x9
adcs x23, x23, x2
mul x2, x1, x10
ldr q22, [x30, #1952]
adcs x11, x11, x2
mul x2, x1, x16
bit v0.16b, v20.16b, v16.16b
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
bit v1.16b, v21.16b, v16.16b
mul x2, x1, x25
adcs x14, x14, x2
adc x15, x7, x7
bit v2.16b, v22.16b, v16.16b
umulh x2, x1, x8
adds x23, x23, x2
umulh x2, x1, x9
add v30.2d, v30.2d, v18.2d
adcs x11, x11, x2
umulh x2, x1, x10
adcs x12, x12, x2
cmeq v31.2d, v30.2d, v19.2d
umulh x2, x1, x16
adcs x13, x13, x2
ldr q24, [x30, #2016]
umulh x2, x1, x24
adcs x14, x14, x2
umulh x2, x1, x25
ldr q25, [x30, #2032]
adc x15, x15, x2
ldr x1, [x0, #848]
mul x2, x1, x8
ldr q26, [x30, #2048]
adds x23, x23, x2
mul x2, x1, x9
adcs x11, x11, x2
bit v4.16b, v24.16b, v31.16b
mul x2, x1, x10
adcs x12, x12, x2
mul x2, x1, x16
bit v5.16b, v25.16b, v31.16b
adcs x13, x13, x2
mul x2, x1, x24
adcs x14, x14, x2
bit v6.16b, v26.16b, v31.16b
mul x2, x1, x25
adcs x15, x15, x2
add v17.2d, v17.2d, v18.2d
adc x21, x7, x7
umulh x2, x1, x8
adds x11, x11, x2
cmeq v16.2d, v17.2d, v19.2d
umulh x2, x1, x9
adcs x12, x12, x2
umulh x2, x1, x10
ldr q20, [x30, #2112]
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
ldr q21, [x30, #2128]
umulh x2, x1, x24
adcs x15, x15, x2
umulh x2, x1, x25
ldr q22, [x30, #2144]
adc x21, x21, x2
ldr x1, [x0, #856]
mul x2, x1, x8
bit v0.16b, v20.16b, v16.16b
adds x11, x11, x2
mul x2, x1, x9
bit v1.16b, v21.16b, v16.16b
adcs x12, x12, x2
mul x2, x1, x10
adcs x13, x13, x2
bit v2.16b, v22.16b, v16.16b
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x24
add v30.2d, v30.2d, v18.2d
adcs x15, x15, x2
mul x2, x1, x25
adcs x21, x21, x2
cmeq v31.2d, v30.2d, v19.2d
adc x4, x7, x7
umulh x2, x1, x8
adds x12, x12, x2
ldr q24, [x30, #2208]
umulh x2, x1, x9
adcs x13, x13, x2
ldr q25, [x30, #2224]
umulh x2, x1, x10
adcs x14, x14, x2
umulh x2, x1, x16
ldr q26, [x30, #2240]
adcs x15, x15, x2
umulh x2, x1, x24
adcs x21, x21, x2
bit v4.16b, v24.16b, v31.16b
umulh x2, x1, x25
adc x4, x4, x2
ldr x1, [x0, #864]
bit v5.16b, v25.16b, v31.16b
mul x2, x1, x8
adds x12, x12, x2
mul x2, x1, x9
bit v6.16b, v26.16b, v31.16b
adcs x13, x13, x2
mul x2, x1, x10
adcs x14, x14, x2
add v17.2d, v17.2d, v18.2d
mul x2, x1, x16
adcs x15, x15, x2
cmeq v16.2d, v17.2d, v19.2d
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
ldr q20, [x30, #2304]
adcs x4, x4, x2
adc x5, x7, x7
umulh x2, x1, x8
ldr q21, [x30, #2320]
adds x13, x13, x2
umulh x2, x1, x9
adcs x14, x14, x2
ldr q22, [x30, #2336]
umulh x2, x1, x10
adcs x15, x15, x2
umulh x2, x1, x16
bit v0.16b, v20.16b, v16.16b
adcs x21, x21, x2
umulh x2, x1, x24
bit v1.16b, v21.16b, v16.16b
adcs x4, x4, x2
umulh x2, x1, x25
adc x5, x5, x2
bit v2.16b, v22.16b, v16.16b
ldr x1, [x0, #872]
mul x2, x1, x8
adds x13, x13, x2
add v30.2d, v30.2d, v18.2d
mul x2, x1, x9
adcs x14, x14, x2
mul x2, x1, x10
cmeq v31.2d, v30.2d, v19.2d
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
ldr q24, [x30, #2400]
mul x2, x1, x24
adcs x4, x4, x2
mul x2, x1, x25
ldr q25, [x30, #2416]
adcs x5, x5, x2
adc x6, x7, x7
ldr q26, [x30, #2432]
umulh x2, x1, x8
adds x14, x14, x2
umulh x2, x1, x9
bit v4.16b, v24.16b, v31.16b
adcs x15, x15, x2
umulh x2, x1, x10
adcs x21, x21, x2
bit v5.16b, v25.16b, v31.16b
umulh x2, x1, x16
adcs x4, x4, x2
umulh x2, x1, x24
bit v6.16b, v26.16b, v31.16b
adcs x5, x5, x2
umulh x2, x1, x25
adc x6, x6, x2
add v17.2d, v17.2d, v18.2d
lsl x8, x17, #32
extr x1, x22, x17, #32
adds x8, x17, x8
cmeq v16.2d, v17.2d, v19.2d
adc x1, x22, x1
add x9, x1, x17
ldr q20, [x30, #2496]
lsl x17, x8, #32
extr x1, x9, x8, #32
lsr x2, x9, #32
ldr q21, [x30, #2512]
adds x3, x9, x17
adcs x16, x8, x1
adcs x24, x9, x2
ldr q22, [x30, #2528]
adc x25, x7, x7
subs x17, x8, x17
sbcs x3, x3, x1
bit v0.16b, v20.16b, v16.16b
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
bit v1.16b, v21.16b, v16.16b
subs x23, x23, x16
sbcs x11, x11, x24
bit v2.16b, v22.16b, v16.16b
sbcs x12, x12, x25
sbcs x13, x13, x7
sbcs x8, x8, x7
add v30.2d, v30.2d, v18.2d
sbc x9, x9, x7
lsl x10, x23, #32
extr x1, x11, x23, #32
cmeq v31.2d, v30.2d, v19.2d
adds x10, x23, x10
adc x1, x11, x1
add x22, x1, x23
ldr q24, [x30, #2592]
lsl x23, x10, #32
extr x1, x22, x10, #32
lsr x2, x22, #32
ldr q25, [x30, #2608]
adds x3, x22, x23
adcs x16, x10, x1
adcs x24, x22, x2
ldr q26, [x30, #2624]
adc x25, x7, x7
subs x23, x10, x23
bit v4.16b, v24.16b, v31.16b
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
bit v5.16b, v25.16b, v31.16b
sbc x25, x25, x7
subs x12, x12, x16
sbcs x13, x13, x24
bit v6.16b, v26.16b, v31.16b
sbcs x8, x8, x25
sbcs x9, x9, x7
sbcs x10, x10, x7
add v17.2d, v17.2d, v18.2d
sbc x22, x22, x7
lsl x11, x12, #32
extr x1, x13, x12, #32
cmeq v16.2d, v17.2d, v19.2d
adds x11, x12, x11
adc x1, x13, x1
ldr q20, [x30, #2688]
add x12, x1, x12
lsl x13, x11, #32
extr x1, x12, x11, #32
ldr q21, [x30, #2704]
lsr x2, x12, #32
adds x3, x12, x13
adcs x16, x11, x1
ldr q22, [x30, #2720]
adcs x24, x12, x2
adc x25, x7, x7
subs x13, x11, x13
bit v0.16b, v20.16b, v16.16b
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
bit v1.16b, v21.16b, v16.16b
sbc x25, x25, x7
subs x8, x8, x16
sbcs x9, x9, x24
bit v2.16b, v22.16b, v16.16b
sbcs x10, x10, x25
sbcs x22, x22, x7
add v30.2d, v30.2d, v18.2d
sbcs x11, x11, x7
sbc x12, x12, x7
adds x8, x8, x14
cmeq v31.2d, v30.2d, v19.2d
adcs x9, x9, x15
adcs x10, x10, x21
adcs x22, x22, x4
ldr q24, [x30, #2784]
adcs x11, x11, x5
adcs x12, x12, x6
adc x13, x7, x7
ldr q25, [x30, #2800]
ldr x2, [x0, #64]
subs x1, x8, x2
ldr x2, [x0, #72]
ldr q26, [x30, #2816]
sbcs x3, x9, x2
ldr x2, [x0, #80]
bit v4.16b, v24.16b, v31.16b
sbcs x4, x10, x2
ldr x2, [x0, #88]
sbcs x5, x22, x2
bit v5.16b, v25.16b, v31.16b
ldr x2, [x0, #96]
sbcs x6, x11, x2
ldr x2, [x0, #104]
bit v6.16b, v26.16b, v31.16b
sbcs x16, x12, x2
sbcs x2, x13, x7
csel x8, x1, x8, hs
add v17.2d, v17.2d, v18.2d
csel x9, x3, x9, hs
csel x10, x4, x10, hs
csel x22, x5, x22, hs
cmeq v16.2d, v17.2d, v19.2d
csel x11, x6, x11, hs
csel x12, x16, x12, hs
str x8, [x0, #1264]
ldr q20, [x30, #2880]
str x9, [x0, #1272]
str x10, [x0, #1280]
ldr q21, [x30, #2896]
str x22, [x0, #1288]
str x11, [x0, #1296]
str x12, [x0, #1304]
ldr q22, [x30, #2912]
movz x7, #0, lsl #0
ldr x8, [x0, #1264]
ldr x9, [x0, #1272]
bit v0.16b, v20.16b, v16.16b
ldr x10, [x0, #1280]
ldr x16, [x0, #1288]
ldr x24, [x0, #1296]
bit v1.16b, v21.16b, v16.16b
ldr x25, [x0, #1304]
ldr x1, [x0, #1072]
mul x17, x1, x8
bit v2.16b, v22.16b, v16.16b
mul x22, x1, x9
mul x23, x1, x10
mul x11, x1, x16
add v30.2d, v30.2d, v18.2d
mul x12, x1, x24
mul x13, x1, x25
cmeq v31.2d, v30.2d, v19.2d
umulh x2, x1, x8
adds x22, x22, x2
umulh x2, x1, x9
ldr q24, [x30, #2976]
adcs x23, x23, x2
umulh x2, x1, x10
adcs x11, x11, x2
ldr q25, [x30, #2992]
umulh x2, x1, x16
adcs x12, x12, x2
umulh x2, x1, x24
ldr q26, [x30, #3008]
adcs x13, x13, x2
umulh x2, x1, x25
adc x14, x2, x7
bit v4.16b, v24.16b, v31.16b
ldr x1, [x0, #1080]
mul x2, x1, x8
bit v5.16b, v25.16b, v31.16b
adds x22, x22, x2
mul x2, x1, x9
adcs x23, x23, x2
bit v6.16b, v26.16b, v31.16b
mul x2, x1, x10
adcs x11, x11, x2
mul x2, x1, x16
add v17.2d, v17.2d, v18.2d
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
cmeq v16.2d, v17.2d, v19.2d
mul x2, x1, x25
adcs x14, x14, x2
adc x15, x7, x7
ldr q20, [x30, #3072]
umulh x2, x1, x8
adds x23, x23, x2
umulh x2, x1, x9
ldr q21, [x30, #3088]
adcs x11, x11, x2
umulh x2, x1, x10
ldr q22, [x30, #3104]
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x24
adcs x14, x14, x2
umulh x2, x1, x25
bit v1.16b, v21.16b, v16.16b
adc x15, x15, x2
ldr x1, [x0, #1088]
mul x2, x1, x8
bit v2.16b, v22.16b, v16.16b
adds x23, x23, x2
mul x2, x1, x9
adcs x11, x11, x2
add v30.2d, v30.2d, v18.2d
mul x2, x1, x10
adcs x12, x12, x2
cmeq v31.2d, v30.2d, v19.2d
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x24
ldr q24, [x30, #3168]
adcs x14, x14, x2
mul x2, x1, x25
adcs x15, x15, x2
ldr q25, [x30, #3184]
adc x21, x7, x7
umulh x2, x1, x8
adds x11, x11, x2
ldr q26, [x30, #3200]
umulh x2, x1, x9
adcs x12, x12, x2
umulh x2, x1, x10
bit v4.16b, v24.16b, v31.16b
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
bit v5.16b, v25.16b, v31.16b
umulh x2, x1, x24
adcs x15, x15, x2
bit v6.16b, v26.16b, v31.16b
umulh x2, x1, x25
adc x21, x21, x2
ldr x1, [x0, #1096]
add v17.2d, v17.2d, v18.2d
mul x2, x1, x8
adds x11, x11, x2
mul x2, x1, x9
cmeq v16.2d, v17.2d, v19.2d
adcs x12, x12, x2
mul x2, x1, x10
adcs x13, x13, x2
ldr q20, [x30, #3264]
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x24
ldr q21, [x30, #3280]
adcs x15, x15, x2
mul x2, x1, x25
adcs x21, x21, x2
ldr q22, [x30, #3296]
adc x4, x7, x7
umulh x2, x1, x8
bit v0.16b, v20.16b, v16.16b
adds x12, x12, x2
umulh x2, x1, x9
adcs x13, x13, x2
bit v1.16b, v21.16b, v16.16b
umulh x2, x1, x10
adcs x14, x14, x2
umulh x2, x1, x16
bit v2.16b, v22.16b, v16.16b
adcs x15, x15, x2
umulh x2, x1, x24
adcs x21, x21, x2
add v30.2d, v30.2d, v18.2d
umulh x2, x1, x25
adc x4, x4, x2
ldr x1, [x0, #1104]
cmeq v31.2d, v30.2d, v19.2d
mul x2, x1, x8
adds x12, x12, x2
ldr q24, [x30, #3360]
mul x2, x1, x9
adcs x13, x13, x2
mul x2, x1, x10
ldr q25, [x30, #3376]
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
ldr q26, [x30, #3392]
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
bit v4.16b, v24.16b, v31.16b
adcs x4, x4, x2
adc x5, x7, x7
umulh x2, x1, x8
bit v5.16b, v25.16b, v31.16b
adds x13, x13, x2
umulh x2, x1, x9
adcs x14, x14, x2
bit v6.16b, v26.16b, v31.16b
umulh x2, x1, x10
adcs x15, x15, x2
add v17.2d, v17.2d, v18.2d
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x24
cmeq v16.2d, v17.2d, v19.2d
adcs x4, x4, x2
umulh x2, x1, x25
adc x5, x5, x2
ldr q20, [x30, #3456]
ldr x1, [x0, #1112]
mul x2, x1, x8
adds x13, x13, x2
ldr q21, [x30, #3472]
mul x2, x1, x9
adcs x14, x14, x2
mul x2, x1, x10
ldr q22, [x30, #3488]
adcs x15, x15, x2
mul x2, x1, x16
bit v0.16b, v20.16b, v16.16b
adcs x21, x21, x2
mul x2, x1, x24
adcs x4, x4, x2
bit v1.16b, v21.16b, v16.16b
mul x2, x1, x25
adcs x5, x5, x2
adc x6, x7, x7
bit v2.16b, v22.16b, v16.16b
umulh x2, x1, x8
adds x14, x14, x2
umulh x2, x1, x9
add v30.2d, v30.2d, v18.2d
adcs x15, x15, x2
umulh x2, x1, x10
adcs x21, x21, x2
cmeq v31.2d, v30.2d, v19.2d
umulh x2, x1, x16
adcs x4, x4, x2
umulh x2, x1, x24
ldr q24, [x30, #3552]
adcs x5, x5, x2
umulh x2, x1, x25
ldr q25, [x30, #3568]
adc x6, x6, x2
lsl x8, x17, #32
extr x1, x22, x17, #32
ldr q26, [x30, #3584]
adds x8, x17, x8
adc x1, x22, x1
add x9, x1, x17
bit v4.16b, v24.16b, v31.16b
lsl x17, x8, #32
extr x1, x9, x8, #32
lsr x2, x9, #32
bit v5.16b, v25.16b, v31.16b
adds x3, x9, x17
adcs x16, x8, x1
adcs x24, x9, x2
bit v6.16b, v26.16b, v31.16b
adc x25, x7, x7
subs x17, x8, x17
sbcs x3, x3, x1
add v17.2d, v17.2d, v18.2d
sbcs x16, x16, x2
sbcs x24, x24, x7
cmeq v16.2d, v17.2d, v19.2d
sbc x25, x25, x7
subs x23, x23, x16
sbcs x11, x11, x24
ldr q20, [x30, #3648]
sbcs x12, x12, x25
sbcs x13, x13, x7
sbcs x8, x8, x7
ldr q21, [x30, #3664]
sbc x9, x9, x7
lsl x10, x23, #32
extr x1, x11, x23, #32
ldr q22, [x30, #3680]
adds x10, x23, x10
adc x1, x11, x1
add x22, x1, x23
bit v0.16b, v20.16b, v16.16b
lsl x23, x10, #32
extr x1, x22, x10, #32
bit v1.16b, v21.16b, v16.16b
lsr x2, x22, #32
adds x3, x22, x23
adcs x16, x10, x1
bit v2.16b, v22.16b, v16.16b
adcs x24, x22, x2
adc x25, x7, x7
subs x23, x10, x23
add v30.2d, v30.2d, v18.2d
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
cmeq v31.2d, v30.2d, v19.2d
sbc x25, x25, x7
subs x12, x12, x16
sbcs x13, x13, x24
ldr q24, [x30, #3744]
sbcs x8, x8, x25
sbcs x9, x9, x7
sbcs x10, x10, x7
ldr q25, [x30, #3760]
sbc x22, x22, x7
lsl x11, x12, #32
ldr q26, [x30, #3776]
extr x1, x13, x12, #32
adds x11, x12, x11
adc x1, x13, x1
bit v4.16b, v24.16b, v31.16b
add x12, x1, x12
lsl x13, x11, #32
extr x1, x12, x11, #32
bit v5.16b, v25.16b, v31.16b
lsr x2, x12, #32
adds x3, x12, x13
adcs x16, x11, x1
bit v6.16b, v26.16b, v31.16b
adcs x24, x12, x2
adc x25, x7, x7
subs x13, x11, x13
add v17.2d, v17.2d, v18.2d
sbcs x3, x3, x1
sbcs x16, x16, x2
cmeq v16.2d, v17.2d, v19.2d
sbcs x24, x24, x7
sbc x25, x25, x7
subs x8, x8, x16
ldr q20, [x30, #3840]
sbcs x9, x9, x24
sbcs x10, x10, x25
sbcs x22, x22, x7
ldr q21, [x30, #3856]
sbcs x11, x11, x7
sbc x12, x12, x7
adds x8, x8, x14
ldr q22, [x30, #3872]
adcs x9, x9, x15
adcs x10, x10, x21
adcs x22, x22, x4
bit v0.16b, v20.16b, v16.16b
adcs x11, x11, x5
adcs x12, x12, x6
adc x13, x7, x7
bit v1.16b, v21.16b, v16.16b
ldr x2, [x0, #64]
subs x1, x8, x2
bit v2.16b, v22.16b, v16.16b
ldr x2, [x0, #72]
sbcs x3, x9, x2
ldr x2, [x0, #80]
add v30.2d, v30.2d, v18.2d
sbcs x4, x10, x2
ldr x2, [x0, #88]
sbcs x5, x22, x2
cmeq v31.2d, v30.2d, v19.2d
ldr x2, [x0, #96]
sbcs x6, x11, x2
ldr x2, [x0, #104]
ldr q24, [x30, #3936]
sbcs x16, x12, x2
sbcs x2, x13, x7
csel x8, x1, x8, hs
ldr q25, [x30, #3952]
csel x9, x3, x9, hs
csel x10, x4, x10, hs
csel x22, x5, x22, hs
ldr q26, [x30, #3968]
csel x11, x6, x11, hs
csel x12, x16, x12, hs
bit v4.16b, v24.16b, v31.16b
str x8, [x0, #1264]
str x9, [x0, #1272]
str x10, [x0, #1280]
bit v5.16b, v25.16b, v31.16b
str x22, [x0, #1288]
str x11, [x0, #1296]
str x12, [x0, #1304]
bit v6.16b, v26.16b, v31.16b
movz x7, #0, lsl #0
ldr x8, [x0, #1216]
ldr x9, [x0, #1224]
add v17.2d, v17.2d, v18.2d
ldr x10, [x0, #1232]
ldr x11, [x0, #1240]
ldr x12, [x0, #1248]
cmeq v16.2d, v17.2d, v19.2d
ldr x13, [x0, #1256]
ldr x2, [x0, #736]
ldr q20, [x30, #4032]
subs x8, x8, x2
ldr x2, [x0, #744]
sbcs x9, x9, x2
ldr q21, [x30, #4048]
ldr x2, [x0, #752]
sbcs x10, x10, x2
ldr x2, [x0, #760]
ldr q22, [x30, #4064]
sbcs x11, x11, x2
ldr x2, [x0, #768]
sbcs x12, x12, x2
bit v0.16b, v20.16b, v16.16b
ldr x2, [x0, #776]
sbcs x13, x13, x2
sbc x17, x7, x7
bit v1.16b, v21.16b, v16.16b
ldr x2, [x0, #64]
and x2, x2, x17
adds x8, x8, x2
bit v2.16b, v22.16b, v16.16b
ldr x2, [x0, #72]
and x2, x2, x17
add v30.2d, v30.2d, v18.2d
adcs x9, x9, x2
ldr x2, [x0, #80]
and x2, x2, x17
cmeq v31.2d, v30.2d, v19.2d
adcs x10, x10, x2
ldr x2, [x0, #88]
and x2, x2, x17
ldr q24, [x30, #4128]
adcs x11, x11, x2
ldr x2, [x0, #96]
and x2, x2, x17
ldr q25, [x30, #4144]
adcs x12, x12, x2
ldr x2, [x0, #104]
and x2, x2, x17
ldr q26, [x30, #4160]
adcs x13, x13, x2
str x8, [x0, #1216]
bit v4.16b, v24.16b, v31.16b
str x9, [x0, #1224]
str x10, [x0, #1232]
str x11, [x0, #1240]
bit v5.16b, v25.16b, v31.16b
str x12, [x0, #1248]
str x13, [x0, #1256]
movz x7, #0, lsl #0
bit v6.16b, v26.16b, v31.16b
ldr x8, [x0, #1264]
ldr x9, [x0, #1272]
ldr x10, [x0, #1280]
add v17.2d, v17.2d, v18.2d
ldr x11, [x0, #1288]
ldr x12, [x0, #1296]
ldr x13, [x0, #1304]
cmeq v16.2d, v17.2d, v19.2d
ldr x2, [x0, #784]
subs x8, x8, x2
ldr x2, [x0, #792]
ldr q20, [x30, #4224]
sbcs x9, x9, x2
ldr x2, [x0, #800]
ldr q21, [x30, #4240]
sbcs x10, x10, x2
ldr x2, [x0, #808]
sbcs x11, x11, x2
ldr q22, [x30, #4256]
ldr x2, [x0, #816]
sbcs x12, x12, x2
ldr x2, [x0, #824]
bit v0.16b, v20.16b, v16.16b
sbcs x13, x13, x2
sbc x17, x7, x7
ldr x2, [x0, #64]
bit v1.16b, v21.16b, v16.16b
and x2, x2, x17
adds x8, x8, x2
ldr x2, [x0, #72]
bit v2.16b, v22.16b, v16.16b
and x2, x2, x17
adcs x9, x9, x2
add v30.2d, v30.2d, v18.2d
ldr x2, [x0, #80]
and x2, x2, x17
adcs x10, x10, x2
cmeq v31.2d, v30.2d, v19.2d
ldr x2, [x0, #88]
and x2, x2, x17
adcs x11, x11, x2
ldr q24, [x30, #4320]
ldr x2, [x0, #96]
and x2, x2, x17
adcs x12, x12, x2
ldr q25, [x30, #4336]
ldr x2, [x0, #104]
and x2, x2, x17
adcs x13, x13, x2
ldr q26, [x30, #4352]
str x8, [x0, #1264]
str x9, [x0, #1272]
str x10, [x0, #1280]
bit v4.16b, v24.16b, v31.16b
str x11, [x0, #1288]
str x12, [x0, #1296]
bit v5.16b, v25.16b, v31.16b
str x13, [x0, #1304]
movz x7, #0, lsl #0
ldr x8, [x0, #1216]
bit v6.16b, v26.16b, v31.16b
ldr x9, [x0, #1224]
ldr x10, [x0, #1232]
ldr x16, [x0, #1240]
add v17.2d, v17.2d, v18.2d
ldr x24, [x0, #1248]
ldr x25, [x0, #1256]
mul x22, x8, x9
cmeq v16.2d, v17.2d, v19.2d
mul x23, x8, x10
mul x11, x8, x16
mul x12, x8, x24
ldr q20, [x30, #4416]
mul x13, x8, x25
umulh x2, x8, x9
adds x23, x23, x2
ldr q21, [x30, #4432]
umulh x2, x8, x10
adcs x11, x11, x2
ldr q22, [x30, #4448]
umulh x2, x8, x16
adcs x12, x12, x2
umulh x2, x8, x24
bit v0.16b, v20.16b, v16.16b
adcs x13, x13, x2
umulh x2, x8, x25
adc x14, x2, x7
bit v1.16b, v21.16b, v16.16b
mul x2, x9, x10
adds x11, x11, x2
mul x2, x9, x16
bit v2.16b, v22.16b, v16.16b
adcs x12, x12, x2
mul x2, x9, x24
adcs x13, x13, x2
add v30.2d, v30.2d, v18.2d
mul x2, x9, x25
adcs x14, x14, x2
cmeq v31.2d, v30.2d, v19.2d
adc x15, x7, x7
umulh x2, x9, x10
adds x12, x12, x2
ldr q24, [x30, #4512]
umulh x2, x9, x16
adcs x13, x13, x2
umulh x2, x9, x24
ldr q25, [x30, #4528]
adcs x14, x14, x2
umulh x2, x9, x25
adc x15, x15, x2
ldr q26, [x30, #4544]
mul x2, x10, x16
adds x13, x13, x2
mul x2, x10, x24
bit v4.16b, v24.16b, v31.16b
adcs x14, x14, x2
mul x2, x10, x25
adcs x15, x15, x2
bit v5.16b, v25.16b, v31.16b
adc x21, x7, x7
umulh x2, x10, x16
bit v6.16b, v26.16b, v31.16b
adds x14, x14, x2
umulh x2, x10, x24
adcs x15, x15, x2
add v17.2d, v17.2d, v18.2d
umulh x2, x10, x25
adc x21, x21, x2
mul x2, x16, x24
cmeq v16.2d, v17.2d, v19.2d
adds x15, x15, x2
mul x2, x16, x25
adcs x21, x21, x2
ldr q20, [x30, #4608]
adc x4, x7, x7
umulh x2, x16, x24
adds x21, x21, x2
ldr q21, [x30, #4624]
umulh x2, x16, x25
adc x4, x4, x2
ldr q22, [x30, #4640]
mul x2, x24, x25
adds x4, x4, x2
umulh x2, x24, x25
bit v0.16b, v20.16b, v16.16b
adc x5, x2, x7
adds x22, x22, x22
adcs x23, x23, x23
bit v1.16b, v21.16b, v16.16b
adcs x11, x11, x11
adcs x12, x12, x12
adcs x13, x13, x13
bit v2.16b, v22.16b, v16.16b
adcs x14, x14, x14
adcs x15, x15, x15
adcs x21, x21, x21
add v30.2d, v30.2d, v18.2d
adcs x4, x4, x4
adcs x5, x5, x5
adc x6, x7, x7
cmeq v31.2d, v30.2d, v19.2d
mul x17, x8, x8
umulh x2, x8, x8
ldr q24, [x30, #4704]
adds x22, x22, x2
mul x2, x9, x9
adcs x23, x23, x2
ldr q25, [x30, #4720]
umulh x2, x9, x9
adcs x11, x11, x2
mul x2, x10, x10
ldr q26, [x30, #4736]
adcs x12, x12, x2
umulh x2, x10, x10
adcs x13, x13, x2
bit v4.16b, v24.16b, v31.16b
mul x2, x16, x16
adcs x14, x14, x2
umulh x2, x16, x16
bit v5.16b, v25.16b, v31.16b
adcs x15, x15, x2
mul x2, x24, x24
adcs x21, x21, x2
bit v6.16b, v26.16b, v31.16b
umulh x2, x24, x24
adcs x4, x4, x2
add v17.2d, v17.2d, v18.2d
mul x2, x25, x25
adcs x5, x5, x2
umulh x2, x25, x25
cmeq v16.2d, v17.2d, v19.2d
adc x6, x6, x2
lsl x8, x17, #32
extr x1, x22, x17, #32
ldr q20, [x30, #4800]
adds x8, x17, x8
adc x1, x22, x1
add x9, x1, x17
ldr q21, [x30, #4816]
lsl x17, x8, #32
extr x1, x9, x8, #32
lsr x2, x9, #32
ldr q22, [x30, #4832]
adds x3, x9, x17
adcs x16, x8, x1
bit v0.16b, v20.16b, v16.16b
adcs x24, x9, x2
adc x25, x7, x7
subs x17, x8, x17
bit v1.16b, v21.16b, v16.16b
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
bit v2.16b, v22.16b, v16.16b
sbc x25, x25, x7
subs x23, x23, x16
sbcs x11, x11, x24
add v30.2d, v30.2d, v18.2d
sbcs x12, x12, x25
sbcs x13, x13, x7
sbcs x8, x8, x7
cmeq v31.2d, v30.2d, v19.2d
sbc x9, x9, x7
lsl x10, x23, #32
extr x1, x11, x23, #32
ldr q24, [x30, #4896]
adds x10, x23, x10
adc x1, x11, x1
ldr q25, [x30, #4912]
add x22, x1, x23
lsl x23, x10, #32
extr x1, x22, x10, #32
ldr q26, [x30, #4928]
lsr x2, x22, #32
adds x3, x22, x23
adcs x16, x10, x1
bit v4.16b, v24.16b, v31.16b
adcs x24, x22, x2
adc x25, x7, x7
subs x23, x10, x23
bit v5.16b, v25.16b, v31.16b
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
bit v6.16b, v26.16b, v31.16b
sbc x25, x25, x7
subs x12, x12, x16
add v17.2d, v17.2d, v18.2d
sbcs x13, x13, x24
sbcs x8, x8, x25
sbcs x9, x9, x7
cmeq v16.2d, v17.2d, v19.2d
sbcs x10, x10, x7
sbc x22, x22, x7
lsl x11, x12, #32
ldr q20, [x30, #4992]
extr x1, x13, x12, #32
adds x11, x12, x11
adc x1, x13, x1
ldr q21, [x30, #5008]
add x12, x1, x12
lsl x13, x11, #32
extr x1, x12, x11, #32
ldr q22, [x30, #5024]
lsr x2, x12, #32
adds x3, x12, x13
adcs x16, x11, x1
bit v0.16b, v20.16b, v16.16b
adcs x24, x12, x2
adc x25, x7, x7
bit v1.16b, v21.16b, v16.16b
subs x13, x11, x13
sbcs x3, x3, x1
sbcs x16, x16, x2
bit v2.16b, v22.16b, v16.16b
sbcs x24, x24, x7
sbc x25, x25, x7
subs x8, x8, x16
add v30.2d, v30.2d, v18.2d
sbcs x9, x9, x24
sbcs x10, x10, x25
sbcs x22, x22, x7
cmeq v31.2d, v30.2d, v19.2d
sbcs x11, x11, x7
sbc x12, x12, x7
adds x8, x8, x14
ldr q24, [x30, #5088]
adcs x9, x9, x15
adcs x10, x10, x21
adcs x22, x22, x4
ldr q25, [x30, #5104]
adcs x11, x11, x5
adcs x12, x12, x6
ldr q26, [x30, #5120]
adc x13, x7, x7
ldr x2, [x0, #64]
subs x1, x8, x2
bit v4.16b, v24.16b, v31.16b
ldr x2, [x0, #72]
sbcs x3, x9, x2
ldr x2, [x0, #80]
bit v5.16b, v25.16b, v31.16b
sbcs x4, x10, x2
ldr x2, [x0, #88]
sbcs x5, x22, x2
bit v6.16b, v26.16b, v31.16b
ldr x2, [x0, #96]
sbcs x6, x11, x2
ldr x2, [x0, #104]
add v17.2d, v17.2d, v18.2d
sbcs x16, x12, x2
sbcs x2, x13, x7
cmeq v16.2d, v17.2d, v19.2d
csel x8, x1, x8, hs
csel x9, x3, x9, hs
csel x10, x4, x10, hs
ldr q20, [x30, #5184]
csel x22, x5, x22, hs
csel x11, x6, x11, hs
csel x12, x16, x12, hs
ldr q21, [x30, #5200]
str x8, [x0, #1312]
str x9, [x0, #1320]
str x10, [x0, #1328]
ldr q22, [x30, #5216]
str x22, [x0, #1336]
str x11, [x0, #1344]
str x12, [x0, #1352]
bit v0.16b, v20.16b, v16.16b
movz x7, #0, lsl #0
ldr x8, [x0, #1312]
ldr x9, [x0, #1320]
bit v1.16b, v21.16b, v16.16b
ldr x10, [x0, #1328]
ldr x16, [x0, #1336]
bit v2.16b, v22.16b, v16.16b
ldr x24, [x0, #1344]
ldr x25, [x0, #1352]
ldr x1, [x0, #1216]
add v30.2d, v30.2d, v18.2d
mul x17, x1, x8
mul x22, x1, x9
mul x23, x1, x10
cmeq v31.2d, v30.2d, v19.2d
mul x11, x1, x16
mul x12, x1, x24
mul x13, x1, x25
ldr q24, [x30, #5280]
umulh x2, x1, x8
adds x22, x22, x2
umulh x2, x1, x9
ldr q25, [x30, #5296]
adcs x23, x23, x2
umulh x2, x1, x10
ldr q26, [x30, #5312]
adcs x11, x11, x2
umulh x2, x1, x16
adcs x12, x12, x2
bit v4.16b, v24.16b, v31.16b
umulh x2, x1, x24
adcs x13, x13, x2
umulh x2, x1, x25
bit v5.16b, v25.16b, v31.16b
adc x14, x2, x7
ldr x1, [x0, #1224]
mul x2, x1, x8
bit v6.16b, v26.16b, v31.16b
adds x22, x22, x2
mul x2, x1, x9
adcs x23, x23, x2
add v17.2d, v17.2d, v18.2d
mul x2, x1, x10
adcs x11, x11, x2
mul x2, x1, x16
cmeq v16.2d, v17.2d, v19.2d
adcs x12, x12, x2
mul x2, x1, x24
ldr q20, [x30, #5376]
adcs x13, x13, x2
mul x2, x1, x25
adcs x14, x14, x2
ldr q21, [x30, #5392]
adc x15, x7, x7
umulh x2, x1, x8
adds x23, x23, x2
ldr q22, [x30, #5408]
umulh x2, x1, x9
adcs x11, x11, x2
umulh x2, x1, x10
bit v0.16b, v20.16b, v16.16b
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
bit v1.16b, v21.16b, v16.16b
umulh x2, x1, x24
adcs x14, x14, x2
umulh x2, x1, x25
bit v2.16b, v22.16b, v16.16b
adc x15, x15, x2
ldr x1, [x0, #1232]
add v30.2d, v30.2d, v18.2d
mul x2, x1, x8
adds x23, x23, x2
mul x2, x1, x9
cmeq v31.2d, v30.2d, v19.2d
adcs x11, x11, x2
mul x2, x1, x10
adcs x12, x12, x2
ldr q24, [x30, #5472]
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x24
ldr q25, [x30, #5488]
adcs x14, x14, x2
mul x2, x1, x25
adcs x15, x15, x2
ldr q26, [x30, #5504]
adc x21, x7, x7
umulh x2, x1, x8
bit v4.16b, v24.16b, v31.16b
adds x11, x11, x2
umulh x2, x1, x9
adcs x12, x12, x2
bit v5.16b, v25.16b, v31.16b
umulh x2, x1, x10
adcs x13, x13, x2
umulh x2, x1, x16
bit v6.16b, v26.16b, v31.16b
adcs x14, x14, x2
umulh x2, x1, x24
adcs x15, x15, x2
add v17.2d, v17.2d, v18.2d
umulh x2, x1, x25
adc x21, x21, x2
ldr x1, [x0, #1240]
cmeq v16.2d, v17.2d, v19.2d
mul x2, x1, x8
adds x11, x11, x2
mul x2, x1, x9
ldr q20, [x30, #5568]
adcs x12, x12, x2
mul x2, x1, x10
ldr q21, [x30, #5584]
adcs x13, x13, x2
mul x2, x1, x16
adcs x14, x14, x2
ldr q22, [x30, #5600]
mul x2, x1, x24
adcs x15, x15, x2
mul x2, x1, x25
bit v0.16b, v20.16b, v16.16b
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x1, x8
bit v1.16b, v21.16b, v16.16b
adds x12, x12, x2
umulh x2, x1, x9
adcs x13, x13, x2
bit v2.16b, v22.16b, v16.16b
umulh x2, x1, x10
adcs x14, x14, x2
add v30.2d, v30.2d, v18.2d
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x24
cmeq v31.2d, v30.2d, v19.2d
adcs x21, x21, x2
umulh x2, x1, x25
adc x4, x4, x2
ldr q24, [x30, #5664]
ldr x1, [x0, #1248]
mul x2, x1, x8
adds x12, x12, x2
ldr q25, [x30, #5680]
mul x2, x1, x9
adcs x13, x13, x2
mul x2, x1, x10
ldr q26, [x30, #5696]
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
bit v4.16b, v24.16b, v31.16b
mul x2, x1, x24
adcs x21, x21, x2
bit v5.16b, v25.16b, v31.16b
mul x2, x1, x25
adcs x4, x4, x2
adc x5, x7, x7
bit v6.16b, v26.16b, v31.16b
umulh x2, x1, x8
adds x13, x13, x2
umulh x2, x1, x9
add v17.2d, v17.2d, v18.2d
adcs x14, x14, x2
umulh x2, x1, x10
adcs x15, x15, x2
cmeq v16.2d, v17.2d, v19.2d
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x24
ldr q20, [x30, #5760]
adcs x4, x4, x2
umulh x2, x1, x25
ldr q21, [x30, #5776]
adc x5, x5, x2
ldr x1, [x0, #1256]
mul x2, x1, x8
ldr q22, [x30, #5792]
adds x13, x13, x2
mul x2, x1, x9
adcs x14, x14, x2
bit v0.16b, v20.16b, v16.16b
mul x2, x1, x10
adcs x15, x15, x2
mul x2, x1, x16
bit v1.16b, v21.16b, v16.16b
adcs x21, x21, x2
mul x2, x1, x24
adcs x4, x4, x2
bit v2.16b, v22.16b, v16.16b
mul x2, x1, x25
adcs x5, x5, x2
adc x6, x7, x7
add v30.2d, v30.2d, v18.2d
umulh x2, x1, x8
adds x14, x14, x2
cmeq v31.2d, v30.2d, v19.2d
umulh x2, x1, x9
adcs x15, x15, x2
umulh x2, x1, x10
ldr q24, [x30, #5856]
adcs x21, x21, x2
umulh x2, x1, x16
adcs x4, x4, x2
ldr q25, [x30, #5872]
umulh x2, x1, x24
adcs x5, x5, x2
umulh x2, x1, x25
ldr q26, [x30, #5888]
adc x6, x6, x2
lsl x8, x17, #32
extr x1, x22, x17, #32
bit v4.16b, v24.16b, v31.16b
adds x8, x17, x8
adc x1, x22, x1
add x9, x1, x17
bit v5.16b, v25.16b, v31.16b
lsl x17, x8, #32
extr x1, x9, x8, #32
bit v6.16b, v26.16b, v31.16b
lsr x2, x9, #32
adds x3, x9, x17
adcs x16, x8, x1
add v17.2d, v17.2d, v18.2d
adcs x24, x9, x2
adc x25, x7, x7
subs x17, x8, x17
cmeq v16.2d, v17.2d, v19.2d
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
ldr q20, [x30, #5952]
sbc x25, x25, x7
subs x23, x23, x16
sbcs x11, x11, x24
ldr q21, [x30, #5968]
sbcs x12, x12, x25
sbcs x13, x13, x7
ldr q22, [x30, #5984]
sbcs x8, x8, x7
sbc x9, x9, x7
lsl x10, x23, #32
bit v0.16b, v20.16b, v16.16b
extr x1, x11, x23, #32
adds x10, x23, x10
adc x1, x11, x1
bit v1.16b, v21.16b, v16.16b
add x22, x1, x23
lsl x23, x10, #32
extr x1, x22, x10, #32
bit v2.16b, v22.16b, v16.16b
lsr x2, x22, #32
adds x3, x22, x23
adcs x16, x10, x1
add v30.2d, v30.2d, v18.2d
adcs x24, x22, x2
adc x25, x7, x7
subs x23, x10, x23
cmeq v31.2d, v30.2d, v19.2d
sbcs x3, x3, x1
sbcs x16, x16, x2
ldr q24, [x30, #6048]
sbcs x24, x24, x7
sbc x25, x25, x7
subs x12, x12, x16
ldr q25, [x30, #6064]
sbcs x13, x13, x24
sbcs x8, x8, x25
sbcs x9, x9, x7
ldr q26, [x30, #6080]
sbcs x10, x10, x7
sbc x22, x22, x7
lsl x11, x12, #32
bit v4.16b, v24.16b, v31.16b
extr x1, x13, x12, #32
adds x11, x12, x11
adc x1, x13, x1
bit v5.16b, v25.16b, v31.16b
add x12, x1, x12
lsl x13, x11, #32
bit v6.16b, v26.16b, v31.16b
extr x1, x12, x11, #32
lsr x2, x12, #32
adds x3, x12, x13
orr v0.16b, v0.16b, v4.16b
adcs x16, x11, x1
adcs x24, x12, x2
adc x25, x7, x7
orr v1.16b, v1.16b, v5.16b
subs x13, x11, x13
sbcs x3, x3, x1
sbcs x16, x16, x2
orr v2.16b, v2.16b, v6.16b
sbcs x24, x24, x7
sbc x25, x25, x7
subs x8, x8, x16
mov v3.16b, v0.16b
sbcs x9, x9, x24
sbcs x10, x10, x25
sbcs x22, x22, x7
mov v7.16b, v1.16b
sbcs x11, x11, x7
sbc x12, x12, x7
mov v23.16b, v2.16b
adds x8, x8, x14
adcs x9, x9, x15
adcs x10, x10, x21
movi v17.2d, #0
adcs x22, x22, x4
adcs x11, x11, x5
adcs x12, x12, x6
sub v17.2d, v17.2d, v28.2d
adc x13, x7, x7
ldr x2, [x0, #64]
subs x1, x8, x2
movi v30.2d, #0
ldr x2, [x0, #72]
sbcs x3, x9, x2
ldr x2, [x0, #80]
movi v0.2d, #0
sbcs x4, x10, x2
ldr x2, [x0, #88]
sbcs x5, x22, x2
movi v1.2d, #0
ldr x2, [x0, #96]
sbcs x6, x11, x2
movi v2.2d, #0
ldr x2, [x0, #104]
sbcs x16, x12, x2
sbcs x2, x13, x7
movi v4.2d, #0
csel x8, x1, x8, hs
csel x9, x3, x9, hs
csel x10, x4, x10, hs
movi v5.2d, #0
csel x22, x5, x22, hs
csel x11, x6, x11, hs
csel x12, x16, x12, hs
movi v6.2d, #0
str x8, [x0, #1360]
str x9, [x0, #1368]
str x10, [x0, #1376]
add v17.2d, v17.2d, v18.2d
str x22, [x0, #1384]
str x11, [x0, #1392]
cmeq v16.2d, v17.2d, v19.2d
str x12, [x0, #1400]
movz x7, #0, lsl #0
ldr x8, [x0, #1312]
ldr q20, [x30, #48]
ldr x9, [x0, #1320]
ldr x10, [x0, #1328]
ldr x16, [x0, #1336]
ldr q21, [x30, #64]
ldr x24, [x0, #1344]
ldr x25, [x0, #1352]
ldr x1, [x0, #736]
ldr q22, [x30, #80]
mul x17, x1, x8
mul x22, x1, x9
mul x23, x1, x10
bit v0.16b, v20.16b, v16.16b
mul x11, x1, x16
mul x12, x1, x24
mul x13, x1, x25
bit v1.16b, v21.16b, v16.16b
umulh x2, x1, x8
adds x22, x22, x2
bit v2.16b, v22.16b, v16.16b
umulh x2, x1, x9
adcs x23, x23, x2
umulh x2, x1, x10
add v30.2d, v30.2d, v18.2d
adcs x11, x11, x2
umulh x2, x1, x16
adcs x12, x12, x2
cmeq v31.2d, v30.2d, v19.2d
umulh x2, x1, x24
adcs x13, x13, x2
umulh x2, x1, x25
ldr q24, [x30, #144]
adc x14, x2, x7
ldr x1, [x0, #744]
mul x2, x1, x8
ldr q25, [x30, #160]
adds x22, x22, x2
mul x2, x1, x9
ldr q26, [x30, #176]
adcs x23, x23, x2
mul x2, x1, x10
adcs x11, x11, x2
bit v4.16b, v24.16b, v31.16b
mul x2, x1, x16
adcs x12, x12, x2
mul x2, x1, x24
bit v5.16b, v25.16b, v31.16b
adcs x13, x13, x2
mul x2, x1, x25
adcs x14, x14, x2
bit v6.16b, v26.16b, v31.16b
adc x15, x7, x7
umulh x2, x1, x8
adds x23, x23, x2
add v17.2d, v17.2d, v18.2d
umulh x2, x1, x9
adcs x11, x11, x2
umulh x2, x1, x10
cmeq v16.2d, v17.2d, v19.2d
adcs x12, x12, x2
umulh x2, x1, x16
ldr q20, [x30, #240]
adcs x13, x13, x2
umulh x2, x1, x24
adcs x14, x14, x2
ldr q21, [x30, #256]
umulh x2, x1, x25
adc x15, x15, x2
ldr x1, [x0, #752]
ldr q22, [x30, #272]
mul x2, x1, x8
adds x23, x23, x2
mul x2, x1, x9
bit v0.16b, v20.16b, v16.16b
adcs x11, x11, x2
mul x2, x1, x10
adcs x12, x12, x2
bit v1.16b, v21.16b, v16.16b
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x24
bit v2.16b, v22.16b, v16.16b
adcs x14, x14, x2
mul x2, x1, x25
add v30.2d, v30.2d, v18.2d
adcs x15, x15, x2
adc x21, x7, x7
umulh x2, x1, x8
cmeq v31.2d, v30.2d, v19.2d
adds x11, x11, x2
umulh x2, x1, x9
adcs x12, x12, x2
ldr q24, [x30, #336]
umulh x2, x1, x10
adcs x13, x13, x2
umulh x2, x1, x16
ldr q25, [x30, #352]
adcs x14, x14, x2
umulh x2, x1, x24
adcs x15, x15, x2
ldr q26, [x30, #368]
umulh x2, x1, x25
adc x21, x21, x2
bit v4.16b, v24.16b, v31.16b
ldr x1, [x0, #760]
mul x2, x1, x8
adds x11, x11, x2
bit v5.16b, v25.16b, v31.16b
mul x2, x1, x9
adcs x12, x12, x2
mul x2, x1, x10
bit v6.16b, v26.16b, v31.16b
adcs x13, x13, x2
mul x2, x1, x16
adcs x14, x14, x2
add v17.2d, v17.2d, v18.2d
mul x2, x1, x24
adcs x15, x15, x2
mul x2, x1, x25
cmeq v16.2d, v17.2d, v19.2d
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x1, x8
ldr q20, [x30, #432]
adds x12, x12, x2
umulh x2, x1, x9
ldr q21, [x30, #448]
adcs x13, x13, x2
umulh x2, x1, x10
adcs x14, x14, x2
ldr q22, [x30, #464]
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x24
bit v0.16b, v20.16b, v16.16b
adcs x21, x21, x2
umulh x2, x1, x25
adc x4, x4, x2
bit v1.16b, v21.16b, v16.16b
ldr x1, [x0, #768]
mul x2, x1, x8
adds x12, x12, x2
bit v2.16b, v22.16b, v16.16b
mul x2, x1, x9
adcs x13, x13, x2
add v30.2d, v30.2d, v18.2d
mul x2, x1, x10
adcs x14, x14, x2
mul x2, x1, x16
cmeq v31.2d, v30.2d, v19.2d
adcs x15, x15, x2
mul x2, x1, x24
adcs x21, x21, x2
ldr q24, [x30, #528]
mul x2, x1, x25
adcs x4, x4, x2
adc x5, x7, x7
ldr q25, [x30, #544]
umulh x2, x1, x8
adds x13, x13, x2
umulh x2, x1, x9
ldr q26, [x30, #560]
adcs x14, x14, x2
umulh x2, x1, x10
adcs x15, x15, x2
bit v4.16b, v24.16b, v31.16b
umulh x2, x1, x16
adcs x21, x21, x2
bit v5.16b, v25.16b, v31.16b
umulh x2, x1, x24
adcs x4, x4, x2
umulh x2, x1, x25
bit v6.16b, v26.16b, v31.16b
adc x5, x5, x2
ldr x1, [x0, #776]
mul x2, x1, x8
add v17.2d, v17.2d, v18.2d
adds x13, x13, x2
mul x2, x1, x9
adcs x14, x14, x2
cmeq v16.2d, v17.2d, v19.2d
mul x2, x1, x10
adcs x15, x15, x2
mul x2, x1, x16
ldr q20, [x30, #624]
adcs x21, x21, x2
mul x2, x1, x24
ldr q21, [x30, #640]
adcs x4, x4, x2
mul x2, x1, x25
adcs x5, x5, x2
ldr q22, [x30, #656]
adc x6, x7, x7
umulh x2, x1, x8
adds x14, x14, x2
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x9
adcs x15, x15, x2
umulh x2, x1, x10
bit v1.16b, v21.16b, v16.16b
adcs x21, x21, x2
umulh x2, x1, x16
adcs x4, x4, x2
bit v2.16b, v22.16b, v16.16b
umulh x2, x1, x24
adcs x5, x5, x2
umulh x2, x1, x25
add v30.2d, v30.2d, v18.2d
adc x6, x6, x2
lsl x8, x17, #32
cmeq v31.2d, v30.2d, v19.2d
extr x1, x22, x17, #32
adds x8, x17, x8
adc x1, x22, x1
ldr q24, [x30, #720]
add x9, x1, x17
lsl x17, x8, #32
extr x1, x9, x8, #32
ldr q25, [x30, #736]
lsr x2, x9, #32
adds x3, x9, x17
adcs x16, x8, x1
ldr q26, [x30, #752]
adcs x24, x9, x2
adc x25, x7, x7
subs x17, x8, x17
bit v4.16b, v24.16b, v31.16b
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
bit v5.16b, v25.16b, v31.16b
sbc x25, x25, x7
subs x23, x23, x16
bit v6.16b, v26.16b, v31.16b
sbcs x11, x11, x24
sbcs x12, x12, x25
sbcs x13, x13, x7
add v17.2d, v17.2d, v18.2d
sbcs x8, x8, x7
sbc x9, x9, x7
lsl x10, x23, #32
cmeq v16.2d, v17.2d, v19.2d
extr x1, x11, x23, #32
adds x10, x23, x10
adc x1, x11, x1
ldr q20, [x30, #816]
add x22, x1, x23
lsl x23, x10, #32
extr x1, x22, x10, #32
ldr q21, [x30, #832]
lsr x2, x22, #32
adds x3, x22, x23
ldr q22, [x30, #848]
adcs x16, x10, x1
adcs x24, x22, x2
adc x25, x7, x7
bit v0.16b, v20.16b, v16.16b
subs x23, x10, x23
sbcs x3, x3, x1
sbcs x16, x16, x2
bit v1.16b, v21.16b, v16.16b
sbcs x24, x24, x7
sbc x25, x25, x7
subs x12, x12, x16
bit v2.16b, v22.16b, v16.16b
sbcs x13, x13, x24
sbcs x8, x8, x25
sbcs x9, x9, x7
add v30.2d, v30.2d, v18.2d
sbcs x10, x10, x7
sbc x22, x22, x7
lsl x11, x12, #32
cmeq v31.2d, v30.2d, v19.2d
extr x1, x13, x12, #32
adds x11, x12, x11
ldr q24, [x30, #912]
adc x1, x13, x1
add x12, x1, x12
lsl x13, x11, #32
ldr q25, [x30, #928]
extr x1, x12, x11, #32
lsr x2, x12, #32
adds x3, x12, x13
ldr q26, [x30, #944]
adcs x16, x11, x1
adcs x24, x12, x2
adc x25, x7, x7
bit v4.16b, v24.16b, v31.16b
subs x13, x11, x13
sbcs x3, x3, x1
sbcs x16, x16, x2
bit v5.16b, v25.16b, v31.16b
sbcs x24, x24, x7
sbc x25, x25, x7
bit v6.16b, v26.16b, v31.16b
subs x8, x8, x16
sbcs x9, x9, x24
sbcs x10, x10, x25
add v17.2d, v17.2d, v18.2d
sbcs x22, x22, x7
sbcs x11, x11, x7
sbc x12, x12, x7
cmeq v16.2d, v17.2d, v19.2d
adds x8, x8, x14
adcs x9, x9, x15
adcs x10, x10, x21
ldr q20, [x30, #1008]
adcs x22, x22, x4
adcs x11, x11, x5
adcs x12, x12, x6
ldr q21, [x30, #1024]
adc x13, x7, x7
ldr x2, [x0, #64]
subs x1, x8, x2
ldr q22, [x30, #1040]
ldr x2, [x0, #72]
sbcs x3, x9, x2
bit v0.16b, v20.16b, v16.16b
ldr x2, [x0, #80]
sbcs x4, x10, x2
ldr x2, [x0, #88]
bit v1.16b, v21.16b, v16.16b
sbcs x5, x22, x2
ldr x2, [x0, #96]
sbcs x6, x11, x2
bit v2.16b, v22.16b, v16.16b
ldr x2, [x0, #104]
sbcs x16, x12, x2
sbcs x2, x13, x7
add v30.2d, v30.2d, v18.2d
csel x8, x1, x8, hs
csel x9, x3, x9, hs
csel x10, x4, x10, hs
cmeq v31.2d, v30.2d, v19.2d
csel x22, x5, x22, hs
csel x11, x6, x11, hs
csel x12, x16, x12, hs
ldr q24, [x30, #1104]
str x8, [x0, #1312]
str x9, [x0, #1320]
ldr q25, [x30, #1120]
str x10, [x0, #1328]
str x22, [x0, #1336]
str x11, [x0, #1344]
ldr q26, [x30, #1136]
str x12, [x0, #1352]
movz x7, #0, lsl #0
ldr x8, [x0, #1264]
bit v4.16b, v24.16b, v31.16b
ldr x9, [x0, #1272]
ldr x10, [x0, #1280]
ldr x16, [x0, #1288]
bit v5.16b, v25.16b, v31.16b
ldr x24, [x0, #1296]
ldr x25, [x0, #1304]
mul x22, x8, x9
bit v6.16b, v26.16b, v31.16b
mul x23, x8, x10
mul x11, x8, x16
add v17.2d, v17.2d, v18.2d
mul x12, x8, x24
mul x13, x8, x25
umulh x2, x8, x9
cmeq v16.2d, v17.2d, v19.2d
adds x23, x23, x2
umulh x2, x8, x10
adcs x11, x11, x2
ldr q20, [x30, #1200]
umulh x2, x8, x16
adcs x12, x12, x2
umulh x2, x8, x24
ldr q21, [x30, #1216]
adcs x13, x13, x2
umulh x2, x8, x25
adc x14, x2, x7
ldr q22, [x30, #1232]
mul x2, x9, x10
adds x11, x11, x2
mul x2, x9, x16
bit v0.16b, v20.16b, v16.16b
adcs x12, x12, x2
mul x2, x9, x24
bit v1.16b, v21.16b, v16.16b
adcs x13, x13, x2
mul x2, x9, x25
adcs x14, x14, x2
bit v2.16b, v22.16b, v16.16b
adc x15, x7, x7
umulh x2, x9, x10
adds x12, x12, x2
add v30.2d, v30.2d, v18.2d
umulh x2, x9, x16
adcs x13, x13, x2
umulh x2, x9, x24
cmeq v31.2d, v30.2d, v19.2d
adcs x14, x14, x2
umulh x2, x9, x25
adc x15, x15, x2
ldr q24, [x30, #1296]
mul x2, x10, x16
adds x13, x13, x2
ldr q25, [x30, #1312]
mul x2, x10, x24
adcs x14, x14, x2
mul x2, x10, x25
ldr q26, [x30, #1328]
adcs x15, x15, x2
adc x21, x7, x7
umulh x2, x10, x16
bit v4.16b, v24.16b, v31.16b
adds x14, x14, x2
umulh x2, x10, x24
adcs x15, x15, x2
bit v5.16b, v25.16b, v31.16b
umulh x2, x10, x25
adc x21, x21, x2
mul x2, x16, x24
bit v6.16b, v26.16b, v31.16b
adds x15, x15, x2
mul x2, x16, x25
adcs x21, x21, x2
add v17.2d, v17.2d, v18.2d
adc x4, x7, x7
umulh x2, x16, x24
cmeq v16.2d, v17.2d, v19.2d
adds x21, x21, x2
umulh x2, x16, x25
adc x4, x4, x2
ldr q20, [x30, #1392]
mul x2, x24, x25
adds x4, x4, x2
umulh x2, x24, x25
ldr q21, [x30, #1408]
adc x5, x2, x7
adds x22, x22, x22
adcs x23, x23, x23
ldr q22, [x30, #1424]
adcs x11, x11, x11
adcs x12, x12, x12
adcs x13, x13, x13
bit v0.16b, v20.16b, v16.16b
adcs x14, x14, x14
adcs x15, x15, x15
adcs x21, x21, x21
bit v1.16b, v21.16b, v16.16b
adcs x4, x4, x4
adcs x5, x5, x5
bit v2.16b, v22.16b, v16.16b
adc x6, x7, x7
mul x17, x8, x8
umulh x2, x8, x8
add v30.2d, v30.2d, v18.2d
adds x22, x22, x2
mul x2, x9, x9
adcs x23, x23, x2
cmeq v31.2d, v30.2d, v19.2d
umulh x2, x9, x9
adcs x11, x11, x2
mul x2, x10, x10
ldr q24, [x30, #1488]
adcs x12, x12, x2
umulh x2, x10, x10
adcs x13, x13, x2
ldr q25, [x30, #1504]
mul x2, x16, x16
adcs x14, x14, x2
ldr q26, [x30, #1520]
umulh x2, x16, x16
adcs x15, x15, x2
mul x2, x24, x24
bit v4.16b, v24.16b, v31.16b
adcs x21, x21, x2
umulh x2, x24, x24
adcs x4, x4, x2
bit v5.16b, v25.16b, v31.16b
mul x2, x25, x25
adcs x5, x5, x2
umulh x2, x25, x25
bit v6.16b, v26.16b, v31.16b
adc x6, x6, x2
lsl x8, x17, #32
extr x1, x22, x17, #32
add v17.2d, v17.2d, v18.2d
adds x8, x17, x8
adc x1, x22, x1
add x9, x1, x17
cmeq v16.2d, v17.2d, v19.2d
lsl x17, x8, #32
extr x1, x9, x8, #32
ldr q20, [x30, #1584]
lsr x2, x9, #32
adds x3, x9, x17
adcs x16, x8, x1
ldr q21, [x30, #1600]
adcs x24, x9, x2
adc x25, x7, x7
subs x17, x8, x17
ldr q22, [x30, #1616]
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
bit v0.16b, v20.16b, v16.16b
sbc x25, x25, x7
subs x23, x23, x16
sbcs x11, x11, x24
bit v1.16b, v21.16b, v16.16b
sbcs x12, x12, x25
sbcs x13, x13, x7
bit v2.16b, v22.16b, v16.16b
sbcs x8, x8, x7
sbc x9, x9, x7
lsl x10, x23, #32
add v30.2d, v30.2d, v18.2d
extr x1, x11, x23, #32
adds x10, x23, x10
adc x1, x11, x1
cmeq v31.2d, v30.2d, v19.2d
add x22, x1, x23
lsl x23, x10, #32
extr x1, x22, x10, #32
ldr q24, [x30, #1680]
lsr x2, x22, #32
adds x3, x22, x23
adcs x16, x10, x1
ldr q25, [x30, #1696]
adcs x24, x22, x2
adc x25, x7, x7
subs x23, x10, x23
ldr q26, [x30, #1712]
sbcs x3, x3, x1
sbcs x16, x16, x2
bit v4.16b, v24.16b, v31.16b
sbcs x24, x24, x7
sbc x25, x25, x7
subs x12, x12, x16
bit v5.16b, v25.16b, v31.16b
sbcs x13, x13, x24
sbcs x8, x8, x25
sbcs x9, x9, x7
bit v6.16b, v26.16b, v31.16b
sbcs x10, x10, x7
sbc x22, x22, x7
lsl x11, x12, #32
add v17.2d, v17.2d, v18.2d
extr x1, x13, x12, #32
adds x11, x12, x11
adc x1, x13, x1
cmeq v16.2d, v17.2d, v19.2d
add x12, x1, x12
lsl x13, x11, #32
extr x1, x12, x11, #32
ldr q20, [x30, #1776]
lsr x2, x12, #32
adds x3, x12, x13
ldr q21, [x30, #1792]
adcs x16, x11, x1
adcs x24, x12, x2
adc x25, x7, x7
ldr q22, [x30, #1808]
subs x13, x11, x13
sbcs x3, x3, x1
sbcs x16, x16, x2
bit v0.16b, v20.16b, v16.16b
sbcs x24, x24, x7
sbc x25, x25, x7
subs x8, x8, x16
bit v1.16b, v21.16b, v16.16b
sbcs x9, x9, x24
sbcs x10, x10, x25
sbcs x22, x22, x7
bit v2.16b, v22.16b, v16.16b
sbcs x11, x11, x7
sbc x12, x12, x7
add v30.2d, v30.2d, v18.2d
adds x8, x8, x14
adcs x9, x9, x15
adcs x10, x10, x21
cmeq v31.2d, v30.2d, v19.2d
adcs x22, x22, x4
adcs x11, x11, x5
adcs x12, x12, x6
ldr q24, [x30, #1872]
adc x13, x7, x7
ldr x2, [x0, #64]
subs x1, x8, x2
ldr q25, [x30, #1888]
ldr x2, [x0, #72]
sbcs x3, x9, x2
ldr x2, [x0, #80]
ldr q26, [x30, #1904]
sbcs x4, x10, x2
ldr x2, [x0, #88]
sbcs x5, x22, x2
bit v4.16b, v24.16b, v31.16b
ldr x2, [x0, #96]
sbcs x6, x11, x2
bit v5.16b, v25.16b, v31.16b
ldr x2, [x0, #104]
sbcs x16, x12, x2
sbcs x2, x13, x7
bit v6.16b, v26.16b, v31.16b
csel x8, x1, x8, hs
csel x9, x3, x9, hs
csel x10, x4, x10, hs
add v17.2d, v17.2d, v18.2d
csel x22, x5, x22, hs
csel x11, x6, x11, hs
csel x12, x16, x12, hs
cmeq v16.2d, v17.2d, v19.2d
str x8, [x0, #880]
str x9, [x0, #888]
str x10, [x0, #896]
ldr q20, [x30, #1968]
str x22, [x0, #904]
str x11, [x0, #912]
ldr q21, [x30, #1984]
str x12, [x0, #920]
movz x7, #0, lsl #0
ldr x8, [x0, #880]
ldr q22, [x30, #2000]
ldr x9, [x0, #888]
ldr x10, [x0, #896]
ldr x11, [x0, #904]
bit v0.16b, v20.16b, v16.16b
ldr x12, [x0, #912]
ldr x13, [x0, #920]
ldr x2, [x0, #1360]
bit v1.16b, v21.16b, v16.16b
subs x8, x8, x2
ldr x2, [x0, #1368]
sbcs x9, x9, x2
bit v2.16b, v22.16b, v16.16b
ldr x2, [x0, #1376]
sbcs x10, x10, x2
ldr x2, [x0, #1384]
add v30.2d, v30.2d, v18.2d
sbcs x11, x11, x2
ldr x2, [x0, #1392]
cmeq v31.2d, v30.2d, v19.2d
sbcs x12, x12, x2
ldr x2, [x0, #1400]
sbcs x13, x13, x2
ldr q24, [x30, #2064]
sbc x17, x7, x7
ldr x2, [x0, #64]
and x2, x2, x17
ldr q25, [x30, #2080]
adds x8, x8, x2
ldr x2, [x0, #72]
and x2, x2, x17
ldr q26, [x30, #2096]
adcs x9, x9, x2
ldr x2, [x0, #80]
and x2, x2, x17
bit v4.16b, v24.16b, v31.16b
adcs x10, x10, x2
ldr x2, [x0, #88]
bit v5.16b, v25.16b, v31.16b
and x2, x2, x17
adcs x11, x11, x2
ldr x2, [x0, #96]
bit v6.16b, v26.16b, v31.16b
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #104]
add v17.2d, v17.2d, v18.2d
and x2, x2, x17
adcs x13, x13, x2
str x8, [x0, #880]
cmeq v16.2d, v17.2d, v19.2d
str x9, [x0, #888]
str x10, [x0, #896]
str x11, [x0, #904]
ldr q20, [x30, #2160]
str x12, [x0, #912]
str x13, [x0, #920]
movz x7, #0, lsl #0
ldr q21, [x30, #2176]
ldr x8, [x0, #1312]
ldr x9, [x0, #1320]
ldr q22, [x30, #2192]
ldr x10, [x0, #1328]
ldr x11, [x0, #1336]
ldr x12, [x0, #1344]
bit v0.16b, v20.16b, v16.16b
ldr x13, [x0, #1352]
ldr x2, [x0, #1312]
adds x8, x8, x2
bit v1.16b, v21.16b, v16.16b
ldr x2, [x0, #1320]
adcs x9, x9, x2
ldr x2, [x0, #1328]
bit v2.16b, v22.16b, v16.16b
adcs x10, x10, x2
ldr x2, [x0, #1336]
adcs x11, x11, x2
add v30.2d, v30.2d, v18.2d
ldr x2, [x0, #1344]
adcs x12, x12, x2
ldr x2, [x0, #1352]
cmeq v31.2d, v30.2d, v19.2d
adcs x13, x13, x2
adc x14, x7, x7
ldr q24, [x30, #2256]
ldr x2, [x0, #64]
subs x1, x8, x2
ldr x2, [x0, #72]
ldr q25, [x30, #2272]
sbcs x3, x9, x2
ldr x2, [x0, #80]
sbcs x4, x10, x2
ldr q26, [x30, #2288]
ldr x2, [x0, #88]
sbcs x5, x11, x2
ldr x2, [x0, #96]
bit v4.16b, v24.16b, v31.16b
sbcs x6, x12, x2
ldr x2, [x0, #104]
sbcs x16, x13, x2
bit v5.16b, v25.16b, v31.16b
sbcs x2, x14, x7
csel x8, x1, x8, hs
bit v6.16b, v26.16b, v31.16b
csel x9, x3, x9, hs
csel x10, x4, x10, hs
csel x11, x5, x11, hs
add v17.2d, v17.2d, v18.2d
csel x12, x6, x12, hs
csel x13, x16, x13, hs
str x8, [x0, #1408]
cmeq v16.2d, v17.2d, v19.2d
str x9, [x0, #1416]
str x10, [x0, #1424]
str x11, [x0, #1432]
ldr q20, [x30, #2352]
str x12, [x0, #1440]
str x13, [x0, #1448]
movz x7, #0, lsl #0
ldr q21, [x30, #2368]
ldr x8, [x0, #880]
ldr x9, [x0, #888]
ldr x10, [x0, #896]
ldr q22, [x30, #2384]
ldr x11, [x0, #904]
ldr x12, [x0, #912]
bit v0.16b, v20.16b, v16.16b
ldr x13, [x0, #920]
ldr x2, [x0, #1408]
subs x8, x8, x2
bit v1.16b, v21.16b, v16.16b
ldr x2, [x0, #1416]
sbcs x9, x9, x2
ldr x2, [x0, #1424]
bit v2.16b, v22.16b, v16.16b
sbcs x10, x10, x2
ldr x2, [x0, #1432]
sbcs x11, x11, x2
add v30.2d, v30.2d, v18.2d
ldr x2, [x0, #1440]
sbcs x12, x12, x2
ldr x2, [x0, #1448]
cmeq v31.2d, v30.2d, v19.2d
sbcs x13, x13, x2
sbc x17, x7, x7
ldr q24, [x30, #2448]
ldr x2, [x0, #64]
and x2, x2, x17
adds x8, x8, x2
ldr q25, [x30, #2464]
ldr x2, [x0, #72]
and x2, x2, x17
adcs x9, x9, x2
ldr q26, [x30, #2480]
ldr x2, [x0, #80]
and x2, x2, x17
adcs x10, x10, x2
bit v4.16b, v24.16b, v31.16b
ldr x2, [x0, #88]
and x2, x2, x17
adcs x11, x11, x2
bit v5.16b, v25.16b, v31.16b
ldr x2, [x0, #96]
and x2, x2, x17
adcs x12, x12, x2
bit v6.16b, v26.16b, v31.16b
ldr x2, [x0, #104]
and x2, x2, x17
add v17.2d, v17.2d, v18.2d
adcs x13, x13, x2
str x8, [x0, #880]
str x9, [x0, #888]
cmeq v16.2d, v17.2d, v19.2d
str x10, [x0, #896]
str x11, [x0, #904]
str x12, [x0, #912]
ldr q20, [x30, #2544]
str x13, [x0, #920]
movz x7, #0, lsl #0
ldr x8, [x0, #1312]
ldr q21, [x30, #2560]
ldr x9, [x0, #1320]
ldr x10, [x0, #1328]
ldr x11, [x0, #1336]
ldr q22, [x30, #2576]
ldr x12, [x0, #1344]
ldr x13, [x0, #1352]
ldr x2, [x0, #880]
bit v0.16b, v20.16b, v16.16b
subs x8, x8, x2
ldr x2, [x0, #888]
bit v1.16b, v21.16b, v16.16b
sbcs x9, x9, x2
ldr x2, [x0, #896]
sbcs x10, x10, x2
bit v2.16b, v22.16b, v16.16b
ldr x2, [x0, #904]
sbcs x11, x11, x2
ldr x2, [x0, #912]
add v30.2d, v30.2d, v18.2d
sbcs x12, x12, x2
ldr x2, [x0, #920]
sbcs x13, x13, x2
cmeq v31.2d, v30.2d, v19.2d
sbc x17, x7, x7
ldr x2, [x0, #64]
and x2, x2, x17
ldr q24, [x30, #2640]
adds x8, x8, x2
ldr x2, [x0, #72]
ldr q25, [x30, #2656]
and x2, x2, x17
adcs x9, x9, x2
ldr x2, [x0, #80]
ldr q26, [x30, #2672]
and x2, x2, x17
adcs x10, x10, x2
ldr x2, [x0, #88]
bit v4.16b, v24.16b, v31.16b
and x2, x2, x17
adcs x11, x11, x2
ldr x2, [x0, #96]
bit v5.16b, v25.16b, v31.16b
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #104]
bit v6.16b, v26.16b, v31.16b
and x2, x2, x17
adcs x13, x13, x2
str x8, [x0, #1312]
add v17.2d, v17.2d, v18.2d
str x9, [x0, #1320]
str x10, [x0, #1328]
cmeq v16.2d, v17.2d, v19.2d
str x11, [x0, #1336]
str x12, [x0, #1344]
str x13, [x0, #1352]
ldr q20, [x30, #2736]
movz x7, #0, lsl #0
ldr x8, [x0, #1312]
ldr x9, [x0, #1320]
ldr q21, [x30, #2752]
ldr x10, [x0, #1328]
ldr x16, [x0, #1336]
ldr x24, [x0, #1344]
ldr q22, [x30, #2768]
ldr x25, [x0, #1352]
ldr x1, [x0, #1264]
mul x17, x1, x8
bit v0.16b, v20.16b, v16.16b
mul x22, x1, x9
mul x23, x1, x10
bit v1.16b, v21.16b, v16.16b
mul x11, x1, x16
mul x12, x1, x24
mul x13, x1, x25
bit v2.16b, v22.16b, v16.16b
umulh x2, x1, x8
adds x22, x22, x2
umulh x2, x1, x9
add v30.2d, v30.2d, v18.2d
adcs x23, x23, x2
umulh x2, x1, x10
adcs x11, x11, x2
cmeq v31.2d, v30.2d, v19.2d
umulh x2, x1, x16
adcs x12, x12, x2
umulh x2, x1, x24
ldr q24, [x30, #2832]
adcs x13, x13, x2
umulh x2, x1, x25
adc x14, x2, x7
ldr q25, [x30, #2848]
ldr x1, [x0, #1272]
mul x2, x1, x8
ldr q26, [x30, #2864]
adds x22, x22, x2
mul x2, x1, x9
adcs x23, x23, x2
bit v4.16b, v24.16b, v31.16b
mul x2, x1, x10
adcs x11, x11, x2
mul x2, x1, x16
bit v5.16b, v25.16b, v31.16b
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
bit v6.16b, v26.16b, v31.16b
mul x2, x1, x25
adcs x14, x14, x2
adc x15, x7, x7
add v17.2d, v17.2d, v18.2d
umulh x2, x1, x8
adds x23, x23, x2
umulh x2, x1, x9
cmeq v16.2d, v17.2d, v19.2d
adcs x11, x11, x2
umulh x2, x1, x10
ldr q20, [x30, #2928]
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
ldr q21, [x30, #2944]
umulh x2, x1, x24
adcs x14, x14, x2
umulh x2, x1, x25
ldr q22, [x30, #2960]
adc x15, x15, x2
ldr x1, [x0, #1280]
mul x2, x1, x8
bit v0.16b, v20.16b, v16.16b
adds x23, x23, x2
mul x2, x1, x9
adcs x11, x11, x2
bit v1.16b, v21.16b, v16.16b
mul x2, x1, x10
adcs x12, x12, x2
bit v2.16b, v22.16b, v16.16b
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x24
add v30.2d, v30.2d, v18.2d
adcs x14, x14, x2
mul x2, x1, x25
adcs x15, x15, x2
cmeq v31.2d, v30.2d, v19.2d
adc x21, x7, x7
umulh x2, x1, x8
adds x11, x11, x2
ldr q24, [x30, #3024]
umulh x2, x1, x9
adcs x12, x12, x2
umulh x2, x1, x10
ldr q25, [x30, #3040]
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
ldr q26, [x30, #3056]
umulh x2, x1, x24
adcs x15, x15, x2
bit v4.16b, v24.16b, v31.16b
umulh x2, x1, x25
adc x21, x21, x2
ldr x1, [x0, #1288]
bit v5.16b, v25.16b, v31.16b
mul x2, x1, x8
adds x11, x11, x2
mul x2, x1, x9
bit v6.16b, v26.16b, v31.16b
adcs x12, x12, x2
mul x2, x1, x10
adcs x13, x13, x2
add v17.2d, v17.2d, v18.2d
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x24
cmeq v16.2d, v17.2d, v19.2d
adcs x15, x15, x2
mul x2, x1, x25
ldr q20, [x30, #3120]
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x1, x8
ldr q21, [x30, #3136]
adds x12, x12, x2
umulh x2, x1, x9
adcs x13, x13, x2
ldr q22, [x30, #3152]
umulh x2, x1, x10
adcs x14, x14, x2
umulh x2, x1, x16
bit v0.16b, v20.16b, v16.16b
adcs x15, x15, x2
umulh x2, x1, x24
adcs x21, x21, x2
bit v1.16b, v21.16b, v16.16b
umulh x2, x1, x25
adc x4, x4, x2
ldr x1, [x0, #1296]
bit v2.16b, v22.16b, v16.16b
mul x2, x1, x8
adds x12, x12, x2
add v30.2d, v30.2d, v18.2d
mul x2, x1, x9
adcs x13, x13, x2
mul x2, x1, x10
cmeq v31.2d, v30.2d, v19.2d
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
ldr q24, [x30, #3216]
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
ldr q25, [x30, #3232]
adcs x4, x4, x2
adc x5, x7, x7
umulh x2, x1, x8
ldr q26, [x30, #3248]
adds x13, x13, x2
umulh x2, x1, x9
adcs x14, x14, x2
bit v4.16b, v24.16b, v31.16b
umulh x2, x1, x10
adcs x15, x15, x2
bit v5.16b, v25.16b, v31.16b
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x24
bit v6.16b, v26.16b, v31.16b
adcs x4, x4, x2
umulh x2, x1, x25
adc x5, x5, x2
add v17.2d, v17.2d, v18.2d
ldr x1, [x0, #1304]
mul x2, x1, x8
adds x13, x13, x2
cmeq v16.2d, v17.2d, v19.2d
mul x2, x1, x9
adcs x14, x14, x2
mul x2, x1, x10
ldr q20, [x30, #3312]
adcs x15, x15, x2
mul x2, x1, x16
ldr q21, [x30, #3328]
adcs x21, x21, x2
mul x2, x1, x24
adcs x4, x4, x2
ldr q22, [x30, #3344]
mul x2, x1, x25
adcs x5, x5, x2
adc x6, x7, x7
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x8
adds x14, x14, x2
umulh x2, x1, x9
bit v1.16b, v21.16b, v16.16b
adcs x15, x15, x2
umulh x2, x1, x10
adcs x21, x21, x2
bit v2.16b, v22.16b, v16.16b
umulh x2, x1, x16
adcs x4, x4, x2
umulh x2, x1, x24
add v30.2d, v30.2d, v18.2d
adcs x5, x5, x2
umulh x2, x1, x25
cmeq v31.2d, v30.2d, v19.2d
adc x6, x6, x2
lsl x8, x17, #32
extr x1, x22, x17, #32
ldr q24, [x30, #3408]
adds x8, x17, x8
adc x1, x22, x1
add x9, x1, x17
ldr q25, [x30, #3424]
lsl x17, x8, #32
extr x1, x9, x8, #32
lsr x2, x9, #32
ldr q26, [x30, #3440]
adds x3, x9, x17
adcs x16, x8, x1
adcs x24, x9, x2
bit v4.16b, v24.16b, v31.16b
adc x25, x7, x7
subs x17, x8, x17
bit v5.16b, v25.16b, v31.16b
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
bit v6.16b, v26.16b, v31.16b
sbc x25, x25, x7
subs x23, x23, x16
sbcs x11, x11, x24
add v17.2d, v17.2d, v18.2d
sbcs x12, x12, x25
sbcs x13, x13, x7
sbcs x8, x8, x7
cmeq v16.2d, v17.2d, v19.2d
sbc x9, x9, x7
lsl x10, x23, #32
extr x1, x11, x23, #32
ldr q20, [x30, #3504]
adds x10, x23, x10
adc x1, x11, x1
add x22, x1, x23
ldr q21, [x30, #3520]
lsl x23, x10, #32
extr x1, x22, x10, #32
ldr q22, [x30, #3536]
lsr x2, x22, #32
adds x3, x22, x23
adcs x16, x10, x1
bit v0.16b, v20.16b, v16.16b
adcs x24, x22, x2
adc x25, x7, x7
subs x23, x10, x23
bit v1.16b, v21.16b, v16.16b
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
bit v2.16b, v22.16b, v16.16b
sbc x25, x25, x7
subs x12, x12, x16
sbcs x13, x13, x24
add v30.2d, v30.2d, v18.2d
sbcs x8, x8, x25
sbcs x9, x9, x7
cmeq v31.2d, v30.2d, v19.2d
sbcs x10, x10, x7
sbc x22, x22, x7
lsl x11, x12, #32
ldr q24, [x30, #3600]
extr x1, x13, x12, #32
adds x11, x12, x11
adc x1, x13, x1
ldr q25, [x30, #3616]
add x12, x1, x12
lsl x13, x11, #32
extr x1, x12, x11, #32
ldr q26, [x30, #3632]
lsr x2, x12, #32
adds x3, x12, x13
adcs x16, x11, x1
bit v4.16b, v24.16b, v31.16b
adcs x24, x12, x2
adc x25, x7, x7
subs x13, x11, x13
bit v5.16b, v25.16b, v31.16b
sbcs x3, x3, x1
sbcs x16, x16, x2
bit v6.16b, v26.16b, v31.16b
sbcs x24, x24, x7
sbc x25, x25, x7
subs x8, x8, x16
add v17.2d, v17.2d, v18.2d
sbcs x9, x9, x24
sbcs x10, x10, x25
sbcs x22, x22, x7
cmeq v16.2d, v17.2d, v19.2d
sbcs x11, x11, x7
sbc x12, x12, x7
adds x8, x8, x14
ldr q20, [x30, #3696]
adcs x9, x9, x15
adcs x10, x10, x21
adcs x22, x22, x4
ldr q21, [x30, #3712]
adcs x11, x11, x5
adcs x12, x12, x6
adc x13, x7, x7
ldr q22, [x30, #3728]
ldr x2, [x0, #64]
subs x1, x8, x2
bit v0.16b, v20.16b, v16.16b
ldr x2, [x0, #72]
sbcs x3, x9, x2
ldr x2, [x0, #80]
bit v1.16b, v21.16b, v16.16b
sbcs x4, x10, x2
ldr x2, [x0, #88]
sbcs x5, x22, x2
bit v2.16b, v22.16b, v16.16b
ldr x2, [x0, #96]
sbcs x6, x11, x2
ldr x2, [x0, #104]
add v30.2d, v30.2d, v18.2d
sbcs x16, x12, x2
sbcs x2, x13, x7
csel x8, x1, x8, hs
cmeq v31.2d, v30.2d, v19.2d
csel x9, x3, x9, hs
csel x10, x4, x10, hs
ldr q24, [x30, #3792]
csel x22, x5, x22, hs
csel x11, x6, x11, hs
csel x12, x16, x12, hs
ldr q25, [x30, #3808]
str x8, [x0, #1312]
str x9, [x0, #1320]
str x10, [x0, #1328]
ldr q26, [x30, #3824]
str x22, [x0, #1336]
str x11, [x0, #1344]
str x12, [x0, #1352]
bit v4.16b, v24.16b, v31.16b
movz x7, #0, lsl #0
ldr x8, [x0, #1360]
ldr x9, [x0, #1368]
bit v5.16b, v25.16b, v31.16b
ldr x10, [x0, #1376]
ldr x16, [x0, #1384]
ldr x24, [x0, #1392]
bit v6.16b, v26.16b, v31.16b
ldr x25, [x0, #1400]
ldr x1, [x0, #784]
add v17.2d, v17.2d, v18.2d
mul x17, x1, x8
mul x22, x1, x9
mul x23, x1, x10
cmeq v16.2d, v17.2d, v19.2d
mul x11, x1, x16
mul x12, x1, x24
mul x13, x1, x25
ldr q20, [x30, #3888]
umulh x2, x1, x8
adds x22, x22, x2
umulh x2, x1, x9
ldr q21, [x30, #3904]
adcs x23, x23, x2
umulh x2, x1, x10
adcs x11, x11, x2
ldr q22, [x30, #3920]
umulh x2, x1, x16
adcs x12, x12, x2
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x24
adcs x13, x13, x2
umulh x2, x1, x25
bit v1.16b, v21.16b, v16.16b
adc x14, x2, x7
ldr x1, [x0, #792]
mul x2, x1, x8
bit v2.16b, v22.16b, v16.16b
adds x22, x22, x2
mul x2, x1, x9
adcs x23, x23, x2
add v30.2d, v30.2d, v18.2d
mul x2, x1, x10
adcs x11, x11, x2
mul x2, x1, x16
cmeq v31.2d, v30.2d, v19.2d
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
ldr q24, [x30, #3984]
mul x2, x1, x25
adcs x14, x14, x2
ldr q25, [x30, #4000]
adc x15, x7, x7
umulh x2, x1, x8
adds x23, x23, x2
ldr q26, [x30, #4016]
umulh x2, x1, x9
adcs x11, x11, x2
umulh x2, x1, x10
bit v4.16b, v24.16b, v31.16b
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
bit v5.16b, v25.16b, v31.16b
umulh x2, x1, x24
adcs x14, x14, x2
umulh x2, x1, x25
bit v6.16b, v26.16b, v31.16b
adc x15, x15, x2
ldr x1, [x0, #800]
mul x2, x1, x8
add v17.2d, v17.2d, v18.2d
adds x23, x23, x2
mul x2, x1, x9
cmeq v16.2d, v17.2d, v19.2d
adcs x11, x11, x2
mul x2, x1, x10
adcs x12, x12, x2
ldr q20, [x30, #4080]
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x24
ldr q21, [x30, #4096]
adcs x14, x14, x2
mul x2, x1, x25
adcs x15, x15, x2
ldr q22, [x30, #4112]
adc x21, x7, x7
umulh x2, x1, x8
adds x11, x11, x2
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x9
adcs x12, x12, x2
bit v1.16b, v21.16b, v16.16b
umulh x2, x1, x10
adcs x13, x13, x2
umulh x2, x1, x16
bit v2.16b, v22.16b, v16.16b
adcs x14, x14, x2
umulh x2, x1, x24
adcs x15, x15, x2
add v30.2d, v30.2d, v18.2d
umulh x2, x1, x25
adc x21, x21, x2
ldr x1, [x0, #808]
cmeq v31.2d, v30.2d, v19.2d
mul x2, x1, x8
adds x11, x11, x2
mul x2, x1, x9
ldr q24, [x30, #4176]
adcs x12, x12, x2
mul x2, x1, x10
adcs x13, x13, x2
ldr q25, [x30, #4192]
mul x2, x1, x16
adcs x14, x14, x2
ldr q26, [x30, #4208]
mul x2, x1, x24
adcs x15, x15, x2
mul x2, x1, x25
bit v4.16b, v24.16b, v31.16b
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x1, x8
bit v5.16b, v25.16b, v31.16b
adds x12, x12, x2
umulh x2, x1, x9
adcs x13, x13, x2
bit v6.16b, v26.16b, v31.16b
umulh x2, x1, x10
adcs x14, x14, x2
umulh x2, x1, x16
add v17.2d, v17.2d, v18.2d
adcs x15, x15, x2
umulh x2, x1, x24
cmeq v16.2d, v17.2d, v19.2d
adcs x21, x21, x2
umulh x2, x1, x25
adc x4, x4, x2
ldr q20, [x30, #4272]
ldr x1, [x0, #816]
mul x2, x1, x8
adds x12, x12, x2
ldr q21, [x30, #4288]
mul x2, x1, x9
adcs x13, x13, x2
mul x2, x1, x10
ldr q22, [x30, #4304]
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
bit v0.16b, v20.16b, v16.16b
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
bit v1.16b, v21.16b, v16.16b
adcs x4, x4, x2
adc x5, x7, x7
bit v2.16b, v22.16b, v16.16b
umulh x2, x1, x8
adds x13, x13, x2
umulh x2, x1, x9
add v30.2d, v30.2d, v18.2d
adcs x14, x14, x2
umulh x2, x1, x10
adcs x15, x15, x2
cmeq v31.2d, v30.2d, v19.2d
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x24
ldr q24, [x30, #4368]
adcs x4, x4, x2
umulh x2, x1, x25
adc x5, x5, x2
ldr q25, [x30, #4384]
ldr x1, [x0, #824]
mul x2, x1, x8
adds x13, x13, x2
ldr q26, [x30, #4400]
mul x2, x1, x9
adcs x14, x14, x2
bit v4.16b, v24.16b, v31.16b
mul x2, x1, x10
adcs x15, x15, x2
mul x2, x1, x16
bit v5.16b, v25.16b, v31.16b
adcs x21, x21, x2
mul x2, x1, x24
adcs x4, x4, x2
bit v6.16b, v26.16b, v31.16b
mul x2, x1, x25
adcs x5, x5, x2
adc x6, x7, x7
add v17.2d, v17.2d, v18.2d
umulh x2, x1, x8
adds x14, x14, x2
umulh x2, x1, x9
cmeq v16.2d, v17.2d, v19.2d
adcs x15, x15, x2
umulh x2, x1, x10
ldr q20, [x30, #4464]
adcs x21, x21, x2
umulh x2, x1, x16
adcs x4, x4, x2
ldr q21, [x30, #4480]
umulh x2, x1, x24
adcs x5, x5, x2
umulh x2, x1, x25
ldr q22, [x30, #4496]
adc x6, x6, x2
lsl x8, x17, #32
extr x1, x22, x17, #32
bit v0.16b, v20.16b, v16.16b
adds x8, x17, x8
adc x1, x22, x1
add x9, x1, x17
bit v1.16b, v21.16b, v16.16b
lsl x17, x8, #32
extr x1, x9, x8, #32
lsr x2, x9, #32
bit v2.16b, v22.16b, v16.16b
adds x3, x9, x17
adcs x16, x8, x1
add v30.2d, v30.2d, v18.2d
adcs x24, x9, x2
adc x25, x7, x7
subs x17, x8, x17
cmeq v31.2d, v30.2d, v19.2d
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
ldr q24, [x30, #4560]
sbc x25, x25, x7
subs x23, x23, x16
sbcs x11, x11, x24
ldr q25, [x30, #4576]
sbcs x12, x12, x25
sbcs x13, x13, x7
sbcs x8, x8, x7
ldr q26, [x30, #4592]
sbc x9, x9, x7
lsl x10, x23, #32
bit v4.16b, v24.16b, v31.16b
extr x1, x11, x23, #32
adds x10, x23, x10
adc x1, x11, x1
bit v5.16b, v25.16b, v31.16b
add x22, x1, x23
lsl x23, x10, #32
extr x1, x22, x10, #32
bit v6.16b, v26.16b, v31.16b
lsr x2, x22, #32
adds x3, x22, x23
adcs x16, x10, x1
add v17.2d, v17.2d, v18.2d
adcs x24, x22, x2
adc x25, x7, x7
subs x23, x10, x23
cmeq v16.2d, v17.2d, v19.2d
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
ldr q20, [x30, #4656]
sbc x25, x25, x7
subs x12, x12, x16
ldr q21, [x30, #4672]
sbcs x13, x13, x24
sbcs x8, x8, x25
sbcs x9, x9, x7
ldr q22, [x30, #4688]
sbcs x10, x10, x7
sbc x22, x22, x7
lsl x11, x12, #32
bit v0.16b, v20.16b, v16.16b
extr x1, x13, x12, #32
adds x11, x12, x11
adc x1, x13, x1
bit v1.16b, v21.16b, v16.16b
add x12, x1, x12
lsl x13, x11, #32
extr x1, x12, x11, #32
bit v2.16b, v22.16b, v16.16b
lsr x2, x12, #32
adds x3, x12, x13
adcs x16, x11, x1
add v30.2d, v30.2d, v18.2d
adcs x24, x12, x2
adc x25, x7, x7
cmeq v31.2d, v30.2d, v19.2d
subs x13, x11, x13
sbcs x3, x3, x1
sbcs x16, x16, x2
ldr q24, [x30, #4752]
sbcs x24, x24, x7
sbc x25, x25, x7
subs x8, x8, x16
ldr q25, [x30, #4768]
sbcs x9, x9, x24
sbcs x10, x10, x25
sbcs x22, x22, x7
ldr q26, [x30, #4784]
sbcs x11, x11, x7
sbc x12, x12, x7
adds x8, x8, x14
bit v4.16b, v24.16b, v31.16b
adcs x9, x9, x15
adcs x10, x10, x21
bit v5.16b, v25.16b, v31.16b
adcs x22, x22, x4
adcs x11, x11, x5
adcs x12, x12, x6
bit v6.16b, v26.16b, v31.16b
adc x13, x7, x7
ldr x2, [x0, #64]
subs x1, x8, x2
add v17.2d, v17.2d, v18.2d
ldr x2, [x0, #72]
sbcs x3, x9, x2
ldr x2, [x0, #80]
cmeq v16.2d, v17.2d, v19.2d
sbcs x4, x10, x2
ldr x2, [x0, #88]
sbcs x5, x22, x2
ldr q20, [x30, #4848]
ldr x2, [x0, #96]
sbcs x6, x11, x2
ldr x2, [x0, #104]
ldr q21, [x30, #4864]
sbcs x16, x12, x2
sbcs x2, x13, x7
ldr q22, [x30, #4880]
csel x8, x1, x8, hs
csel x9, x3, x9, hs
csel x10, x4, x10, hs
bit v0.16b, v20.16b, v16.16b
csel x22, x5, x22, hs
csel x11, x6, x11, hs
csel x12, x16, x12, hs
bit v1.16b, v21.16b, v16.16b
str x8, [x0, #1360]
str x9, [x0, #1368]
str x10, [x0, #1376]
bit v2.16b, v22.16b, v16.16b
str x22, [x0, #1384]
str x11, [x0, #1392]
str x12, [x0, #1400]
add v30.2d, v30.2d, v18.2d
movz x7, #0, lsl #0
ldr x8, [x0, #1312]
cmeq v31.2d, v30.2d, v19.2d
ldr x9, [x0, #1320]
ldr x10, [x0, #1328]
ldr x11, [x0, #1336]
ldr q24, [x30, #4944]
ldr x12, [x0, #1344]
ldr x13, [x0, #1352]
ldr x2, [x0, #1360]
ldr q25, [x30, #4960]
subs x8, x8, x2
ldr x2, [x0, #1368]
sbcs x9, x9, x2
ldr q26, [x30, #4976]
ldr x2, [x0, #1376]
sbcs x10, x10, x2
ldr x2, [x0, #1384]
bit v4.16b, v24.16b, v31.16b
sbcs x11, x11, x2
ldr x2, [x0, #1392]
sbcs x12, x12, x2
bit v5.16b, v25.16b, v31.16b
ldr x2, [x0, #1400]
sbcs x13, x13, x2
bit v6.16b, v26.16b, v31.16b
sbc x17, x7, x7
ldr x2, [x0, #64]
and x2, x2, x17
add v17.2d, v17.2d, v18.2d
adds x8, x8, x2
ldr x2, [x0, #72]
and x2, x2, x17
cmeq v16.2d, v17.2d, v19.2d
adcs x9, x9, x2
ldr x2, [x0, #80]
and x2, x2, x17
ldr q20, [x30, #5040]
adcs x10, x10, x2
ldr x2, [x0, #88]
and x2, x2, x17
ldr q21, [x30, #5056]
adcs x11, x11, x2
ldr x2, [x0, #96]
ldr q22, [x30, #5072]
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #104]
bit v0.16b, v20.16b, v16.16b
and x2, x2, x17
adcs x13, x13, x2
str x8, [x0, #928]
bit v1.16b, v21.16b, v16.16b
str x9, [x0, #936]
str x10, [x0, #944]
str x11, [x0, #952]
bit v2.16b, v22.16b, v16.16b
str x12, [x0, #960]
str x13, [x0, #968]
movz x7, #0, lsl #0
add v30.2d, v30.2d, v18.2d
ldr x8, [x0, #1216]
ldr x9, [x0, #1224]
ldr x10, [x0, #1232]
cmeq v31.2d, v30.2d, v19.2d
ldr x16, [x0, #1240]
ldr x24, [x0, #1248]
ldr q24, [x30, #5136]
ldr x25, [x0, #1256]
ldr x1, [x0, #832]
mul x17, x1, x8
ldr q25, [x30, #5152]
mul x22, x1, x9
mul x23, x1, x10
mul x11, x1, x16
ldr q26, [x30, #5168]
mul x12, x1, x24
mul x13, x1, x25
umulh x2, x1, x8
bit v4.16b, v24.16b, v31.16b
adds x22, x22, x2
umulh x2, x1, x9
adcs x23, x23, x2
bit v5.16b, v25.16b, v31.16b
umulh x2, x1, x10
adcs x11, x11, x2
umulh x2, x1, x16
bit v6.16b, v26.16b, v31.16b
adcs x12, x12, x2
umulh x2, x1, x24
add v17.2d, v17.2d, v18.2d
adcs x13, x13, x2
umulh x2, x1, x25
adc x14, x2, x7
cmeq v16.2d, v17.2d, v19.2d
ldr x1, [x0, #840]
mul x2, x1, x8
adds x22, x22, x2
ldr q20, [x30, #5232]
mul x2, x1, x9
adcs x23, x23, x2
mul x2, x1, x10
ldr q21, [x30, #5248]
adcs x11, x11, x2
mul x2, x1, x16
adcs x12, x12, x2
ldr q22, [x30, #5264]
mul x2, x1, x24
adcs x13, x13, x2
bit v0.16b, v20.16b, v16.16b
mul x2, x1, x25
adcs x14, x14, x2
adc x15, x7, x7
bit v1.16b, v21.16b, v16.16b
umulh x2, x1, x8
adds x23, x23, x2
umulh x2, x1, x9
bit v2.16b, v22.16b, v16.16b
adcs x11, x11, x2
umulh x2, x1, x10
adcs x12, x12, x2
add v30.2d, v30.2d, v18.2d
umulh x2, x1, x16
adcs x13, x13, x2
umulh x2, x1, x24
cmeq v31.2d, v30.2d, v19.2d
adcs x14, x14, x2
umulh x2, x1, x25
adc x15, x15, x2
ldr q24, [x30, #5328]
ldr x1, [x0, #848]
mul x2, x1, x8
ldr q25, [x30, #5344]
adds x23, x23, x2
mul x2, x1, x9
adcs x11, x11, x2
ldr q26, [x30, #5360]
mul x2, x1, x10
adcs x12, x12, x2
mul x2, x1, x16
bit v4.16b, v24.16b, v31.16b
adcs x13, x13, x2
mul x2, x1, x24
adcs x14, x14, x2
bit v5.16b, v25.16b, v31.16b
mul x2, x1, x25
adcs x15, x15, x2
adc x21, x7, x7
bit v6.16b, v26.16b, v31.16b
umulh x2, x1, x8
adds x11, x11, x2
add v17.2d, v17.2d, v18.2d
umulh x2, x1, x9
adcs x12, x12, x2
umulh x2, x1, x10
cmeq v16.2d, v17.2d, v19.2d
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
ldr q20, [x30, #5424]
umulh x2, x1, x24
adcs x15, x15, x2
umulh x2, x1, x25
ldr q21, [x30, #5440]
adc x21, x21, x2
ldr x1, [x0, #856]
mul x2, x1, x8
ldr q22, [x30, #5456]
adds x11, x11, x2
mul x2, x1, x9
adcs x12, x12, x2
bit v0.16b, v20.16b, v16.16b
mul x2, x1, x10
adcs x13, x13, x2
bit v1.16b, v21.16b, v16.16b
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x24
bit v2.16b, v22.16b, v16.16b
adcs x15, x15, x2
mul x2, x1, x25
adcs x21, x21, x2
add v30.2d, v30.2d, v18.2d
adc x4, x7, x7
umulh x2, x1, x8
adds x12, x12, x2
cmeq v31.2d, v30.2d, v19.2d
umulh x2, x1, x9
adcs x13, x13, x2
umulh x2, x1, x10
ldr q24, [x30, #5520]
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
ldr q25, [x30, #5536]
umulh x2, x1, x24
adcs x21, x21, x2
ldr q26, [x30, #5552]
umulh x2, x1, x25
adc x4, x4, x2
ldr x1, [x0, #864]
bit v4.16b, v24.16b, v31.16b
mul x2, x1, x8
adds x12, x12, x2
mul x2, x1, x9
bit v5.16b, v25.16b, v31.16b
adcs x13, x13, x2
mul x2, x1, x10
adcs x14, x14, x2
bit v6.16b, v26.16b, v31.16b
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x24
add v17.2d, v17.2d, v18.2d
adcs x21, x21, x2
mul x2, x1, x25
cmeq v16.2d, v17.2d, v19.2d
adcs x4, x4, x2
adc x5, x7, x7
umulh x2, x1, x8
ldr q20, [x30, #5616]
adds x13, x13, x2
umulh x2, x1, x9
adcs x14, x14, x2
ldr q21, [x30, #5632]
umulh x2, x1, x10
adcs x15, x15, x2
umulh x2, x1, x16
ldr q22, [x30, #5648]
adcs x21, x21, x2
umulh x2, x1, x24
adcs x4, x4, x2
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x25
adc x5, x5, x2
ldr x1, [x0, #872]
bit v1.16b, v21.16b, v16.16b
mul x2, x1, x8
adds x13, x13, x2
bit v2.16b, v22.16b, v16.16b
mul x2, x1, x9
adcs x14, x14, x2
mul x2, x1, x10
add v30.2d, v30.2d, v18.2d
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
cmeq v31.2d, v30.2d, v19.2d
mul x2, x1, x24
adcs x4, x4, x2
mul x2, x1, x25
ldr q24, [x30, #5712]
adcs x5, x5, x2
adc x6, x7, x7
umulh x2, x1, x8
ldr q25, [x30, #5728]
adds x14, x14, x2
umulh x2, x1, x9
ldr q26, [x30, #5744]
adcs x15, x15, x2
umulh x2, x1, x10
adcs x21, x21, x2
bit v4.16b, v24.16b, v31.16b
umulh x2, x1, x16
adcs x4, x4, x2
umulh x2, x1, x24
bit v5.16b, v25.16b, v31.16b
adcs x5, x5, x2
umulh x2, x1, x25
adc x6, x6, x2
bit v6.16b, v26.16b, v31.16b
lsl x8, x17, #32
extr x1, x22, x17, #32
adds x8, x17, x8
add v17.2d, v17.2d, v18.2d
adc x1, x22, x1
add x9, x1, x17
lsl x17, x8, #32
cmeq v16.2d, v17.2d, v19.2d
extr x1, x9, x8, #32
lsr x2, x9, #32
ldr q20, [x30, #5808]
adds x3, x9, x17
adcs x16, x8, x1
adcs x24, x9, x2
ldr q21, [x30, #5824]
adc x25, x7, x7
subs x17, x8, x17
sbcs x3, x3, x1
ldr q22, [x30, #5840]
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
bit v0.16b, v20.16b, v16.16b
subs x23, x23, x16
sbcs x11, x11, x24
sbcs x12, x12, x25
bit v1.16b, v21.16b, v16.16b
sbcs x13, x13, x7
sbcs x8, x8, x7
sbc x9, x9, x7
bit v2.16b, v22.16b, v16.16b
lsl x10, x23, #32
extr x1, x11, x23, #32
add v30.2d, v30.2d, v18.2d
adds x10, x23, x10
adc x1, x11, x1
add x22, x1, x23
cmeq v31.2d, v30.2d, v19.2d
lsl x23, x10, #32
extr x1, x22, x10, #32
lsr x2, x22, #32
ldr q24, [x30, #5904]
adds x3, x22, x23
adcs x16, x10, x1
adcs x24, x22, x2
ldr q25, [x30, #5920]
adc x25, x7, x7
subs x23, x10, x23
sbcs x3, x3, x1
ldr q26, [x30, #5936]
sbcs x16, x16, x2
sbcs x24, x24, x7
bit v4.16b, v24.16b, v31.16b
sbc x25, x25, x7
subs x12, x12, x16
sbcs x13, x13, x24
bit v5.16b, v25.16b, v31.16b
sbcs x8, x8, x25
sbcs x9, x9, x7
sbcs x10, x10, x7
bit v6.16b, v26.16b, v31.16b
sbc x22, x22, x7
lsl x11, x12, #32
extr x1, x13, x12, #32
add v17.2d, v17.2d, v18.2d
adds x11, x12, x11
adc x1, x13, x1
add x12, x1, x12
cmeq v16.2d, v17.2d, v19.2d
lsl x13, x11, #32
extr x1, x12, x11, #32
lsr x2, x12, #32
ldr q20, [x30, #6000]
adds x3, x12, x13
adcs x16, x11, x1
ldr q21, [x30, #6016]
adcs x24, x12, x2
adc x25, x7, x7
subs x13, x11, x13
ldr q22, [x30, #6032]
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
bit v0.16b, v20.16b, v16.16b
sbc x25, x25, x7
subs x8, x8, x16
sbcs x9, x9, x24
bit v1.16b, v21.16b, v16.16b
sbcs x10, x10, x25
sbcs x22, x22, x7
sbcs x11, x11, x7
bit v2.16b, v22.16b, v16.16b
sbc x12, x12, x7
adds x8, x8, x14
add v30.2d, v30.2d, v18.2d
adcs x9, x9, x15
adcs x10, x10, x21
adcs x22, x22, x4
cmeq v31.2d, v30.2d, v19.2d
adcs x11, x11, x5
adcs x12, x12, x6
adc x13, x7, x7
ldr q24, [x30, #6096]
ldr x2, [x0, #64]
subs x1, x8, x2
ldr x2, [x0, #72]
ldr q25, [x30, #6112]
sbcs x3, x9, x2
ldr x2, [x0, #80]
sbcs x4, x10, x2
ldr q26, [x30, #6128]
ldr x2, [x0, #88]
sbcs x5, x22, x2
ldr x2, [x0, #96]
bit v4.16b, v24.16b, v31.16b
sbcs x6, x11, x2
ldr x2, [x0, #104]
bit v5.16b, v25.16b, v31.16b
sbcs x16, x12, x2
sbcs x2, x13, x7
csel x8, x1, x8, hs
bit v6.16b, v26.16b, v31.16b
csel x9, x3, x9, hs
csel x10, x4, x10, hs
csel x22, x5, x22, hs
orr v0.16b, v0.16b, v4.16b
csel x11, x6, x11, hs
csel x12, x16, x12, hs
str x8, [x0, #976]
orr v1.16b, v1.16b, v5.16b
str x9, [x0, #984]
str x10, [x0, #992]
str x22, [x0, #1000]
orr v2.16b, v2.16b, v6.16b
str x11, [x0, #1008]
str x12, [x0, #1016]
movz x7, #0, lsl #0
ldr x1, [x0, #832]
ldr x2, [x0, #840]
orr x1, x1, x2
ldr x2, [x0, #848]
orr x1, x1, x2
ldr x2, [x0, #856]
orr x1, x1, x2
ldr x2, [x0, #864]
orr x1, x1, x2
ldr x2, [x0, #872]
orr x1, x1, x2
subs x16, x7, x1
sbc x3, x7, x7
ldr x1, [x0, #1024]
ldr x2, [x0, #880]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #880]
ldr x1, [x0, #1032]
ldr x2, [x0, #888]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #888]
ldr x1, [x0, #1040]
ldr x2, [x0, #896]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #896]
ldr x1, [x0, #1048]
ldr x2, [x0, #904]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #904]
ldr x1, [x0, #1056]
ldr x2, [x0, #912]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #912]
ldr x1, [x0, #1064]
ldr x2, [x0, #920]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #920]
ldr x1, [x0, #1072]
ldr x2, [x0, #928]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #928]
ldr x1, [x0, #1080]
ldr x2, [x0, #936]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #936]
ldr x1, [x0, #1088]
ldr x2, [x0, #944]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #944]
ldr x1, [x0, #1096]
ldr x2, [x0, #952]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #952]
ldr x1, [x0, #1104]
ldr x2, [x0, #960]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #960]
ldr x1, [x0, #1112]
ldr x2, [x0, #968]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #968]
ldr x1, [x0, #1120]
ldr x2, [x0, #976]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #976]
ldr x1, [x0, #1128]
ldr x2, [x0, #984]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #984]
ldr x1, [x0, #1136]
ldr x2, [x0, #992]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #992]
ldr x1, [x0, #1144]
ldr x2, [x0, #1000]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1000]
ldr x1, [x0, #1152]
ldr x2, [x0, #1008]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1008]
ldr x1, [x0, #1160]
ldr x2, [x0, #1016]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1016]
movz x16, #7, lsl #0
mul x16, x19, x16
add x16, x0, x16
movz x2, #0, lsl #0
add x2, x2, x2
ldrb w4, [x16, #2230]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2229]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2228]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2227]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2226]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2225]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2224]
add x2, x2, x4
ldrb w4, [x16, #2223]
add x2, x2, x4
movz x7, #0, lsl #0
ldrb w4, [x16, #2230]
sub x3, x7, x4
eor x2, x2, x3
sub x2, x2, x3
movz x9, #128, lsl #0
and x3, x3, x9
add x2, x2, x3
movz x7, #0, lsl #0
movz x5, #1, lsl #0
subs x16, x2, x5
sbc x3, x7, x7
ldr x1, [x0, #880]
ldr x2, [x0, #736]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #736]
ldr x1, [x0, #888]
ldr x2, [x0, #744]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #744]
ldr x1, [x0, #896]
ldr x2, [x0, #752]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #752]
ldr x1, [x0, #904]
ldr x2, [x0, #760]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #760]
ldr x1, [x0, #912]
ldr x2, [x0, #768]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #768]
ldr x1, [x0, #920]
ldr x2, [x0, #776]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #776]
ldr x1, [x0, #928]
ldr x2, [x0, #784]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #784]
ldr x1, [x0, #936]
ldr x2, [x0, #792]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #792]
ldr x1, [x0, #944]
ldr x2, [x0, #800]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #800]
ldr x1, [x0, #952]
ldr x2, [x0, #808]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #808]
ldr x1, [x0, #960]
ldr x2, [x0, #816]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #816]
ldr x1, [x0, #968]
ldr x2, [x0, #824]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #824]
ldr x1, [x0, #976]
ldr x2, [x0, #832]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #832]
ldr x1, [x0, #984]
ldr x2, [x0, #840]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #840]
ldr x1, [x0, #992]
ldr x2, [x0, #848]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #848]
ldr x1, [x0, #1000]
ldr x2, [x0, #856]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #856]
ldr x1, [x0, #1008]
ldr x2, [x0, #864]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #864]
ldr x1, [x0, #1016]
ldr x2, [x0, #872]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #872]
add x19, x19, #1
sub x4, x19, #55
movz x16, #7, lsl #0
mul x16, x19, x16
add x16, x0, x16
movz x2, #0, lsl #0
add x2, x2, x2
ldrb w4, [x16, #2230]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2229]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2228]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2227]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2226]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2225]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2224]
add x2, x2, x4
ldrb w4, [x16, #2223]
add x2, x2, x4
movz x7, #0, lsl #0
ldrb w4, [x16, #2230]
sub x3, x7, x4
eor x2, x2, x3
sub x2, x2, x3
movz x9, #128, lsl #0
and x3, x3, x9
add x2, x2, x3
movz x7, #0, lsl #0
movz x5, #1, lsl #0
movi v16.2d, #0
cmeq v16.2d, v16.2d, v19.2d
movz x6, #1, lsl #0
movk x6, #65535, lsl #32
movk x6, #65535, lsl #48
mov v20.d[0], x6
movz x6, #65535, lsl #0
movk x6, #65535, lsl #16
mov v20.d[1], x6
bit v0.16b, v20.16b, v16.16b
movz x6, #1, lsl #0
mov v20.d[0], x6
movz x6, #0, lsl #48
mov v20.d[1], x6
bit v1.16b, v20.16b, v16.16b
movz x6, #0, lsl #48
mov v20.d[0], x6
movz x6, #0, lsl #48
mov v20.d[1], x6
bit v2.16b, v20.16b, v16.16b
str q3, [x0, #1024]
str q7, [x0, #1040]
str q23, [x0, #1056]
str q0, [x0, #1072]
str q1, [x0, #1088]
str q2, [x0, #1104]
subs x4, x2, x5
movz x6, #1, lsl #0
movk x6, #65535, lsl #32
movk x6, #65535, lsl #48
csel x6, x6, x7, hs
str x6, [x0, #1120]
movz x6, #65535, lsl #0
movk x6, #65535, lsl #16
csel x6, x6, x7, hs
str x6, [x0, #1128]
movz x6, #1, lsl #0
csel x6, x6, x7, hs
str x6, [x0, #1136]
movz x6, #0, lsl #48
csel x6, x6, x7, hs
str x6, [x0, #1144]
movz x6, #0, lsl #48
csel x6, x6, x7, hs
str x6, [x0, #1152]
movz x6, #0, lsl #48
csel x6, x6, x7, hs
str x6, [x0, #1160]
movz x7, #0, lsl #0
ldr x8, [x0, #208]
ldr x9, [x0, #216]
ldr x10, [x0, #224]
ldr x11, [x0, #232]
ldr x12, [x0, #240]
ldr x13, [x0, #248]
ldr x2, [x0, #1072]
subs x8, x8, x2
ldr x2, [x0, #1080]
sbcs x9, x9, x2
ldr x2, [x0, #1088]
sbcs x10, x10, x2
ldr x2, [x0, #1096]
sbcs x11, x11, x2
ldr x2, [x0, #1104]
sbcs x12, x12, x2
ldr x2, [x0, #1112]
sbcs x13, x13, x2
sbc x17, x7, x7
ldr x2, [x0, #64]
and x2, x2, x17
adds x8, x8, x2
ldr x2, [x0, #72]
and x2, x2, x17
adcs x9, x9, x2
ldr x2, [x0, #80]
and x2, x2, x17
adcs x10, x10, x2
ldr x2, [x0, #88]
and x2, x2, x17
adcs x11, x11, x2
ldr x2, [x0, #96]
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #104]
and x2, x2, x17
adcs x13, x13, x2
str x8, [x0, #1504]
str x9, [x0, #1512]
str x10, [x0, #1520]
str x11, [x0, #1528]
str x12, [x0, #1536]
str x13, [x0, #1544]
movz x16, #7, lsl #0
mul x16, x19, x16
add x16, x0, x16
movz x7, #0, lsl #0
ldrb w4, [x16, #2230]
sub x3, x7, x4
ldr x1, [x0, #1072]
ldr x2, [x0, #1504]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1072]
ldr x1, [x0, #1080]
ldr x2, [x0, #1512]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1080]
ldr x1, [x0, #1088]
ldr x2, [x0, #1520]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1088]
ldr x1, [x0, #1096]
ldr x2, [x0, #1528]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1096]
ldr x1, [x0, #1104]
ldr x2, [x0, #1536]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1104]
ldr x1, [x0, #1112]
ldr x2, [x0, #1544]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1112]
sub x4, x19, #54
cbnz x4, 21b
mov v30.d[0], x30
mov v29.d[0], x30
movz x1, #1168, lsl #0
movz x2, #832, lsl #0
movz x3, #832, lsl #0
bl N(vg_p384_sqr_mod_p)
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1216, lsl #0
movz x2, #1024, lsl #0
movz x3, #1168, lsl #0
bl N(vg_p384_mul_mod_p)
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1264, lsl #0
movz x2, #832, lsl #0
movz x3, #1168, lsl #0
bl N(vg_p384_mul_mod_p)
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1264, lsl #0
movz x2, #1072, lsl #0
movz x3, #1264, lsl #0
bl N(vg_p384_mul_mod_p)
umov x30, v29.d[0]
add x15, x0, #1216
add x1, x0, #1216
add x3, x0, #736
bl N(vg_p384_sub_mod_p)
add x15, x0, #1264
add x1, x0, #1264
add x3, x0, #784
bl N(vg_p384_sub_mod_p)
mov v29.d[0], x30
movz x1, #1312, lsl #0
movz x2, #1216, lsl #0
movz x3, #1216, lsl #0
bl N(vg_p384_sqr_mod_p)
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1360, lsl #0
movz x2, #1216, lsl #0
movz x3, #1312, lsl #0
bl N(vg_p384_mul_mod_p)
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1312, lsl #0
movz x2, #736, lsl #0
movz x3, #1312, lsl #0
bl N(vg_p384_mul_mod_p)
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #880, lsl #0
movz x2, #1264, lsl #0
movz x3, #1264, lsl #0
bl N(vg_p384_sqr_mod_p)
umov x30, v29.d[0]
add x15, x0, #880
add x1, x0, #880
add x3, x0, #1360
bl N(vg_p384_sub_mod_p)
add x15, x0, #1408
add x1, x0, #1312
add x3, x0, #1312
bl N(vg_p384_add_mod_p)
add x15, x0, #880
add x1, x0, #880
add x3, x0, #1408
bl N(vg_p384_sub_mod_p)
add x15, x0, #1312
add x1, x0, #1312
add x3, x0, #880
bl N(vg_p384_sub_mod_p)
mov v29.d[0], x30
movz x1, #1312, lsl #0
movz x2, #1264, lsl #0
movz x3, #1312, lsl #0
bl N(vg_p384_mul_mod_p)
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1360, lsl #0
movz x2, #784, lsl #0
movz x3, #1360, lsl #0
bl N(vg_p384_mul_mod_p)
umov x30, v29.d[0]
add x15, x0, #928
add x1, x0, #1312
add x3, x0, #1360
bl N(vg_p384_sub_mod_p)
mov v29.d[0], x30
movz x1, #976, lsl #0
movz x2, #832, lsl #0
movz x3, #1216, lsl #0
bl N(vg_p384_mul_mod_p)
umov x30, v29.d[0]
umov x30, v30.d[0]
movz x7, #0, lsl #0
ldr x1, [x0, #832]
ldr x2, [x0, #840]
orr x1, x1, x2
ldr x2, [x0, #848]
orr x1, x1, x2
ldr x2, [x0, #856]
orr x1, x1, x2
ldr x2, [x0, #864]
orr x1, x1, x2
ldr x2, [x0, #872]
orr x1, x1, x2
subs x16, x7, x1
sbc x3, x7, x7
ldr x1, [x0, #1024]
ldr x2, [x0, #880]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #880]
ldr x1, [x0, #1032]
ldr x2, [x0, #888]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #888]
ldr x1, [x0, #1040]
ldr x2, [x0, #896]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #896]
ldr x1, [x0, #1048]
ldr x2, [x0, #904]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #904]
ldr x1, [x0, #1056]
ldr x2, [x0, #912]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #912]
ldr x1, [x0, #1064]
ldr x2, [x0, #920]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #920]
ldr x1, [x0, #1072]
ldr x2, [x0, #928]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #928]
ldr x1, [x0, #1080]
ldr x2, [x0, #936]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #936]
ldr x1, [x0, #1088]
ldr x2, [x0, #944]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #944]
ldr x1, [x0, #1096]
ldr x2, [x0, #952]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #952]
ldr x1, [x0, #1104]
ldr x2, [x0, #960]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #960]
ldr x1, [x0, #1112]
ldr x2, [x0, #968]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #968]
ldr x1, [x0, #1120]
ldr x2, [x0, #976]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #976]
ldr x1, [x0, #1128]
ldr x2, [x0, #984]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #984]
ldr x1, [x0, #1136]
ldr x2, [x0, #992]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #992]
ldr x1, [x0, #1144]
ldr x2, [x0, #1000]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1000]
ldr x1, [x0, #1152]
ldr x2, [x0, #1008]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1008]
ldr x1, [x0, #1160]
ldr x2, [x0, #1016]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1016]
movz x16, #7, lsl #0
mul x16, x19, x16
add x16, x0, x16
movz x2, #0, lsl #0
add x2, x2, x2
ldrb w4, [x16, #2230]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2229]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2228]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2227]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2226]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2225]
add x2, x2, x4
add x2, x2, x2
ldrb w4, [x16, #2224]
add x2, x2, x4
ldrb w4, [x16, #2223]
add x2, x2, x4
movz x7, #0, lsl #0
ldrb w4, [x16, #2230]
sub x3, x7, x4
eor x2, x2, x3
sub x2, x2, x3
movz x9, #128, lsl #0
and x3, x3, x9
add x2, x2, x3
movz x7, #0, lsl #0
movz x5, #1, lsl #0
subs x16, x2, x5
sbc x3, x7, x7
ldr x1, [x0, #880]
ldr x2, [x0, #736]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #736]
ldr x1, [x0, #888]
ldr x2, [x0, #744]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #744]
ldr x1, [x0, #896]
ldr x2, [x0, #752]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #752]
ldr x1, [x0, #904]
ldr x2, [x0, #760]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #760]
ldr x1, [x0, #912]
ldr x2, [x0, #768]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #768]
ldr x1, [x0, #920]
ldr x2, [x0, #776]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #776]
ldr x1, [x0, #928]
ldr x2, [x0, #784]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #784]
ldr x1, [x0, #936]
ldr x2, [x0, #792]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #792]
ldr x1, [x0, #944]
ldr x2, [x0, #800]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #800]
ldr x1, [x0, #952]
ldr x2, [x0, #808]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #808]
ldr x1, [x0, #960]
ldr x2, [x0, #816]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #816]
ldr x1, [x0, #968]
ldr x2, [x0, #824]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #824]
ldr x1, [x0, #976]
ldr x2, [x0, #832]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #832]
ldr x1, [x0, #984]
ldr x2, [x0, #840]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #840]
ldr x1, [x0, #992]
ldr x2, [x0, #848]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #848]
ldr x1, [x0, #1000]
ldr x2, [x0, #856]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #856]
ldr x1, [x0, #1008]
ldr x2, [x0, #864]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #864]
ldr x1, [x0, #1016]
ldr x2, [x0, #872]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #872]
add x19, x19, #1
sub x4, x19, #55
movz x7, #0, lsl #0
ldr x1, [x0, #832]
ldr x2, [x0, #840]
orr x1, x1, x2
ldr x2, [x0, #848]
orr x1, x1, x2
ldr x2, [x0, #856]
orr x1, x1, x2
ldr x2, [x0, #864]
orr x1, x1, x2
ldr x2, [x0, #872]
orr x1, x1, x2
subs x16, x7, x1
sbc x3, x7, x7
ldr x1, [x0, #208]
ldr x2, [x0, #784]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #784]
ldr x1, [x0, #216]
ldr x2, [x0, #792]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #792]
ldr x1, [x0, #224]
ldr x2, [x0, #800]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #800]
ldr x1, [x0, #232]
ldr x2, [x0, #808]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #808]
ldr x1, [x0, #240]
ldr x2, [x0, #816]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #816]
ldr x1, [x0, #248]
ldr x2, [x0, #824]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #824]
sub x4, x7, #1
eor x3, x3, x4
movz x1, #1, lsl #0
movk x1, #65535, lsl #32
movk x1, #65535, lsl #48
and x1, x1, x3
ldr x2, [x0, #784]
orr x1, x1, x2
str x1, [x0, #784]
movz x1, #65535, lsl #0
movk x1, #65535, lsl #16
and x1, x1, x3
ldr x2, [x0, #792]
orr x1, x1, x2
str x1, [x0, #792]
movz x1, #1, lsl #0
and x1, x1, x3
ldr x2, [x0, #800]
orr x1, x1, x2
str x1, [x0, #800]
movz x1, #0, lsl #48
and x1, x1, x3
ldr x2, [x0, #808]
orr x1, x1, x2
str x1, [x0, #808]
movz x1, #0, lsl #48
and x1, x1, x3
ldr x2, [x0, #816]
orr x1, x1, x2
str x1, [x0, #816]
movz x1, #0, lsl #48
and x1, x1, x3
ldr x2, [x0, #824]
orr x1, x1, x2
str x1, [x0, #824]
mov v30.d[0], x30
mov v29.d[0], x30
movz x1, #736, lsl #0
movz x2, #736, lsl #0
movz x3, #832, lsl #0
bl N(vg_p384_mul_mod_p)
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1168, lsl #0
movz x2, #832, lsl #0
movz x3, #832, lsl #0
bl N(vg_p384_sqr_mod_p)
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #832, lsl #0
movz x2, #1168, lsl #0
movz x3, #832, lsl #0
bl N(vg_p384_mul_mod_p)
umov x30, v29.d[0]
umov x30, v30.d[0]
umov x30, v27.d[0]
ret
.p2align 6
ret
.p2align 4
.global N(vg_p384_mul_mod_p)
N(vg_p384_mul_mod_p):
add w1, w1, #0
add w2, w2, #0
add w3, w3, #0
mov v16.d[0], x21
mov v16.d[1], x22
mov v17.d[0], x23
mov v17.d[1], x24
mov v18.d[0], x25
mov v18.d[1], x26
mov v19.d[0], x27
mov v19.d[1], x28
add x28, x0, x1
add x27, x0, x2
add x3, x0, x3
movz x7, #0, lsl #0
ldr x8, [x3, #0]
ldr x9, [x3, #8]
ldr x10, [x3, #16]
ldr x16, [x3, #24]
ldr x24, [x3, #32]
ldr x25, [x3, #40]
ldr x1, [x27, #0]
mul x17, x1, x8
mul x22, x1, x9
mul x23, x1, x10
mul x11, x1, x16
mul x12, x1, x24
mul x13, x1, x25
umulh x2, x1, x8
adds x22, x22, x2
umulh x2, x1, x9
adcs x23, x23, x2
umulh x2, x1, x10
adcs x11, x11, x2
umulh x2, x1, x16
adcs x12, x12, x2
umulh x2, x1, x24
adcs x13, x13, x2
umulh x2, x1, x25
adc x14, x2, x7
ldr x1, [x27, #8]
mul x2, x1, x8
adds x22, x22, x2
mul x2, x1, x9
adcs x23, x23, x2
mul x2, x1, x10
adcs x11, x11, x2
mul x2, x1, x16
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
mul x2, x1, x25
adcs x14, x14, x2
adc x15, x7, x7
umulh x2, x1, x8
adds x23, x23, x2
umulh x2, x1, x9
adcs x11, x11, x2
umulh x2, x1, x10
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
umulh x2, x1, x24
adcs x14, x14, x2
umulh x2, x1, x25
adc x15, x15, x2
ldr x1, [x27, #16]
mul x2, x1, x8
adds x23, x23, x2
mul x2, x1, x9
adcs x11, x11, x2
mul x2, x1, x10
adcs x12, x12, x2
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x24
adcs x14, x14, x2
mul x2, x1, x25
adcs x15, x15, x2
adc x21, x7, x7
umulh x2, x1, x8
adds x11, x11, x2
umulh x2, x1, x9
adcs x12, x12, x2
umulh x2, x1, x10
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
umulh x2, x1, x24
adcs x15, x15, x2
umulh x2, x1, x25
adc x21, x21, x2
ldr x1, [x27, #24]
mul x2, x1, x8
adds x11, x11, x2
mul x2, x1, x9
adcs x12, x12, x2
mul x2, x1, x10
adcs x13, x13, x2
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x24
adcs x15, x15, x2
mul x2, x1, x25
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x1, x8
adds x12, x12, x2
umulh x2, x1, x9
adcs x13, x13, x2
umulh x2, x1, x10
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x24
adcs x21, x21, x2
umulh x2, x1, x25
adc x4, x4, x2
ldr x1, [x27, #32]
mul x2, x1, x8
adds x12, x12, x2
mul x2, x1, x9
adcs x13, x13, x2
mul x2, x1, x10
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
adcs x4, x4, x2
adc x5, x7, x7
umulh x2, x1, x8
adds x13, x13, x2
umulh x2, x1, x9
adcs x14, x14, x2
umulh x2, x1, x10
adcs x15, x15, x2
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x24
adcs x4, x4, x2
umulh x2, x1, x25
adc x5, x5, x2
ldr x1, [x27, #40]
mul x2, x1, x8
adds x13, x13, x2
mul x2, x1, x9
adcs x14, x14, x2
mul x2, x1, x10
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
mul x2, x1, x24
adcs x4, x4, x2
mul x2, x1, x25
adcs x5, x5, x2
adc x6, x7, x7
umulh x2, x1, x8
adds x14, x14, x2
umulh x2, x1, x9
adcs x15, x15, x2
umulh x2, x1, x10
adcs x21, x21, x2
umulh x2, x1, x16
adcs x4, x4, x2
umulh x2, x1, x24
adcs x5, x5, x2
umulh x2, x1, x25
adc x6, x6, x2
lsl x8, x17, #32
extr x1, x22, x17, #32
adds x8, x17, x8
adc x1, x22, x1
add x9, x1, x17
lsl x17, x8, #32
extr x1, x9, x8, #32
lsr x2, x9, #32
adds x3, x9, x17
adcs x16, x8, x1
adcs x24, x9, x2
adc x25, x7, x7
subs x17, x8, x17
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
subs x23, x23, x16
sbcs x11, x11, x24
sbcs x12, x12, x25
sbcs x13, x13, x7
sbcs x8, x8, x7
sbc x9, x9, x7
lsl x10, x23, #32
extr x1, x11, x23, #32
adds x10, x23, x10
adc x1, x11, x1
add x22, x1, x23
lsl x23, x10, #32
extr x1, x22, x10, #32
lsr x2, x22, #32
adds x3, x22, x23
adcs x16, x10, x1
adcs x24, x22, x2
adc x25, x7, x7
subs x23, x10, x23
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
subs x12, x12, x16
sbcs x13, x13, x24
sbcs x8, x8, x25
sbcs x9, x9, x7
sbcs x10, x10, x7
sbc x22, x22, x7
lsl x11, x12, #32
extr x1, x13, x12, #32
adds x11, x12, x11
adc x1, x13, x1
add x12, x1, x12
lsl x13, x11, #32
extr x1, x12, x11, #32
lsr x2, x12, #32
adds x3, x12, x13
adcs x16, x11, x1
adcs x24, x12, x2
adc x25, x7, x7
subs x13, x11, x13
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
subs x8, x8, x16
sbcs x9, x9, x24
sbcs x10, x10, x25
sbcs x22, x22, x7
sbcs x11, x11, x7
sbc x12, x12, x7
adds x8, x8, x14
adcs x9, x9, x15
adcs x10, x10, x21
adcs x22, x22, x4
adcs x11, x11, x5
adcs x12, x12, x6
adc x13, x7, x7
sub x26, x7, #1
lsr x23, x26, #32
lsl x24, x26, #32
sub x25, x26, #1
subs x1, x8, x23
sbcs x3, x9, x24
sbcs x4, x10, x25
sbcs x5, x22, x26
sbcs x6, x11, x26
sbcs x16, x12, x26
sbcs x2, x13, x7
csel x8, x1, x8, hs
csel x9, x3, x9, hs
csel x10, x4, x10, hs
csel x22, x5, x22, hs
csel x11, x6, x11, hs
csel x12, x16, x12, hs
str x8, [x28, #0]
str x9, [x28, #8]
str x10, [x28, #16]
str x22, [x28, #24]
str x11, [x28, #32]
str x12, [x28, #40]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x28, v19.d[1]
ret
.p2align 6
ret
.p2align 4
.global N(vg_p384_sqr_mod_p)
N(vg_p384_sqr_mod_p):
add w1, w1, #0
add w2, w2, #0
add w3, w3, #0
mov v16.d[0], x21
mov v16.d[1], x22
mov v17.d[0], x23
mov v17.d[1], x24
mov v18.d[0], x25
mov v18.d[1], x26
mov v19.d[0], x27
mov v19.d[1], x28
add x28, x0, x1
add x27, x0, x2
add x3, x0, x3
movz x7, #0, lsl #0
ldr x8, [x27, #0]
ldr x9, [x27, #8]
ldr x10, [x27, #16]
ldr x16, [x27, #24]
ldr x24, [x27, #32]
ldr x25, [x27, #40]
mul x22, x8, x9
mul x23, x8, x10
mul x11, x8, x16
mul x12, x8, x24
mul x13, x8, x25
umulh x2, x8, x9
adds x23, x23, x2
umulh x2, x8, x10
adcs x11, x11, x2
umulh x2, x8, x16
adcs x12, x12, x2
umulh x2, x8, x24
adcs x13, x13, x2
umulh x2, x8, x25
adc x14, x2, x7
mul x2, x9, x10
adds x11, x11, x2
mul x2, x9, x16
adcs x12, x12, x2
mul x2, x9, x24
adcs x13, x13, x2
mul x2, x9, x25
adcs x14, x14, x2
adc x15, x7, x7
umulh x2, x9, x10
adds x12, x12, x2
umulh x2, x9, x16
adcs x13, x13, x2
umulh x2, x9, x24
adcs x14, x14, x2
umulh x2, x9, x25
adc x15, x15, x2
mul x2, x10, x16
adds x13, x13, x2
mul x2, x10, x24
adcs x14, x14, x2
mul x2, x10, x25
adcs x15, x15, x2
adc x21, x7, x7
umulh x2, x10, x16
adds x14, x14, x2
umulh x2, x10, x24
adcs x15, x15, x2
umulh x2, x10, x25
adc x21, x21, x2
mul x2, x16, x24
adds x15, x15, x2
mul x2, x16, x25
adcs x21, x21, x2
adc x4, x7, x7
umulh x2, x16, x24
adds x21, x21, x2
umulh x2, x16, x25
adc x4, x4, x2
mul x2, x24, x25
adds x4, x4, x2
umulh x2, x24, x25
adc x5, x2, x7
adds x22, x22, x22
adcs x23, x23, x23
adcs x11, x11, x11
adcs x12, x12, x12
adcs x13, x13, x13
adcs x14, x14, x14
adcs x15, x15, x15
adcs x21, x21, x21
adcs x4, x4, x4
adcs x5, x5, x5
adc x6, x7, x7
mul x17, x8, x8
umulh x2, x8, x8
adds x22, x22, x2
mul x2, x9, x9
adcs x23, x23, x2
umulh x2, x9, x9
adcs x11, x11, x2
mul x2, x10, x10
adcs x12, x12, x2
umulh x2, x10, x10
adcs x13, x13, x2
mul x2, x16, x16
adcs x14, x14, x2
umulh x2, x16, x16
adcs x15, x15, x2
mul x2, x24, x24
adcs x21, x21, x2
umulh x2, x24, x24
adcs x4, x4, x2
mul x2, x25, x25
adcs x5, x5, x2
umulh x2, x25, x25
adc x6, x6, x2
lsl x8, x17, #32
extr x1, x22, x17, #32
adds x8, x17, x8
adc x1, x22, x1
add x9, x1, x17
lsl x17, x8, #32
extr x1, x9, x8, #32
lsr x2, x9, #32
adds x3, x9, x17
adcs x16, x8, x1
adcs x24, x9, x2
adc x25, x7, x7
subs x17, x8, x17
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
subs x23, x23, x16
sbcs x11, x11, x24
sbcs x12, x12, x25
sbcs x13, x13, x7
sbcs x8, x8, x7
sbc x9, x9, x7
lsl x10, x23, #32
extr x1, x11, x23, #32
adds x10, x23, x10
adc x1, x11, x1
add x22, x1, x23
lsl x23, x10, #32
extr x1, x22, x10, #32
lsr x2, x22, #32
adds x3, x22, x23
adcs x16, x10, x1
adcs x24, x22, x2
adc x25, x7, x7
subs x23, x10, x23
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
subs x12, x12, x16
sbcs x13, x13, x24
sbcs x8, x8, x25
sbcs x9, x9, x7
sbcs x10, x10, x7
sbc x22, x22, x7
lsl x11, x12, #32
extr x1, x13, x12, #32
adds x11, x12, x11
adc x1, x13, x1
add x12, x1, x12
lsl x13, x11, #32
extr x1, x12, x11, #32
lsr x2, x12, #32
adds x3, x12, x13
adcs x16, x11, x1
adcs x24, x12, x2
adc x25, x7, x7
subs x13, x11, x13
sbcs x3, x3, x1
sbcs x16, x16, x2
sbcs x24, x24, x7
sbc x25, x25, x7
subs x8, x8, x16
sbcs x9, x9, x24
sbcs x10, x10, x25
sbcs x22, x22, x7
sbcs x11, x11, x7
sbc x12, x12, x7
adds x8, x8, x14
adcs x9, x9, x15
adcs x10, x10, x21
adcs x22, x22, x4
adcs x11, x11, x5
adcs x12, x12, x6
adc x13, x7, x7
sub x26, x7, #1
lsr x23, x26, #32
lsl x24, x26, #32
sub x25, x26, #1
subs x1, x8, x23
sbcs x3, x9, x24
sbcs x4, x10, x25
sbcs x5, x22, x26
sbcs x6, x11, x26
sbcs x16, x12, x26
sbcs x2, x13, x7
csel x8, x1, x8, hs
csel x9, x3, x9, hs
csel x10, x4, x10, hs
csel x22, x5, x22, hs
csel x11, x6, x11, hs
csel x12, x16, x12, hs
str x8, [x28, #0]
str x9, [x28, #8]
str x10, [x28, #16]
str x22, [x28, #24]
str x11, [x28, #32]
str x12, [x28, #40]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x28, v19.d[1]
ret
.p2align 6
ret
.p2align 4
.global N(vg_p384_sub_mod_p)
N(vg_p384_sub_mod_p):
movz x7, #0, lsl #0
ldr x8, [x1, #0]
ldr x9, [x1, #8]
ldr x10, [x1, #16]
ldr x11, [x1, #24]
ldr x12, [x1, #32]
ldr x13, [x1, #40]
ldr x2, [x3, #0]
subs x8, x8, x2
ldr x2, [x3, #8]
sbcs x9, x9, x2
ldr x2, [x3, #16]
sbcs x10, x10, x2
ldr x2, [x3, #24]
sbcs x11, x11, x2
ldr x2, [x3, #32]
sbcs x12, x12, x2
ldr x2, [x3, #40]
sbcs x13, x13, x2
sbc x17, x7, x7
ldr x2, [x0, #64]
and x2, x2, x17
adds x8, x8, x2
ldr x2, [x0, #72]
and x2, x2, x17
adcs x9, x9, x2
ldr x2, [x0, #80]
and x2, x2, x17
adcs x10, x10, x2
ldr x2, [x0, #88]
and x2, x2, x17
adcs x11, x11, x2
ldr x2, [x0, #96]
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #104]
and x2, x2, x17
adcs x13, x13, x2
str x8, [x15, #0]
str x9, [x15, #8]
str x10, [x15, #16]
str x11, [x15, #24]
str x12, [x15, #32]
str x13, [x15, #40]
ret
.p2align 6
ret
.p2align 4
.global N(vg_p384_add_mod_p)
N(vg_p384_add_mod_p):
movz x7, #0, lsl #0
ldr x8, [x1, #0]
ldr x9, [x1, #8]
ldr x10, [x1, #16]
ldr x11, [x1, #24]
ldr x12, [x1, #32]
ldr x13, [x1, #40]
ldr x2, [x3, #0]
adds x8, x8, x2
ldr x2, [x3, #8]
adcs x9, x9, x2
ldr x2, [x3, #16]
adcs x10, x10, x2
ldr x2, [x3, #24]
adcs x11, x11, x2
ldr x2, [x3, #32]
adcs x12, x12, x2
ldr x2, [x3, #40]
adcs x13, x13, x2
adc x14, x7, x7
ldr x2, [x0, #64]
subs x1, x8, x2
ldr x2, [x0, #72]
sbcs x3, x9, x2
ldr x2, [x0, #80]
sbcs x4, x10, x2
ldr x2, [x0, #88]
sbcs x5, x11, x2
ldr x2, [x0, #96]
sbcs x6, x12, x2
ldr x2, [x0, #104]
sbcs x16, x13, x2
sbcs x2, x14, x7
csel x8, x1, x8, hs
csel x9, x3, x9, hs
csel x10, x4, x10, hs
csel x11, x5, x11, hs
csel x12, x6, x12, hs
csel x13, x16, x13, hs
str x8, [x15, #0]
str x9, [x15, #8]
str x10, [x15, #16]
str x11, [x15, #24]
str x12, [x15, #32]
str x13, [x15, #40]
ret
.p2align 6
ret
.p2align 4
.global N(vg_p384_comb_select)
N(vg_p384_comb_select):
movz x7, #0, lsl #0
ADR(x16)
movz x17, #6144, lsl #0
mul x17, x19, x17
add x16, x16, x17
movz x5, #1, lsl #0
movz x1, #0, lsl #0
dup v19.2d, x2
dup v28.2d, x5
add v18.2d, v28.2d, v28.2d
movi v17.2d, #0
sub v17.2d, v17.2d, v28.2d
movi v30.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #0]
ldr q21, [x16, #16]
ldr q22, [x16, #32]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #96]
ldr q25, [x16, #112]
ldr q26, [x16, #128]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #192]
ldr q21, [x16, #208]
ldr q22, [x16, #224]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #288]
ldr q25, [x16, #304]
ldr q26, [x16, #320]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #384]
ldr q21, [x16, #400]
ldr q22, [x16, #416]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #480]
ldr q25, [x16, #496]
ldr q26, [x16, #512]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #576]
ldr q21, [x16, #592]
ldr q22, [x16, #608]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #672]
ldr q25, [x16, #688]
ldr q26, [x16, #704]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #768]
ldr q21, [x16, #784]
ldr q22, [x16, #800]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #864]
ldr q25, [x16, #880]
ldr q26, [x16, #896]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #960]
ldr q21, [x16, #976]
ldr q22, [x16, #992]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #1056]
ldr q25, [x16, #1072]
ldr q26, [x16, #1088]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1152]
ldr q21, [x16, #1168]
ldr q22, [x16, #1184]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #1248]
ldr q25, [x16, #1264]
ldr q26, [x16, #1280]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1344]
ldr q21, [x16, #1360]
ldr q22, [x16, #1376]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #1440]
ldr q25, [x16, #1456]
ldr q26, [x16, #1472]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1536]
ldr q21, [x16, #1552]
ldr q22, [x16, #1568]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #1632]
ldr q25, [x16, #1648]
ldr q26, [x16, #1664]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1728]
ldr q21, [x16, #1744]
ldr q22, [x16, #1760]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #1824]
ldr q25, [x16, #1840]
ldr q26, [x16, #1856]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1920]
ldr q21, [x16, #1936]
ldr q22, [x16, #1952]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2016]
ldr q25, [x16, #2032]
ldr q26, [x16, #2048]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #2112]
ldr q21, [x16, #2128]
ldr q22, [x16, #2144]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2208]
ldr q25, [x16, #2224]
ldr q26, [x16, #2240]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #2304]
ldr q21, [x16, #2320]
ldr q22, [x16, #2336]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2400]
ldr q25, [x16, #2416]
ldr q26, [x16, #2432]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #2496]
ldr q21, [x16, #2512]
ldr q22, [x16, #2528]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2592]
ldr q25, [x16, #2608]
ldr q26, [x16, #2624]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #2688]
ldr q21, [x16, #2704]
ldr q22, [x16, #2720]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2784]
ldr q25, [x16, #2800]
ldr q26, [x16, #2816]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #2880]
ldr q21, [x16, #2896]
ldr q22, [x16, #2912]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2976]
ldr q25, [x16, #2992]
ldr q26, [x16, #3008]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #3072]
ldr q21, [x16, #3088]
ldr q22, [x16, #3104]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3168]
ldr q25, [x16, #3184]
ldr q26, [x16, #3200]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #3264]
ldr q21, [x16, #3280]
ldr q22, [x16, #3296]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3360]
ldr q25, [x16, #3376]
ldr q26, [x16, #3392]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #3456]
ldr q21, [x16, #3472]
ldr q22, [x16, #3488]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3552]
ldr q25, [x16, #3568]
ldr q26, [x16, #3584]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #3648]
ldr q21, [x16, #3664]
ldr q22, [x16, #3680]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3744]
ldr q25, [x16, #3760]
ldr q26, [x16, #3776]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #3840]
ldr q21, [x16, #3856]
ldr q22, [x16, #3872]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3936]
ldr q25, [x16, #3952]
ldr q26, [x16, #3968]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4032]
ldr q21, [x16, #4048]
ldr q22, [x16, #4064]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #4128]
ldr q25, [x16, #4144]
ldr q26, [x16, #4160]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4224]
ldr q21, [x16, #4240]
ldr q22, [x16, #4256]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #4320]
ldr q25, [x16, #4336]
ldr q26, [x16, #4352]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4416]
ldr q21, [x16, #4432]
ldr q22, [x16, #4448]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #4512]
ldr q25, [x16, #4528]
ldr q26, [x16, #4544]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4608]
ldr q21, [x16, #4624]
ldr q22, [x16, #4640]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #4704]
ldr q25, [x16, #4720]
ldr q26, [x16, #4736]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4800]
ldr q21, [x16, #4816]
ldr q22, [x16, #4832]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #4896]
ldr q25, [x16, #4912]
ldr q26, [x16, #4928]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4992]
ldr q21, [x16, #5008]
ldr q22, [x16, #5024]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #5088]
ldr q25, [x16, #5104]
ldr q26, [x16, #5120]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #5184]
ldr q21, [x16, #5200]
ldr q22, [x16, #5216]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #5280]
ldr q25, [x16, #5296]
ldr q26, [x16, #5312]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #5376]
ldr q21, [x16, #5392]
ldr q22, [x16, #5408]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #5472]
ldr q25, [x16, #5488]
ldr q26, [x16, #5504]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #5568]
ldr q21, [x16, #5584]
ldr q22, [x16, #5600]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #5664]
ldr q25, [x16, #5680]
ldr q26, [x16, #5696]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #5760]
ldr q21, [x16, #5776]
ldr q22, [x16, #5792]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #5856]
ldr q25, [x16, #5872]
ldr q26, [x16, #5888]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #5952]
ldr q21, [x16, #5968]
ldr q22, [x16, #5984]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #6048]
ldr q25, [x16, #6064]
ldr q26, [x16, #6080]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
orr v0.16b, v0.16b, v4.16b
orr v1.16b, v1.16b, v5.16b
orr v2.16b, v2.16b, v6.16b
str q0, [x0, #1024]
str q1, [x0, #1040]
str q2, [x0, #1056]
movi v17.2d, #0
sub v17.2d, v17.2d, v28.2d
movi v30.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #48]
ldr q21, [x16, #64]
ldr q22, [x16, #80]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #144]
ldr q25, [x16, #160]
ldr q26, [x16, #176]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #240]
ldr q21, [x16, #256]
ldr q22, [x16, #272]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #336]
ldr q25, [x16, #352]
ldr q26, [x16, #368]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #432]
ldr q21, [x16, #448]
ldr q22, [x16, #464]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #528]
ldr q25, [x16, #544]
ldr q26, [x16, #560]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #624]
ldr q21, [x16, #640]
ldr q22, [x16, #656]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #720]
ldr q25, [x16, #736]
ldr q26, [x16, #752]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #816]
ldr q21, [x16, #832]
ldr q22, [x16, #848]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #912]
ldr q25, [x16, #928]
ldr q26, [x16, #944]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1008]
ldr q21, [x16, #1024]
ldr q22, [x16, #1040]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #1104]
ldr q25, [x16, #1120]
ldr q26, [x16, #1136]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1200]
ldr q21, [x16, #1216]
ldr q22, [x16, #1232]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #1296]
ldr q25, [x16, #1312]
ldr q26, [x16, #1328]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1392]
ldr q21, [x16, #1408]
ldr q22, [x16, #1424]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #1488]
ldr q25, [x16, #1504]
ldr q26, [x16, #1520]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1584]
ldr q21, [x16, #1600]
ldr q22, [x16, #1616]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #1680]
ldr q25, [x16, #1696]
ldr q26, [x16, #1712]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1776]
ldr q21, [x16, #1792]
ldr q22, [x16, #1808]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #1872]
ldr q25, [x16, #1888]
ldr q26, [x16, #1904]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #1968]
ldr q21, [x16, #1984]
ldr q22, [x16, #2000]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2064]
ldr q25, [x16, #2080]
ldr q26, [x16, #2096]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #2160]
ldr q21, [x16, #2176]
ldr q22, [x16, #2192]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2256]
ldr q25, [x16, #2272]
ldr q26, [x16, #2288]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #2352]
ldr q21, [x16, #2368]
ldr q22, [x16, #2384]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2448]
ldr q25, [x16, #2464]
ldr q26, [x16, #2480]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #2544]
ldr q21, [x16, #2560]
ldr q22, [x16, #2576]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2640]
ldr q25, [x16, #2656]
ldr q26, [x16, #2672]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #2736]
ldr q21, [x16, #2752]
ldr q22, [x16, #2768]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #2832]
ldr q25, [x16, #2848]
ldr q26, [x16, #2864]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #2928]
ldr q21, [x16, #2944]
ldr q22, [x16, #2960]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3024]
ldr q25, [x16, #3040]
ldr q26, [x16, #3056]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #3120]
ldr q21, [x16, #3136]
ldr q22, [x16, #3152]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3216]
ldr q25, [x16, #3232]
ldr q26, [x16, #3248]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #3312]
ldr q21, [x16, #3328]
ldr q22, [x16, #3344]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3408]
ldr q25, [x16, #3424]
ldr q26, [x16, #3440]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #3504]
ldr q21, [x16, #3520]
ldr q22, [x16, #3536]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3600]
ldr q25, [x16, #3616]
ldr q26, [x16, #3632]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #3696]
ldr q21, [x16, #3712]
ldr q22, [x16, #3728]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3792]
ldr q25, [x16, #3808]
ldr q26, [x16, #3824]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #3888]
ldr q21, [x16, #3904]
ldr q22, [x16, #3920]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #3984]
ldr q25, [x16, #4000]
ldr q26, [x16, #4016]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4080]
ldr q21, [x16, #4096]
ldr q22, [x16, #4112]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #4176]
ldr q25, [x16, #4192]
ldr q26, [x16, #4208]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4272]
ldr q21, [x16, #4288]
ldr q22, [x16, #4304]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #4368]
ldr q25, [x16, #4384]
ldr q26, [x16, #4400]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4464]
ldr q21, [x16, #4480]
ldr q22, [x16, #4496]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #4560]
ldr q25, [x16, #4576]
ldr q26, [x16, #4592]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4656]
ldr q21, [x16, #4672]
ldr q22, [x16, #4688]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #4752]
ldr q25, [x16, #4768]
ldr q26, [x16, #4784]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #4848]
ldr q21, [x16, #4864]
ldr q22, [x16, #4880]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #4944]
ldr q25, [x16, #4960]
ldr q26, [x16, #4976]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #5040]
ldr q21, [x16, #5056]
ldr q22, [x16, #5072]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #5136]
ldr q25, [x16, #5152]
ldr q26, [x16, #5168]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #5232]
ldr q21, [x16, #5248]
ldr q22, [x16, #5264]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #5328]
ldr q25, [x16, #5344]
ldr q26, [x16, #5360]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #5424]
ldr q21, [x16, #5440]
ldr q22, [x16, #5456]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #5520]
ldr q25, [x16, #5536]
ldr q26, [x16, #5552]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #5616]
ldr q21, [x16, #5632]
ldr q22, [x16, #5648]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #5712]
ldr q25, [x16, #5728]
ldr q26, [x16, #5744]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #5808]
ldr q21, [x16, #5824]
ldr q22, [x16, #5840]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #5904]
ldr q25, [x16, #5920]
ldr q26, [x16, #5936]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
add v17.2d, v17.2d, v18.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x16, #6000]
ldr q21, [x16, #6016]
ldr q22, [x16, #6032]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
add v30.2d, v30.2d, v18.2d
cmeq v31.2d, v30.2d, v19.2d
ldr q24, [x16, #6096]
ldr q25, [x16, #6112]
ldr q26, [x16, #6128]
bit v4.16b, v24.16b, v31.16b
bit v5.16b, v25.16b, v31.16b
bit v6.16b, v26.16b, v31.16b
orr v0.16b, v0.16b, v4.16b
orr v1.16b, v1.16b, v5.16b
orr v2.16b, v2.16b, v6.16b
movi v16.2d, #0
cmeq v16.2d, v16.2d, v19.2d
movz x6, #1, lsl #0
movk x6, #65535, lsl #32
movk x6, #65535, lsl #48
mov v20.d[0], x6
movz x6, #65535, lsl #0
movk x6, #65535, lsl #16
mov v20.d[1], x6
bit v0.16b, v20.16b, v16.16b
movz x6, #1, lsl #0
mov v20.d[0], x6
movz x6, #0, lsl #48
mov v20.d[1], x6
bit v1.16b, v20.16b, v16.16b
movz x6, #0, lsl #48
mov v20.d[0], x6
movz x6, #0, lsl #48
mov v20.d[1], x6
bit v2.16b, v20.16b, v16.16b
str q0, [x0, #1072]
str q1, [x0, #1088]
str q2, [x0, #1104]
subs x4, x2, x5
movz x6, #1, lsl #0
movk x6, #65535, lsl #32
movk x6, #65535, lsl #48
csel x6, x6, x7, hs
str x6, [x0, #1120]
movz x6, #65535, lsl #0
movk x6, #65535, lsl #16
csel x6, x6, x7, hs
str x6, [x0, #1128]
movz x6, #1, lsl #0
csel x6, x6, x7, hs
str x6, [x0, #1136]
movz x6, #0, lsl #48
csel x6, x6, x7, hs
str x6, [x0, #1144]
movz x6, #0, lsl #48
csel x6, x6, x7, hs
str x6, [x0, #1152]
movz x6, #0, lsl #48
csel x6, x6, x7, hs
str x6, [x0, #1160]
ret
.p2align 6
ret
