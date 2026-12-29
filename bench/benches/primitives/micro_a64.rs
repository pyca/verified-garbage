//! Prototype, for timing only.
use std::arch::global_asm;
global_asm!(r#"
.p2align 6
mb_prod4:
movz x7, #0
ldr x4, [x23, #0]
ldr x5, [x23, #8]
ldr x16, [x23, #16]
ldr x17, [x23, #24]
movz x12, #0
movz x13, #0
ldr x1, [x22, #0]
mul x8, x1, x4
mul x9, x1, x5
mul x10, x1, x16
mul x11, x1, x17
umulh x2, x1, x4
adds x9, x9, x2
umulh x2, x1, x5
adcs x10, x10, x2
umulh x2, x1, x16
adcs x11, x11, x2
umulh x2, x1, x17
adcs x12, x12, x2
mul x1, x8, x6
sub x2, x7, x8
adds x8, x8, x2
mul x2, x1, x15
adcs x9, x9, x2
mul x2, x1, x24
adcs x10, x10, x2
mul x2, x1, x25
adcs x11, x11, x2
umulh x2, x1, x25
adcs x12, x12, x2
adcs x13, x13, x7
umulh x2, x1, x14
adds x9, x9, x2
umulh x2, x1, x15
adcs x10, x10, x2
umulh x2, x1, x24
adcs x11, x11, x2
adcs x12, x12, x7
adcs x13, x13, x7
ldr x1, [x22, #8]
mul x2, x1, x4
adds x9, x9, x2
mul x2, x1, x5
adcs x10, x10, x2
mul x2, x1, x16
adcs x11, x11, x2
mul x2, x1, x17
adcs x12, x12, x2
umulh x2, x1, x17
adcs x13, x13, x2
umulh x2, x1, x4
adds x10, x10, x2
umulh x2, x1, x5
adcs x11, x11, x2
umulh x2, x1, x16
adcs x12, x12, x2
adcs x13, x13, x7
mul x1, x9, x6
sub x2, x7, x9
adds x9, x9, x2
mul x2, x1, x15
adcs x10, x10, x2
mul x2, x1, x24
adcs x11, x11, x2
mul x2, x1, x25
adcs x12, x12, x2
umulh x2, x1, x25
adcs x13, x13, x2
adcs x8, x8, x7
umulh x2, x1, x14
adds x10, x10, x2
umulh x2, x1, x15
adcs x11, x11, x2
umulh x2, x1, x24
adcs x12, x12, x2
adcs x13, x13, x7
adcs x8, x8, x7
ldr x1, [x22, #16]
mul x2, x1, x4
adds x10, x10, x2
mul x2, x1, x5
adcs x11, x11, x2
mul x2, x1, x16
adcs x12, x12, x2
mul x2, x1, x17
adcs x13, x13, x2
umulh x2, x1, x17
adcs x8, x8, x2
umulh x2, x1, x4
adds x11, x11, x2
umulh x2, x1, x5
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
adcs x8, x8, x7
mul x1, x10, x6
sub x2, x7, x10
adds x10, x10, x2
mul x2, x1, x15
adcs x11, x11, x2
mul x2, x1, x24
adcs x12, x12, x2
mul x2, x1, x25
adcs x13, x13, x2
umulh x2, x1, x25
adcs x8, x8, x2
adcs x9, x9, x7
umulh x2, x1, x14
adds x11, x11, x2
umulh x2, x1, x15
adcs x12, x12, x2
umulh x2, x1, x24
adcs x13, x13, x2
adcs x8, x8, x7
adcs x9, x9, x7
ldr x1, [x22, #24]
mul x2, x1, x4
adds x11, x11, x2
mul x2, x1, x5
adcs x12, x12, x2
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x17
adcs x8, x8, x2
umulh x2, x1, x17
adcs x9, x9, x2
umulh x2, x1, x4
adds x12, x12, x2
umulh x2, x1, x5
adcs x13, x13, x2
umulh x2, x1, x16
adcs x8, x8, x2
adcs x9, x9, x7
mul x1, x11, x6
sub x2, x7, x11
adds x11, x11, x2
mul x2, x1, x15
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
mul x2, x1, x25
adcs x8, x8, x2
umulh x2, x1, x25
adcs x9, x9, x2
adcs x10, x10, x7
umulh x2, x1, x14
adds x12, x12, x2
umulh x2, x1, x15
adcs x13, x13, x2
umulh x2, x1, x24
adcs x8, x8, x2
adcs x9, x9, x7
adcs x10, x10, x7
ldr x2, [x0, #64]
subs x1, x12, x2
ldr x2, [x0, #72]
sbcs x3, x13, x2
ldr x2, [x0, #80]
sbcs x4, x8, x2
ldr x2, [x0, #88]
sbcs x5, x9, x2
sbcs x2, x10, x7
csel x12, x1, x12, hs
csel x13, x3, x13, hs
csel x8, x4, x8, hs
csel x9, x5, x9, hs
str x12, [x21, #0]
str x13, [x21, #8]
str x8, [x21, #16]
str x9, [x21, #24]
ret
.p2align 6
mb_add4:
movz x7, #0
ldr x8, [x22, #0]
ldr x9, [x22, #8]
ldr x10, [x22, #16]
ldr x11, [x22, #24]
ldr x2, [x23, #0]
adds x8, x8, x2
ldr x2, [x23, #8]
adcs x9, x9, x2
ldr x2, [x23, #16]
adcs x10, x10, x2
ldr x2, [x23, #24]
adcs x11, x11, x2
adc x12, x7, x7
ldr x2, [x0, #64]
subs x1, x8, x2
ldr x2, [x0, #72]
sbcs x3, x9, x2
ldr x2, [x0, #80]
sbcs x4, x10, x2
ldr x2, [x0, #88]
sbcs x5, x11, x2
sbcs x2, x12, x7
csel x8, x1, x8, hs
csel x9, x3, x9, hs
csel x10, x4, x10, hs
csel x11, x5, x11, hs
str x8, [x21, #0]
str x9, [x21, #8]
str x10, [x21, #16]
str x11, [x21, #24]
ret
.p2align 6
mb_sub4:
movz x7, #0
ldr x8, [x22, #0]
ldr x9, [x22, #8]
ldr x10, [x22, #16]
ldr x11, [x22, #24]
ldr x2, [x23, #0]
subs x8, x8, x2
ldr x2, [x23, #8]
sbcs x9, x9, x2
ldr x2, [x23, #16]
sbcs x10, x10, x2
ldr x2, [x23, #24]
sbcs x11, x11, x2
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
str x8, [x21, #0]
str x9, [x21, #8]
str x10, [x21, #16]
str x11, [x21, #24]
ret
.p2align 6
mb_prodsel4:
movz x7, #0
add v17.2d, v17.2d, v28.2d
ldr x4, [x23, #0]
ldr x5, [x23, #8]
ldr x16, [x23, #16]
ldr x17, [x23, #24]
cmeq v16.2d, v17.2d, v19.2d
movz x12, #0
movz x13, #0
ldr x1, [x22, #0]
mul x8, x1, x4
ldr q20, [x26, #0]
mul x9, x1, x5
mul x10, x1, x16
mul x11, x1, x17
umulh x2, x1, x4
ldr q21, [x26, #16]
adds x9, x9, x2
umulh x2, x1, x5
adcs x10, x10, x2
umulh x2, x1, x16
ldr q22, [x26, #32]
adcs x11, x11, x2
umulh x2, x1, x17
adcs x12, x12, x2
mul x1, x8, x6
ldr q23, [x26, #48]
sub x2, x7, x8
adds x8, x8, x2
mul x2, x1, x15
adcs x9, x9, x2
mul x2, x1, x24
bit v0.16b, v20.16b, v16.16b
adcs x10, x10, x2
mul x2, x1, x25
adcs x11, x11, x2
umulh x2, x1, x25
bit v1.16b, v21.16b, v16.16b
adcs x12, x12, x2
adcs x13, x13, x7
umulh x2, x1, x14
adds x9, x9, x2
bit v2.16b, v22.16b, v16.16b
umulh x2, x1, x15
adcs x10, x10, x2
umulh x2, x1, x24
adcs x11, x11, x2
bit v3.16b, v23.16b, v16.16b
adcs x12, x12, x7
adcs x13, x13, x7
ldr x1, [x22, #8]
mul x2, x1, x4
add v17.2d, v17.2d, v28.2d
adds x9, x9, x2
mul x2, x1, x5
adcs x10, x10, x2
mul x2, x1, x16
cmeq v16.2d, v17.2d, v19.2d
adcs x11, x11, x2
mul x2, x1, x17
adcs x12, x12, x2
umulh x2, x1, x17
adcs x13, x13, x2
ldr q20, [x26, #64]
umulh x2, x1, x4
adds x10, x10, x2
umulh x2, x1, x5
adcs x11, x11, x2
ldr q21, [x26, #80]
umulh x2, x1, x16
adcs x12, x12, x2
adcs x13, x13, x7
mul x1, x9, x6
ldr q22, [x26, #96]
sub x2, x7, x9
adds x9, x9, x2
mul x2, x1, x15
adcs x10, x10, x2
ldr q23, [x26, #112]
mul x2, x1, x24
adcs x11, x11, x2
mul x2, x1, x25
adcs x12, x12, x2
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x25
adcs x13, x13, x2
adcs x8, x8, x7
umulh x2, x1, x14
bit v1.16b, v21.16b, v16.16b
adds x10, x10, x2
umulh x2, x1, x15
adcs x11, x11, x2
umulh x2, x1, x24
adcs x12, x12, x2
bit v2.16b, v22.16b, v16.16b
adcs x13, x13, x7
adcs x8, x8, x7
ldr x1, [x22, #16]
mul x2, x1, x4
bit v3.16b, v23.16b, v16.16b
adds x10, x10, x2
mul x2, x1, x5
adcs x11, x11, x2
mul x2, x1, x16
add v17.2d, v17.2d, v28.2d
adcs x12, x12, x2
mul x2, x1, x17
adcs x13, x13, x2
umulh x2, x1, x17
cmeq v16.2d, v17.2d, v19.2d
adcs x8, x8, x2
umulh x2, x1, x4
adds x11, x11, x2
umulh x2, x1, x5
ldr q20, [x26, #128]
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
adcs x8, x8, x7
ldr q21, [x26, #144]
mul x1, x10, x6
sub x2, x7, x10
adds x10, x10, x2
mul x2, x1, x15
adcs x11, x11, x2
ldr q22, [x26, #160]
mul x2, x1, x24
adcs x12, x12, x2
mul x2, x1, x25
adcs x13, x13, x2
ldr q23, [x26, #176]
umulh x2, x1, x25
adcs x8, x8, x2
adcs x9, x9, x7
umulh x2, x1, x14
bit v0.16b, v20.16b, v16.16b
adds x11, x11, x2
umulh x2, x1, x15
adcs x12, x12, x2
umulh x2, x1, x24
bit v1.16b, v21.16b, v16.16b
adcs x13, x13, x2
adcs x8, x8, x7
adcs x9, x9, x7
ldr x1, [x22, #24]
bit v2.16b, v22.16b, v16.16b
mul x2, x1, x4
adds x11, x11, x2
mul x2, x1, x5
adcs x12, x12, x2
bit v3.16b, v23.16b, v16.16b
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x17
adcs x8, x8, x2
umulh x2, x1, x17
add v17.2d, v17.2d, v28.2d
adcs x9, x9, x2
umulh x2, x1, x4
adds x12, x12, x2
umulh x2, x1, x5
cmeq v16.2d, v17.2d, v19.2d
adcs x13, x13, x2
umulh x2, x1, x16
adcs x8, x8, x2
adcs x9, x9, x7
ldr q20, [x26, #192]
mul x1, x11, x6
sub x2, x7, x11
adds x11, x11, x2
mul x2, x1, x15
ldr q21, [x26, #208]
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
mul x2, x1, x25
ldr q22, [x26, #224]
adcs x8, x8, x2
umulh x2, x1, x25
adcs x9, x9, x2
adcs x10, x10, x7
ldr q23, [x26, #240]
umulh x2, x1, x14
adds x12, x12, x2
umulh x2, x1, x15
adcs x13, x13, x2
umulh x2, x1, x24
bit v0.16b, v20.16b, v16.16b
adcs x8, x8, x2
adcs x9, x9, x7
adcs x10, x10, x7
ldr x2, [x0, #64]
bit v1.16b, v21.16b, v16.16b
subs x1, x12, x2
ldr x2, [x0, #72]
sbcs x3, x13, x2
ldr x2, [x0, #80]
bit v2.16b, v22.16b, v16.16b
sbcs x4, x8, x2
ldr x2, [x0, #88]
sbcs x5, x9, x2
sbcs x2, x10, x7
bit v3.16b, v23.16b, v16.16b
csel x12, x1, x12, hs
csel x13, x3, x13, hs
csel x8, x4, x8, hs
csel x9, x5, x9, hs
add x26, x26, #256
str x12, [x21, #0]
str x13, [x21, #8]
str x8, [x21, #16]
str x9, [x21, #24]
ret
.p2align 6
mb_mul2_4:
fmov d31, x21
mov v31.d[1], x24
fmov d30, x30
mov v30.d[1], x26
ldp x14, x15, [x0, #64]
ldp x16, x17, [x0, #80]
movz x4, #35257
movk x4, #52989, lsl #16
movk x4, #21904, lsl #32
movk x4, #0, lsl #48
mov x5, xzr
mov x6, xzr
mov x7, xzr
mov x8, xzr
mov x9, xzr
mov x10, xzr
mov x11, xzr
mov x12, xzr
mov x13, xzr
mov x19, xzr
mov x20, xzr
mov x21, xzr
ldr x1, [x22, #0]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x5, x5, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x6, x6, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x8, x8, x2
adcs x9, x9, xzr
adc x10, x10, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x6, x6, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x9, x9, x2
adc x10, x10, xzr
ldr x1, [x25, #0]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x11, x11, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x12, x12, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x13, x13, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x19, x19, x2
adcs x20, x20, xzr
adc x21, x21, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x12, x12, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x13, x13, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x20, x20, x2
adc x21, x21, xzr
mul x3, x5, x4
cmp x5, #1
mul x2, x3, x15
adcs x6, x6, x2
mul x2, x3, x16
adcs x7, x7, x2
mul x2, x3, x17
adcs x8, x8, x2
adcs x9, x9, xzr
adc x10, x10, xzr
umulh x2, x3, x14
adds x6, x6, x2
umulh x2, x3, x15
adcs x7, x7, x2
umulh x2, x3, x16
adcs x8, x8, x2
umulh x2, x3, x17
adcs x9, x9, x2
adc x10, x10, xzr
mov x5, xzr
mul x3, x11, x4
cmp x11, #1
mul x2, x3, x15
adcs x12, x12, x2
mul x2, x3, x16
adcs x13, x13, x2
mul x2, x3, x17
adcs x19, x19, x2
adcs x20, x20, xzr
adc x21, x21, xzr
umulh x2, x3, x14
adds x12, x12, x2
umulh x2, x3, x15
adcs x13, x13, x2
umulh x2, x3, x16
adcs x19, x19, x2
umulh x2, x3, x17
adcs x20, x20, x2
adc x21, x21, xzr
mov x11, xzr
ldr x1, [x22, #8]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x6, x6, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x9, x9, x2
adcs x10, x10, xzr
adc x5, x5, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x7, x7, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x10, x10, x2
adc x5, x5, xzr
ldr x1, [x25, #8]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x12, x12, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x13, x13, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x20, x20, x2
adcs x21, x21, xzr
adc x11, x11, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x13, x13, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x21, x21, x2
adc x11, x11, xzr
mul x3, x6, x4
cmp x6, #1
mul x2, x3, x15
adcs x7, x7, x2
mul x2, x3, x16
adcs x8, x8, x2
mul x2, x3, x17
adcs x9, x9, x2
adcs x10, x10, xzr
adc x5, x5, xzr
umulh x2, x3, x14
adds x7, x7, x2
umulh x2, x3, x15
adcs x8, x8, x2
umulh x2, x3, x16
adcs x9, x9, x2
umulh x2, x3, x17
adcs x10, x10, x2
adc x5, x5, xzr
mov x6, xzr
mul x3, x12, x4
cmp x12, #1
mul x2, x3, x15
adcs x13, x13, x2
mul x2, x3, x16
adcs x19, x19, x2
mul x2, x3, x17
adcs x20, x20, x2
adcs x21, x21, xzr
adc x11, x11, xzr
umulh x2, x3, x14
adds x13, x13, x2
umulh x2, x3, x15
adcs x19, x19, x2
umulh x2, x3, x16
adcs x20, x20, x2
umulh x2, x3, x17
adcs x21, x21, x2
adc x11, x11, xzr
mov x12, xzr
ldr x1, [x22, #16]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x7, x7, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x10, x10, x2
adcs x5, x5, xzr
adc x6, x6, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x8, x8, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x5, x5, x2
adc x6, x6, xzr
ldr x1, [x25, #16]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x13, x13, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x21, x21, x2
adcs x11, x11, xzr
adc x12, x12, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x19, x19, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x11, x11, x2
adc x12, x12, xzr
mul x3, x7, x4
cmp x7, #1
mul x2, x3, x15
adcs x8, x8, x2
mul x2, x3, x16
adcs x9, x9, x2
mul x2, x3, x17
adcs x10, x10, x2
adcs x5, x5, xzr
adc x6, x6, xzr
umulh x2, x3, x14
adds x8, x8, x2
umulh x2, x3, x15
adcs x9, x9, x2
umulh x2, x3, x16
adcs x10, x10, x2
umulh x2, x3, x17
adcs x5, x5, x2
adc x6, x6, xzr
mov x7, xzr
mul x3, x13, x4
cmp x13, #1
mul x2, x3, x15
adcs x19, x19, x2
mul x2, x3, x16
adcs x20, x20, x2
mul x2, x3, x17
adcs x21, x21, x2
adcs x11, x11, xzr
adc x12, x12, xzr
umulh x2, x3, x14
adds x19, x19, x2
umulh x2, x3, x15
adcs x20, x20, x2
umulh x2, x3, x16
adcs x21, x21, x2
umulh x2, x3, x17
adcs x11, x11, x2
adc x12, x12, xzr
mov x13, xzr
ldr x1, [x22, #24]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x8, x8, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x5, x5, x2
adcs x6, x6, xzr
adc x7, x7, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x9, x9, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x5, x5, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x6, x6, x2
adc x7, x7, xzr
ldr x1, [x25, #24]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x19, x19, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x11, x11, x2
adcs x12, x12, xzr
adc x13, x13, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x20, x20, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x11, x11, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x12, x12, x2
adc x13, x13, xzr
mul x3, x8, x4
cmp x8, #1
mul x2, x3, x15
adcs x9, x9, x2
mul x2, x3, x16
adcs x10, x10, x2
mul x2, x3, x17
adcs x5, x5, x2
adcs x6, x6, xzr
adc x7, x7, xzr
umulh x2, x3, x14
adds x9, x9, x2
umulh x2, x3, x15
adcs x10, x10, x2
umulh x2, x3, x16
adcs x5, x5, x2
umulh x2, x3, x17
adcs x6, x6, x2
adc x7, x7, xzr
mov x8, xzr
mul x3, x19, x4
cmp x19, #1
mul x2, x3, x15
adcs x20, x20, x2
mul x2, x3, x16
adcs x21, x21, x2
mul x2, x3, x17
adcs x11, x11, x2
adcs x12, x12, xzr
adc x13, x13, xzr
umulh x2, x3, x14
adds x20, x20, x2
umulh x2, x3, x15
adcs x21, x21, x2
umulh x2, x3, x16
adcs x11, x11, x2
umulh x2, x3, x17
adcs x12, x12, x2
adc x13, x13, xzr
mov x19, xzr
ldr x2, [x0, #64]
subs x3, x9, x2
ldr x2, [x0, #72]
sbcs x4, x10, x2
ldr x2, [x0, #80]
sbcs x8, x5, x2
ldr x2, [x0, #88]
sbcs x14, x6, x2
sbcs x2, x7, xzr
umov x1, v31.d[0]
csel x3, x3, x9, hs
csel x4, x4, x10, hs
csel x8, x8, x5, hs
csel x14, x14, x6, hs
str x3, [x1, #0]
str x4, [x1, #8]
str x8, [x1, #16]
str x14, [x1, #24]
ldr x2, [x0, #64]
subs x3, x20, x2
ldr x2, [x0, #72]
sbcs x4, x21, x2
ldr x2, [x0, #80]
sbcs x8, x11, x2
ldr x2, [x0, #88]
sbcs x14, x12, x2
sbcs x2, x13, xzr
umov x1, v31.d[1]
csel x3, x3, x20, hs
csel x4, x4, x21, hs
csel x8, x8, x11, hs
csel x14, x14, x12, hs
str x3, [x1, #0]
str x4, [x1, #8]
str x8, [x1, #16]
str x14, [x1, #24]
fmov x30, d30
umov x26, v30.d[1]
ret
.p2align 6
mb_piece4:
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #0]
ldr q21, [x26, #16]
ldr q22, [x26, #32]
ldr q23, [x26, #48]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #64]
ldr q21, [x26, #80]
ldr q22, [x26, #96]
ldr q23, [x26, #112]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #128]
ldr q21, [x26, #144]
ldr q22, [x26, #160]
ldr q23, [x26, #176]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #192]
ldr q21, [x26, #208]
ldr q22, [x26, #224]
ldr q23, [x26, #240]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
add x26, x26, #256
ret
.p2align 6
.globl mb_madd4
mb_madd4:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
ldr x14, [x0, #64]
ldr x15, [x0, #72]
ldr x24, [x0, #80]
ldr x25, [x0, #88]
movz x6, #35257
movk x6, #52989, lsl #16
movk x6, #21904, lsl #32
movk x6, #0, lsl #48
add x21, x0, #800
add x22, x0, #704
add x23, x0, #576
bl mb_prod4
add x21, x0, #832
add x22, x0, #736
add x23, x0, #608
bl mb_prod4
add x21, x0, #800
add x22, x0, #800
add x23, x0, #512
bl mb_sub4
add x21, x0, #832
add x22, x0, #832
add x23, x0, #544
bl mb_sub4
add x21, x0, #864
add x22, x0, #800
add x23, x0, #800
bl mb_prod4
add x21, x0, #896
add x22, x0, #800
add x23, x0, #864
bl mb_prod4
add x21, x0, #928
add x22, x0, #512
add x23, x0, #864
bl mb_prod4
add x21, x0, #576
add x22, x0, #576
add x23, x0, #864
bl mb_prod4
add x21, x0, #608
add x22, x0, #608
add x23, x0, #896
bl mb_prod4
add x21, x0, #512
add x22, x0, #832
add x23, x0, #832
bl mb_prod4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #896
bl mb_sub4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #928
bl mb_sub4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #928
bl mb_sub4
add x21, x0, #928
add x22, x0, #928
add x23, x0, #512
bl mb_sub4
add x21, x0, #928
add x22, x0, #832
add x23, x0, #928
bl mb_prod4
add x21, x0, #896
add x22, x0, #544
add x23, x0, #896
bl mb_prod4
add x21, x0, #544
add x22, x0, #928
add x23, x0, #896
bl mb_sub4
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_madd_then_sel4
mb_madd_then_sel4:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
ldr x14, [x0, #64]
ldr x15, [x0, #72]
ldr x24, [x0, #80]
ldr x25, [x0, #88]
movz x6, #35257
movk x6, #52989, lsl #16
movk x6, #21904, lsl #32
movk x6, #0, lsl #48
add x21, x0, #800
add x22, x0, #704
add x23, x0, #576
bl mb_prod4
add x21, x0, #832
add x22, x0, #736
add x23, x0, #608
bl mb_prod4
add x21, x0, #800
add x22, x0, #800
add x23, x0, #512
bl mb_sub4
add x21, x0, #832
add x22, x0, #832
add x23, x0, #544
bl mb_sub4
add x21, x0, #864
add x22, x0, #800
add x23, x0, #800
bl mb_prod4
add x21, x0, #896
add x22, x0, #800
add x23, x0, #864
bl mb_prod4
add x21, x0, #928
add x22, x0, #512
add x23, x0, #864
bl mb_prod4
add x21, x0, #576
add x22, x0, #576
add x23, x0, #864
bl mb_prod4
add x21, x0, #608
add x22, x0, #608
add x23, x0, #896
bl mb_prod4
add x21, x0, #512
add x22, x0, #832
add x23, x0, #832
bl mb_prod4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #896
bl mb_sub4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #928
bl mb_sub4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #928
bl mb_sub4
add x21, x0, #928
add x22, x0, #928
add x23, x0, #512
bl mb_sub4
add x21, x0, #928
add x22, x0, #832
add x23, x0, #928
bl mb_prod4
add x21, x0, #896
add x22, x0, #544
add x23, x0, #896
bl mb_prod4
add x21, x0, #544
add x22, x0, #928
add x23, x0, #896
bl mb_sub4
ldr x26, [sp, #176]
movi v17.2d, #0
mov x1, #1
dup v28.2d, x1
ldr x1, [sp, #160]
and x1, x1, #15
dup v19.2d, x1
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
mov x17, #16
21:
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #0]
ldr q21, [x26, #16]
ldr q22, [x26, #32]
ldr q23, [x26, #48]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #64]
ldr q21, [x26, #80]
ldr q22, [x26, #96]
ldr q23, [x26, #112]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
add x26, x26, #128
sub x17, x17, #1
cbnz x17, 21b
str q0, [x0, #3072]
str q1, [x0, #3088]
str q2, [x0, #3104]
str q3, [x0, #3120]
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_madd_woven4
mb_madd_woven4:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
ldr x26, [sp, #176]
movi v17.2d, #0
mov x1, #1
dup v28.2d, x1
ldr x1, [sp, #160]
and x1, x1, #15
dup v19.2d, x1
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
ldr x14, [x0, #64]
ldr x15, [x0, #72]
ldr x24, [x0, #80]
ldr x25, [x0, #88]
movz x6, #35257
movk x6, #52989, lsl #16
movk x6, #21904, lsl #32
movk x6, #0, lsl #48
add x21, x0, #800
add x22, x0, #704
add x23, x0, #576
bl mb_prodsel4
add x21, x0, #832
add x22, x0, #736
add x23, x0, #608
bl mb_prodsel4
add x21, x0, #800
add x22, x0, #800
add x23, x0, #512
bl mb_sub4
add x21, x0, #832
add x22, x0, #832
add x23, x0, #544
bl mb_sub4
add x21, x0, #864
add x22, x0, #800
add x23, x0, #800
bl mb_prodsel4
add x21, x0, #896
add x22, x0, #800
add x23, x0, #864
bl mb_prodsel4
add x21, x0, #928
add x22, x0, #512
add x23, x0, #864
bl mb_prodsel4
add x21, x0, #576
add x22, x0, #576
add x23, x0, #864
bl mb_prodsel4
add x21, x0, #608
add x22, x0, #608
add x23, x0, #896
bl mb_prodsel4
add x21, x0, #512
add x22, x0, #832
add x23, x0, #832
bl mb_prodsel4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #896
bl mb_sub4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #928
bl mb_sub4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #928
bl mb_sub4
add x21, x0, #928
add x22, x0, #928
add x23, x0, #512
bl mb_sub4
add x21, x0, #928
add x22, x0, #832
add x23, x0, #928
bl mb_prod4
add x21, x0, #896
add x22, x0, #544
add x23, x0, #896
bl mb_prod4
add x21, x0, #544
add x22, x0, #928
add x23, x0, #896
bl mb_sub4
str q0, [x0, #3072]
str q1, [x0, #3088]
str q2, [x0, #3104]
str q3, [x0, #3120]
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_madd_piece4
mb_madd_piece4:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
ldr x26, [sp, #176]
movi v17.2d, #0
mov x1, #1
dup v28.2d, x1
ldr x1, [sp, #160]
and x1, x1, #15
dup v19.2d, x1
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
ldr x14, [x0, #64]
ldr x15, [x0, #72]
ldr x24, [x0, #80]
ldr x25, [x0, #88]
movz x6, #35257
movk x6, #52989, lsl #16
movk x6, #21904, lsl #32
movk x6, #0, lsl #48
bl mb_piece4
add x21, x0, #800
add x22, x0, #704
add x23, x0, #576
bl mb_prod4
bl mb_piece4
add x21, x0, #832
add x22, x0, #736
add x23, x0, #608
bl mb_prod4
add x21, x0, #800
add x22, x0, #800
add x23, x0, #512
bl mb_sub4
add x21, x0, #832
add x22, x0, #832
add x23, x0, #544
bl mb_sub4
bl mb_piece4
add x21, x0, #864
add x22, x0, #800
add x23, x0, #800
bl mb_prod4
bl mb_piece4
add x21, x0, #896
add x22, x0, #800
add x23, x0, #864
bl mb_prod4
bl mb_piece4
add x21, x0, #928
add x22, x0, #512
add x23, x0, #864
bl mb_prod4
bl mb_piece4
add x21, x0, #576
add x22, x0, #576
add x23, x0, #864
bl mb_prod4
bl mb_piece4
add x21, x0, #608
add x22, x0, #608
add x23, x0, #896
bl mb_prod4
bl mb_piece4
add x21, x0, #512
add x22, x0, #832
add x23, x0, #832
bl mb_prod4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #896
bl mb_sub4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #928
bl mb_sub4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #928
bl mb_sub4
add x21, x0, #928
add x22, x0, #928
add x23, x0, #512
bl mb_sub4
add x21, x0, #928
add x22, x0, #832
add x23, x0, #928
bl mb_prod4
add x21, x0, #896
add x22, x0, #544
add x23, x0, #896
bl mb_prod4
add x21, x0, #544
add x22, x0, #928
add x23, x0, #896
bl mb_sub4
str q0, [x0, #3072]
str q1, [x0, #3088]
str q2, [x0, #3104]
str q3, [x0, #3120]
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_madd_mul2_4
mb_madd_mul2_4:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
add x21, x0, #800
add x22, x0, #704
add x23, x0, #576
add x24, x0, #832
add x25, x0, #736
add x27, x0, #608
bl mb_mul2_4
add x21, x0, #800
add x22, x0, #800
add x23, x0, #512
bl mb_sub4
add x21, x0, #832
add x22, x0, #832
add x23, x0, #544
bl mb_sub4
ldr x14, [x0, #64]
ldr x15, [x0, #72]
ldr x24, [x0, #80]
ldr x25, [x0, #88]
movz x6, #35257
movk x6, #52989, lsl #16
movk x6, #21904, lsl #32
movk x6, #0, lsl #48
add x21, x0, #864
add x22, x0, #800
add x23, x0, #800
bl mb_prod4
add x21, x0, #896
add x22, x0, #800
add x23, x0, #864
add x24, x0, #928
add x25, x0, #512
add x27, x0, #864
bl mb_mul2_4
add x21, x0, #608
add x22, x0, #608
add x23, x0, #896
add x24, x0, #512
add x25, x0, #832
add x27, x0, #832
bl mb_mul2_4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #896
bl mb_sub4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #928
bl mb_sub4
add x21, x0, #512
add x22, x0, #512
add x23, x0, #928
bl mb_sub4
add x21, x0, #928
add x22, x0, #928
add x23, x0, #512
bl mb_sub4
add x21, x0, #576
add x22, x0, #576
add x23, x0, #864
add x24, x0, #928
add x25, x0, #832
add x27, x0, #928
bl mb_mul2_4
ldr x14, [x0, #64]
ldr x15, [x0, #72]
ldr x24, [x0, #80]
ldr x25, [x0, #88]
movz x6, #35257
movk x6, #52989, lsl #16
movk x6, #21904, lsl #32
movk x6, #0, lsl #48
add x21, x0, #896
add x22, x0, #544
add x23, x0, #896
bl mb_prod4
add x21, x0, #544
add x22, x0, #928
add x23, x0, #896
bl mb_sub4
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_lat4
mb_lat4:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
ldr x14, [x0, #64]
ldr x15, [x0, #72]
ldr x24, [x0, #80]
ldr x25, [x0, #88]
movz x6, #35257
movk x6, #52989, lsl #16
movk x6, #21904, lsl #32
movk x6, #0, lsl #48
add x21, x0, #2048
add x22, x0, #2048
add x23, x0, #2048
bl mb_prod4
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_two4
mb_two4:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
ldr x14, [x0, #64]
ldr x15, [x0, #72]
ldr x24, [x0, #80]
ldr x25, [x0, #88]
movz x6, #35257
movk x6, #52989, lsl #16
movk x6, #21904, lsl #32
movk x6, #0, lsl #48
add x21, x0, #2048
add x22, x0, #2048
add x23, x0, #2048
bl mb_prod4
add x21, x0, #2176
add x22, x0, #2176
add x23, x0, #2176
bl mb_prod4
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_mul2lat_4
mb_mul2lat_4:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
add x21, x0, #2048
mov x22, x21
mov x23, x21
add x24, x0, #2176
mov x25, x24
mov x27, x24
bl mb_mul2_4
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
mb_prod8:
movz x7, #0
ldr x4, [x24, #0]
ldr x5, [x24, #8]
ldr x16, [x24, #16]
ldr x17, [x24, #24]
movz x6, #61381
movk x6, #32137, lsl #16
movk x6, #12832, lsl #32
movk x6, #33691, lsl #48
movz x8, #0
movz x9, #0
movz x10, #0
movz x11, #0
movz x12, #0
movz x13, #0
movz x14, #0
movz x15, #0
movz x21, #0
movz x22, #0
ldr x1, [x25, #0]
mul x2, x1, x4
adds x8, x8, x2
mul x2, x1, x5
adcs x9, x9, x2
mul x2, x1, x16
adcs x10, x10, x2
mul x2, x1, x17
adcs x11, x11, x2
ldr x3, [x24, #32]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x21, x21, x2
umulh x2, x1, x4
adds x9, x9, x2
umulh x2, x1, x5
adcs x10, x10, x2
umulh x2, x1, x16
adcs x11, x11, x2
umulh x2, x1, x17
adcs x12, x12, x2
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x13, x13, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x15, x15, x2
adcs x21, x21, x7
mul x1, x8, x6
sub x2, x7, x8
adds x8, x8, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #120]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x21, x21, x2
adcs x22, x22, x7
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x9, x9, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x15, x15, x2
adcs x21, x21, x7
adcs x22, x22, x7
ldr x1, [x25, #8]
mul x2, x1, x4
adds x9, x9, x2
mul x2, x1, x5
adcs x10, x10, x2
mul x2, x1, x16
adcs x11, x11, x2
mul x2, x1, x17
adcs x12, x12, x2
ldr x3, [x24, #32]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x22, x22, x2
umulh x2, x1, x4
adds x10, x10, x2
umulh x2, x1, x5
adcs x11, x11, x2
umulh x2, x1, x16
adcs x12, x12, x2
umulh x2, x1, x17
adcs x13, x13, x2
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x21, x21, x2
adcs x22, x22, x7
mul x1, x9, x6
sub x2, x7, x9
adds x9, x9, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #120]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x22, x22, x2
adcs x8, x8, x7
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x10, x10, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x21, x21, x2
adcs x22, x22, x7
adcs x8, x8, x7
ldr x1, [x25, #16]
mul x2, x1, x4
adds x10, x10, x2
mul x2, x1, x5
adcs x11, x11, x2
mul x2, x1, x16
adcs x12, x12, x2
mul x2, x1, x17
adcs x13, x13, x2
ldr x3, [x24, #32]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x8, x8, x2
umulh x2, x1, x4
adds x11, x11, x2
umulh x2, x1, x5
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
umulh x2, x1, x17
adcs x14, x14, x2
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x22, x22, x2
adcs x8, x8, x7
mul x1, x10, x6
sub x2, x7, x10
adds x10, x10, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #120]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x8, x8, x2
adcs x9, x9, x7
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x11, x11, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x22, x22, x2
adcs x8, x8, x7
adcs x9, x9, x7
ldr x1, [x25, #24]
mul x2, x1, x4
adds x11, x11, x2
mul x2, x1, x5
adcs x12, x12, x2
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x17
adcs x14, x14, x2
ldr x3, [x24, #32]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x9, x9, x2
umulh x2, x1, x4
adds x12, x12, x2
umulh x2, x1, x5
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
umulh x2, x1, x17
adcs x15, x15, x2
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x8, x8, x2
adcs x9, x9, x7
mul x1, x11, x6
sub x2, x7, x11
adds x11, x11, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #120]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x9, x9, x2
adcs x10, x10, x7
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x12, x12, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x8, x8, x2
adcs x9, x9, x7
adcs x10, x10, x7
ldr x1, [x25, #32]
mul x2, x1, x4
adds x12, x12, x2
mul x2, x1, x5
adcs x13, x13, x2
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x17
adcs x15, x15, x2
ldr x3, [x24, #32]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x10, x10, x2
umulh x2, x1, x4
adds x13, x13, x2
umulh x2, x1, x5
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x17
adcs x21, x21, x2
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x8, x8, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x9, x9, x2
adcs x10, x10, x7
mul x1, x12, x6
sub x2, x7, x12
adds x12, x12, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #120]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x10, x10, x2
adcs x11, x11, x7
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x13, x13, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x9, x9, x2
adcs x10, x10, x7
adcs x11, x11, x7
ldr x1, [x25, #40]
mul x2, x1, x4
adds x13, x13, x2
mul x2, x1, x5
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x17
adcs x21, x21, x2
ldr x3, [x24, #32]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x11, x11, x2
umulh x2, x1, x4
adds x14, x14, x2
umulh x2, x1, x5
adcs x15, x15, x2
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x17
adcs x22, x22, x2
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x8, x8, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x9, x9, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x10, x10, x2
adcs x11, x11, x7
mul x1, x13, x6
sub x2, x7, x13
adds x13, x13, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #120]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x11, x11, x2
adcs x12, x12, x7
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x14, x14, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x10, x10, x2
adcs x11, x11, x7
adcs x12, x12, x7
ldr x1, [x25, #48]
mul x2, x1, x4
adds x14, x14, x2
mul x2, x1, x5
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
mul x2, x1, x17
adcs x22, x22, x2
ldr x3, [x24, #32]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x11, x11, x2
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x12, x12, x2
umulh x2, x1, x4
adds x15, x15, x2
umulh x2, x1, x5
adcs x21, x21, x2
umulh x2, x1, x16
adcs x22, x22, x2
umulh x2, x1, x17
adcs x8, x8, x2
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x9, x9, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x10, x10, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x11, x11, x2
adcs x12, x12, x7
mul x1, x14, x6
sub x2, x7, x14
adds x14, x14, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #120]
mul x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x12, x12, x2
adcs x13, x13, x7
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x15, x15, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x11, x11, x2
adcs x12, x12, x7
adcs x13, x13, x7
ldr x1, [x25, #56]
mul x2, x1, x4
adds x15, x15, x2
mul x2, x1, x5
adcs x21, x21, x2
mul x2, x1, x16
adcs x22, x22, x2
mul x2, x1, x17
adcs x8, x8, x2
ldr x3, [x24, #32]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x11, x11, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x13, x13, x2
umulh x2, x1, x4
adds x21, x21, x2
umulh x2, x1, x5
adcs x22, x22, x2
umulh x2, x1, x16
adcs x8, x8, x2
umulh x2, x1, x17
adcs x9, x9, x2
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x10, x10, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x11, x11, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x12, x12, x2
adcs x13, x13, x7
mul x1, x15, x6
sub x2, x7, x15
adds x15, x15, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #120]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x13, x13, x2
adcs x14, x14, x7
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x21, x21, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x12, x12, x2
adcs x13, x13, x7
adcs x14, x14, x7
ldr x2, [x0, #64]
subs x1, x21, x2
ldr x2, [x0, #72]
sbcs x3, x22, x2
ldr x2, [x0, #80]
sbcs x4, x8, x2
ldr x2, [x0, #88]
sbcs x5, x9, x2
ldr x2, [x0, #96]
sbcs x6, x10, x2
ldr x2, [x0, #104]
sbcs x16, x11, x2
ldr x2, [x0, #112]
sbcs x17, x12, x2
ldr x2, [x0, #120]
sbcs x24, x13, x2
sbcs x2, x14, x7
csel x21, x1, x21, hs
csel x22, x3, x22, hs
csel x8, x4, x8, hs
csel x9, x5, x9, hs
csel x10, x6, x10, hs
csel x11, x16, x11, hs
csel x12, x17, x12, hs
csel x13, x24, x13, hs
str x21, [x23, #0]
str x22, [x23, #8]
str x8, [x23, #16]
str x9, [x23, #24]
str x10, [x23, #32]
str x11, [x23, #40]
str x12, [x23, #48]
str x13, [x23, #56]
ret
.p2align 6
mb_add8:
movz x7, #0
ldr x8, [x25, #0]
ldr x9, [x25, #8]
ldr x10, [x25, #16]
ldr x11, [x25, #24]
ldr x12, [x25, #32]
ldr x13, [x25, #40]
ldr x14, [x25, #48]
ldr x15, [x25, #56]
ldr x2, [x24, #0]
adds x8, x8, x2
ldr x2, [x24, #8]
adcs x9, x9, x2
ldr x2, [x24, #16]
adcs x10, x10, x2
ldr x2, [x24, #24]
adcs x11, x11, x2
ldr x2, [x24, #32]
adcs x12, x12, x2
ldr x2, [x24, #40]
adcs x13, x13, x2
ldr x2, [x24, #48]
adcs x14, x14, x2
ldr x2, [x24, #56]
adcs x15, x15, x2
adc x21, x7, x7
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
ldr x2, [x0, #112]
sbcs x17, x14, x2
ldr x2, [x0, #120]
sbcs x24, x15, x2
sbcs x2, x21, x7
csel x8, x1, x8, hs
csel x9, x3, x9, hs
csel x10, x4, x10, hs
csel x11, x5, x11, hs
csel x12, x6, x12, hs
csel x13, x16, x13, hs
csel x14, x17, x14, hs
csel x15, x24, x15, hs
str x8, [x23, #0]
str x9, [x23, #8]
str x10, [x23, #16]
str x11, [x23, #24]
str x12, [x23, #32]
str x13, [x23, #40]
str x14, [x23, #48]
str x15, [x23, #56]
ret
.p2align 6
mb_sub8:
movz x7, #0
ldr x8, [x25, #0]
ldr x9, [x25, #8]
ldr x10, [x25, #16]
ldr x11, [x25, #24]
ldr x12, [x25, #32]
ldr x13, [x25, #40]
ldr x14, [x25, #48]
ldr x15, [x25, #56]
ldr x2, [x24, #0]
subs x8, x8, x2
ldr x2, [x24, #8]
sbcs x9, x9, x2
ldr x2, [x24, #16]
sbcs x10, x10, x2
ldr x2, [x24, #24]
sbcs x11, x11, x2
ldr x2, [x24, #32]
sbcs x12, x12, x2
ldr x2, [x24, #40]
sbcs x13, x13, x2
ldr x2, [x24, #48]
sbcs x14, x14, x2
ldr x2, [x24, #56]
sbcs x15, x15, x2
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
ldr x2, [x0, #112]
and x2, x2, x17
adcs x14, x14, x2
ldr x2, [x0, #120]
and x2, x2, x17
adcs x15, x15, x2
str x8, [x23, #0]
str x9, [x23, #8]
str x10, [x23, #16]
str x11, [x23, #24]
str x12, [x23, #32]
str x13, [x23, #40]
str x14, [x23, #48]
str x15, [x23, #56]
ret
.p2align 6
mb_prodsel8:
movz x7, #0
add v17.2d, v17.2d, v28.2d
ldr x4, [x24, #0]
ldr x5, [x24, #8]
ldr x16, [x24, #16]
ldr x17, [x24, #24]
movz x6, #61381
cmeq v16.2d, v17.2d, v19.2d
movk x6, #32137, lsl #16
movk x6, #12832, lsl #32
movk x6, #33691, lsl #48
movz x8, #0
movz x9, #0
ldr q20, [x26, #0]
movz x10, #0
movz x11, #0
movz x12, #0
movz x13, #0
movz x14, #0
movz x15, #0
ldr q21, [x26, #16]
movz x21, #0
movz x22, #0
ldr x1, [x25, #0]
mul x2, x1, x4
adds x8, x8, x2
ldr q22, [x26, #32]
mul x2, x1, x5
adcs x9, x9, x2
mul x2, x1, x16
adcs x10, x10, x2
mul x2, x1, x17
adcs x11, x11, x2
ldr q23, [x26, #48]
ldr x3, [x24, #32]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x24, #40]
mul x2, x1, x3
ldr q24, [x26, #64]
adcs x13, x13, x2
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x24, #56]
mul x2, x1, x3
ldr q25, [x26, #80]
adcs x15, x15, x2
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x21, x21, x2
umulh x2, x1, x4
ldr q26, [x26, #96]
adds x9, x9, x2
umulh x2, x1, x5
adcs x10, x10, x2
umulh x2, x1, x16
adcs x11, x11, x2
umulh x2, x1, x17
ldr q27, [x26, #112]
adcs x12, x12, x2
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x13, x13, x2
ldr x3, [x24, #40]
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x15, x15, x2
adcs x21, x21, x7
bit v1.16b, v21.16b, v16.16b
mul x1, x8, x6
sub x2, x7, x8
adds x8, x8, x2
ldr x3, [x0, #72]
mul x2, x1, x3
bit v2.16b, v22.16b, v16.16b
adcs x9, x9, x2
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #88]
mul x2, x1, x3
bit v3.16b, v23.16b, v16.16b
adcs x11, x11, x2
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #104]
bit v4.16b, v24.16b, v16.16b
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #120]
bit v5.16b, v25.16b, v16.16b
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x21, x21, x2
bit v6.16b, v26.16b, v16.16b
adcs x22, x22, x7
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x9, x9, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
bit v7.16b, v27.16b, v16.16b
adcs x10, x10, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #88]
add v17.2d, v17.2d, v28.2d
umulh x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #104]
cmeq v16.2d, v17.2d, v19.2d
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x15, x15, x2
ldr q20, [x26, #128]
adcs x21, x21, x7
adcs x22, x22, x7
ldr x1, [x25, #8]
mul x2, x1, x4
adds x9, x9, x2
mul x2, x1, x5
ldr q21, [x26, #144]
adcs x10, x10, x2
mul x2, x1, x16
adcs x11, x11, x2
mul x2, x1, x17
adcs x12, x12, x2
ldr q22, [x26, #160]
ldr x3, [x24, #32]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x14, x14, x2
ldr q23, [x26, #176]
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x24, #56]
mul x2, x1, x3
ldr q24, [x26, #192]
adcs x21, x21, x2
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x22, x22, x2
umulh x2, x1, x4
adds x10, x10, x2
ldr q25, [x26, #208]
umulh x2, x1, x5
adcs x11, x11, x2
umulh x2, x1, x16
adcs x12, x12, x2
umulh x2, x1, x17
ldr q26, [x26, #224]
adcs x13, x13, x2
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
ldr q27, [x26, #240]
adcs x15, x15, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x21, x21, x2
adcs x22, x22, x7
bit v0.16b, v20.16b, v16.16b
mul x1, x9, x6
sub x2, x7, x9
adds x9, x9, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x10, x10, x2
bit v1.16b, v21.16b, v16.16b
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #88]
mul x2, x1, x3
bit v2.16b, v22.16b, v16.16b
adcs x12, x12, x2
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #104]
mul x2, x1, x3
bit v3.16b, v23.16b, v16.16b
adcs x14, x14, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #120]
bit v4.16b, v24.16b, v16.16b
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x22, x22, x2
adcs x8, x8, x7
bit v5.16b, v25.16b, v16.16b
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x10, x10, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
bit v6.16b, v26.16b, v16.16b
adcs x11, x11, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
bit v7.16b, v27.16b, v16.16b
adcs x13, x13, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #104]
add v17.2d, v17.2d, v28.2d
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x21, x21, x2
adcs x22, x22, x7
cmeq v16.2d, v17.2d, v19.2d
adcs x8, x8, x7
ldr x1, [x25, #16]
mul x2, x1, x4
adds x10, x10, x2
mul x2, x1, x5
ldr q20, [x26, #256]
adcs x11, x11, x2
mul x2, x1, x16
adcs x12, x12, x2
mul x2, x1, x17
adcs x13, x13, x2
ldr x3, [x24, #32]
ldr q21, [x26, #272]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x15, x15, x2
ldr q22, [x26, #288]
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x22, x22, x2
ldr q23, [x26, #304]
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x8, x8, x2
umulh x2, x1, x4
adds x11, x11, x2
ldr q24, [x26, #320]
umulh x2, x1, x5
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
umulh x2, x1, x17
adcs x14, x14, x2
ldr q25, [x26, #336]
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
ldr q26, [x26, #352]
adcs x21, x21, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x22, x22, x2
adcs x8, x8, x7
mul x1, x10, x6
ldr q27, [x26, #368]
sub x2, x7, x10
adds x10, x10, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x11, x11, x2
bit v0.16b, v20.16b, v16.16b
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x13, x13, x2
bit v1.16b, v21.16b, v16.16b
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #104]
mul x2, x1, x3
bit v2.16b, v22.16b, v16.16b
adcs x15, x15, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #120]
bit v3.16b, v23.16b, v16.16b
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x8, x8, x2
adcs x9, x9, x7
bit v4.16b, v24.16b, v16.16b
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x11, x11, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
bit v5.16b, v25.16b, v16.16b
adcs x12, x12, x2
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
bit v6.16b, v26.16b, v16.16b
adcs x14, x14, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #104]
bit v7.16b, v27.16b, v16.16b
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x22, x22, x2
adcs x8, x8, x7
add v17.2d, v17.2d, v28.2d
adcs x9, x9, x7
ldr x1, [x25, #24]
mul x2, x1, x4
adds x11, x11, x2
mul x2, x1, x5
cmeq v16.2d, v17.2d, v19.2d
adcs x12, x12, x2
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x17
adcs x14, x14, x2
ldr x3, [x24, #32]
ldr q20, [x26, #384]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x21, x21, x2
ldr q21, [x26, #400]
ldr x3, [x24, #48]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x8, x8, x2
ldr q22, [x26, #416]
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x9, x9, x2
umulh x2, x1, x4
adds x12, x12, x2
ldr q23, [x26, #432]
umulh x2, x1, x5
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
umulh x2, x1, x17
adcs x15, x15, x2
ldr q24, [x26, #448]
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
ldr q25, [x26, #464]
adcs x22, x22, x2
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x8, x8, x2
adcs x9, x9, x7
mul x1, x11, x6
ldr q26, [x26, #480]
sub x2, x7, x11
adds x11, x11, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x12, x12, x2
ldr q27, [x26, #496]
ldr x3, [x0, #80]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x14, x14, x2
bit v0.16b, v20.16b, v16.16b
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #104]
mul x2, x1, x3
bit v1.16b, v21.16b, v16.16b
adcs x21, x21, x2
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #120]
mul x2, x1, x3
bit v2.16b, v22.16b, v16.16b
adcs x8, x8, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x9, x9, x2
adcs x10, x10, x7
bit v3.16b, v23.16b, v16.16b
ldr x3, [x0, #64]
umulh x2, x1, x3
adds x12, x12, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x13, x13, x2
bit v4.16b, v24.16b, v16.16b
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
bit v5.16b, v25.16b, v16.16b
adcs x15, x15, x2
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
bit v6.16b, v26.16b, v16.16b
adcs x22, x22, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x8, x8, x2
adcs x9, x9, x7
bit v7.16b, v27.16b, v16.16b
adcs x10, x10, x7
ldr x1, [x25, #32]
mul x2, x1, x4
adds x12, x12, x2
mul x2, x1, x5
adcs x13, x13, x2
add v17.2d, v17.2d, v28.2d
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x17
adcs x15, x15, x2
ldr x3, [x24, #32]
cmeq v16.2d, v17.2d, v19.2d
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x24, #48]
ldr q20, [x26, #512]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x9, x9, x2
ldr q21, [x26, #528]
ldr x3, [x24, #56]
umulh x2, x1, x3
adcs x10, x10, x2
umulh x2, x1, x4
adds x13, x13, x2
umulh x2, x1, x5
ldr q22, [x26, #544]
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x17
adcs x21, x21, x2
ldr q23, [x26, #560]
ldr x3, [x24, #32]
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x8, x8, x2
ldr q24, [x26, #576]
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x9, x9, x2
adcs x10, x10, x7
mul x1, x12, x6
ldr q25, [x26, #592]
sub x2, x7, x12
adds x12, x12, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x13, x13, x2
ldr x3, [x0, #80]
ldr q26, [x26, #608]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x15, x15, x2
ldr q27, [x26, #624]
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x22, x22, x2
bit v0.16b, v20.16b, v16.16b
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #120]
mul x2, x1, x3
bit v1.16b, v21.16b, v16.16b
adcs x9, x9, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x10, x10, x2
adcs x11, x11, x7
ldr x3, [x0, #64]
bit v2.16b, v22.16b, v16.16b
umulh x2, x1, x3
adds x13, x13, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x14, x14, x2
bit v3.16b, v23.16b, v16.16b
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x21, x21, x2
bit v4.16b, v24.16b, v16.16b
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
bit v5.16b, v25.16b, v16.16b
adcs x8, x8, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x9, x9, x2
adcs x10, x10, x7
adcs x11, x11, x7
bit v6.16b, v26.16b, v16.16b
ldr x1, [x25, #40]
mul x2, x1, x4
adds x13, x13, x2
mul x2, x1, x5
adcs x14, x14, x2
bit v7.16b, v27.16b, v16.16b
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x17
adcs x21, x21, x2
ldr x3, [x24, #32]
mul x2, x1, x3
add v17.2d, v17.2d, v28.2d
adcs x22, x22, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x24, #48]
cmeq v16.2d, v17.2d, v19.2d
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x24, #56]
ldr q20, [x26, #640]
umulh x2, x1, x3
adcs x11, x11, x2
umulh x2, x1, x4
adds x14, x14, x2
umulh x2, x1, x5
ldr q21, [x26, #656]
adcs x15, x15, x2
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x17
adcs x22, x22, x2
ldr x3, [x24, #32]
ldr q22, [x26, #672]
umulh x2, x1, x3
adcs x8, x8, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x9, x9, x2
ldr q23, [x26, #688]
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x10, x10, x2
adcs x11, x11, x7
mul x1, x13, x6
sub x2, x7, x13
ldr q24, [x26, #704]
adds x13, x13, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x14, x14, x2
ldr x3, [x0, #80]
ldr q25, [x26, #720]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x21, x21, x2
ldr q26, [x26, #736]
ldr x3, [x0, #96]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x8, x8, x2
ldr q27, [x26, #752]
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #120]
mul x2, x1, x3
bit v0.16b, v20.16b, v16.16b
adcs x10, x10, x2
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x11, x11, x2
adcs x12, x12, x7
ldr x3, [x0, #64]
bit v1.16b, v21.16b, v16.16b
umulh x2, x1, x3
adds x14, x14, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x15, x15, x2
bit v2.16b, v22.16b, v16.16b
ldr x3, [x0, #80]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x22, x22, x2
bit v3.16b, v23.16b, v16.16b
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
bit v4.16b, v24.16b, v16.16b
adcs x9, x9, x2
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x10, x10, x2
adcs x11, x11, x7
adcs x12, x12, x7
bit v5.16b, v25.16b, v16.16b
ldr x1, [x25, #48]
mul x2, x1, x4
adds x14, x14, x2
mul x2, x1, x5
adcs x15, x15, x2
bit v6.16b, v26.16b, v16.16b
mul x2, x1, x16
adcs x21, x21, x2
mul x2, x1, x17
adcs x22, x22, x2
ldr x3, [x24, #32]
mul x2, x1, x3
bit v7.16b, v27.16b, v16.16b
adcs x8, x8, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x24, #48]
add v17.2d, v17.2d, v28.2d
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x11, x11, x2
ldr x3, [x24, #56]
cmeq v16.2d, v17.2d, v19.2d
umulh x2, x1, x3
adcs x12, x12, x2
umulh x2, x1, x4
adds x15, x15, x2
umulh x2, x1, x5
ldr q20, [x26, #768]
adcs x21, x21, x2
umulh x2, x1, x16
adcs x22, x22, x2
umulh x2, x1, x17
adcs x8, x8, x2
ldr x3, [x24, #32]
ldr q21, [x26, #784]
umulh x2, x1, x3
adcs x9, x9, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x10, x10, x2
ldr q22, [x26, #800]
ldr x3, [x24, #48]
umulh x2, x1, x3
adcs x11, x11, x2
adcs x12, x12, x7
mul x1, x14, x6
sub x2, x7, x14
ldr q23, [x26, #816]
adds x14, x14, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x15, x15, x2
ldr x3, [x0, #80]
ldr q24, [x26, #832]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #96]
ldr q25, [x26, #848]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x9, x9, x2
ldr q26, [x26, #864]
ldr x3, [x0, #112]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #120]
mul x2, x1, x3
adcs x11, x11, x2
ldr q27, [x26, #880]
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x12, x12, x2
adcs x13, x13, x7
ldr x3, [x0, #64]
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x3
adds x15, x15, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #80]
bit v1.16b, v21.16b, v16.16b
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x8, x8, x2
bit v2.16b, v22.16b, v16.16b
ldr x3, [x0, #96]
umulh x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
adcs x10, x10, x2
bit v3.16b, v23.16b, v16.16b
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x11, x11, x2
adcs x12, x12, x7
adcs x13, x13, x7
bit v4.16b, v24.16b, v16.16b
ldr x1, [x25, #56]
mul x2, x1, x4
adds x15, x15, x2
mul x2, x1, x5
adcs x21, x21, x2
mul x2, x1, x16
bit v5.16b, v25.16b, v16.16b
adcs x22, x22, x2
mul x2, x1, x17
adcs x8, x8, x2
ldr x3, [x24, #32]
mul x2, x1, x3
bit v6.16b, v26.16b, v16.16b
adcs x9, x9, x2
ldr x3, [x24, #40]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x24, #48]
mul x2, x1, x3
bit v7.16b, v27.16b, v16.16b
adcs x11, x11, x2
ldr x3, [x24, #56]
mul x2, x1, x3
adcs x12, x12, x2
ldr x3, [x24, #56]
add v17.2d, v17.2d, v28.2d
umulh x2, x1, x3
adcs x13, x13, x2
umulh x2, x1, x4
adds x21, x21, x2
umulh x2, x1, x5
adcs x22, x22, x2
cmeq v16.2d, v17.2d, v19.2d
umulh x2, x1, x16
adcs x8, x8, x2
umulh x2, x1, x17
adcs x9, x9, x2
ldr x3, [x24, #32]
ldr q20, [x26, #896]
umulh x2, x1, x3
adcs x10, x10, x2
ldr x3, [x24, #40]
umulh x2, x1, x3
adcs x11, x11, x2
ldr x3, [x24, #48]
ldr q21, [x26, #912]
umulh x2, x1, x3
adcs x12, x12, x2
adcs x13, x13, x7
mul x1, x15, x6
sub x2, x7, x15
ldr q22, [x26, #928]
adds x15, x15, x2
ldr x3, [x0, #72]
mul x2, x1, x3
adcs x21, x21, x2
ldr x3, [x0, #80]
mul x2, x1, x3
ldr q23, [x26, #944]
adcs x22, x22, x2
ldr x3, [x0, #88]
mul x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #96]
ldr q24, [x26, #960]
mul x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #104]
mul x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #112]
ldr q25, [x26, #976]
mul x2, x1, x3
adcs x11, x11, x2
ldr x3, [x0, #120]
mul x2, x1, x3
adcs x12, x12, x2
ldr q26, [x26, #992]
ldr x3, [x0, #120]
umulh x2, x1, x3
adcs x13, x13, x2
adcs x14, x14, x7
ldr x3, [x0, #64]
umulh x2, x1, x3
ldr q27, [x26, #1008]
adds x21, x21, x2
ldr x3, [x0, #72]
umulh x2, x1, x3
adcs x22, x22, x2
ldr x3, [x0, #80]
bit v0.16b, v20.16b, v16.16b
umulh x2, x1, x3
adcs x8, x8, x2
ldr x3, [x0, #88]
umulh x2, x1, x3
adcs x9, x9, x2
ldr x3, [x0, #96]
bit v1.16b, v21.16b, v16.16b
umulh x2, x1, x3
adcs x10, x10, x2
ldr x3, [x0, #104]
umulh x2, x1, x3
adcs x11, x11, x2
bit v2.16b, v22.16b, v16.16b
ldr x3, [x0, #112]
umulh x2, x1, x3
adcs x12, x12, x2
adcs x13, x13, x7
adcs x14, x14, x7
ldr x2, [x0, #64]
bit v3.16b, v23.16b, v16.16b
subs x1, x21, x2
ldr x2, [x0, #72]
sbcs x3, x22, x2
ldr x2, [x0, #80]
sbcs x4, x8, x2
bit v4.16b, v24.16b, v16.16b
ldr x2, [x0, #88]
sbcs x5, x9, x2
ldr x2, [x0, #96]
sbcs x6, x10, x2
ldr x2, [x0, #104]
sbcs x16, x11, x2
bit v5.16b, v25.16b, v16.16b
ldr x2, [x0, #112]
sbcs x17, x12, x2
ldr x2, [x0, #120]
sbcs x24, x13, x2
sbcs x2, x14, x7
bit v6.16b, v26.16b, v16.16b
csel x21, x1, x21, hs
csel x22, x3, x22, hs
csel x8, x4, x8, hs
csel x9, x5, x9, hs
csel x10, x6, x10, hs
csel x11, x16, x11, hs
bit v7.16b, v27.16b, v16.16b
csel x12, x17, x12, hs
csel x13, x24, x13, hs
str x21, [x23, #0]
str x22, [x23, #8]
str x8, [x23, #16]
add x26, x26, #1024
str x9, [x23, #24]
str x10, [x23, #32]
str x11, [x23, #40]
str x12, [x23, #48]
str x13, [x23, #56]
ret
.p2align 6
mb_mul2_8:
fmov d31, x21
mov v31.d[1], x24
fmov d30, x30
mov v30.d[1], x26
movz x4, #61381
movk x4, #32137, lsl #16
movk x4, #12832, lsl #32
movk x4, #33691, lsl #48
mov x5, xzr
mov x6, xzr
mov x7, xzr
mov x8, xzr
mov x9, xzr
mov x10, xzr
mov x11, xzr
mov x12, xzr
mov x13, xzr
mov x14, xzr
mov x15, xzr
mov x16, xzr
mov x17, xzr
mov x19, xzr
mov x20, xzr
mov x21, xzr
mov x24, xzr
mov x28, xzr
mov x29, xzr
mov x30, xzr
ldr x1, [x22, #0]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x5, x5, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x6, x6, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #32]
mul x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #40]
mul x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #48]
mul x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #56]
mul x2, x1, x2
adcs x12, x12, x2
adcs x13, x13, xzr
adc x14, x14, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x6, x6, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #32]
umulh x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #40]
umulh x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #48]
umulh x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #56]
umulh x2, x1, x2
adcs x13, x13, x2
adc x14, x14, xzr
ldr x1, [x25, #0]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x15, x15, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x16, x16, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x17, x17, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #32]
mul x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #40]
mul x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #48]
mul x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #56]
mul x2, x1, x2
adcs x28, x28, x2
adcs x29, x29, xzr
adc x30, x30, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x16, x16, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x17, x17, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #32]
umulh x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #40]
umulh x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #48]
umulh x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #56]
umulh x2, x1, x2
adcs x29, x29, x2
adc x30, x30, xzr
mul x3, x5, x4
cmp x5, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x6, x6, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x7, x7, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x8, x8, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x9, x9, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x10, x10, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x12, x12, x2
adcs x13, x13, xzr
adc x14, x14, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x6, x6, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x7, x7, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x8, x8, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x9, x9, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x10, x10, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x13, x13, x2
adc x14, x14, xzr
mov x5, xzr
mul x3, x15, x4
cmp x15, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x16, x16, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x17, x17, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x19, x19, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x20, x20, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x21, x21, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x28, x28, x2
adcs x29, x29, xzr
adc x30, x30, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x16, x16, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x17, x17, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x19, x19, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x20, x20, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x21, x21, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x29, x29, x2
adc x30, x30, xzr
mov x15, xzr
ldr x1, [x22, #8]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x6, x6, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #32]
mul x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #40]
mul x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #48]
mul x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #56]
mul x2, x1, x2
adcs x13, x13, x2
adcs x14, x14, xzr
adc x5, x5, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x7, x7, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #32]
umulh x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #40]
umulh x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #48]
umulh x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #56]
umulh x2, x1, x2
adcs x14, x14, x2
adc x5, x5, xzr
ldr x1, [x25, #8]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x16, x16, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x17, x17, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #32]
mul x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #40]
mul x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #48]
mul x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #56]
mul x2, x1, x2
adcs x29, x29, x2
adcs x30, x30, xzr
adc x15, x15, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x17, x17, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #32]
umulh x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #40]
umulh x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #48]
umulh x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #56]
umulh x2, x1, x2
adcs x30, x30, x2
adc x15, x15, xzr
mul x3, x6, x4
cmp x6, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x7, x7, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x8, x8, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x9, x9, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x10, x10, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x13, x13, x2
adcs x14, x14, xzr
adc x5, x5, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x7, x7, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x8, x8, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x9, x9, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x10, x10, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x14, x14, x2
adc x5, x5, xzr
mov x6, xzr
mul x3, x16, x4
cmp x16, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x17, x17, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x19, x19, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x20, x20, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x21, x21, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x29, x29, x2
adcs x30, x30, xzr
adc x15, x15, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x17, x17, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x19, x19, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x20, x20, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x21, x21, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x30, x30, x2
adc x15, x15, xzr
mov x16, xzr
ldr x1, [x22, #16]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x7, x7, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #32]
mul x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #40]
mul x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #48]
mul x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #56]
mul x2, x1, x2
adcs x14, x14, x2
adcs x5, x5, xzr
adc x6, x6, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x8, x8, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #32]
umulh x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #40]
umulh x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #48]
umulh x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #56]
umulh x2, x1, x2
adcs x5, x5, x2
adc x6, x6, xzr
ldr x1, [x25, #16]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x17, x17, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #32]
mul x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #40]
mul x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #48]
mul x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #56]
mul x2, x1, x2
adcs x30, x30, x2
adcs x15, x15, xzr
adc x16, x16, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x19, x19, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #32]
umulh x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #40]
umulh x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #48]
umulh x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #56]
umulh x2, x1, x2
adcs x15, x15, x2
adc x16, x16, xzr
mul x3, x7, x4
cmp x7, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x8, x8, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x9, x9, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x10, x10, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x14, x14, x2
adcs x5, x5, xzr
adc x6, x6, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x8, x8, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x9, x9, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x10, x10, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x5, x5, x2
adc x6, x6, xzr
mov x7, xzr
mul x3, x17, x4
cmp x17, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x19, x19, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x20, x20, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x21, x21, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x30, x30, x2
adcs x15, x15, xzr
adc x16, x16, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x19, x19, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x20, x20, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x21, x21, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x15, x15, x2
adc x16, x16, xzr
mov x17, xzr
ldr x1, [x22, #24]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x8, x8, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #32]
mul x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #40]
mul x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #48]
mul x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #56]
mul x2, x1, x2
adcs x5, x5, x2
adcs x6, x6, xzr
adc x7, x7, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x9, x9, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #32]
umulh x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #40]
umulh x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #48]
umulh x2, x1, x2
adcs x5, x5, x2
ldr x2, [x23, #56]
umulh x2, x1, x2
adcs x6, x6, x2
adc x7, x7, xzr
ldr x1, [x25, #24]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x19, x19, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #32]
mul x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #40]
mul x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #48]
mul x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #56]
mul x2, x1, x2
adcs x15, x15, x2
adcs x16, x16, xzr
adc x17, x17, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x20, x20, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #32]
umulh x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #40]
umulh x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #48]
umulh x2, x1, x2
adcs x15, x15, x2
ldr x2, [x27, #56]
umulh x2, x1, x2
adcs x16, x16, x2
adc x17, x17, xzr
mul x3, x8, x4
cmp x8, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x9, x9, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x10, x10, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x5, x5, x2
adcs x6, x6, xzr
adc x7, x7, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x9, x9, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x10, x10, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x5, x5, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x6, x6, x2
adc x7, x7, xzr
mov x8, xzr
mul x3, x19, x4
cmp x19, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x20, x20, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x21, x21, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x15, x15, x2
adcs x16, x16, xzr
adc x17, x17, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x20, x20, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x21, x21, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x15, x15, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x16, x16, x2
adc x17, x17, xzr
mov x19, xzr
ldr x1, [x22, #32]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x9, x9, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x10, x10, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #32]
mul x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #40]
mul x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #48]
mul x2, x1, x2
adcs x5, x5, x2
ldr x2, [x23, #56]
mul x2, x1, x2
adcs x6, x6, x2
adcs x7, x7, xzr
adc x8, x8, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x10, x10, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #32]
umulh x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #40]
umulh x2, x1, x2
adcs x5, x5, x2
ldr x2, [x23, #48]
umulh x2, x1, x2
adcs x6, x6, x2
ldr x2, [x23, #56]
umulh x2, x1, x2
adcs x7, x7, x2
adc x8, x8, xzr
ldr x1, [x25, #32]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x20, x20, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x21, x21, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #32]
mul x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #40]
mul x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #48]
mul x2, x1, x2
adcs x15, x15, x2
ldr x2, [x27, #56]
mul x2, x1, x2
adcs x16, x16, x2
adcs x17, x17, xzr
adc x19, x19, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x21, x21, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #32]
umulh x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #40]
umulh x2, x1, x2
adcs x15, x15, x2
ldr x2, [x27, #48]
umulh x2, x1, x2
adcs x16, x16, x2
ldr x2, [x27, #56]
umulh x2, x1, x2
adcs x17, x17, x2
adc x19, x19, xzr
mul x3, x9, x4
cmp x9, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x10, x10, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x5, x5, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x6, x6, x2
adcs x7, x7, xzr
adc x8, x8, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x10, x10, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x5, x5, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x6, x6, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x7, x7, x2
adc x8, x8, xzr
mov x9, xzr
mul x3, x20, x4
cmp x20, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x21, x21, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x15, x15, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x16, x16, x2
adcs x17, x17, xzr
adc x19, x19, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x21, x21, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x15, x15, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x16, x16, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x17, x17, x2
adc x19, x19, xzr
mov x20, xzr
ldr x1, [x22, #40]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x10, x10, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x11, x11, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #32]
mul x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #40]
mul x2, x1, x2
adcs x5, x5, x2
ldr x2, [x23, #48]
mul x2, x1, x2
adcs x6, x6, x2
ldr x2, [x23, #56]
mul x2, x1, x2
adcs x7, x7, x2
adcs x8, x8, xzr
adc x9, x9, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x11, x11, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #32]
umulh x2, x1, x2
adcs x5, x5, x2
ldr x2, [x23, #40]
umulh x2, x1, x2
adcs x6, x6, x2
ldr x2, [x23, #48]
umulh x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #56]
umulh x2, x1, x2
adcs x8, x8, x2
adc x9, x9, xzr
ldr x1, [x25, #40]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x21, x21, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x24, x24, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #32]
mul x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #40]
mul x2, x1, x2
adcs x15, x15, x2
ldr x2, [x27, #48]
mul x2, x1, x2
adcs x16, x16, x2
ldr x2, [x27, #56]
mul x2, x1, x2
adcs x17, x17, x2
adcs x19, x19, xzr
adc x20, x20, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x24, x24, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #32]
umulh x2, x1, x2
adcs x15, x15, x2
ldr x2, [x27, #40]
umulh x2, x1, x2
adcs x16, x16, x2
ldr x2, [x27, #48]
umulh x2, x1, x2
adcs x17, x17, x2
ldr x2, [x27, #56]
umulh x2, x1, x2
adcs x19, x19, x2
adc x20, x20, xzr
mul x3, x10, x4
cmp x10, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x11, x11, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x5, x5, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x6, x6, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x7, x7, x2
adcs x8, x8, xzr
adc x9, x9, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x11, x11, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x5, x5, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x6, x6, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x7, x7, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x8, x8, x2
adc x9, x9, xzr
mov x10, xzr
mul x3, x21, x4
cmp x21, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x24, x24, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x15, x15, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x16, x16, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x17, x17, x2
adcs x19, x19, xzr
adc x20, x20, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x24, x24, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x15, x15, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x16, x16, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x17, x17, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x19, x19, x2
adc x20, x20, xzr
mov x21, xzr
ldr x1, [x22, #48]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x11, x11, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x12, x12, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #32]
mul x2, x1, x2
adcs x5, x5, x2
ldr x2, [x23, #40]
mul x2, x1, x2
adcs x6, x6, x2
ldr x2, [x23, #48]
mul x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #56]
mul x2, x1, x2
adcs x8, x8, x2
adcs x9, x9, xzr
adc x10, x10, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x12, x12, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x5, x5, x2
ldr x2, [x23, #32]
umulh x2, x1, x2
adcs x6, x6, x2
ldr x2, [x23, #40]
umulh x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #48]
umulh x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #56]
umulh x2, x1, x2
adcs x9, x9, x2
adc x10, x10, xzr
ldr x1, [x25, #48]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x24, x24, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x28, x28, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #32]
mul x2, x1, x2
adcs x15, x15, x2
ldr x2, [x27, #40]
mul x2, x1, x2
adcs x16, x16, x2
ldr x2, [x27, #48]
mul x2, x1, x2
adcs x17, x17, x2
ldr x2, [x27, #56]
mul x2, x1, x2
adcs x19, x19, x2
adcs x20, x20, xzr
adc x21, x21, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x28, x28, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x15, x15, x2
ldr x2, [x27, #32]
umulh x2, x1, x2
adcs x16, x16, x2
ldr x2, [x27, #40]
umulh x2, x1, x2
adcs x17, x17, x2
ldr x2, [x27, #48]
umulh x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #56]
umulh x2, x1, x2
adcs x20, x20, x2
adc x21, x21, xzr
mul x3, x11, x4
cmp x11, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x12, x12, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x5, x5, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x6, x6, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x7, x7, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x8, x8, x2
adcs x9, x9, xzr
adc x10, x10, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x12, x12, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x5, x5, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x6, x6, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x7, x7, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x8, x8, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x9, x9, x2
adc x10, x10, xzr
mov x11, xzr
mul x3, x24, x4
cmp x24, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x28, x28, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x15, x15, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x16, x16, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x17, x17, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x19, x19, x2
adcs x20, x20, xzr
adc x21, x21, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x28, x28, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x15, x15, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x16, x16, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x17, x17, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x19, x19, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x20, x20, x2
adc x21, x21, xzr
mov x24, xzr
ldr x1, [x22, #56]
ldr x2, [x23, #0]
mul x2, x1, x2
adds x12, x12, x2
ldr x2, [x23, #8]
mul x2, x1, x2
adcs x13, x13, x2
ldr x2, [x23, #16]
mul x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #24]
mul x2, x1, x2
adcs x5, x5, x2
ldr x2, [x23, #32]
mul x2, x1, x2
adcs x6, x6, x2
ldr x2, [x23, #40]
mul x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #48]
mul x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #56]
mul x2, x1, x2
adcs x9, x9, x2
adcs x10, x10, xzr
adc x11, x11, xzr
ldr x2, [x23, #0]
umulh x2, x1, x2
adds x13, x13, x2
ldr x2, [x23, #8]
umulh x2, x1, x2
adcs x14, x14, x2
ldr x2, [x23, #16]
umulh x2, x1, x2
adcs x5, x5, x2
ldr x2, [x23, #24]
umulh x2, x1, x2
adcs x6, x6, x2
ldr x2, [x23, #32]
umulh x2, x1, x2
adcs x7, x7, x2
ldr x2, [x23, #40]
umulh x2, x1, x2
adcs x8, x8, x2
ldr x2, [x23, #48]
umulh x2, x1, x2
adcs x9, x9, x2
ldr x2, [x23, #56]
umulh x2, x1, x2
adcs x10, x10, x2
adc x11, x11, xzr
ldr x1, [x25, #56]
ldr x2, [x27, #0]
mul x2, x1, x2
adds x28, x28, x2
ldr x2, [x27, #8]
mul x2, x1, x2
adcs x29, x29, x2
ldr x2, [x27, #16]
mul x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #24]
mul x2, x1, x2
adcs x15, x15, x2
ldr x2, [x27, #32]
mul x2, x1, x2
adcs x16, x16, x2
ldr x2, [x27, #40]
mul x2, x1, x2
adcs x17, x17, x2
ldr x2, [x27, #48]
mul x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #56]
mul x2, x1, x2
adcs x20, x20, x2
adcs x21, x21, xzr
adc x24, x24, xzr
ldr x2, [x27, #0]
umulh x2, x1, x2
adds x29, x29, x2
ldr x2, [x27, #8]
umulh x2, x1, x2
adcs x30, x30, x2
ldr x2, [x27, #16]
umulh x2, x1, x2
adcs x15, x15, x2
ldr x2, [x27, #24]
umulh x2, x1, x2
adcs x16, x16, x2
ldr x2, [x27, #32]
umulh x2, x1, x2
adcs x17, x17, x2
ldr x2, [x27, #40]
umulh x2, x1, x2
adcs x19, x19, x2
ldr x2, [x27, #48]
umulh x2, x1, x2
adcs x20, x20, x2
ldr x2, [x27, #56]
umulh x2, x1, x2
adcs x21, x21, x2
adc x24, x24, xzr
mul x3, x12, x4
cmp x12, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x13, x13, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x5, x5, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x6, x6, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x7, x7, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x8, x8, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x9, x9, x2
adcs x10, x10, xzr
adc x11, x11, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x13, x13, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x14, x14, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x5, x5, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x6, x6, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x7, x7, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x8, x8, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x9, x9, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x10, x10, x2
adc x11, x11, xzr
mov x12, xzr
mul x3, x28, x4
cmp x28, #1
ldr x2, [x0, #72]
mul x2, x3, x2
adcs x29, x29, x2
ldr x2, [x0, #80]
mul x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #88]
mul x2, x3, x2
adcs x15, x15, x2
ldr x2, [x0, #96]
mul x2, x3, x2
adcs x16, x16, x2
ldr x2, [x0, #104]
mul x2, x3, x2
adcs x17, x17, x2
ldr x2, [x0, #112]
mul x2, x3, x2
adcs x19, x19, x2
ldr x2, [x0, #120]
mul x2, x3, x2
adcs x20, x20, x2
adcs x21, x21, xzr
adc x24, x24, xzr
ldr x2, [x0, #64]
umulh x2, x3, x2
adds x29, x29, x2
ldr x2, [x0, #72]
umulh x2, x3, x2
adcs x30, x30, x2
ldr x2, [x0, #80]
umulh x2, x3, x2
adcs x15, x15, x2
ldr x2, [x0, #88]
umulh x2, x3, x2
adcs x16, x16, x2
ldr x2, [x0, #96]
umulh x2, x3, x2
adcs x17, x17, x2
ldr x2, [x0, #104]
umulh x2, x3, x2
adcs x19, x19, x2
ldr x2, [x0, #112]
umulh x2, x3, x2
adcs x20, x20, x2
ldr x2, [x0, #120]
umulh x2, x3, x2
adcs x21, x21, x2
adc x24, x24, xzr
mov x28, xzr
ldr x2, [x0, #64]
subs x3, x13, x2
ldr x2, [x0, #72]
sbcs x4, x14, x2
ldr x2, [x0, #80]
sbcs x12, x5, x2
ldr x2, [x0, #88]
sbcs x22, x6, x2
ldr x2, [x0, #96]
sbcs x23, x7, x2
ldr x2, [x0, #104]
sbcs x25, x8, x2
ldr x2, [x0, #112]
sbcs x26, x9, x2
ldr x2, [x0, #120]
sbcs x27, x10, x2
sbcs x2, x11, xzr
umov x1, v31.d[0]
csel x3, x3, x13, hs
csel x4, x4, x14, hs
csel x12, x12, x5, hs
csel x22, x22, x6, hs
csel x23, x23, x7, hs
csel x25, x25, x8, hs
csel x26, x26, x9, hs
csel x27, x27, x10, hs
str x3, [x1, #0]
str x4, [x1, #8]
str x12, [x1, #16]
str x22, [x1, #24]
str x23, [x1, #32]
str x25, [x1, #40]
str x26, [x1, #48]
str x27, [x1, #56]
ldr x2, [x0, #64]
subs x3, x29, x2
ldr x2, [x0, #72]
sbcs x4, x30, x2
ldr x2, [x0, #80]
sbcs x12, x15, x2
ldr x2, [x0, #88]
sbcs x22, x16, x2
ldr x2, [x0, #96]
sbcs x23, x17, x2
ldr x2, [x0, #104]
sbcs x25, x19, x2
ldr x2, [x0, #112]
sbcs x26, x20, x2
ldr x2, [x0, #120]
sbcs x27, x21, x2
sbcs x2, x24, xzr
umov x1, v31.d[1]
csel x3, x3, x29, hs
csel x4, x4, x30, hs
csel x12, x12, x15, hs
csel x22, x22, x16, hs
csel x23, x23, x17, hs
csel x25, x25, x19, hs
csel x26, x26, x20, hs
csel x27, x27, x21, hs
str x3, [x1, #0]
str x4, [x1, #8]
str x12, [x1, #16]
str x22, [x1, #24]
str x23, [x1, #32]
str x25, [x1, #40]
str x26, [x1, #48]
str x27, [x1, #56]
fmov x30, d30
umov x26, v30.d[1]
ret
.p2align 6
mb_piece8:
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #0]
ldr q21, [x26, #16]
ldr q22, [x26, #32]
ldr q23, [x26, #48]
ldr q24, [x26, #64]
ldr q25, [x26, #80]
ldr q26, [x26, #96]
ldr q27, [x26, #112]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
bit v4.16b, v24.16b, v16.16b
bit v5.16b, v25.16b, v16.16b
bit v6.16b, v26.16b, v16.16b
bit v7.16b, v27.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #128]
ldr q21, [x26, #144]
ldr q22, [x26, #160]
ldr q23, [x26, #176]
ldr q24, [x26, #192]
ldr q25, [x26, #208]
ldr q26, [x26, #224]
ldr q27, [x26, #240]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
bit v4.16b, v24.16b, v16.16b
bit v5.16b, v25.16b, v16.16b
bit v6.16b, v26.16b, v16.16b
bit v7.16b, v27.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #256]
ldr q21, [x26, #272]
ldr q22, [x26, #288]
ldr q23, [x26, #304]
ldr q24, [x26, #320]
ldr q25, [x26, #336]
ldr q26, [x26, #352]
ldr q27, [x26, #368]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
bit v4.16b, v24.16b, v16.16b
bit v5.16b, v25.16b, v16.16b
bit v6.16b, v26.16b, v16.16b
bit v7.16b, v27.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #384]
ldr q21, [x26, #400]
ldr q22, [x26, #416]
ldr q23, [x26, #432]
ldr q24, [x26, #448]
ldr q25, [x26, #464]
ldr q26, [x26, #480]
ldr q27, [x26, #496]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
bit v4.16b, v24.16b, v16.16b
bit v5.16b, v25.16b, v16.16b
bit v6.16b, v26.16b, v16.16b
bit v7.16b, v27.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #512]
ldr q21, [x26, #528]
ldr q22, [x26, #544]
ldr q23, [x26, #560]
ldr q24, [x26, #576]
ldr q25, [x26, #592]
ldr q26, [x26, #608]
ldr q27, [x26, #624]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
bit v4.16b, v24.16b, v16.16b
bit v5.16b, v25.16b, v16.16b
bit v6.16b, v26.16b, v16.16b
bit v7.16b, v27.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #640]
ldr q21, [x26, #656]
ldr q22, [x26, #672]
ldr q23, [x26, #688]
ldr q24, [x26, #704]
ldr q25, [x26, #720]
ldr q26, [x26, #736]
ldr q27, [x26, #752]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
bit v4.16b, v24.16b, v16.16b
bit v5.16b, v25.16b, v16.16b
bit v6.16b, v26.16b, v16.16b
bit v7.16b, v27.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #768]
ldr q21, [x26, #784]
ldr q22, [x26, #800]
ldr q23, [x26, #816]
ldr q24, [x26, #832]
ldr q25, [x26, #848]
ldr q26, [x26, #864]
ldr q27, [x26, #880]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
bit v4.16b, v24.16b, v16.16b
bit v5.16b, v25.16b, v16.16b
bit v6.16b, v26.16b, v16.16b
bit v7.16b, v27.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #896]
ldr q21, [x26, #912]
ldr q22, [x26, #928]
ldr q23, [x26, #944]
ldr q24, [x26, #960]
ldr q25, [x26, #976]
ldr q26, [x26, #992]
ldr q27, [x26, #1008]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
bit v4.16b, v24.16b, v16.16b
bit v5.16b, v25.16b, v16.16b
bit v6.16b, v26.16b, v16.16b
bit v7.16b, v27.16b, v16.16b
add x26, x26, #1024
ret
.p2align 6
.globl mb_madd8
mb_madd8:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
add x23, x0, #1536
add x24, x0, #1088
add x25, x0, #1344
bl mb_prod8
add x23, x0, #1600
add x24, x0, #1152
add x25, x0, #1408
bl mb_prod8
add x23, x0, #1536
add x24, x0, #960
add x25, x0, #1536
bl mb_sub8
add x23, x0, #1600
add x24, x0, #1024
add x25, x0, #1600
bl mb_sub8
add x23, x0, #1664
add x24, x0, #1536
add x25, x0, #1536
bl mb_prod8
add x23, x0, #1728
add x24, x0, #1664
add x25, x0, #1536
bl mb_prod8
add x23, x0, #1792
add x24, x0, #1664
add x25, x0, #960
bl mb_prod8
add x23, x0, #1088
add x24, x0, #1664
add x25, x0, #1088
bl mb_prod8
add x23, x0, #1152
add x24, x0, #1728
add x25, x0, #1152
bl mb_prod8
add x23, x0, #960
add x24, x0, #1600
add x25, x0, #1600
bl mb_prod8
add x23, x0, #960
add x24, x0, #1728
add x25, x0, #960
bl mb_sub8
add x23, x0, #960
add x24, x0, #1792
add x25, x0, #960
bl mb_sub8
add x23, x0, #960
add x24, x0, #1792
add x25, x0, #960
bl mb_sub8
add x23, x0, #1792
add x24, x0, #960
add x25, x0, #1792
bl mb_sub8
add x23, x0, #1792
add x24, x0, #1792
add x25, x0, #1600
bl mb_prod8
add x23, x0, #1728
add x24, x0, #1728
add x25, x0, #1024
bl mb_prod8
add x23, x0, #1024
add x24, x0, #1728
add x25, x0, #1792
bl mb_sub8
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_madd_then_sel8
mb_madd_then_sel8:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
add x23, x0, #1536
add x24, x0, #1088
add x25, x0, #1344
bl mb_prod8
add x23, x0, #1600
add x24, x0, #1152
add x25, x0, #1408
bl mb_prod8
add x23, x0, #1536
add x24, x0, #960
add x25, x0, #1536
bl mb_sub8
add x23, x0, #1600
add x24, x0, #1024
add x25, x0, #1600
bl mb_sub8
add x23, x0, #1664
add x24, x0, #1536
add x25, x0, #1536
bl mb_prod8
add x23, x0, #1728
add x24, x0, #1664
add x25, x0, #1536
bl mb_prod8
add x23, x0, #1792
add x24, x0, #1664
add x25, x0, #960
bl mb_prod8
add x23, x0, #1088
add x24, x0, #1664
add x25, x0, #1088
bl mb_prod8
add x23, x0, #1152
add x24, x0, #1728
add x25, x0, #1152
bl mb_prod8
add x23, x0, #960
add x24, x0, #1600
add x25, x0, #1600
bl mb_prod8
add x23, x0, #960
add x24, x0, #1728
add x25, x0, #960
bl mb_sub8
add x23, x0, #960
add x24, x0, #1792
add x25, x0, #960
bl mb_sub8
add x23, x0, #960
add x24, x0, #1792
add x25, x0, #960
bl mb_sub8
add x23, x0, #1792
add x24, x0, #960
add x25, x0, #1792
bl mb_sub8
add x23, x0, #1792
add x24, x0, #1792
add x25, x0, #1600
bl mb_prod8
add x23, x0, #1728
add x24, x0, #1728
add x25, x0, #1024
bl mb_prod8
add x23, x0, #1024
add x24, x0, #1728
add x25, x0, #1792
bl mb_sub8
ldr x26, [sp, #176]
movi v17.2d, #0
mov x1, #1
dup v28.2d, x1
ldr x1, [sp, #160]
and x1, x1, #15
dup v19.2d, x1
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
movi v7.2d, #0
mov x17, #32
21:
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #0]
ldr q21, [x26, #16]
ldr q22, [x26, #32]
ldr q23, [x26, #48]
ldr q24, [x26, #64]
ldr q25, [x26, #80]
ldr q26, [x26, #96]
ldr q27, [x26, #112]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
bit v4.16b, v24.16b, v16.16b
bit v5.16b, v25.16b, v16.16b
bit v6.16b, v26.16b, v16.16b
bit v7.16b, v27.16b, v16.16b
add v17.2d, v17.2d, v28.2d
cmeq v16.2d, v17.2d, v19.2d
ldr q20, [x26, #128]
ldr q21, [x26, #144]
ldr q22, [x26, #160]
ldr q23, [x26, #176]
ldr q24, [x26, #192]
ldr q25, [x26, #208]
ldr q26, [x26, #224]
ldr q27, [x26, #240]
bit v0.16b, v20.16b, v16.16b
bit v1.16b, v21.16b, v16.16b
bit v2.16b, v22.16b, v16.16b
bit v3.16b, v23.16b, v16.16b
bit v4.16b, v24.16b, v16.16b
bit v5.16b, v25.16b, v16.16b
bit v6.16b, v26.16b, v16.16b
bit v7.16b, v27.16b, v16.16b
add x26, x26, #256
sub x17, x17, #1
cbnz x17, 21b
str q0, [x0, #3072]
str q1, [x0, #3088]
str q2, [x0, #3104]
str q3, [x0, #3120]
str q4, [x0, #3136]
str q5, [x0, #3152]
str q6, [x0, #3168]
str q7, [x0, #3184]
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_madd_woven8
mb_madd_woven8:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
ldr x26, [sp, #176]
movi v17.2d, #0
mov x1, #1
dup v28.2d, x1
ldr x1, [sp, #160]
and x1, x1, #15
dup v19.2d, x1
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
movi v7.2d, #0
add x23, x0, #1536
add x24, x0, #1088
add x25, x0, #1344
bl mb_prodsel8
add x23, x0, #1600
add x24, x0, #1152
add x25, x0, #1408
bl mb_prodsel8
add x23, x0, #1536
add x24, x0, #960
add x25, x0, #1536
bl mb_sub8
add x23, x0, #1600
add x24, x0, #1024
add x25, x0, #1600
bl mb_sub8
add x23, x0, #1664
add x24, x0, #1536
add x25, x0, #1536
bl mb_prodsel8
add x23, x0, #1728
add x24, x0, #1664
add x25, x0, #1536
bl mb_prodsel8
add x23, x0, #1792
add x24, x0, #1664
add x25, x0, #960
bl mb_prodsel8
add x23, x0, #1088
add x24, x0, #1664
add x25, x0, #1088
bl mb_prodsel8
add x23, x0, #1152
add x24, x0, #1728
add x25, x0, #1152
bl mb_prodsel8
add x23, x0, #960
add x24, x0, #1600
add x25, x0, #1600
bl mb_prodsel8
add x23, x0, #960
add x24, x0, #1728
add x25, x0, #960
bl mb_sub8
add x23, x0, #960
add x24, x0, #1792
add x25, x0, #960
bl mb_sub8
add x23, x0, #960
add x24, x0, #1792
add x25, x0, #960
bl mb_sub8
add x23, x0, #1792
add x24, x0, #960
add x25, x0, #1792
bl mb_sub8
add x23, x0, #1792
add x24, x0, #1792
add x25, x0, #1600
bl mb_prod8
add x23, x0, #1728
add x24, x0, #1728
add x25, x0, #1024
bl mb_prod8
add x23, x0, #1024
add x24, x0, #1728
add x25, x0, #1792
bl mb_sub8
str q0, [x0, #3072]
str q1, [x0, #3088]
str q2, [x0, #3104]
str q3, [x0, #3120]
str q4, [x0, #3136]
str q5, [x0, #3152]
str q6, [x0, #3168]
str q7, [x0, #3184]
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_madd_piece8
mb_madd_piece8:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
ldr x26, [sp, #176]
movi v17.2d, #0
mov x1, #1
dup v28.2d, x1
ldr x1, [sp, #160]
and x1, x1, #15
dup v19.2d, x1
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
movi v7.2d, #0
bl mb_piece8
add x23, x0, #1536
add x24, x0, #1088
add x25, x0, #1344
bl mb_prod8
bl mb_piece8
add x23, x0, #1600
add x24, x0, #1152
add x25, x0, #1408
bl mb_prod8
add x23, x0, #1536
add x24, x0, #960
add x25, x0, #1536
bl mb_sub8
add x23, x0, #1600
add x24, x0, #1024
add x25, x0, #1600
bl mb_sub8
bl mb_piece8
add x23, x0, #1664
add x24, x0, #1536
add x25, x0, #1536
bl mb_prod8
bl mb_piece8
add x23, x0, #1728
add x24, x0, #1664
add x25, x0, #1536
bl mb_prod8
bl mb_piece8
add x23, x0, #1792
add x24, x0, #1664
add x25, x0, #960
bl mb_prod8
bl mb_piece8
add x23, x0, #1088
add x24, x0, #1664
add x25, x0, #1088
bl mb_prod8
bl mb_piece8
add x23, x0, #1152
add x24, x0, #1728
add x25, x0, #1152
bl mb_prod8
bl mb_piece8
add x23, x0, #960
add x24, x0, #1600
add x25, x0, #1600
bl mb_prod8
add x23, x0, #960
add x24, x0, #1728
add x25, x0, #960
bl mb_sub8
add x23, x0, #960
add x24, x0, #1792
add x25, x0, #960
bl mb_sub8
add x23, x0, #960
add x24, x0, #1792
add x25, x0, #960
bl mb_sub8
add x23, x0, #1792
add x24, x0, #960
add x25, x0, #1792
bl mb_sub8
add x23, x0, #1792
add x24, x0, #1792
add x25, x0, #1600
bl mb_prod8
add x23, x0, #1728
add x24, x0, #1728
add x25, x0, #1024
bl mb_prod8
add x23, x0, #1024
add x24, x0, #1728
add x25, x0, #1792
bl mb_sub8
str q0, [x0, #3072]
str q1, [x0, #3088]
str q2, [x0, #3104]
str q3, [x0, #3120]
str q4, [x0, #3136]
str q5, [x0, #3152]
str q6, [x0, #3168]
str q7, [x0, #3184]
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_madd_mul2_8
mb_madd_mul2_8:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
add x21, x0, #1536
add x22, x0, #1088
add x23, x0, #1344
add x24, x0, #1600
add x25, x0, #1152
add x27, x0, #1408
bl mb_mul2_8
add x23, x0, #1536
add x24, x0, #960
add x25, x0, #1536
bl mb_sub8
add x23, x0, #1600
add x24, x0, #1024
add x25, x0, #1600
bl mb_sub8
add x23, x0, #1664
add x24, x0, #1536
add x25, x0, #1536
bl mb_prod8
add x21, x0, #1728
add x22, x0, #1664
add x23, x0, #1536
add x24, x0, #1792
add x25, x0, #1664
add x27, x0, #960
bl mb_mul2_8
add x21, x0, #1152
add x22, x0, #1728
add x23, x0, #1152
add x24, x0, #960
add x25, x0, #1600
add x27, x0, #1600
bl mb_mul2_8
add x23, x0, #960
add x24, x0, #1728
add x25, x0, #960
bl mb_sub8
add x23, x0, #960
add x24, x0, #1792
add x25, x0, #960
bl mb_sub8
add x23, x0, #960
add x24, x0, #1792
add x25, x0, #960
bl mb_sub8
add x23, x0, #1792
add x24, x0, #960
add x25, x0, #1792
bl mb_sub8
add x21, x0, #1088
add x22, x0, #1664
add x23, x0, #1088
add x24, x0, #1792
add x25, x0, #1792
add x27, x0, #1600
bl mb_mul2_8
add x23, x0, #1728
add x24, x0, #1728
add x25, x0, #1024
bl mb_prod8
add x23, x0, #1024
add x24, x0, #1728
add x25, x0, #1792
bl mb_sub8
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_lat8
mb_lat8:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
add x23, x0, #2048
add x24, x0, #2048
add x25, x0, #2048
bl mb_prod8
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_two8
mb_two8:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
add x23, x0, #2048
add x24, x0, #2048
add x25, x0, #2048
bl mb_prod8
add x23, x0, #2176
add x24, x0, #2176
add x25, x0, #2176
bl mb_prod8
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
.p2align 6
.globl mb_mul2lat_8
mb_mul2lat_8:
stp x19, x20, [sp, #-224]!
stp x21, x22, [sp, #16]
stp x23, x24, [sp, #32]
stp x25, x26, [sp, #48]
stp x27, x28, [sp, #64]
stp x29, x30, [sp, #80]
stp d8, d9, [sp, #96]
stp d10, d11, [sp, #112]
stp d12, d13, [sp, #128]
stp d14, d15, [sp, #144]
stp x2, x3, [sp, #160]
str x1, [sp, #176]
.p2align 5
20:
str x2, [sp, #184]
add x21, x0, #2048
mov x22, x21
mov x23, x21
add x24, x0, #2176
mov x25, x24
mov x27, x24
bl mb_mul2_8
ldr x2, [sp, #184]
sub x2, x2, #1
cbnz x2, 20b
ldp x21, x22, [sp, #16]
ldp x23, x24, [sp, #32]
ldp x25, x26, [sp, #48]
ldp x27, x28, [sp, #64]
ldp x29, x30, [sp, #80]
ldp d8, d9, [sp, #96]
ldp d10, d11, [sp, #112]
ldp d12, d13, [sp, #128]
ldp d14, d15, [sp, #144]
ldp x19, x20, [sp], #224
ret
"#);
#[repr(align(4096))]
struct F([u64; 1024]);
unsafe extern "C" {
fn mb_madd4(f: *mut u64, t: *const u64, n: u64);
fn mb_madd_then_sel4(f: *mut u64, t: *const u64, n: u64);
fn mb_madd_woven4(f: *mut u64, t: *const u64, n: u64);
fn mb_madd_piece4(f: *mut u64, t: *const u64, n: u64);
fn mb_madd_mul2_4(f: *mut u64, t: *const u64, n: u64);
fn mb_lat4(f: *mut u64, t: *const u64, n: u64);
fn mb_two4(f: *mut u64, t: *const u64, n: u64);
fn mb_mul2lat_4(f: *mut u64, t: *const u64, n: u64);
fn mb_madd8(f: *mut u64, t: *const u64, n: u64);
fn mb_madd_then_sel8(f: *mut u64, t: *const u64, n: u64);
fn mb_madd_woven8(f: *mut u64, t: *const u64, n: u64);
fn mb_madd_piece8(f: *mut u64, t: *const u64, n: u64);
fn mb_madd_mul2_8(f: *mut u64, t: *const u64, n: u64);
fn mb_lat8(f: *mut u64, t: *const u64, n: u64);
fn mb_two8(f: *mut u64, t: *const u64, n: u64);
fn mb_mul2lat_8(f: *mut u64, t: *const u64, n: u64);
}
type Fun = unsafe extern "C" fn(*mut u64, *const u64, u64);
pub fn run(c: &mut criterion::Criterion) {
    let mut g = c.benchmark_group("ec_brainpoolp256r1_micro");
    let mut t = vec![0u64; 8192];
    let mut s = 0x9e3779b97f4a7c15u64;
    for x in &mut t { s ^= s << 13; s ^= s >> 7; s ^= s << 17; *x = s >> 1; }
    let p4: [u64; 4] = [0x2013481d1f6e5377,0x6e3bf623d5262028,0x3e660a909d838d72,0xa9fb57dba1eea9bc]; let p8: [u64; 8] = [0x28aa6056583a48f3,0x2881ff2f2d82c685,0xaecda12ae6a380e6,0x7d4d9b009bc66842,0xd6639cca70330871,0xcb308db3b3c9d20e,0x3fd4e6ae33c9fc07,0xaadd9db8dbe9c48b];
    let fs: &[(&str, Fun, usize)] = &[("mb_madd4", mb_madd4, 4),("mb_madd_then_sel4", mb_madd_then_sel4, 4),("mb_madd_woven4", mb_madd_woven4, 4),("mb_madd_piece4", mb_madd_piece4, 4),("mb_madd_mul2_4", mb_madd_mul2_4, 4),("mb_lat4", mb_lat4, 4),("mb_two4", mb_two4, 4),("mb_mul2lat_4", mb_mul2lat_4, 4),("mb_madd8", mb_madd8, 8),("mb_madd_then_sel8", mb_madd_then_sel8, 8),("mb_madd_woven8", mb_madd_woven8, 8),("mb_madd_piece8", mb_madd_piece8, 8),("mb_madd_mul2_8", mb_madd_mul2_8, 8),("mb_lat8", mb_lat8, 8),("mb_two8", mb_two8, 8),("mb_mul2lat_8", mb_mul2lat_8, 8),];
    for (name, f, n) in fs {
        let mut fr = F([0; 1024]);
        for (i, x) in fr.0.iter_mut().enumerate() { *x = t[i] >> if i % n == n - 1 { 4 } else { 0 }; }
        if *n == 4 { fr.0[8..12].copy_from_slice(&p4) } else { fr.0[8..16].copy_from_slice(&p8) }
        unsafe { f(fr.0.as_mut_ptr(), t.as_ptr(), 3) };
        let h = fr.0[..300].iter().fold(0u64, |a, x| a.rotate_left(5) ^ x);
        let k: u64 = 100;
        let i = fs.iter().position(|x| x.0 == *name).unwrap();
        std::hint::black_box(h);
        g.bench_function(criterion::BenchmarkId::new(crate::VG, i), |b| {
            b.iter(|| unsafe { f(fr.0.as_mut_ptr(), t.as_ptr(), k) })
        });
    }
    g.finish();
}
