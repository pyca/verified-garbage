// Bench-only prototype (bench/ branch): P-384 [k]G by tree sums over 4 combs of 8 teeth in 12 columns, hand-assembled
// from a scratch Lean program; not verified. Table lookups by TBL, six columns a pass, products by calls.
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_p384_comb() {
    core::arch::naked_asm!(
        r"stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v27.d[0], x30
ldr x1, [x0, #1552]
str x1, [x0, #4576]
ldr x1, [x0, #1560]
str x1, [x0, #4584]
ldr x1, [x0, #1568]
str x1, [x0, #4592]
ldr x1, [x0, #1576]
str x1, [x0, #4600]
ldr x1, [x0, #1584]
str x1, [x0, #4608]
ldr x1, [x0, #1592]
str x1, [x0, #4616]
ldr x1, [x0, #112]
str x1, [x0, #4624]
ldr x1, [x0, #120]
str x1, [x0, #4632]
ldr x1, [x0, #128]
str x1, [x0, #4640]
ldr x1, [x0, #136]
str x1, [x0, #4648]
ldr x1, [x0, #144]
str x1, [x0, #4656]
ldr x1, [x0, #152]
str x1, [x0, #4664]
add x0, x0, #2048
add x0, x0, #2048
str x26, [x0, #3960]
str x27, [x0, #3968]
mov v30.d[1], x20
ldr x1, [x0, #480]
ldr x2, [x0, #488]
ldr x3, [x0, #496]
ldr x4, [x0, #504]
ldr x5, [x0, #512]
ldr x6, [x0, #520]
movz x7, #0, lsl #0
movz x8, #27462, lsl #0
movk x8, #39325, lsl #16
movk x8, #62282, lsl #32
movk x8, #35209, lsl #48
adds x1, x1, x8
movz x8, #44098, lsl #0
movk x8, #56231, lsl #16
movk x8, #63782, lsl #32
movk x8, #21490, lsl #48
adcs x2, x2, x8
movz x8, #26896, lsl #0
movk x8, #1508, lsl #16
movk x8, #22847, lsl #32
movk x8, #7246, lsl #48
adcs x3, x3, x8
movz x8, #0, lsl #0
movk x8, #0, lsl #16
movk x8, #0, lsl #32
movk x8, #0, lsl #48
adcs x4, x4, x8
movz x8, #0, lsl #0
movk x8, #0, lsl #16
movk x8, #0, lsl #32
movk x8, #0, lsl #48
adcs x5, x5, x8
movz x8, #0, lsl #0
movk x8, #0, lsl #16
movk x8, #0, lsl #32
movk x8, #0, lsl #48
adcs x6, x6, x8
movz x8, #0, lsl #0
movk x8, #0, lsl #16
movk x8, #0, lsl #32
movk x8, #0, lsl #48
adcs x7, x7, x8
add x13, x0, #1312
movz x14, #12, lsl #0
20:
movz x9, #0, lsl #0
and x8, x1, #0x1
orr x9, x9, x8, ror #0
and x8, x1, #0x1000
orr x9, x9, x8, ror #11
and x8, x1, #0x1000000
orr x9, x9, x8, ror #22
and x8, x1, #0x1000000000
orr x9, x9, x8, ror #33
and x8, x1, #0x1000000000000
orr x9, x9, x8, ror #44
and x8, x1, #0x1000000000000000
orr x9, x9, x8, ror #55
and x8, x2, #0x100
orr x9, x9, x8, ror #2
and x8, x2, #0x100000
orr x9, x9, x8, ror #13
lsr x10, x9, #7
sub x10, x10, #1
eor x9, x9, x10
and x9, x9, #0x7f
and x10, x10, #0x1
orr x9, x9, x10, ror #57
str x9, [x13, #0]
movz x9, #0, lsl #0
and x8, x2, #0x100000000
orr x9, x9, x8, ror #32
and x8, x2, #0x100000000000
orr x9, x9, x8, ror #43
and x8, x2, #0x100000000000000
orr x9, x9, x8, ror #54
and x8, x3, #0x10
orr x9, x9, x8, ror #1
and x8, x3, #0x10000
orr x9, x9, x8, ror #12
and x8, x3, #0x10000000
orr x9, x9, x8, ror #23
and x8, x3, #0x10000000000
orr x9, x9, x8, ror #34
and x8, x3, #0x10000000000000
orr x9, x9, x8, ror #45
lsr x10, x9, #7
sub x10, x10, #1
eor x9, x9, x10
and x9, x9, #0x7f
and x10, x10, #0x1
orr x9, x9, x10, ror #57
str x9, [x13, #8]
movz x9, #0, lsl #0
and x8, x4, #0x1
orr x9, x9, x8, ror #0
and x8, x4, #0x1000
orr x9, x9, x8, ror #11
and x8, x4, #0x1000000
orr x9, x9, x8, ror #22
and x8, x4, #0x1000000000
orr x9, x9, x8, ror #33
and x8, x4, #0x1000000000000
orr x9, x9, x8, ror #44
and x8, x4, #0x1000000000000000
orr x9, x9, x8, ror #55
and x8, x5, #0x100
orr x9, x9, x8, ror #2
and x8, x5, #0x100000
orr x9, x9, x8, ror #13
lsr x10, x9, #7
sub x10, x10, #1
eor x9, x9, x10
and x9, x9, #0x7f
and x10, x10, #0x1
orr x9, x9, x10, ror #57
str x9, [x13, #16]
movz x9, #0, lsl #0
and x8, x5, #0x100000000
orr x9, x9, x8, ror #32
and x8, x5, #0x100000000000
orr x9, x9, x8, ror #43
and x8, x5, #0x100000000000000
orr x9, x9, x8, ror #54
and x8, x6, #0x10
orr x9, x9, x8, ror #1
and x8, x6, #0x10000
orr x9, x9, x8, ror #12
and x8, x6, #0x10000000
orr x9, x9, x8, ror #23
and x8, x6, #0x10000000000
orr x9, x9, x8, ror #34
and x8, x6, #0x10000000000000
orr x9, x9, x8, ror #45
lsr x10, x9, #7
sub x10, x10, #1
eor x9, x9, x10
and x9, x9, #0x7f
and x10, x10, #0x1
orr x9, x9, x10, ror #57
str x9, [x13, #24]
extr x1, x2, x1, #1
extr x2, x3, x2, #1
extr x3, x4, x3, #1
extr x4, x5, x4, #1
extr x5, x6, x5, #1
extr x6, x7, x6, #1
lsr x7, x7, #1
sub x13, x13, #32
sub x14, x14, #1
cbnz x14, 20b
movz x9, #0, lsl #0
str x9, [x0, #1344]
add x27, x0, #480
add x26, x0, #960
str x19, [x0, #3976]
movz x1, #0, lsl #0
mov v30.d[0], x1
bl {vg_p384_tree_look7}
umov x2, v30.d[0]
lsl x4, x2, #5
add x4, x4, x0
movz x3, #43, lsl #0
mul x3, x2, x3
lsr x3, x3, #8
movz x5, #6, lsl #0
mul x3, x3, x5
sub x2, x2, x3
lsl x3, x2, #8
lsl x2, x2, #7
add x3, x3, x2
add x3, x3, x0
add x3, x3, #1424
ldp x17, x22, [x3, #0]
ldp x23, x11, [x3, #16]
ldp x12, x13, [x3, #32]
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
ldr x5, [x4, #960]
lsr x5, x5, #7
ldp x17, x22, [x3, #48]
ldp x23, x11, [x3, #64]
ldp x12, x13, [x3, #80]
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
subs x5, x5, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x0, #192]
stp x23, x11, [x0, #208]
stp x12, x13, [x0, #224]
ldp x17, x22, [x3, #96]
ldp x23, x11, [x3, #112]
ldp x12, x13, [x3, #128]
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
ldr x5, [x4, #968]
lsr x5, x5, #7
ldp x17, x22, [x3, #144]
ldp x23, x11, [x3, #160]
ldp x12, x13, [x3, #176]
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
subs x5, x5, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
ldp x17, x22, [x3, #192]
ldp x23, x11, [x3, #208]
ldp x12, x13, [x3, #224]
stp x17, x22, [x0, #96]
stp x23, x11, [x0, #112]
stp x12, x13, [x0, #128]
ldr x5, [x4, #976]
lsr x5, x5, #7
ldp x17, x22, [x3, #240]
ldp x23, x11, [x3, #256]
ldp x12, x13, [x3, #272]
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
subs x5, x5, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x0, #288]
stp x23, x11, [x0, #304]
stp x12, x13, [x0, #320]
ldp x17, x22, [x3, #288]
ldp x23, x11, [x3, #304]
ldp x12, x13, [x3, #320]
stp x17, x22, [x0, #144]
stp x23, x11, [x0, #160]
stp x12, x13, [x0, #176]
ldr x5, [x4, #984]
lsr x5, x5, #7
ldp x17, x22, [x3, #336]
ldp x23, x11, [x3, #352]
ldp x12, x13, [x3, #368]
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
subs x5, x5, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x0, #336]
stp x23, x11, [x0, #352]
stp x12, x13, [x0, #368]
bl {vg_p384_tree_first7}
movz x1, #1, lsl #0
mov v30.d[0], x1
21:
add x27, x0, #480
add x26, x0, #960
umov x2, v30.d[0]
lsl x4, x2, #5
add x4, x4, x0
movz x3, #43, lsl #0
mul x3, x2, x3
lsr x3, x3, #8
movz x5, #6, lsl #0
mul x3, x3, x5
sub x2, x2, x3
lsl x3, x2, #8
lsl x2, x2, #7
add x3, x3, x2
add x3, x3, x0
add x3, x3, #1424
ldp x17, x22, [x3, #0]
ldp x23, x11, [x3, #16]
ldp x12, x13, [x3, #32]
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
ldr x5, [x4, #960]
lsr x5, x5, #7
eor x5, x5, #0x1
ldp x17, x22, [x3, #48]
ldp x23, x11, [x3, #64]
ldp x12, x13, [x3, #80]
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
subs x5, x5, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x0, #192]
stp x23, x11, [x0, #208]
stp x12, x13, [x0, #224]
ldp x17, x22, [x3, #96]
ldp x23, x11, [x3, #112]
ldp x12, x13, [x3, #128]
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
ldr x5, [x4, #968]
lsr x5, x5, #7
eor x5, x5, #0x1
ldp x17, x22, [x3, #144]
ldp x23, x11, [x3, #160]
ldp x12, x13, [x3, #176]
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
subs x5, x5, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
ldp x17, x22, [x3, #192]
ldp x23, x11, [x3, #208]
ldp x12, x13, [x3, #224]
stp x17, x22, [x0, #96]
stp x23, x11, [x0, #112]
stp x12, x13, [x0, #128]
ldr x5, [x4, #976]
lsr x5, x5, #7
eor x5, x5, #0x1
ldp x17, x22, [x3, #240]
ldp x23, x11, [x3, #256]
ldp x12, x13, [x3, #272]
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
subs x5, x5, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x0, #288]
stp x23, x11, [x0, #304]
stp x12, x13, [x0, #320]
ldp x17, x22, [x3, #288]
ldp x23, x11, [x3, #304]
ldp x12, x13, [x3, #320]
stp x17, x22, [x0, #144]
stp x23, x11, [x0, #160]
stp x12, x13, [x0, #176]
ldr x5, [x4, #984]
lsr x5, x5, #7
eor x5, x5, #0x1
ldp x17, x22, [x3, #336]
ldp x23, x11, [x3, #352]
ldp x12, x13, [x3, #368]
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
subs x5, x5, x20
csel x17, x1, x17, hs
csel x22, x2, x22, hs
csel x23, x8, x23, hs
csel x11, x9, x11, hs
csel x12, x10, x12, hs
csel x13, x16, x13, hs
stp x17, x22, [x0, #336]
stp x23, x11, [x0, #352]
stp x12, x13, [x0, #368]
umov x2, v30.d[0]
sub x16, x2, #5
cbnz x16, 22f
umov x2, v30.d[0]
lsl x4, x2, #5
add x4, x4, x0
movz x1, #0, lsl #0
ldr x2, [x4, #992]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #0
ldr x2, [x4, #1024]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #8
ldr x2, [x4, #1056]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #16
ldr x2, [x4, #1088]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #24
ldr x2, [x4, #1120]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #32
ldr x2, [x4, #1152]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #40
str x1, [x0, #1360]
movz x2, #0, lsl #0
str x2, [x0, #1368]
movz x1, #0, lsl #0
ldr x2, [x4, #1000]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #0
ldr x2, [x4, #1032]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #8
ldr x2, [x4, #1064]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #16
ldr x2, [x4, #1096]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #24
ldr x2, [x4, #1128]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #32
ldr x2, [x4, #1160]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #40
str x1, [x0, #1376]
movz x2, #0, lsl #0
str x2, [x0, #1384]
movz x1, #0, lsl #0
ldr x2, [x4, #1008]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #0
ldr x2, [x4, #1040]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #8
ldr x2, [x4, #1072]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #16
ldr x2, [x4, #1104]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #24
ldr x2, [x4, #1136]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #32
ldr x2, [x4, #1168]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #40
str x1, [x0, #1392]
movz x2, #0, lsl #0
str x2, [x0, #1400]
movz x1, #0, lsl #0
ldr x2, [x4, #1016]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #0
ldr x2, [x4, #1048]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #8
ldr x2, [x4, #1080]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #16
ldr x2, [x4, #1112]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #24
ldr x2, [x4, #1144]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #32
ldr x2, [x4, #1176]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #40
str x1, [x0, #1408]
movz x2, #0, lsl #0
str x2, [x0, #1416]
bl {vg_p384_tree_col7l}
b 23f
22:
bl {vg_p384_tree_col7}
23:
umov x2, v30.d[0]
add x2, x2, #1
mov v30.d[0], x2
movz x16, #12, lsl #0
sub x16, x16, x2
cbnz x16, 21b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x8, x9, [x27, #96]
ldp x10, x16, [x27, #112]
ldp x24, x25, [x27, #128]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
movz x7, #0, lsl #0
ldp x8, x9, [x27, #96]
ldp x10, x16, [x27, #112]
ldp x24, x25, [x27, #128]
ldr x1, [x27, #144]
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
ldr x1, [x27, #152]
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
ldr x1, [x27, #160]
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
ldr x1, [x27, #168]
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
ldr x1, [x27, #176]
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
ldr x1, [x27, #184]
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
stp x17, x22, [x0, #96]
stp x23, x11, [x0, #112]
stp x12, x13, [x0, #128]
movz x7, #0, lsl #0
ldp x8, x9, [x27, #96]
ldp x10, x16, [x27, #112]
ldp x24, x25, [x27, #128]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
ldp x17, x22, [x27, #48]
ldp x23, x11, [x27, #64]
ldp x12, x13, [x27, #80]
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
ldr x19, [x0, #3976]
umov x20, v30.d[1]
ldr x26, [x0, #3960]
ldr x27, [x0, #3968]
sub x0, x0, #2048
sub x0, x0, #2048
ldr x1, [x0, #4096]
str x1, [x0, #736]
ldr x1, [x0, #4104]
str x1, [x0, #744]
ldr x1, [x0, #4112]
str x1, [x0, #752]
ldr x1, [x0, #4120]
str x1, [x0, #760]
ldr x1, [x0, #4128]
str x1, [x0, #768]
ldr x1, [x0, #4136]
str x1, [x0, #776]
ldr x1, [x0, #4144]
str x1, [x0, #784]
ldr x1, [x0, #4152]
str x1, [x0, #792]
ldr x1, [x0, #4160]
str x1, [x0, #800]
ldr x1, [x0, #4168]
str x1, [x0, #808]
ldr x1, [x0, #4176]
str x1, [x0, #816]
ldr x1, [x0, #4184]
str x1, [x0, #824]
ldr x1, [x0, #4192]
str x1, [x0, #832]
ldr x1, [x0, #4200]
str x1, [x0, #840]
ldr x1, [x0, #4208]
str x1, [x0, #848]
ldr x1, [x0, #4216]
str x1, [x0, #856]
ldr x1, [x0, #4224]
str x1, [x0, #864]
ldr x1, [x0, #4232]
str x1, [x0, #872]
umov x30, v27.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6",
        vg_p384_tree_look7 = sym vg_p384_tree_look7,
        vg_p384_tree_first7 = sym vg_p384_tree_first7,
        vg_p384_tree_col7l = sym vg_p384_tree_col7l,
        vg_p384_tree_col7 = sym vg_p384_tree_col7,
    )
}
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_p384_tree_look7() {
    core::arch::naked_asm!(
        concat!("adrp x19, ", vg_sym_page!("{VG_P384_TREE_T}")),
        concat!("add x19, x19, ", vg_sym_pageoff!("{VG_P384_TREE_T}")),
        r"umov x2, v30.d[0]
lsl x4, x2, #5
add x4, x4, x0
movz x1, #0, lsl #0
ldr x2, [x4, #960]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #0
ldr x2, [x4, #992]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #8
ldr x2, [x4, #1024]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #16
ldr x2, [x4, #1056]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #24
ldr x2, [x4, #1088]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #32
ldr x2, [x4, #1120]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #40
str x1, [x0, #1360]
movz x2, #0, lsl #0
str x2, [x0, #1368]
movz x1, #0, lsl #0
ldr x2, [x4, #968]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #0
ldr x2, [x4, #1000]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #8
ldr x2, [x4, #1032]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #16
ldr x2, [x4, #1064]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #24
ldr x2, [x4, #1096]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #32
ldr x2, [x4, #1128]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #40
str x1, [x0, #1376]
movz x2, #0, lsl #0
str x2, [x0, #1384]
movz x1, #0, lsl #0
ldr x2, [x4, #976]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #0
ldr x2, [x4, #1008]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #8
ldr x2, [x4, #1040]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #16
ldr x2, [x4, #1072]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #24
ldr x2, [x4, #1104]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #32
ldr x2, [x4, #1136]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #40
str x1, [x0, #1392]
movz x2, #0, lsl #0
str x2, [x0, #1400]
movz x1, #0, lsl #0
ldr x2, [x4, #984]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #0
ldr x2, [x4, #1016]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #8
ldr x2, [x4, #1048]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #16
ldr x2, [x4, #1080]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #24
ldr x2, [x4, #1112]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #32
ldr x2, [x4, #1144]
and x2, x2, #0x7f
orr x1, x1, x2, lsl #40
str x1, [x0, #1408]
movz x2, #0, lsl #0
str x2, [x0, #1416]
add x6, x0, #1424
add x8, x0, #1360
movz x7, #4, lsl #0
20:
ldr q20, [x8, #0]
add x8, x8, #16
movi v21.16b, #64
sub v21.16b, v20.16b, v21.16b
movz x5, #6, lsl #0
21:
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x6, #0]
str q17, [x6, #384]
str q18, [x6, #768]
str q19, [x6, #1152]
str q24, [x6, #1536]
str q25, [x6, #1920]
add x6, x6, #16
sub x5, x5, #1
cbnz x5, 21b
sub x7, x7, #1
cbnz x7, 20b
ret
.p2align 6",
        VG_P384_TREE_T = sym crate::consts::VG_P384_TREE_T,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_p384_tree_first7() {
    core::arch::naked_asm!(
        r"mov v29.d[0], x30
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x0, #0]
ldp x8, x9, [x0, #16]
ldp x10, x16, [x0, #32]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #144]
ldp x23, x11, [x0, #160]
ldp x12, x13, [x0, #176]
ldp x1, x2, [x0, #96]
ldp x8, x9, [x0, #112]
ldp x10, x16, [x0, #128]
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
stp x17, x22, [x27, #192]
stp x23, x11, [x27, #208]
stp x12, x13, [x27, #224]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #192]
ldp x8, x9, [x0, #208]
ldp x10, x16, [x0, #224]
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
stp x17, x22, [x27, #240]
stp x23, x11, [x27, #256]
stp x12, x13, [x27, #272]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #336]
ldp x23, x11, [x0, #352]
ldp x12, x13, [x0, #368]
ldp x1, x2, [x0, #288]
ldp x8, x9, [x0, #304]
ldp x10, x16, [x0, #320]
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
stp x17, x22, [x27, #288]
stp x23, x11, [x27, #304]
stp x12, x13, [x27, #320]
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #624
add x27, x0, #672
bl {vg_p384_plain_mul}
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #672
bl {vg_p384_plain_mul}
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #624
bl {vg_p384_plain_mul}
add x26, x0, #720
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #0
bl {vg_p384_plain_sqr}
add x26, x0, #672
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #816
bl {vg_p384_plain_mul}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #0]
ldp x23, x11, [x0, #16]
ldp x12, x13, [x0, #32]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x27, #288]
stp x23, x11, [x27, #304]
stp x12, x13, [x27, #320]
add x26, x0, #624
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #768
bl {vg_p384_plain_mul_neg}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #192]
ldp x23, x11, [x0, #208]
ldp x12, x13, [x0, #224]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #0
bl {vg_p384_plain_mul_wide}
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #624
bl {vg_p384_plain_sqr_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x27, #144]
ldp x8, x9, [x27, #160]
ldp x10, x16, [x27, #176]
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
stp x17, x22, [x27, #288]
stp x23, x11, [x27, #304]
stp x12, x13, [x27, #320]
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #768
bl {vg_p384_plain_mul_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #96]
ldp x23, x11, [x0, #112]
ldp x12, x13, [x0, #128]
ldp x1, x2, [x0, #144]
ldp x8, x9, [x0, #160]
ldp x10, x16, [x0, #176]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #240
bl {vg_p384_plain_mul_neg}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #288]
ldp x23, x11, [x0, #304]
ldp x12, x13, [x0, #320]
ldp x1, x2, [x0, #336]
ldp x8, x9, [x0, #352]
ldp x10, x16, [x0, #368]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #624
bl {vg_p384_plain_mul_wide}
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #912
add x27, x0, #0
bl {vg_p384_plain_sqr_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #384]
ldp x23, x11, [x27, #400]
ldp x12, x13, [x27, #416]
ldp x1, x2, [x0, #0]
ldp x8, x9, [x0, #16]
ldp x10, x16, [x0, #32]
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
stp x17, x22, [x27, #288]
stp x23, x11, [x27, #304]
stp x12, x13, [x27, #320]
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #912
add x27, x0, #768
bl {vg_p384_plain_mul_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #384]
ldp x23, x11, [x27, #400]
ldp x12, x13, [x27, #416]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x0, #144]
stp x23, x11, [x0, #160]
stp x12, x13, [x0, #176]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #96]
ldp x23, x11, [x0, #112]
ldp x12, x13, [x0, #128]
ldp x1, x2, [x0, #192]
ldp x8, x9, [x0, #208]
ldp x10, x16, [x0, #224]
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
stp x17, x22, [x27, #240]
stp x23, x11, [x27, #256]
stp x12, x13, [x27, #272]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #240]
ldp x23, x11, [x27, #256]
ldp x12, x13, [x27, #272]
ldp x1, x2, [x27, #240]
ldp x8, x9, [x27, #256]
ldp x10, x16, [x27, #272]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #0
bl {vg_p384_plain_sqr}
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #144
bl {vg_p384_plain_mul}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #144]
ldp x23, x11, [x0, #160]
ldp x12, x13, [x0, #176]
ldp x1, x2, [x0, #144]
ldp x8, x9, [x0, #160]
ldp x10, x16, [x0, #176]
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
stp x17, x22, [x27, #192]
stp x23, x11, [x27, #208]
stp x12, x13, [x27, #224]
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #672
bl {vg_p384_plain_mul}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x27, #384]
ldp x8, x9, [x27, #400]
ldp x10, x16, [x27, #416]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #144]
ldp x23, x11, [x27, #160]
ldp x12, x13, [x27, #176]
ldp x1, x2, [x27, #144]
ldp x8, x9, [x27, #160]
ldp x10, x16, [x27, #176]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #624
bl {vg_p384_plain_mul_neg}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #192]
ldp x23, x11, [x0, #208]
ldp x12, x13, [x0, #224]
ldp x1, x2, [x0, #96]
ldp x8, x9, [x0, #112]
ldp x10, x16, [x0, #128]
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
stp x17, x22, [x27, #432]
stp x23, x11, [x27, #448]
stp x12, x13, [x27, #464]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #432]
ldp x23, x11, [x27, #448]
ldp x12, x13, [x27, #464]
ldp x1, x2, [x27, #432]
ldp x8, x9, [x27, #448]
ldp x10, x16, [x27, #464]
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
stp x17, x22, [x27, #432]
stp x23, x11, [x27, #448]
stp x12, x13, [x27, #464]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #432]
ldp x23, x11, [x27, #448]
ldp x12, x13, [x27, #464]
ldp x1, x2, [x27, #432]
ldp x8, x9, [x27, #448]
ldp x10, x16, [x27, #464]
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
stp x17, x22, [x27, #432]
stp x23, x11, [x27, #448]
stp x12, x13, [x27, #464]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #336
add x27, x0, #912
bl {vg_p384_plain_mul_wide}
add x26, x0, #480
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl {vg_p384_plain_sqr_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #0]
ldp x23, x11, [x27, #16]
ldp x12, x13, [x27, #32]
ldp x1, x2, [x0, #0]
ldp x8, x9, [x0, #16]
ldp x10, x16, [x0, #32]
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
stp x17, x22, [x27, #288]
stp x23, x11, [x27, #304]
stp x12, x13, [x27, #320]
add x26, x0, #528
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #768
bl {vg_p384_plain_mul_add}
umov x30, v29.d[0]
ret
.p2align 6",
        vg_p384_plain_mul = sym crate::ec_p384::vg_p384_plain_mul::vg_p384_plain_mul,
        vg_p384_plain_sqr = sym crate::ec_p384::vg_p384_plain_sqr::vg_p384_plain_sqr,
        vg_p384_plain_mul_neg = sym crate::ec_p384::vg_p384_plain_mul_neg::vg_p384_plain_mul_neg,
        vg_p384_plain_mul_wide = sym crate::ec_p384::vg_p384_plain_mul_wide::vg_p384_plain_mul_wide,
        vg_p384_plain_sqr_add = sym crate::ec_p384::vg_p384_plain_sqr_add::vg_p384_plain_sqr_add,
        vg_p384_plain_mul_add = sym crate::ec_p384::vg_p384_plain_mul_add::vg_p384_plain_mul_add,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_p384_tree_col7() {
    core::arch::naked_asm!(
        r"mov v29.d[0], x30
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x0, #0]
ldp x8, x9, [x0, #16]
ldp x10, x16, [x0, #32]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #144]
ldp x23, x11, [x0, #160]
ldp x12, x13, [x0, #176]
ldp x1, x2, [x0, #96]
ldp x8, x9, [x0, #112]
ldp x10, x16, [x0, #128]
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
stp x17, x22, [x27, #192]
stp x23, x11, [x27, #208]
stp x12, x13, [x27, #224]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #192]
ldp x8, x9, [x0, #208]
ldp x10, x16, [x0, #224]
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
stp x17, x22, [x27, #240]
stp x23, x11, [x27, #256]
stp x12, x13, [x27, #272]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #336]
ldp x23, x11, [x0, #352]
ldp x12, x13, [x0, #368]
ldp x1, x2, [x0, #288]
ldp x8, x9, [x0, #304]
ldp x10, x16, [x0, #320]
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
stp x17, x22, [x27, #288]
stp x23, x11, [x27, #304]
stp x12, x13, [x27, #320]
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #624
add x27, x0, #672
bl {vg_p384_plain_mul}
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #672
bl {vg_p384_plain_mul}
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #624
bl {vg_p384_plain_mul}
add x26, x0, #672
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #624
bl {vg_p384_plain_mul}
add x26, x0, #624
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #864
bl {vg_p384_plain_mul}
add x26, x0, #720
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #912
bl {vg_p384_plain_mul}
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #0
bl {vg_p384_plain_sqr}
add x26, x0, #768
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #672
bl {vg_p384_plain_mul}
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #0
bl {vg_p384_plain_sqr}
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #912
add x27, x0, #816
bl {vg_p384_plain_mul}
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #480
add x27, x0, #912
bl {vg_p384_plain_mul}
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #528
add x27, x0, #816
bl {vg_p384_plain_mul}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #0]
ldp x23, x11, [x0, #16]
ldp x12, x13, [x0, #32]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #0
bl {vg_p384_plain_mul_neg}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #192]
ldp x23, x11, [x0, #208]
ldp x12, x13, [x0, #224]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #0
bl {vg_p384_plain_mul_wide}
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #624
add x27, x0, #48
bl {vg_p384_plain_sqr_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #192]
ldp x23, x11, [x0, #208]
ldp x12, x13, [x0, #224]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #624
add x27, x0, #240
bl {vg_p384_plain_mul_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #96]
ldp x23, x11, [x0, #112]
ldp x12, x13, [x0, #128]
ldp x1, x2, [x0, #144]
ldp x8, x9, [x0, #160]
ldp x10, x16, [x0, #176]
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
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
add x26, x0, #624
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #48
bl {vg_p384_plain_mul_neg}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #288]
ldp x23, x11, [x0, #304]
ldp x12, x13, [x0, #320]
ldp x1, x2, [x0, #336]
ldp x8, x9, [x0, #352]
ldp x10, x16, [x0, #368]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #240
bl {vg_p384_plain_mul_wide}
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #624
bl {vg_p384_plain_sqr_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #96]
ldp x23, x11, [x0, #112]
ldp x12, x13, [x0, #128]
ldp x1, x2, [x27, #144]
ldp x8, x9, [x27, #160]
ldp x10, x16, [x27, #176]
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
stp x17, x22, [x0, #144]
stp x23, x11, [x0, #160]
stp x12, x13, [x0, #176]
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #144
bl {vg_p384_plain_mul_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #192]
ldp x23, x11, [x0, #208]
ldp x12, x13, [x0, #224]
ldp x1, x2, [x27, #432]
ldp x8, x9, [x27, #448]
ldp x10, x16, [x27, #464]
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
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #96]
ldp x23, x11, [x0, #112]
ldp x12, x13, [x0, #128]
ldp x1, x2, [x27, #432]
ldp x8, x9, [x27, #448]
ldp x10, x16, [x27, #464]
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
stp x17, x22, [x0, #288]
stp x23, x11, [x0, #304]
stp x12, x13, [x0, #320]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #0]
ldp x23, x11, [x0, #16]
ldp x12, x13, [x0, #32]
ldp x1, x2, [x27, #336]
ldp x8, x9, [x27, #352]
ldp x10, x16, [x27, #368]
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
stp x17, x22, [x0, #336]
stp x23, x11, [x0, #352]
stp x12, x13, [x0, #368]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #384]
ldp x23, x11, [x27, #400]
ldp x12, x13, [x27, #416]
ldp x1, x2, [x27, #336]
ldp x8, x9, [x27, #352]
ldp x10, x16, [x27, #368]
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
stp x17, x22, [x27, #288]
stp x23, x11, [x27, #304]
stp x12, x13, [x27, #320]
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl {vg_p384_plain_mul}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #288]
ldp x23, x11, [x0, #304]
ldp x12, x13, [x0, #320]
ldp x1, x2, [x0, #288]
ldp x8, x9, [x0, #304]
ldp x10, x16, [x0, #320]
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
stp x17, x22, [x27, #240]
stp x23, x11, [x27, #256]
stp x12, x13, [x27, #272]
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #336
add x27, x0, #720
bl {vg_p384_plain_mul}
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #624
bl {vg_p384_plain_mul}
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl {vg_p384_plain_sqr}
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #240
bl {vg_p384_plain_mul}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x27, #240]
stp x23, x11, [x27, #256]
stp x12, x13, [x27, #272]
add x26, x0, #768
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #720
bl {vg_p384_plain_mul}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #432]
ldp x23, x11, [x27, #448]
ldp x12, x13, [x27, #464]
ldp x1, x2, [x0, #192]
ldp x8, x9, [x0, #208]
ldp x10, x16, [x0, #224]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #144]
ldp x23, x11, [x27, #160]
ldp x12, x13, [x27, #176]
ldp x1, x2, [x27, #144]
ldp x8, x9, [x27, #160]
ldp x10, x16, [x27, #176]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #624
bl {vg_p384_plain_mul_neg}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #336]
ldp x23, x11, [x27, #352]
ldp x12, x13, [x27, #368]
ldp x1, x2, [x0, #0]
ldp x8, x9, [x0, #16]
ldp x10, x16, [x0, #32]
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
stp x17, x22, [x27, #192]
stp x23, x11, [x27, #208]
stp x12, x13, [x27, #224]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #192]
ldp x23, x11, [x27, #208]
ldp x12, x13, [x27, #224]
ldp x1, x2, [x27, #192]
ldp x8, x9, [x27, #208]
ldp x10, x16, [x27, #224]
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
stp x17, x22, [x27, #192]
stp x23, x11, [x27, #208]
stp x12, x13, [x27, #224]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #192]
ldp x23, x11, [x27, #208]
ldp x12, x13, [x27, #224]
ldp x1, x2, [x27, #192]
ldp x8, x9, [x27, #208]
ldp x10, x16, [x27, #224]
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
stp x17, x22, [x27, #192]
stp x23, x11, [x27, #208]
stp x12, x13, [x27, #224]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #336
add x27, x0, #672
bl {vg_p384_plain_mul_wide}
add x26, x0, #720
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #240
bl {vg_p384_plain_sqr_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #240]
ldp x23, x11, [x27, #256]
ldp x12, x13, [x27, #272]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #192]
stp x23, x11, [x0, #208]
stp x12, x13, [x0, #224]
add x26, x0, #624
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #192
bl {vg_p384_plain_mul_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #432]
ldp x23, x11, [x27, #448]
ldp x12, x13, [x27, #464]
ldp x1, x2, [x0, #96]
ldp x8, x9, [x0, #112]
ldp x10, x16, [x0, #128]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #0]
ldp x23, x11, [x0, #16]
ldp x12, x13, [x0, #32]
ldp x1, x2, [x0, #0]
ldp x8, x9, [x0, #16]
ldp x10, x16, [x0, #32]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
add x26, x0, #672
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #0
bl {vg_p384_plain_mul_neg}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #336]
ldp x23, x11, [x27, #352]
ldp x12, x13, [x27, #368]
ldp x1, x2, [x27, #384]
ldp x8, x9, [x27, #400]
ldp x10, x16, [x27, #416]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #336
add x27, x0, #240
bl {vg_p384_plain_mul_wide}
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #672
bl {vg_p384_plain_sqr_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #144]
ldp x23, x11, [x0, #160]
ldp x12, x13, [x0, #176]
ldp x1, x2, [x27, #192]
ldp x8, x9, [x27, #208]
ldp x10, x16, [x27, #224]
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
stp x17, x22, [x0, #192]
stp x23, x11, [x0, #208]
stp x12, x13, [x0, #224]
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #192
bl {vg_p384_plain_mul_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #144]
ldp x23, x11, [x0, #160]
ldp x12, x13, [x0, #176]
ldp x1, x2, [x27, #240]
ldp x8, x9, [x27, #256]
ldp x10, x16, [x27, #272]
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
stp x17, x22, [x0, #96]
stp x23, x11, [x0, #112]
stp x12, x13, [x0, #128]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #432]
ldp x23, x11, [x27, #448]
ldp x12, x13, [x27, #464]
ldp x1, x2, [x27, #144]
ldp x8, x9, [x27, #160]
ldp x10, x16, [x27, #176]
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
stp x17, x22, [x0, #288]
stp x23, x11, [x0, #304]
stp x12, x13, [x0, #320]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #288]
ldp x23, x11, [x0, #304]
ldp x12, x13, [x0, #320]
ldp x1, x2, [x0, #288]
ldp x8, x9, [x0, #304]
ldp x10, x16, [x0, #320]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #0
bl {vg_p384_plain_sqr}
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #96
bl {vg_p384_plain_mul}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #96]
ldp x23, x11, [x0, #112]
ldp x12, x13, [x0, #128]
ldp x1, x2, [x0, #96]
ldp x8, x9, [x0, #112]
ldp x10, x16, [x0, #128]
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
stp x17, x22, [x0, #336]
stp x23, x11, [x0, #352]
stp x12, x13, [x0, #368]
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #336
bl {vg_p384_plain_mul}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #240]
ldp x23, x11, [x27, #256]
ldp x12, x13, [x27, #272]
ldp x1, x2, [x0, #144]
ldp x8, x9, [x0, #160]
ldp x10, x16, [x0, #176]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
add x26, x0, #672
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #240
bl {vg_p384_plain_mul_neg}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #144]
ldp x23, x11, [x27, #160]
ldp x12, x13, [x27, #176]
ldp x1, x2, [x27, #432]
ldp x8, x9, [x27, #448]
ldp x10, x16, [x27, #464]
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
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #48
bl {vg_p384_plain_mul_wide}
add x26, x0, #480
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #672
bl {vg_p384_plain_sqr_add}
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #0]
ldp x23, x11, [x27, #16]
ldp x12, x13, [x27, #32]
ldp x1, x2, [x27, #192]
ldp x8, x9, [x27, #208]
ldp x10, x16, [x27, #224]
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
stp x17, x22, [x0, #192]
stp x23, x11, [x0, #208]
stp x12, x13, [x0, #224]
add x26, x0, #528
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl {vg_p384_plain_mul_add}
umov x30, v29.d[0]
ret
.p2align 6",
        vg_p384_plain_mul = sym crate::ec_p384::vg_p384_plain_mul::vg_p384_plain_mul,
        vg_p384_plain_sqr = sym crate::ec_p384::vg_p384_plain_sqr::vg_p384_plain_sqr,
        vg_p384_plain_mul_neg = sym crate::ec_p384::vg_p384_plain_mul_neg::vg_p384_plain_mul_neg,
        vg_p384_plain_mul_wide = sym crate::ec_p384::vg_p384_plain_mul_wide::vg_p384_plain_mul_wide,
        vg_p384_plain_sqr_add = sym crate::ec_p384::vg_p384_plain_sqr_add::vg_p384_plain_sqr_add,
        vg_p384_plain_mul_add = sym crate::ec_p384::vg_p384_plain_mul_add::vg_p384_plain_mul_add,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_p384_tree_col7l() {
    core::arch::naked_asm!(
        r"mov v29.d[0], x30",
        concat!("adrp x19, ", vg_sym_page!("{VG_P384_TREE_T}")),
        concat!("add x19, x19, ", vg_sym_pageoff!("{VG_P384_TREE_T}")),
        r"ldr q20, [x0, #1360]
movi v21.16b, #64
sub v21.16b, v20.16b, v21.16b
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x0, #0]
ldp x8, x9, [x0, #16]
ldp x10, x16, [x0, #32]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #144]
ldp x23, x11, [x0, #160]
ldp x12, x13, [x0, #176]
ldp x1, x2, [x0, #96]
ldp x8, x9, [x0, #112]
ldp x10, x16, [x0, #128]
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
stp x17, x22, [x27, #192]
stp x23, x11, [x27, #208]
stp x12, x13, [x27, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #192]
ldp x8, x9, [x0, #208]
ldp x10, x16, [x0, #224]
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
stp x17, x22, [x27, #240]
stp x23, x11, [x27, #256]
stp x12, x13, [x27, #272]
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1424]
str q17, [x0, #1808]
str q18, [x0, #2192]
str q19, [x0, #2576]
str q24, [x0, #2960]
str q25, [x0, #3344]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #336]
ldp x23, x11, [x0, #352]
ldp x12, x13, [x0, #368]
ldp x1, x2, [x0, #288]
ldp x8, x9, [x0, #304]
ldp x10, x16, [x0, #320]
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
stp x17, x22, [x27, #288]
stp x23, x11, [x27, #304]
stp x12, x13, [x27, #320]
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #624
add x27, x0, #672
bl {vg_p384_plain_mul}
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #672
bl {vg_p384_plain_mul}
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1440]
str q17, [x0, #1824]
str q18, [x0, #2208]
str q19, [x0, #2592]
str q24, [x0, #2976]
str q25, [x0, #3360]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #624
bl {vg_p384_plain_mul}
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x26, x0, #672
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #624
bl {vg_p384_plain_mul}
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x26, x0, #624
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #864
bl {vg_p384_plain_mul}
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1456]
str q17, [x0, #1840]
str q18, [x0, #2224]
str q19, [x0, #2608]
add x26, x0, #720
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #912
bl {vg_p384_plain_mul}
str q24, [x0, #2992]
str q25, [x0, #3376]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #0
bl {vg_p384_plain_sqr}
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x26, x0, #768
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #672
bl {vg_p384_plain_mul}
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #0
bl {vg_p384_plain_sqr}
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1472]
str q17, [x0, #1856]
str q18, [x0, #2240]
str q19, [x0, #2624]
str q24, [x0, #3008]
str q25, [x0, #3392]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #912
add x27, x0, #816
bl {vg_p384_plain_mul}
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #480
add x27, x0, #912
bl {vg_p384_plain_mul}
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #528
add x27, x0, #816
bl {vg_p384_plain_mul}
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1488]
str q17, [x0, #1872]
str q18, [x0, #2256]
str q19, [x0, #2640]
str q24, [x0, #3024]
str q25, [x0, #3408]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #0]
ldp x23, x11, [x0, #16]
ldp x12, x13, [x0, #32]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #0
bl {vg_p384_plain_mul_neg}
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #192]
ldp x23, x11, [x0, #208]
ldp x12, x13, [x0, #224]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1504]
str q17, [x0, #1888]
str q18, [x0, #2272]
str q19, [x0, #2656]
str q24, [x0, #3040]
str q25, [x0, #3424]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #0
bl {vg_p384_plain_mul_wide}
ldr q20, [x0, #1376]
movi v21.16b, #64
sub v21.16b, v20.16b, v21.16b
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #624
add x27, x0, #48
bl {vg_p384_plain_sqr_add}
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #192]
ldp x23, x11, [x0, #208]
ldp x12, x13, [x0, #224]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #624
add x27, x0, #240
bl {vg_p384_plain_mul_add}
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1520]
str q17, [x0, #1904]
str q18, [x0, #2288]
str q19, [x0, #2672]
str q24, [x0, #3056]
str q25, [x0, #3440]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #96]
ldp x23, x11, [x0, #112]
ldp x12, x13, [x0, #128]
ldp x1, x2, [x0, #144]
ldp x8, x9, [x0, #160]
ldp x10, x16, [x0, #176]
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
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
add x26, x0, #624
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #48
bl {vg_p384_plain_mul_neg}
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #288]
ldp x23, x11, [x0, #304]
ldp x12, x13, [x0, #320]
ldp x1, x2, [x0, #336]
ldp x8, x9, [x0, #352]
ldp x10, x16, [x0, #368]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1536]
str q17, [x0, #1920]
str q18, [x0, #2304]
str q19, [x0, #2688]
str q24, [x0, #3072]
str q25, [x0, #3456]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #240
bl {vg_p384_plain_mul_wide}
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #624
bl {vg_p384_plain_sqr_add}
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #96]
ldp x23, x11, [x0, #112]
ldp x12, x13, [x0, #128]
ldp x1, x2, [x27, #144]
ldp x8, x9, [x27, #160]
ldp x10, x16, [x27, #176]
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
stp x17, x22, [x0, #144]
stp x23, x11, [x0, #160]
stp x12, x13, [x0, #176]
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1552]
str q17, [x0, #1936]
str q18, [x0, #2320]
str q19, [x0, #2704]
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #144
bl {vg_p384_plain_mul_add}
str q24, [x0, #3088]
str q25, [x0, #3472]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #192]
ldp x23, x11, [x0, #208]
ldp x12, x13, [x0, #224]
ldp x1, x2, [x27, #432]
ldp x8, x9, [x27, #448]
ldp x10, x16, [x27, #464]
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
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #96]
ldp x23, x11, [x0, #112]
ldp x12, x13, [x0, #128]
ldp x1, x2, [x27, #432]
ldp x8, x9, [x27, #448]
ldp x10, x16, [x27, #464]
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
stp x17, x22, [x0, #288]
stp x23, x11, [x0, #304]
stp x12, x13, [x0, #320]
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #0]
ldp x23, x11, [x0, #16]
ldp x12, x13, [x0, #32]
ldp x1, x2, [x27, #336]
ldp x8, x9, [x27, #352]
ldp x10, x16, [x27, #368]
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
stp x17, x22, [x0, #336]
stp x23, x11, [x0, #352]
stp x12, x13, [x0, #368]
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1568]
str q17, [x0, #1952]
str q18, [x0, #2336]
str q19, [x0, #2720]
str q24, [x0, #3104]
str q25, [x0, #3488]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #384]
ldp x23, x11, [x27, #400]
ldp x12, x13, [x27, #416]
ldp x1, x2, [x27, #336]
ldp x8, x9, [x27, #352]
ldp x10, x16, [x27, #368]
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
stp x17, x22, [x27, #288]
stp x23, x11, [x27, #304]
stp x12, x13, [x27, #320]
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl {vg_p384_plain_mul}
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1584]
str q17, [x0, #1968]
str q18, [x0, #2352]
str q19, [x0, #2736]
str q24, [x0, #3120]
str q25, [x0, #3504]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #288]
ldp x23, x11, [x0, #304]
ldp x12, x13, [x0, #320]
ldp x1, x2, [x0, #288]
ldp x8, x9, [x0, #304]
ldp x10, x16, [x0, #320]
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
stp x17, x22, [x27, #240]
stp x23, x11, [x27, #256]
stp x12, x13, [x27, #272]
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #336
add x27, x0, #720
bl {vg_p384_plain_mul}
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #624
bl {vg_p384_plain_mul}
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1600]
str q17, [x0, #1984]
str q18, [x0, #2368]
str q19, [x0, #2752]
str q24, [x0, #3136]
str q25, [x0, #3520]
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl {vg_p384_plain_sqr}
ldr q20, [x0, #1392]
movi v21.16b, #64
sub v21.16b, v20.16b, v21.16b
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #240
bl {vg_p384_plain_mul}
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x27, #240]
stp x23, x11, [x27, #256]
stp x12, x13, [x27, #272]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
add x26, x0, #768
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #720
bl {vg_p384_plain_mul}
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1616]
str q17, [x0, #2000]
str q18, [x0, #2384]
str q19, [x0, #2768]
str q24, [x0, #3152]
str q25, [x0, #3536]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #432]
ldp x23, x11, [x27, #448]
ldp x12, x13, [x27, #464]
ldp x1, x2, [x0, #192]
ldp x8, x9, [x0, #208]
ldp x10, x16, [x0, #224]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #144]
ldp x23, x11, [x27, #160]
ldp x12, x13, [x27, #176]
ldp x1, x2, [x27, #144]
ldp x8, x9, [x27, #160]
ldp x10, x16, [x27, #176]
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
stp x17, x22, [x27, #144]
stp x23, x11, [x27, #160]
stp x12, x13, [x27, #176]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #624
bl {vg_p384_plain_mul_neg}
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1632]
str q17, [x0, #2016]
str q18, [x0, #2400]
str q19, [x0, #2784]
str q24, [x0, #3168]
str q25, [x0, #3552]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #336]
ldp x23, x11, [x27, #352]
ldp x12, x13, [x27, #368]
ldp x1, x2, [x0, #0]
ldp x8, x9, [x0, #16]
ldp x10, x16, [x0, #32]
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
stp x17, x22, [x27, #192]
stp x23, x11, [x27, #208]
stp x12, x13, [x27, #224]
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #192]
ldp x23, x11, [x27, #208]
ldp x12, x13, [x27, #224]
ldp x1, x2, [x27, #192]
ldp x8, x9, [x27, #208]
ldp x10, x16, [x27, #224]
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
stp x17, x22, [x27, #192]
stp x23, x11, [x27, #208]
stp x12, x13, [x27, #224]
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #192]
ldp x23, x11, [x27, #208]
ldp x12, x13, [x27, #224]
ldp x1, x2, [x27, #192]
ldp x8, x9, [x27, #208]
ldp x10, x16, [x27, #224]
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
stp x17, x22, [x27, #192]
stp x23, x11, [x27, #208]
stp x12, x13, [x27, #224]
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1648]
str q17, [x0, #2032]
str q18, [x0, #2416]
str q19, [x0, #2800]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #336
add x27, x0, #672
bl {vg_p384_plain_mul_wide}
str q24, [x0, #3184]
str q25, [x0, #3568]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x26, x0, #720
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #240
bl {vg_p384_plain_sqr_add}
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #240]
ldp x23, x11, [x27, #256]
ldp x12, x13, [x27, #272]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #192]
stp x23, x11, [x0, #208]
stp x12, x13, [x0, #224]
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
add x26, x0, #624
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #192
bl {vg_p384_plain_mul_add}
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1664]
str q17, [x0, #2048]
str q18, [x0, #2432]
str q19, [x0, #2816]
str q24, [x0, #3200]
str q25, [x0, #3584]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #432]
ldp x23, x11, [x27, #448]
ldp x12, x13, [x27, #464]
ldp x1, x2, [x0, #96]
ldp x8, x9, [x0, #112]
ldp x10, x16, [x0, #128]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #0]
ldp x23, x11, [x0, #16]
ldp x12, x13, [x0, #32]
ldp x1, x2, [x0, #0]
ldp x8, x9, [x0, #16]
ldp x10, x16, [x0, #32]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x26, x0, #672
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #0
bl {vg_p384_plain_mul_neg}
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1680]
str q17, [x0, #2064]
str q18, [x0, #2448]
str q19, [x0, #2832]
str q24, [x0, #3216]
str q25, [x0, #3600]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #336]
ldp x23, x11, [x27, #352]
ldp x12, x13, [x27, #368]
ldp x1, x2, [x27, #384]
ldp x8, x9, [x27, #400]
ldp x10, x16, [x27, #416]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1696]
str q17, [x0, #2080]
str q18, [x0, #2464]
str q19, [x0, #2848]
str q24, [x0, #3232]
str q25, [x0, #3616]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #336
add x27, x0, #240
bl {vg_p384_plain_mul_wide}
ldr q20, [x0, #1408]
movi v21.16b, #64
sub v21.16b, v20.16b, v21.16b
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #672
bl {vg_p384_plain_sqr_add}
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #144]
ldp x23, x11, [x0, #160]
ldp x12, x13, [x0, #176]
ldp x1, x2, [x27, #192]
ldp x8, x9, [x27, #208]
ldp x10, x16, [x27, #224]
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
stp x17, x22, [x0, #192]
stp x23, x11, [x0, #208]
stp x12, x13, [x0, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #192
bl {vg_p384_plain_mul_add}
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1712]
str q17, [x0, #2096]
str q18, [x0, #2480]
str q19, [x0, #2864]
str q24, [x0, #3248]
str q25, [x0, #3632]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #144]
ldp x23, x11, [x0, #160]
ldp x12, x13, [x0, #176]
ldp x1, x2, [x27, #240]
ldp x8, x9, [x27, #256]
ldp x10, x16, [x27, #272]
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
stp x17, x22, [x0, #96]
stp x23, x11, [x0, #112]
stp x12, x13, [x0, #128]
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #432]
ldp x23, x11, [x27, #448]
ldp x12, x13, [x27, #464]
ldp x1, x2, [x27, #144]
ldp x8, x9, [x27, #160]
ldp x10, x16, [x27, #176]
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
stp x17, x22, [x0, #288]
stp x23, x11, [x0, #304]
stp x12, x13, [x0, #320]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #288]
ldp x23, x11, [x0, #304]
ldp x12, x13, [x0, #320]
ldp x1, x2, [x0, #288]
ldp x8, x9, [x0, #304]
ldp x10, x16, [x0, #320]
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
stp x17, x22, [x0, #0]
stp x23, x11, [x0, #16]
stp x12, x13, [x0, #32]
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1728]
str q17, [x0, #2112]
str q18, [x0, #2496]
str q19, [x0, #2880]
str q24, [x0, #3264]
str q25, [x0, #3648]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #0
bl {vg_p384_plain_sqr}
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #96
bl {vg_p384_plain_mul}
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #96]
ldp x23, x11, [x0, #112]
ldp x12, x13, [x0, #128]
ldp x1, x2, [x0, #96]
ldp x8, x9, [x0, #112]
ldp x10, x16, [x0, #128]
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
stp x17, x22, [x0, #336]
stp x23, x11, [x0, #352]
stp x12, x13, [x0, #368]
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1744]
str q17, [x0, #2128]
str q18, [x0, #2512]
str q19, [x0, #2896]
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #768
add x27, x0, #336
bl {vg_p384_plain_mul}
str q24, [x0, #3280]
str q25, [x0, #3664]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #240]
ldp x23, x11, [x27, #256]
ldp x12, x13, [x27, #272]
ldp x1, x2, [x0, #144]
ldp x8, x9, [x0, #160]
ldp x10, x16, [x0, #176]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #240]
ldp x23, x11, [x0, #256]
ldp x12, x13, [x0, #272]
ldp x1, x2, [x0, #240]
ldp x8, x9, [x0, #256]
ldp x10, x16, [x0, #272]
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
stp x17, x22, [x0, #240]
stp x23, x11, [x0, #256]
stp x12, x13, [x0, #272]
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
add x26, x0, #672
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #240
bl {vg_p384_plain_mul_neg}
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1760]
str q17, [x0, #2144]
str q18, [x0, #2528]
str q19, [x0, #2912]
str q24, [x0, #3296]
str q25, [x0, #3680]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #144]
ldp x23, x11, [x27, #160]
ldp x12, x13, [x27, #176]
ldp x1, x2, [x27, #432]
ldp x8, x9, [x27, #448]
ldp x10, x16, [x27, #464]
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
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x0, #48]
ldp x23, x11, [x0, #64]
ldp x12, x13, [x0, #80]
ldp x1, x2, [x0, #48]
ldp x8, x9, [x0, #64]
ldp x10, x16, [x0, #80]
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
stp x17, x22, [x0, #48]
stp x23, x11, [x0, #64]
stp x12, x13, [x0, #80]
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1776]
str q17, [x0, #2160]
str q18, [x0, #2544]
str q19, [x0, #2928]
str q24, [x0, #3312]
str q25, [x0, #3696]
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #48
bl {vg_p384_plain_mul_wide}
zip1 v0.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v1.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v2.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v3.16b, v28.16b, v31.16b
add x26, x0, #480
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #672
bl {vg_p384_plain_sqr_add}
add x19, x19, #1024
ldp q16, q17, [x19, #0]
ldp q18, q19, [x19, #32]
ldp q24, q25, [x19, #64]
ldp q26, q27, [x19, #96]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #128]
ldp q18, q19, [x19, #160]
ldp q24, q25, [x19, #192]
ldp q26, q27, [x19, #224]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v4.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #256]
ldp q18, q19, [x19, #288]
ldp q24, q25, [x19, #320]
ldp q26, q27, [x19, #352]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #384]
ldp q18, q19, [x19, #416]
ldp q24, q25, [x19, #448]
ldp q26, q27, [x19, #480]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v5.16b, v28.16b, v31.16b
ldp q16, q17, [x19, #512]
ldp q18, q19, [x19, #544]
ldp q24, q25, [x19, #576]
ldp q26, q27, [x19, #608]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #640]
ldp q18, q19, [x19, #672]
ldp q24, q25, [x19, #704]
ldp q26, q27, [x19, #736]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v6.16b, v28.16b, v31.16b
add x27, x0, #480
add x26, x0, #960
movz x7, #0, lsl #0
ldp x17, x22, [x27, #0]
ldp x23, x11, [x27, #16]
ldp x12, x13, [x27, #32]
ldp x1, x2, [x27, #192]
ldp x8, x9, [x27, #208]
ldp x10, x16, [x27, #224]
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
stp x17, x22, [x0, #192]
stp x23, x11, [x0, #208]
stp x12, x13, [x0, #224]
ldp q16, q17, [x19, #768]
ldp q18, q19, [x19, #800]
ldp q24, q25, [x19, #832]
ldp q26, q27, [x19, #864]
tbl v28.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v28.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
ldp q16, q17, [x19, #896]
ldp q18, q19, [x19, #928]
ldp q24, q25, [x19, #960]
ldp q26, q27, [x19, #992]
tbl v31.16b, {{v16.16b, v17.16b, v18.16b, v19.16b}}, v20.16b
tbx v31.16b, {{v24.16b, v25.16b, v26.16b, v27.16b}}, v21.16b
zip1 v7.16b, v28.16b, v31.16b
add x19, x19, #1024
zip1 v16.8h, v0.8h, v1.8h
zip1 v17.8h, v2.8h, v3.8h
zip1 v18.8h, v4.8h, v5.8h
zip1 v19.8h, v6.8h, v7.8h
zip2 v24.8h, v0.8h, v1.8h
zip2 v25.8h, v2.8h, v3.8h
zip2 v26.8h, v4.8h, v5.8h
zip2 v27.8h, v6.8h, v7.8h
zip1 v0.4s, v16.4s, v17.4s
zip2 v1.4s, v16.4s, v17.4s
zip1 v2.4s, v18.4s, v19.4s
zip2 v3.4s, v18.4s, v19.4s
zip1 v4.4s, v24.4s, v25.4s
zip1 v5.4s, v26.4s, v27.4s
zip1 v16.2d, v0.2d, v2.2d
zip2 v17.2d, v0.2d, v2.2d
zip1 v18.2d, v1.2d, v3.2d
zip2 v19.2d, v1.2d, v3.2d
zip1 v24.2d, v4.2d, v5.2d
zip2 v25.2d, v4.2d, v5.2d
str q16, [x0, #1792]
str q17, [x0, #2176]
str q18, [x0, #2560]
str q19, [x0, #2944]
str q24, [x0, #3328]
str q25, [x0, #3712]
add x26, x0, #528
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl {vg_p384_plain_mul_add}
umov x30, v29.d[0]
ret
.p2align 6",
        VG_P384_TREE_T = sym crate::consts::VG_P384_TREE_T,
        vg_p384_plain_mul = sym crate::ec_p384::vg_p384_plain_mul::vg_p384_plain_mul,
        vg_p384_plain_sqr = sym crate::ec_p384::vg_p384_plain_sqr::vg_p384_plain_sqr,
        vg_p384_plain_mul_neg = sym crate::ec_p384::vg_p384_plain_mul_neg::vg_p384_plain_mul_neg,
        vg_p384_plain_mul_wide = sym crate::ec_p384::vg_p384_plain_mul_wide::vg_p384_plain_mul_wide,
        vg_p384_plain_sqr_add = sym crate::ec_p384::vg_p384_plain_sqr_add::vg_p384_plain_sqr_add,
        vg_p384_plain_mul_add = sym crate::ec_p384::vg_p384_plain_mul_add::vg_p384_plain_mul_add,
    )
}
