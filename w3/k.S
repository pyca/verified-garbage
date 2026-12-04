.text
.globl tfwd
.p2align 4
tfwd:
movn x28, #0, lsl #0
lsr x28, x28, #6
add x27, x0, #1152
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
add x27, x0, #288
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #1224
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
add x27, x0, #360
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1872
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1944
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
bl vg_p521_dbl58
add x27, x0, #576
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
lsl x10, x10, #2
lsl x11, x11, #2
lsl x12, x12, #2
lsl x13, x13, #2
lsl x14, x14, #2
lsl x15, x15, #2
lsl x19, x19, #2
lsl x20, x20, #2
lsl x21, x21, #2
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x1, x1, #1
lsl x2, x2, #1
lsl x3, x3, #1
lsl x4, x4, #1
lsl x5, x5, #1
lsl x6, x6, #1
lsl x7, x7, #1
lsl x8, x8, #1
lsl x9, x9, #1
add x27, x0, #792
bl vg_p521_mul58
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #720]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #728]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #736]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #744]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #752]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #760]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #768]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #776]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #784]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #432
bl vg_p521_mul58
movz x16, #7, lsl #0
mov v30.d[0], x16
.L0b:
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #720]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #728]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #736]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #744]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #752]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #760]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #768]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #776]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #784]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #504
bl vg_p521_sqr58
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
add x27, x0, #288
bl vg_p521_mul58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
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
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #792]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #800]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #808]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #816]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #824]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #832]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #840]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #848]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #856]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #720
bl vg_p521_sqr58_add
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #504]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #512]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #520]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #528]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #536]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #544]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #552]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #560]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #568]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #576
bl vg_p521_mul58
add x27, x0, #576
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
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #720]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #728]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #736]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #744]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #752]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #760]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #768]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #776]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #784]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #792]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #800]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #808]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #816]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #824]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #832]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #840]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #848]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #856]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #792
bl vg_p521_mul58_add
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #720]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #728]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #736]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #744]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #752]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #760]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #768]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #776]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #784]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #432
bl vg_p521_mul58
umov x16, v30.d[0]
movz x17, #216, lsl #0
mul x16, x16, x17
add x17, x0, #3600
sub x17, x17, x16
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #360
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
stp x1, x2, [x17, #0]
stp x3, x4, [x17, #16]
stp x5, x6, [x17, #32]
stp x7, x8, [x17, #48]
str x9, [x17, #64]
add x27, x0, #792
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
stp x1, x2, [x17, #72]
stp x3, x4, [x17, #88]
stp x5, x6, [x17, #104]
stp x7, x8, [x17, #120]
str x9, [x17, #136]
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
stp x1, x2, [x17, #144]
stp x3, x4, [x17, #160]
stp x5, x6, [x17, #176]
stp x7, x8, [x17, #192]
str x9, [x17, #208]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, .L0b
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1152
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
.globl tback
.p2align 4
tback:
movn x28, #0, lsl #0
lsr x28, x28, #6
add x27, x0, #1152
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
add x27, x0, #432
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
movz x16, #7, lsl #0
mov v30.d[0], x16
.L1b:
umov x16, v30.d[0]
movz x17, #216, lsl #0
mul x16, x16, x17
add x17, x0, #1872
add x17, x17, x16
ldp x1, x2, [x17, #0]
ldp x3, x4, [x17, #16]
ldp x5, x6, [x17, #32]
ldp x7, x8, [x17, #48]
ldr x9, [x17, #64]
add x27, x0, #720
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
ldp x1, x2, [x17, #72]
ldp x3, x4, [x17, #88]
ldp x5, x6, [x17, #104]
ldp x7, x8, [x17, #120]
ldr x9, [x17, #136]
add x27, x0, #792
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
ldp x1, x2, [x17, #144]
ldp x3, x4, [x17, #160]
ldp x5, x6, [x17, #176]
ldp x7, x8, [x17, #192]
ldr x9, [x17, #208]
add x27, x0, #288
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #720]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #728]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #736]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #744]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #752]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #760]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #768]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #776]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #784]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #432
bl vg_p521_mul58
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl vg_p521_sqr58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #720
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
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #792
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #792
bl vg_p521_mul58
umov x16, v30.d[0]
movz x17, #216, lsl #0
mul x16, x16, x17
add x17, x0, #1872
add x17, x17, x16
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
stp x1, x2, [x17, #0]
stp x3, x4, [x17, #16]
stp x5, x6, [x17, #32]
stp x7, x8, [x17, #48]
str x9, [x17, #64]
add x27, x0, #792
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
stp x1, x2, [x17, #72]
stp x3, x4, [x17, #88]
stp x5, x6, [x17, #104]
stp x7, x8, [x17, #120]
str x9, [x17, #136]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, .L1b
b goret
.globl mult
.p2align 4
mult:
movn x28, #0, lsl #0
lsr x28, x28, #6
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
extr x9, x9, x8, #9
extr x8, x8, x7, #9
extr x7, x7, x6, #9
extr x6, x6, x5, #9
extr x5, x5, x4, #9
extr x4, x4, x3, #9
extr x3, x3, x2, #9
extr x2, x2, x1, #9
lsl x1, x1, #55
add x27, x0, #1080
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #1872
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
add x27, x0, #1944
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #360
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
movz x16, #130, lsl #0
mov v30.d[0], x16
.L2b:
umov x14, v30.d[0]
umov x15, v30.d[1]
add x27, x0, #1080
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsr x10, x9, #60
extr x9, x9, x8, #60
extr x8, x8, x7, #60
extr x7, x7, x6, #60
extr x6, x6, x5, #60
extr x5, x5, x4, #60
extr x4, x4, x3, #60
extr x3, x3, x2, #60
extr x2, x2, x1, #60
lsl x1, x1, #4
add x27, x0, #1080
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
lsr x17, x10, #3
sub x17, x17, #1
eor x17, x10, x17
movz x16, #7, lsl #0
and x17, x17, x16
dup v24.2d, x17
add x16, x0, #1872
movz x17, #1, lsl #0
dup v20.2d, x17
movi v19.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
movi v7.2d, #0
movi v16.2d, #0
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
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #216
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
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #216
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
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #216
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
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #216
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
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #216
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
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #216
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
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #216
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
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #216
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
mov v30.d[0], x14
mov v30.d[1], x15
bl vg_p521_dbl58
bl vg_p521_dbl58
bl vg_p521_dbl58
bl vg_p521_dbl58
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl vg_p521_sqr58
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
add x27, x0, #576
bl vg_p521_mul58
add x27, x0, #504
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
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #576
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
add x27, x0, #576
bl vg_p521_mul58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #296]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #304]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #312]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #320]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #328]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #336]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #344]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #352]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #432
bl vg_p521_mul58
add x27, x0, #504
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
add x27, x0, #648
bl vg_p521_sqr58
add x27, x0, #648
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
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #648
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
add x27, x0, #648
bl vg_p521_mul58
add x27, x0, #504
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #648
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
add x27, x0, #288
bl vg_p521_sqr58_add
add x27, x0, #504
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
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #504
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
add x27, x0, #648
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #296]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #304]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #312]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #320]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #328]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #336]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #344]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #352]
add x21, x21, x23
sub x21, x21, x16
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
add x27, x0, #360
bl vg_p521_mul58_add
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, .L2b
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl vg_p521_sqr58
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1152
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
add x27, x0, #504
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1296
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
.globl jmult
.p2align 4
jmult:
movn x28, #0, lsl #0
lsr x28, x28, #6
movz x16, #0, lsl #0
str x16, [x0, #1080]
str x16, [x0, #288]
str x16, [x0, #296]
str x16, [x0, #304]
str x16, [x0, #312]
str x16, [x0, #320]
str x16, [x0, #328]
str x16, [x0, #336]
str x16, [x0, #344]
str x16, [x0, #352]
str x16, [x0, #360]
str x16, [x0, #368]
str x16, [x0, #376]
str x16, [x0, #384]
str x16, [x0, #392]
str x16, [x0, #400]
str x16, [x0, #408]
str x16, [x0, #416]
str x16, [x0, #424]
str x16, [x0, #432]
str x16, [x0, #440]
str x16, [x0, #448]
str x16, [x0, #456]
str x16, [x0, #464]
str x16, [x0, #472]
str x16, [x0, #480]
str x16, [x0, #488]
str x16, [x0, #496]
movz x16, #522, lsl #0
mov v30.d[0], x16
.L3b:
bl vg_p521_dbl58
umov x16, v30.d[0]
movz x17, #2441, lsl #0
sub x17, x0, x17
add x17, x17, x16
ldrb w10, [x17, #0]
ldr x11, [x0, #1080]
cbz x10, .L4e
lsr x16, x10, #7
lsr x17, x10, #1
movz x22, #0, lsl #0
sub x22, x22, x16
eor x17, x17, x22
movz x22, #63, lsl #0
and x17, x17, x22
movz x22, #1, lsl #0
sub x16, x22, x16
lsl x10, x16, #3
movz x16, #216, lsl #0
mul x17, x17, x16
add x17, x17, x0
add x17, x17, #1872
ldp x1, x2, [x17, #0]
ldp x3, x4, [x17, #16]
ldp x5, x6, [x17, #32]
ldp x7, x8, [x17, #48]
ldr x9, [x17, #64]
add x27, x0, #936
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
ldp x1, x2, [x17, #72]
ldp x3, x4, [x17, #88]
ldp x5, x6, [x17, #104]
ldp x7, x8, [x17, #120]
ldr x9, [x17, #136]
add x27, x0, #1008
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
cbz x11, .L5e
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl vg_p521_sqr58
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
add x27, x0, #576
bl vg_p521_mul58
add x27, x0, #504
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
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #576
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
add x27, x0, #576
bl vg_p521_mul58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #296]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #304]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #312]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #320]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #328]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #336]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #344]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #352]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #432
bl vg_p521_mul58
add x27, x0, #504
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
add x27, x0, #648
bl vg_p521_sqr58
add x27, x0, #648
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
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #648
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
add x27, x0, #648
bl vg_p521_mul58
add x27, x0, #504
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #648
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
add x27, x0, #288
bl vg_p521_sqr58_add
add x27, x0, #504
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
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #504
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
add x27, x0, #648
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #296]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #304]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #312]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #320]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #328]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #336]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #344]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #352]
add x21, x21, x23
sub x21, x21, x16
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
add x27, x0, #360
bl vg_p521_mul58_add
b .L5f
.L5e:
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
movz x16, #1, lsl #0
str x16, [x0, #1080]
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
.L5f:
b .L4f
.L4e:
.L4f:
umov x16, v30.d[0]
movz x17, #3025, lsl #0
sub x17, x0, x17
add x17, x17, x16
ldrb w10, [x17, #0]
ldr x11, [x0, #1080]
cbz x10, .L6e
lsr x16, x10, #7
lsr x17, x10, #1
movz x22, #0, lsl #0
sub x22, x22, x16
eor x17, x17, x22
movz x22, #63, lsl #0
and x17, x17, x22
movz x22, #1, lsl #0
sub x16, x22, x16
lsl x10, x16, #3
movz x16, #288, lsl #0
mul x17, x17, x16
ldr x16, [x0, #1088]
add x17, x17, x16
ldp x1, x2, [x17, #0]
ldp x3, x4, [x17, #16]
ldp x5, x6, [x17, #32]
ldp x7, x8, [x17, #48]
ldr x9, [x17, #64]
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
ldp x1, x2, [x17, #72]
ldp x3, x4, [x17, #88]
ldp x5, x6, [x17, #104]
ldp x7, x8, [x17, #120]
ldr x9, [x17, #136]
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
cbz x11, .L7e
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl vg_p521_sqr58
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
add x27, x0, #576
bl vg_p521_mul58
add x27, x0, #504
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
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #576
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
add x27, x0, #576
bl vg_p521_mul58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #296]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #304]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #312]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #320]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #328]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #336]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #344]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #352]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #432
bl vg_p521_mul58
add x27, x0, #504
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
add x27, x0, #648
bl vg_p521_sqr58
add x27, x0, #648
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
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #648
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
add x27, x0, #648
bl vg_p521_mul58
add x27, x0, #504
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #648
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
add x27, x0, #288
bl vg_p521_sqr58_add
add x27, x0, #504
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
add x27, x0, #504
bl vg_p521_mul58
add x27, x0, #504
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
add x27, x0, #648
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #296]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #304]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #312]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #320]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #328]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #336]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #344]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #352]
add x21, x21, x23
sub x21, x21, x16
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
add x27, x0, #360
bl vg_p521_mul58_add
b .L7f
.L7e:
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
movz x16, #1, lsl #0
str x16, [x0, #1080]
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
.L7f:
b .L6f
.L6e:
.L6f:
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, .L3b
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl vg_p521_sqr58
add x27, x0, #432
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
add x27, x0, #288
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
add x27, x0, #432
bl vg_p521_mul58
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1152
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
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1296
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
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1440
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
.p2align 4
vg_p521_dbl58:
mov v31.d[0], x30
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl vg_p521_sqr58
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #576
bl vg_p521_sqr58
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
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
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
ldr x16, [x0, #432]
add x1, x1, x16
ldr x16, [x0, #440]
add x2, x2, x16
ldr x16, [x0, #448]
add x3, x3, x16
ldr x16, [x0, #456]
add x4, x4, x16
ldr x16, [x0, #464]
add x5, x5, x16
ldr x16, [x0, #472]
add x6, x6, x16
ldr x16, [x0, #480]
add x7, x7, x16
ldr x16, [x0, #488]
add x8, x8, x16
ldr x16, [x0, #496]
add x9, x9, x16
add x27, x0, #432
bl vg_p521_sqr58_add
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
ldr x16, [x0, #504]
add x10, x10, x16
ldr x16, [x0, #512]
add x11, x11, x16
ldr x16, [x0, #520]
add x12, x12, x16
ldr x16, [x0, #528]
add x13, x13, x16
ldr x16, [x0, #536]
add x14, x14, x16
ldr x16, [x0, #544]
add x15, x15, x16
ldr x16, [x0, #552]
add x19, x19, x16
ldr x16, [x0, #560]
add x20, x20, x16
ldr x16, [x0, #568]
add x21, x21, x16
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #504]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #512]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #520]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #528]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #536]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #544]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #552]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #560]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #568]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #648
bl vg_p521_mul58
add x27, x0, #576
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
lsl x10, x10, #2
lsl x11, x11, #2
lsl x12, x12, #2
lsl x13, x13, #2
lsl x14, x14, #2
lsl x15, x15, #2
lsl x19, x19, #2
lsl x20, x20, #2
lsl x21, x21, #2
add x27, x0, #288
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
lsl x1, x1, #1
lsl x2, x2, #1
lsl x3, x3, #1
lsl x4, x4, #1
lsl x5, x5, #1
lsl x6, x6, #1
lsl x7, x7, #1
lsl x8, x8, #1
lsl x9, x9, #1
add x27, x0, #792
bl vg_p521_sqr58
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x1, x1, #1
lsl x2, x2, #1
lsl x3, x3, #1
lsl x4, x4, #1
lsl x5, x5, #1
lsl x6, x6, #1
lsl x7, x7, #1
lsl x8, x8, #1
lsl x9, x9, #1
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
add x27, x0, #648
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #1
add x1, x1, x16
lsl x16, x2, #1
add x2, x2, x16
lsl x16, x3, #1
add x3, x3, x16
lsl x16, x4, #1
add x4, x4, x16
lsl x16, x5, #1
add x5, x5, x16
lsl x16, x6, #1
add x6, x6, x16
lsl x16, x7, #1
add x7, x7, x16
lsl x16, x8, #1
add x8, x8, x16
lsl x16, x9, #1
add x9, x9, x16
add x27, x0, #288
bl vg_p521_sqr58_add
add x27, x0, #792
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x1, x1, #1
lsl x2, x2, #1
lsl x3, x3, #1
lsl x4, x4, #1
lsl x5, x5, #1
lsl x6, x6, #1
lsl x7, x7, #1
lsl x8, x8, #1
lsl x9, x9, #1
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
add x27, x0, #720
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #296]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #304]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #312]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #320]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #328]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #336]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #344]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #352]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #648
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #1
add x1, x1, x16
lsl x16, x2, #1
add x2, x2, x16
lsl x16, x3, #1
add x3, x3, x16
lsl x16, x4, #1
add x4, x4, x16
lsl x16, x5, #1
add x5, x5, x16
lsl x16, x6, #1
add x6, x6, x16
lsl x16, x7, #1
add x7, x7, x16
lsl x16, x8, #1
add x8, x8, x16
lsl x16, x9, #1
add x9, x9, x16
add x27, x0, #360
bl vg_p521_mul58_add
umov x30, v31.d[0]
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
 b.lo tfwd
 b.eq tback
 b jmult
goret: ldp x19,x20,[sp,#16]
 ldp x21,x22,[sp,#32]
 ldp x23,x24,[sp,#48]
 ldp x25,x26,[sp,#64]
 ldp x27,x28,[sp,#80]
 ldp x29,x30,[sp],#112
 ret
