.text
.globl vg_ecdh_p384_main
.p2align 6
.type vg_ecdh_p384_main, %function
vg_ecdh_p384_main:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
add x4, x3, #0
add x6, x2, #0
add x3, x1, #0
add x2, x2, #1
stp x19, x20, [x4, #0]
stp x21, x22, [x4, #16]
stp x23, x24, [x4, #32]
stp x25, x30, [x4, #48]
add x20, x0, #0
add x0, x4, #0
bl vg_p384_setup_main
ldr x30, [x0, #56]
movz x19, #48, lsl #0
movz x5, #1, lsl #0
20:
sub x19, x19, #1
add x16, x0, x19
ldrb w1, [x16, #1552]
lsl x17, x19, #3
add x17, x0, x17
and x2, x1, x5
strb w2, [x17, #2224]
lsr x2, x1, #1
and x2, x2, x5
strb w2, [x17, #2225]
lsr x2, x1, #2
and x2, x2, x5
strb w2, [x17, #2226]
lsr x2, x1, #3
and x2, x2, x5
strb w2, [x17, #2227]
lsr x2, x1, #4
and x2, x2, x5
strb w2, [x17, #2228]
lsr x2, x1, #5
and x2, x2, x5
strb w2, [x17, #2229]
lsr x2, x1, #6
and x2, x2, x5
strb w2, [x17, #2230]
lsr x2, x1, #7
and x2, x2, x5
strb w2, [x17, #2231]
cbnz x19, 20b
movz x1, #1, lsl #0
movk x1, #65534, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #1936]
movz x1, #2, lsl #32
str x1, [x0, #1944]
movz x1, #65534, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #1952]
movz x1, #2, lsl #32
str x1, [x0, #1960]
movz x1, #1, lsl #0
str x1, [x0, #1968]
str xzr, [x0, #1976]
movz x1, #11724, lsl #0
movk x1, #40257, lsl #16
movk x1, #34929, lsl #32
movk x1, #2065, lsl #48
str x1, [x0, #1984]
movz x1, #13036, lsl #0
movk x1, #31308, lsl #16
movk x1, #44504, lsl #32
movk x1, #63273, lsl #48
str x1, [x0, #1992]
movz x1, #558, lsl #0
movk x1, #6432, lsl #16
movk x1, #8347, lsl #32
movk x1, #30706, lsl #48
str x1, [x0, #2000]
movz x1, #35554, lsl #0
movk x1, #38035, lsl #16
movk x1, #19438, lsl #32
movk x1, #58167, lsl #48
str x1, [x0, #2008]
movz x1, #8340, lsl #0
movk x1, #7938, lsl #16
movk x1, #8692, lsl #32
movk x1, #46635, lsl #48
str x1, [x0, #2016]
movz x1, #49145, lsl #0
movk x1, #24655, lsl #16
movk x1, #4427, lsl #32
movk x1, #52488, lsl #48
str x1, [x0, #2024]
add x2, x6, #49
ldr x5, [x2, #40]
rev x5, x5
str x5, [x0, #1792]
ldr x5, [x2, #32]
rev x5, x5
str x5, [x0, #1800]
ldr x5, [x2, #24]
rev x5, x5
str x5, [x0, #1808]
ldr x5, [x2, #16]
rev x5, x5
str x5, [x0, #1816]
ldr x5, [x2, #8]
rev x5, x5
str x5, [x0, #1824]
ldr x5, [x2, #0]
rev x5, x5
str x5, [x0, #1832]
movz x7, #0, lsl #0
ldrb w1, [x6, #0]
movz x5, #4, lsl #0
eor x1, x1, x5
movz x5, #1, lsl #0
subs x16, x1, x5
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
mov v28.d[0], x30
bl vg_p384_check_point_main
umov x30, v28.d[0]
ldr x1, [x0, #304]
str x1, [x0, #4720]
ldr x1, [x0, #312]
str x1, [x0, #4728]
ldr x1, [x0, #320]
str x1, [x0, #4736]
ldr x1, [x0, #328]
str x1, [x0, #4744]
ldr x1, [x0, #336]
str x1, [x0, #4752]
ldr x1, [x0, #344]
str x1, [x0, #4760]
ldr x1, [x0, #1888]
str x1, [x0, #4768]
ldr x1, [x0, #1896]
str x1, [x0, #4776]
ldr x1, [x0, #1904]
str x1, [x0, #4784]
ldr x1, [x0, #1912]
str x1, [x0, #4792]
ldr x1, [x0, #1920]
str x1, [x0, #4800]
ldr x1, [x0, #1928]
str x1, [x0, #4808]
ldr x1, [x0, #2128]
str x1, [x0, #4816]
ldr x1, [x0, #2136]
str x1, [x0, #4824]
ldr x1, [x0, #2144]
str x1, [x0, #4832]
ldr x1, [x0, #2152]
str x1, [x0, #4840]
ldr x1, [x0, #2160]
str x1, [x0, #4848]
ldr x1, [x0, #2168]
str x1, [x0, #4856]
add x0, x0, #2048
add x0, x0, #2048
str x26, [x0, #3960]
str x27, [x0, #3968]
mov v30.d[1], x20
bl vg_p384_table_head_main
add x26, x0, #1152
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2208
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1152
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2208
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2256
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2304
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2304
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #2352
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1152
bl vg_p384_plain_mul_main
add x26, x0, #1200
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2304
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1200
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2304
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2352
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2400
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2400
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #2448
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1200
bl vg_p384_plain_mul_main
add x26, x0, #1248
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2400
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1248
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2400
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2448
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2496
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2496
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #2544
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1248
bl vg_p384_plain_mul_main
add x26, x0, #1296
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2496
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1296
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2496
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2544
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2592
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2592
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #2640
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1296
bl vg_p384_plain_mul_main
add x26, x0, #1344
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2592
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1344
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2592
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2640
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2688
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2688
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #2736
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1344
bl vg_p384_plain_mul_main
add x26, x0, #1392
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2688
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1392
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2688
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2736
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2784
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2784
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #2832
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1392
bl vg_p384_plain_mul_main
add x26, x0, #1440
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2784
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1440
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2784
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2832
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2880
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2880
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #2928
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1440
bl vg_p384_plain_mul_main
add x26, x0, #1488
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2880
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1488
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2880
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2928
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2976
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2976
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #3024
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1488
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #624
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #624
bl vg_p384_plain_mul_main
umov x20, v30.d[1]
ldr x26, [x0, #3960]
ldr x27, [x0, #3968]
sub x0, x0, #2048
sub x0, x0, #2048
ldr x1, [x0, #4672]
str x1, [x0, #832]
ldr x1, [x0, #4680]
str x1, [x0, #840]
ldr x1, [x0, #4688]
str x1, [x0, #848]
ldr x1, [x0, #4696]
str x1, [x0, #856]
ldr x1, [x0, #4704]
str x1, [x0, #864]
ldr x1, [x0, #4712]
str x1, [x0, #872]
ldr x1, [x0, #64]
str x1, [x0, #3816]
ldr x1, [x0, #72]
str x1, [x0, #3824]
ldr x1, [x0, #80]
str x1, [x0, #3832]
ldr x1, [x0, #88]
str x1, [x0, #3840]
ldr x1, [x0, #96]
str x1, [x0, #3848]
ldr x1, [x0, #104]
str x1, [x0, #3856]
ldr x1, [x0, #832]
str x1, [x0, #3864]
ldr x1, [x0, #840]
str x1, [x0, #3872]
ldr x1, [x0, #848]
str x1, [x0, #3880]
ldr x1, [x0, #856]
str x1, [x0, #3888]
ldr x1, [x0, #864]
str x1, [x0, #3896]
ldr x1, [x0, #872]
str x1, [x0, #3904]
str xzr, [x0, #3912]
movz x1, #2048, lsl #0
movk x1, #61440, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #3920]
movz x1, #2047, lsl #0
movk x1, #4096, lsl #32
str x1, [x0, #3928]
movz x1, #61440, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #3936]
movz x1, #2047, lsl #0
movk x1, #4096, lsl #32
str x1, [x0, #3944]
movz x1, #2048, lsl #0
str x1, [x0, #3952]
movz x1, #1, lsl #0
movk x1, #1, lsl #32
str x1, [x0, #3960]
mov v29.d[0], x30
bl vg_inv6_main
umov x30, v29.d[0]
ldr x1, [x0, #1456]
str x1, [x0, #4672]
ldr x1, [x0, #1464]
str x1, [x0, #4680]
ldr x1, [x0, #1472]
str x1, [x0, #4688]
ldr x1, [x0, #1480]
str x1, [x0, #4696]
ldr x1, [x0, #1488]
str x1, [x0, #4704]
ldr x1, [x0, #1496]
str x1, [x0, #4712]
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
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2976
mov v22.d[0], x26
add x26, x0, #2976
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #3024
mov v22.d[0], x26
add x26, x0, #3024
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1488
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2880
mov v22.d[0], x26
add x26, x0, #2880
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #2928
mov v22.d[0], x26
add x26, x0, #2928
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1440
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2784
mov v22.d[0], x26
add x26, x0, #2784
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #2832
mov v22.d[0], x26
add x26, x0, #2832
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1392
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2688
mov v22.d[0], x26
add x26, x0, #2688
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #2736
mov v22.d[0], x26
add x26, x0, #2736
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1344
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2592
mov v22.d[0], x26
add x26, x0, #2592
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #2640
mov v22.d[0], x26
add x26, x0, #2640
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1296
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2496
mov v22.d[0], x26
add x26, x0, #2496
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #2544
mov v22.d[0], x26
add x26, x0, #2544
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1248
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2400
mov v22.d[0], x26
add x26, x0, #2400
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #2448
mov v22.d[0], x26
add x26, x0, #2448
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1200
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2304
mov v22.d[0], x26
add x26, x0, #2304
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #2352
mov v22.d[0], x26
add x26, x0, #2352
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1152
bl vg_p384_plain_mul_main
bl vg_p384_table_back_main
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
and x3, x17, x3
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x14, x17, hs
csel x22, x15, x22, hs
csel x23, x21, x23, hs
csel x11, x4, x11, hs
csel x12, x5, x12, hs
csel x13, x6, x13, hs
adds x17, x17, x1
adcs x22, x22, x2
adcs x23, x23, x8
adcs x11, x11, x9
adcs x12, x12, x10
adcs x13, x13, x16
adc x6, x7, x7
extr x24, x6, x13, #2
extr x16, x13, x12, #2
extr x10, x12, x11, #2
extr x9, x11, x23, #2
extr x8, x23, x22, #2
extr x2, x22, x17, #2
lsl x1, x17, #62
add x26, x0, #576
stp x2, x8, [x26, #0]
stp x9, x10, [x26, #16]
stp x16, x24, [x26, #32]
str x1, [x0, #768]
add x26, x0, #624
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #96
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #624
bl vg_p384_plain_mul_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #624
bl vg_p384_plain_mul_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #624
bl vg_p384_plain_mul_main
movz x16, #77, lsl #0
mov v30.d[0], x16
21:
umov x4, v30.d[0]
umov x5, v30.d[1]
ldr x6, [x0, #768]
add x26, x0, #576
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
lsr x24, x13, #59
extr x16, x13, x12, #59
extr x10, x12, x11, #59
extr x9, x11, x23, #59
extr x8, x23, x22, #59
extr x2, x22, x17, #59
extr x1, x17, x6, #59
lsl x14, x6, #5
str x14, [x0, #768]
add x26, x0, #576
stp x1, x2, [x26, #0]
stp x8, x9, [x26, #16]
stp x10, x16, [x26, #32]
lsr x3, x24, #4
sub x3, x3, #1
eor x1, x24, x3
movz x2, #15, lsl #0
and x1, x1, x2
lsr x3, x3, #63
dup v24.2d, x1
add x16, x0, #1536
movz x17, #1, lsl #0
dup v20.2d, x17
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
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
add x26, x0, #528
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
mov v30.d[0], x4
mov v30.d[1], x5
bl vg_p384_plain_double_main
bl vg_p384_plain_double_main
bl vg_p384_plain_double_main
bl vg_p384_plain_double_main
bl vg_p384_plain_double_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #480
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #528
add x27, x0, #192
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #0
bl vg_p384_plain_sub_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #240
bl vg_p384_plain_mul_neg_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #240
bl vg_p384_plain_mul_neg_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #240
bl vg_p384_plain_sqr_add_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_add_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #240
bl vg_p384_plain_add_main
add x26, x0, #384
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #144
bl vg_p384_plain_mul_wide_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #240
bl vg_p384_plain_mul_add_main
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 21b
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #0
bl vg_p384_plain_sqr_main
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
str x1, [x0, #832]
ldr x1, [x0, #4152]
str x1, [x0, #840]
ldr x1, [x0, #4160]
str x1, [x0, #848]
ldr x1, [x0, #4168]
str x1, [x0, #856]
ldr x1, [x0, #4176]
str x1, [x0, #864]
ldr x1, [x0, #4184]
str x1, [x0, #872]
ldr x1, [x0, #64]
str x1, [x0, #3816]
ldr x1, [x0, #72]
str x1, [x0, #3824]
ldr x1, [x0, #80]
str x1, [x0, #3832]
ldr x1, [x0, #88]
str x1, [x0, #3840]
ldr x1, [x0, #96]
str x1, [x0, #3848]
ldr x1, [x0, #104]
str x1, [x0, #3856]
ldr x1, [x0, #832]
str x1, [x0, #3864]
ldr x1, [x0, #840]
str x1, [x0, #3872]
ldr x1, [x0, #848]
str x1, [x0, #3880]
ldr x1, [x0, #856]
str x1, [x0, #3888]
ldr x1, [x0, #864]
str x1, [x0, #3896]
ldr x1, [x0, #872]
str x1, [x0, #3904]
str xzr, [x0, #3912]
movz x1, #2048, lsl #0
movk x1, #61440, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #3920]
movz x1, #2047, lsl #0
movk x1, #4096, lsl #32
str x1, [x0, #3928]
movz x1, #61440, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #3936]
movz x1, #2047, lsl #0
movk x1, #4096, lsl #32
str x1, [x0, #3944]
movz x1, #2048, lsl #0
str x1, [x0, #3952]
movz x1, #1, lsl #0
movk x1, #1, lsl #32
str x1, [x0, #3960]
mov v29.d[0], x30
bl vg_inv6_main
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1696, lsl #0
movz x2, #736, lsl #0
movz x3, #1456, lsl #0
bl vg_p384_mul_mod_p_main
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1744, lsl #0
movz x2, #1696, lsl #0
movz x3, #256, lsl #0
bl vg_p384_mul_mod_p_main
umov x30, v29.d[0]
movz x7, #0, lsl #0
ldr x1, [x0, #1600]
ldr x2, [x0, #112]
subs x16, x1, x2
ldr x1, [x0, #1608]
ldr x2, [x0, #120]
sbcs x16, x1, x2
ldr x1, [x0, #1616]
ldr x2, [x0, #128]
sbcs x16, x1, x2
ldr x1, [x0, #1624]
ldr x2, [x0, #136]
sbcs x16, x1, x2
ldr x1, [x0, #1632]
ldr x2, [x0, #144]
sbcs x16, x1, x2
ldr x1, [x0, #1640]
ldr x2, [x0, #152]
sbcs x16, x1, x2
sbc x2, x7, x7
add x4, x2, #0
movz x7, #0, lsl #0
ldr x1, [x0, #1600]
ldr x2, [x0, #1608]
orr x1, x1, x2
ldr x2, [x0, #1616]
orr x1, x1, x2
ldr x2, [x0, #1624]
orr x1, x1, x2
ldr x2, [x0, #1632]
orr x1, x1, x2
ldr x2, [x0, #1640]
orr x1, x1, x2
subs x16, x7, x1
sbc x2, x7, x7
and x2, x2, x4
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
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
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
ldr x3, [x0, #2176]
ldr x1, [x0, #1744]
and x1, x1, x3
rev x1, x1
str x1, [x20, #40]
ldr x1, [x0, #1752]
and x1, x1, x3
rev x1, x1
str x1, [x20, #32]
ldr x1, [x0, #1760]
and x1, x1, x3
rev x1, x1
str x1, [x20, #24]
ldr x1, [x0, #1768]
and x1, x1, x3
rev x1, x1
str x1, [x20, #16]
ldr x1, [x0, #1776]
and x1, x1, x3
rev x1, x1
str x1, [x20, #8]
ldr x1, [x0, #1784]
and x1, x1, x3
rev x1, x1
str x1, [x20, #0]
ldp x19, x20, [x0, #0]
ldp x21, x22, [x0, #16]
ldp x23, x24, [x0, #32]
ldp x25, x30, [x0, #48]
movz x1, #1, lsl #0
and x0, x3, x1
add x9, x30, #0
bl vg_clear_regs_main
add x30, x9, #0
add w0, w0, #0
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_setup_main, %function
vg_p384_setup_main:
ldr x5, [x3, #40]
rev x5, x5
str x5, [x0, #1552]
ldr x5, [x3, #32]
rev x5, x5
str x5, [x0, #1560]
ldr x5, [x3, #24]
rev x5, x5
str x5, [x0, #1568]
ldr x5, [x3, #16]
rev x5, x5
str x5, [x0, #1576]
ldr x5, [x3, #8]
rev x5, x5
str x5, [x0, #1584]
ldr x5, [x3, #0]
rev x5, x5
str x5, [x0, #1592]
ldr x5, [x1, #40]
rev x5, x5
str x5, [x0, #1600]
ldr x5, [x1, #32]
rev x5, x5
str x5, [x0, #1608]
ldr x5, [x1, #24]
rev x5, x5
str x5, [x0, #1616]
ldr x5, [x1, #16]
rev x5, x5
str x5, [x0, #1624]
ldr x5, [x1, #8]
rev x5, x5
str x5, [x0, #1632]
ldr x5, [x1, #0]
rev x5, x5
str x5, [x0, #1640]
ldr x5, [x2, #40]
rev x5, x5
str x5, [x0, #1648]
ldr x5, [x2, #32]
rev x5, x5
str x5, [x0, #1656]
ldr x5, [x2, #24]
rev x5, x5
str x5, [x0, #1664]
ldr x5, [x2, #16]
rev x5, x5
str x5, [x0, #1672]
ldr x5, [x2, #8]
rev x5, x5
str x5, [x0, #1680]
ldr x5, [x2, #0]
rev x5, x5
str x5, [x0, #1688]
movz x1, #65535, lsl #0
movk x1, #65535, lsl #16
str x1, [x0, #64]
str x1, [x0, #312]
str x1, [x0, #792]
movz x1, #65535, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #72]
movn x1, #1, lsl #0
str x1, [x0, #80]
movn x1, #0, lsl #48
str x1, [x0, #88]
str x1, [x0, #96]
str x1, [x0, #104]
str x1, [x0, #136]
str x1, [x0, #144]
str x1, [x0, #152]
str x1, [x0, #376]
str x1, [x0, #384]
str x1, [x0, #392]
movz x1, #10611, lsl #0
movk x1, #52421, lsl #16
movk x1, #6506, lsl #32
movk x1, #60652, lsl #48
str x1, [x0, #112]
movz x1, #42874, lsl #0
movk x1, #18608, lsl #16
movk x1, #3506, lsl #32
movk x1, #22554, lsl #48
str x1, [x0, #120]
movz x1, #11743, lsl #0
movk x1, #62519, lsl #16
movk x1, #19841, lsl #32
movk x1, #51043, lsl #48
str x1, [x0, #128]
movz x1, #0, lsl #48
str x1, [x0, #208]
str x1, [x0, #216]
str x1, [x0, #224]
str x1, [x0, #232]
str x1, [x0, #240]
str x1, [x0, #248]
str x1, [x0, #264]
str x1, [x0, #272]
str x1, [x0, #280]
str x1, [x0, #288]
str x1, [x0, #296]
str x1, [x0, #328]
str x1, [x0, #336]
str x1, [x0, #344]
str x1, [x0, #616]
str x1, [x0, #624]
str x1, [x0, #632]
str x1, [x0, #736]
str x1, [x0, #744]
str x1, [x0, #752]
str x1, [x0, #760]
str x1, [x0, #768]
str x1, [x0, #776]
str x1, [x0, #808]
str x1, [x0, #816]
str x1, [x0, #824]
str x1, [x0, #832]
str x1, [x0, #840]
str x1, [x0, #848]
str x1, [x0, #856]
str x1, [x0, #864]
str x1, [x0, #872]
movz x1, #1, lsl #0
str x1, [x0, #256]
str x1, [x0, #320]
str x1, [x0, #800]
movn x1, #65534, lsl #0
movk x1, #0, lsl #16
str x1, [x0, #304]
str x1, [x0, #784]
movz x1, #65532, lsl #0
movk x1, #65535, lsl #16
movk x1, #3, lsl #32
str x1, [x0, #352]
movz x1, #65532, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #360]
movn x1, #4, lsl #0
str x1, [x0, #368]
movz x1, #11724, lsl #0
movk x1, #40257, lsl #16
movk x1, #34929, lsl #32
movk x1, #2065, lsl #48
str x1, [x0, #400]
movz x1, #13036, lsl #0
movk x1, #31308, lsl #16
movk x1, #44504, lsl #32
movk x1, #63273, lsl #48
str x1, [x0, #408]
movz x1, #558, lsl #0
movk x1, #6432, lsl #16
movk x1, #8347, lsl #32
movk x1, #30706, lsl #48
str x1, [x0, #416]
movz x1, #35554, lsl #0
movk x1, #38035, lsl #16
movk x1, #19438, lsl #32
movk x1, #58167, lsl #48
str x1, [x0, #424]
movz x1, #8340, lsl #0
movk x1, #7938, lsl #16
movk x1, #8692, lsl #32
movk x1, #46635, lsl #48
str x1, [x0, #432]
movz x1, #49145, lsl #0
movk x1, #24655, lsl #16
movk x1, #4427, lsl #32
movk x1, #52488, lsl #48
str x1, [x0, #440]
movz x1, #46376, lsl #0
movk x1, #18880, lsl #16
movk x1, #30054, lsl #32
movk x1, #15824, lsl #48
str x1, [x0, #448]
movz x1, #52792, lsl #0
movk x1, #41174, lsl #16
movk x1, #30946, lsl #32
movk x1, #8419, lsl #48
str x1, [x0, #456]
movz x1, #19822, lsl #0
movk x1, #21531, lsl #16
movk x1, #15100, lsl #32
movk x1, #34716, lsl #48
str x1, [x0, #464]
movz x1, #3839, lsl #0
movk x1, #22947, lsl #16
movk x1, #34436, lsl #32
movk x1, #25684, lsl #48
str x1, [x0, #472]
movz x1, #56875, lsl #0
movk x1, #24910, lsl #16
movk x1, #63267, lsl #32
movk x1, #33071, lsl #48
str x1, [x0, #480]
movz x1, #5395, lsl #0
movk x1, #10654, lsl #16
movk x1, #44482, lsl #32
movk x1, #19770, lsl #48
str x1, [x0, #488]
movz x1, #42238, lsl #0
movk x1, #19203, lsl #16
movk x1, #15789, lsl #32
movk x1, #8964, lsl #48
str x1, [x0, #496]
movz x1, #43436, lsl #0
movk x1, #31668, lsl #16
movk x1, #43199, lsl #32
movk x1, #41407, lsl #48
str x1, [x0, #504]
movz x1, #45136, lsl #0
movk x1, #11907, lsl #16
movk x1, #59222, lsl #32
movk x1, #35757, lsl #48
str x1, [x0, #512]
movz x1, #65497, lsl #0
movk x1, #26868, lsl #16
movk x1, #21017, lsl #32
movk x1, #50883, lsl #48
str x1, [x0, #520]
movz x1, #43072, lsl #0
movk x1, #14697, lsl #16
movk x1, #550, lsl #32
movk x1, #56704, lsl #48
str x1, [x0, #528]
movz x1, #50665, lsl #0
movk x1, #23061, lsl #16
movk x1, #43970, lsl #32
movk x1, #11128, lsl #48
str x1, [x0, #536]
movz x1, #2473, lsl #0
movk x1, #6580, lsl #16
movk x1, #39716, lsl #32
movk x1, #11569, lsl #48
str x1, [x0, #544]
movz x1, #42009, lsl #0
movk x1, #57114, lsl #16
movk x1, #33253, lsl #32
movk x1, #65341, lsl #48
str x1, [x0, #552]
movz x1, #10567, lsl #0
movk x1, #64696, lsl #16
movk x1, #18490, lsl #32
movk x1, #48190, lsl #48
str x1, [x0, #560]
movz x1, #7365, lsl #0
movk x1, #19115, lsl #16
movk x1, #18711, lsl #32
movk x1, #54285, lsl #48
str x1, [x0, #568]
movz x1, #26773, lsl #0
movk x1, #10278, lsl #16
movk x1, #23418, lsl #32
movk x1, #16304, lsl #48
str x1, [x0, #576]
movz x1, #48929, lsl #0
movk x1, #11065, lsl #16
movk x1, #60929, lsl #32
movk x1, #3204, lsl #48
str x1, [x0, #584]
movz x1, #54925, lsl #0
movk x1, #13114, lsl #16
movk x1, #59029, lsl #32
movk x1, #4883, lsl #48
str x1, [x0, #592]
movz x1, #22661, lsl #0
movk x1, #46927, lsl #16
movk x1, #62029, lsl #32
movk x1, #42981, lsl #48
str x1, [x0, #600]
movz x1, #53792, lsl #0
movk x1, #3016, lsl #16
movk x1, #45694, lsl #32
movk x1, #14492, lsl #48
str x1, [x0, #608]
movn x1, #0, lsl #48
str x1, [x0, #2176]
ret
.p2align 6
.type vg_p384_check_point_main, %function
vg_p384_check_point_main:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
movz x7, #0, lsl #0
ldr x1, [x0, #1648]
ldr x2, [x0, #64]
subs x16, x1, x2
ldr x1, [x0, #1656]
ldr x2, [x0, #72]
sbcs x16, x1, x2
ldr x1, [x0, #1664]
ldr x2, [x0, #80]
sbcs x16, x1, x2
ldr x1, [x0, #1672]
ldr x2, [x0, #88]
sbcs x16, x1, x2
ldr x1, [x0, #1680]
ldr x2, [x0, #96]
sbcs x16, x1, x2
ldr x1, [x0, #1688]
ldr x2, [x0, #104]
sbcs x16, x1, x2
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
movz x7, #0, lsl #0
ldr x1, [x0, #1792]
ldr x2, [x0, #64]
subs x16, x1, x2
ldr x1, [x0, #1800]
ldr x2, [x0, #72]
sbcs x16, x1, x2
ldr x1, [x0, #1808]
ldr x2, [x0, #80]
sbcs x16, x1, x2
ldr x1, [x0, #1816]
ldr x2, [x0, #88]
sbcs x16, x1, x2
ldr x1, [x0, #1824]
ldr x2, [x0, #96]
sbcs x16, x1, x2
ldr x1, [x0, #1832]
ldr x2, [x0, #104]
sbcs x16, x1, x2
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
mov v29.d[0], x30
movz x1, #1696, lsl #0
movz x2, #1648, lsl #0
movz x3, #1936, lsl #0
bl vg_p384_mul_mod_p_main
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1744, lsl #0
movz x2, #1792, lsl #0
movz x3, #1936, lsl #0
bl vg_p384_mul_mod_p_main
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1840, lsl #0
movz x2, #1744, lsl #0
movz x3, #1744, lsl #0
bl vg_p384_sqr_mod_p_main
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2032, lsl #0
movz x2, #1696, lsl #0
movz x3, #1696, lsl #0
bl vg_p384_sqr_mod_p_main
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2080, lsl #0
movz x2, #2032, lsl #0
movz x3, #1696, lsl #0
bl vg_p384_mul_mod_p_main
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2032, lsl #0
movz x2, #352, lsl #0
movz x3, #1696, lsl #0
bl vg_p384_mul_mod_p_main
umov x30, v29.d[0]
movz x7, #0, lsl #0
ldr x8, [x0, #2080]
ldr x9, [x0, #2088]
ldr x10, [x0, #2096]
ldr x11, [x0, #2104]
ldr x12, [x0, #2112]
ldr x13, [x0, #2120]
ldr x2, [x0, #2032]
adds x8, x8, x2
ldr x2, [x0, #2040]
adcs x9, x9, x2
ldr x2, [x0, #2048]
adcs x10, x10, x2
ldr x2, [x0, #2056]
adcs x11, x11, x2
ldr x2, [x0, #2064]
adcs x12, x12, x2
ldr x2, [x0, #2072]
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
str x8, [x0, #1888]
str x9, [x0, #1896]
str x10, [x0, #1904]
str x11, [x0, #1912]
str x12, [x0, #1920]
str x13, [x0, #1928]
movz x7, #0, lsl #0
ldr x8, [x0, #1888]
ldr x9, [x0, #1896]
ldr x10, [x0, #1904]
ldr x11, [x0, #1912]
ldr x12, [x0, #1920]
ldr x13, [x0, #1928]
ldr x2, [x0, #1984]
adds x8, x8, x2
ldr x2, [x0, #1992]
adcs x9, x9, x2
ldr x2, [x0, #2000]
adcs x10, x10, x2
ldr x2, [x0, #2008]
adcs x11, x11, x2
ldr x2, [x0, #2016]
adcs x12, x12, x2
ldr x2, [x0, #2024]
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
str x8, [x0, #2080]
str x9, [x0, #2088]
str x10, [x0, #2096]
str x11, [x0, #2104]
str x12, [x0, #2112]
str x13, [x0, #2120]
movz x7, #0, lsl #0
ldr x8, [x0, #1840]
ldr x9, [x0, #1848]
ldr x10, [x0, #1856]
ldr x11, [x0, #1864]
ldr x12, [x0, #1872]
ldr x13, [x0, #1880]
ldr x2, [x0, #2080]
subs x8, x8, x2
ldr x2, [x0, #2088]
sbcs x9, x9, x2
ldr x2, [x0, #2096]
sbcs x10, x10, x2
ldr x2, [x0, #2104]
sbcs x11, x11, x2
ldr x2, [x0, #2112]
sbcs x12, x12, x2
ldr x2, [x0, #2120]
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
str x8, [x0, #2032]
str x9, [x0, #2040]
str x10, [x0, #2048]
str x11, [x0, #2056]
str x12, [x0, #2064]
str x13, [x0, #2072]
movz x7, #0, lsl #0
ldr x1, [x0, #2032]
ldr x2, [x0, #2040]
orr x1, x1, x2
ldr x2, [x0, #2048]
orr x1, x1, x2
ldr x2, [x0, #2056]
orr x1, x1, x2
ldr x2, [x0, #2064]
orr x1, x1, x2
ldr x2, [x0, #2072]
orr x1, x1, x2
movz x5, #1, lsl #0
subs x16, x1, x5
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
ldr x3, [x0, #2176]
ldr x1, [x0, #448]
ldr x2, [x0, #1696]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1888]
ldr x1, [x0, #456]
ldr x2, [x0, #1704]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1896]
ldr x1, [x0, #464]
ldr x2, [x0, #1712]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1904]
ldr x1, [x0, #472]
ldr x2, [x0, #1720]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1912]
ldr x1, [x0, #480]
ldr x2, [x0, #1728]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1920]
ldr x1, [x0, #488]
ldr x2, [x0, #1736]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1928]
ldr x1, [x0, #496]
ldr x2, [x0, #1744]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2128]
ldr x1, [x0, #504]
ldr x2, [x0, #1752]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2136]
ldr x1, [x0, #512]
ldr x2, [x0, #1760]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2144]
ldr x1, [x0, #520]
ldr x2, [x0, #1768]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2152]
ldr x1, [x0, #528]
ldr x2, [x0, #1776]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2160]
ldr x1, [x0, #536]
ldr x2, [x0, #1784]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2168]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_mul_mod_p_main, %function
vg_p384_mul_mod_p_main:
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
mov v19.d[1], x19
add x19, x0, x1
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
str x8, [x19, #0]
str x9, [x19, #8]
str x10, [x19, #16]
str x22, [x19, #24]
str x11, [x19, #32]
str x12, [x19, #40]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x19, v19.d[1]
ret
.p2align 6
.type vg_p384_sqr_mod_p_main, %function
vg_p384_sqr_mod_p_main:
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
mov v19.d[1], x19
add x19, x0, x1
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
str x8, [x19, #0]
str x9, [x19, #8]
str x10, [x19, #16]
str x22, [x19, #24]
str x11, [x19, #32]
str x12, [x19, #40]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x19, v19.d[1]
ret
.p2align 6
.type vg_p384_table_head_main, %function
vg_p384_table_head_main:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v31.d[0], x30
add x26, x0, #624
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #96
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #624
bl vg_p384_plain_mul_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #624
bl vg_p384_plain_mul_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #624
bl vg_p384_plain_mul_main
add x26, x0, #1536
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #624
bl vg_p384_plain_mul_main
bl vg_p384_plain_double_main
add x26, x0, #1536
mov v22.d[0], x26
add x26, x0, #1536
add x27, x0, #192
bl vg_p384_plain_mul_main
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #192
bl vg_p384_plain_mul_neg_main
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1536
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1536
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1584
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #1632
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1632
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #1680
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #816
bl vg_p384_plain_mul_main
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1632
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1632
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1680
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #1728
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1728
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #1776
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #864
bl vg_p384_plain_mul_main
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1728
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #912
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1728
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1776
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #1824
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1824
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #1872
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #912
bl vg_p384_plain_mul_main
add x26, x0, #960
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1824
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #960
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1824
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1872
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #1920
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1920
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #1968
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #960
bl vg_p384_plain_mul_main
add x26, x0, #1008
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1920
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1008
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1920
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1968
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2016
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2016
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #2064
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1008
bl vg_p384_plain_mul_main
add x26, x0, #1056
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2016
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1056
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2016
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2064
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2112
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2112
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #2160
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1056
bl vg_p384_plain_mul_main
add x26, x0, #1104
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2112
bl vg_p384_plain_sub_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1104
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2112
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2160
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_main
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2208
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2208
bl vg_p384_plain_sub_main
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_main
add x26, x0, #2256
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_main
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1104
bl vg_p384_plain_mul_main
umov x30, v31.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_plain_mul_main, %function
vg_p384_plain_mul_main:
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
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_double_main, %function
vg_p384_plain_double_main:
mov v22.d[1], x19
ldr x1, [x0, #96]
ldr x2, [x0, #104]
ldr x3, [x0, #112]
ldr x4, [x0, #120]
ldr x5, [x0, #128]
ldr x6, [x0, #136]
movz x7, #0, lsl #0
mul x8, x1, x3
mul x9, x1, x4
mul x10, x1, x5
mul x11, x1, x6
umulh x12, x1, x2
adds x12, x8, x12
umulh x8, x1, x3
adcs x9, x9, x8
umulh x8, x1, x4
adcs x10, x10, x8
umulh x8, x1, x5
adcs x11, x11, x8
umulh x8, x1, x6
adc x8, x8, x7
mul x13, x2, x3
adds x9, x9, x13
mul x13, x2, x4
adcs x13, x10, x13
mul x10, x2, x5
adcs x11, x11, x10
mul x10, x2, x6
adcs x8, x8, x10
adc x10, x7, x7
umulh x14, x2, x3
adds x14, x13, x14
umulh x13, x2, x4
adcs x11, x11, x13
umulh x13, x2, x5
adcs x8, x8, x13
umulh x13, x2, x6
adc x10, x10, x13
mul x13, x3, x4
adds x13, x11, x13
mul x11, x3, x5
adcs x11, x8, x11
mul x8, x3, x6
adcs x10, x10, x8
adc x8, x7, x7
umulh x15, x3, x4
adds x15, x11, x15
umulh x11, x3, x5
adcs x11, x10, x11
umulh x10, x3, x6
adc x10, x8, x10
mul x8, x4, x5
adds x8, x11, x8
mul x11, x4, x6
adcs x10, x10, x11
adc x11, x7, x7
umulh x16, x4, x5
adds x16, x10, x16
umulh x10, x4, x6
adc x10, x11, x10
mul x11, x5, x6
adds x10, x10, x11
umulh x11, x5, x6
adc x11, x11, x7
mul x17, x1, x2
adds x17, x17, x17
adcs x12, x12, x12
adcs x9, x9, x9
adcs x14, x14, x14
adcs x13, x13, x13
adcs x15, x15, x15
adcs x8, x8, x8
adcs x16, x16, x16
adcs x10, x10, x10
adcs x11, x11, x11
adc x20, x7, x7
umulh x21, x1, x1
adds x21, x17, x21
mul x17, x2, x2
adcs x17, x12, x17
umulh x12, x2, x2
adcs x12, x9, x12
mul x9, x3, x3
adcs x9, x14, x9
umulh x14, x3, x3
adcs x14, x13, x14
mul x13, x4, x4
adcs x15, x15, x13
umulh x13, x4, x4
adcs x8, x8, x13
mul x13, x5, x5
adcs x16, x16, x13
umulh x13, x5, x5
adcs x10, x10, x13
mul x13, x6, x6
adcs x13, x11, x13
umulh x11, x6, x6
adc x11, x20, x11
mul x20, x1, x1
extr x22, x7, x11, #32
extr x23, x11, x13, #32
extr x24, x13, x10, #32
extr x25, x10, x16, #32
extr x26, x16, x8, #32
extr x27, x8, x15, #32
adds x20, x20, x15
adcs x21, x21, x8
adcs x17, x17, x16
adcs x12, x12, x10
adcs x9, x9, x13
adcs x14, x14, x11
adc x19, x7, x7
adds x1, x27, x15
adcs x8, x26, x8
adcs x16, x25, x16
adcs x10, x24, x10
adcs x13, x23, x13
adcs x11, x22, x11
adc x6, x7, x7
lsl x15, x15, #32
adds x21, x21, x15
adcs x1, x17, x1
adcs x8, x12, x8
adcs x9, x9, x16
adcs x10, x14, x10
adcs x13, x19, x13
adcs x11, x11, x7
adcs x6, x6, x7
subs x15, x20, x15
sbcs x21, x21, x27
sbcs x1, x1, x26
sbcs x8, x8, x25
sbcs x24, x9, x24
sbcs x23, x10, x23
sbcs x13, x13, x22
sbcs x11, x11, x7
sbcs x6, x6, x7
extr x22, x6, x11, #32
extr x10, x11, x13, #32
lsl x9, x13, #32
adds x25, x11, x9
adcs x26, x13, x10
adcs x11, x11, x22
adcs x27, x6, x7
sub x22, x22, x6
subs x9, x13, x9
sbcs x25, x25, x10
sbcs x26, x26, x22
sbcs x11, x11, x7
sbcs x27, x27, x7
adds x15, x15, x9
adcs x25, x21, x25
adcs x1, x1, x26
adcs x11, x8, x11
adcs x24, x24, x27
adcs x23, x23, x7
adc x27, x7, x7
movn x8, #0, lsl #0
lsr x26, x8, #32
lsl x21, x8, #32
add x9, x8, x8
subs x26, x15, x26
sbcs x21, x25, x21
sbcs x9, x1, x9
sbcs x22, x11, x8
sbcs x10, x24, x8
sbcs x8, x23, x8
sbcs x7, x27, x7
csel x15, x26, x15, hs
csel x21, x21, x25, hs
csel x1, x9, x1, hs
csel x22, x22, x11, hs
csel x10, x10, x24, hs
csel x8, x8, x23, hs
ldr x23, [x0, #0]
ldr x24, [x0, #8]
ldr x11, [x0, #16]
ldr x9, [x0, #24]
ldr x25, [x0, #32]
ldr x26, [x0, #40]
movz x7, #0, lsl #0
adds x27, x23, x15
adcs x13, x24, x21
adcs x6, x11, x1
adcs x20, x9, x22
adcs x19, x25, x10
adcs x14, x26, x8
adc x16, x7, x7
movn x12, #0, lsl #0
lsr x17, x12, #32
lsl x5, x12, #32
add x4, x12, x12
subs x17, x27, x17
sbcs x5, x13, x5
sbcs x4, x6, x4
sbcs x3, x20, x12
sbcs x2, x19, x12
sbcs x12, x14, x12
sbcs x16, x16, x7
csel x17, x17, x27, hs
csel x13, x5, x13, hs
csel x4, x4, x6, hs
csel x3, x3, x20, hs
csel x19, x2, x19, hs
csel x12, x12, x14, hs
movz x14, #0, lsl #0
subs x15, x23, x15
sbcs x21, x24, x21
sbcs x1, x11, x1
sbcs x22, x9, x22
sbcs x10, x25, x10
sbcs x8, x26, x8
sbc x14, x14, x14
lsr x2, x14, #32
lsl x20, x14, #32
add x6, x14, x14
adds x15, x15, x2
adcs x20, x21, x20
adcs x1, x1, x6
adcs x22, x22, x14
adcs x10, x10, x14
adcs x14, x8, x14
ldr x8, [x0, #48]
ldr x6, [x0, #56]
ldr x21, [x0, #64]
ldr x2, [x0, #72]
ldr x5, [x0, #80]
ldr x27, [x0, #88]
movz x16, #0, lsl #0
mul x7, x8, x21
mul x26, x8, x2
mul x25, x8, x5
mul x9, x8, x27
umulh x11, x8, x6
adds x11, x7, x11
umulh x7, x8, x21
adcs x7, x26, x7
umulh x26, x8, x2
adcs x25, x25, x26
umulh x26, x8, x5
adcs x26, x9, x26
umulh x9, x8, x27
adc x9, x9, x16
mul x24, x6, x21
adds x24, x7, x24
mul x7, x6, x2
adcs x7, x25, x7
mul x25, x6, x5
adcs x25, x26, x25
mul x26, x6, x27
adcs x26, x9, x26
adc x9, x16, x16
umulh x23, x6, x21
adds x23, x7, x23
umulh x7, x6, x2
adcs x7, x25, x7
umulh x25, x6, x5
adcs x25, x26, x25
umulh x26, x6, x27
adc x9, x9, x26
mul x26, x21, x2
adds x26, x7, x26
mul x7, x21, x5
adcs x25, x25, x7
mul x7, x21, x27
adcs x7, x9, x7
adc x9, x16, x16
str x14, [x0, #144]
umulh x14, x21, x2
adds x14, x25, x14
umulh x25, x21, x5
adcs x7, x7, x25
umulh x25, x21, x27
adc x9, x9, x25
mul x25, x2, x5
adds x7, x7, x25
mul x25, x2, x27
adcs x25, x9, x25
adc x9, x16, x16
str x10, [x0, #152]
umulh x10, x2, x5
adds x25, x25, x10
umulh x10, x2, x27
adc x10, x9, x10
mul x9, x5, x27
adds x10, x10, x9
umulh x9, x5, x27
adc x9, x9, x16
str x22, [x0, #160]
mul x22, x8, x6
adds x22, x22, x22
adcs x11, x11, x11
adcs x24, x24, x24
adcs x23, x23, x23
adcs x26, x26, x26
adcs x14, x14, x14
adcs x7, x7, x7
adcs x25, x25, x25
adcs x10, x10, x10
adcs x9, x9, x9
str x1, [x0, #168]
adc x1, x16, x16
str x20, [x0, #176]
umulh x20, x8, x8
adds x20, x22, x20
mul x22, x6, x6
adcs x11, x11, x22
umulh x22, x6, x6
adcs x22, x24, x22
mul x24, x21, x21
adcs x24, x23, x24
umulh x23, x21, x21
adcs x23, x26, x23
mul x26, x2, x2
adcs x26, x14, x26
umulh x14, x2, x2
adcs x7, x7, x14
mul x14, x5, x5
adcs x25, x25, x14
umulh x14, x5, x5
adcs x14, x10, x14
mul x10, x27, x27
adcs x9, x9, x10
umulh x10, x27, x27
adc x1, x1, x10
mul x10, x8, x8
extr x27, x16, x1, #32
extr x5, x1, x9, #32
extr x2, x9, x14, #32
extr x21, x14, x25, #32
extr x6, x25, x7, #32
extr x8, x7, x26, #32
adds x10, x10, x26
adcs x20, x20, x7
adcs x11, x11, x25
adcs x22, x22, x14
adcs x24, x24, x9
adcs x23, x23, x1
str x17, [x0, #184]
adc x17, x16, x16
str x12, [x0, #240]
adds x12, x8, x26
adcs x7, x6, x7
adcs x25, x21, x25
adcs x14, x2, x14
adcs x9, x5, x9
adcs x1, x27, x1
str x19, [x0, #248]
adc x19, x16, x16
lsl x26, x26, #32
adds x20, x20, x26
adcs x11, x11, x12
adcs x22, x22, x7
adcs x24, x24, x25
adcs x23, x23, x14
adcs x9, x17, x9
adcs x1, x1, x16
adcs x19, x19, x16
subs x10, x10, x26
sbcs x8, x20, x8
sbcs x11, x11, x6
sbcs x22, x22, x21
sbcs x24, x24, x2
sbcs x23, x23, x5
sbcs x9, x9, x27
sbcs x1, x1, x16
sbcs x19, x19, x16
extr x27, x19, x1, #32
extr x5, x1, x9, #32
lsl x2, x9, #32
adds x21, x1, x2
adcs x6, x9, x5
adcs x1, x1, x27
adcs x20, x19, x16
sub x27, x27, x19
subs x2, x9, x2
sbcs x5, x21, x5
sbcs x6, x6, x27
sbcs x1, x1, x16
sbcs x20, x20, x16
adds x10, x10, x2
adcs x8, x8, x5
adcs x6, x11, x6
adcs x22, x22, x1
adcs x24, x24, x20
adcs x23, x23, x16
adc x20, x16, x16
movn x1, #0, lsl #0
lsr x11, x1, #32
lsl x5, x1, #32
add x2, x1, x1
subs x11, x10, x11
sbcs x5, x8, x5
sbcs x2, x6, x2
sbcs x27, x22, x1
sbcs x21, x24, x1
sbcs x1, x23, x1
sbcs x16, x20, x16
csel x11, x11, x10, hs
csel x8, x5, x8, hs
csel x2, x2, x6, hs
csel x27, x27, x22, hs
csel x24, x21, x24, hs
csel x23, x1, x23, hs
str x11, [x0, #192]
str x8, [x0, #200]
str x2, [x0, #208]
str x27, [x0, #216]
str x24, [x0, #224]
str x23, [x0, #232]
movz x1, #0, lsl #0
mul x21, x15, x13
mul x22, x15, x4
mul x6, x15, x3
ldr x5, [x0, #248]
mul x10, x15, x5
ldr x16, [x0, #240]
mul x20, x15, x16
ldr x9, [x0, #184]
umulh x19, x15, x9
adds x21, x21, x19
umulh x19, x15, x13
adcs x22, x22, x19
umulh x19, x15, x4
adcs x6, x6, x19
umulh x19, x15, x3
adcs x10, x10, x19
umulh x19, x15, x5
adcs x20, x20, x19
umulh x19, x15, x16
adc x19, x19, x1
ldr x26, [x0, #176]
mul x17, x26, x9
adds x21, x21, x17
mul x17, x26, x13
adcs x17, x22, x17
mul x22, x26, x4
adcs x6, x6, x22
mul x22, x26, x3
adcs x10, x10, x22
mul x22, x26, x5
adcs x22, x20, x22
mul x20, x26, x16
adcs x19, x19, x20
adc x20, x1, x1
umulh x14, x26, x9
adds x14, x17, x14
umulh x17, x26, x13
adcs x17, x6, x17
umulh x6, x26, x4
adcs x10, x10, x6
umulh x6, x26, x3
adcs x6, x22, x6
umulh x22, x26, x5
adcs x22, x19, x22
umulh x26, x26, x16
adc x26, x20, x26
ldr x20, [x0, #168]
mul x19, x20, x9
adds x19, x14, x19
mul x14, x20, x13
adcs x14, x17, x14
mul x17, x20, x4
adcs x10, x10, x17
mul x17, x20, x3
adcs x17, x6, x17
mul x6, x20, x5
adcs x6, x22, x6
mul x22, x20, x16
adcs x26, x26, x22
adc x22, x1, x1
umulh x25, x20, x9
adds x14, x14, x25
umulh x25, x20, x13
adcs x25, x10, x25
umulh x10, x20, x4
adcs x17, x17, x10
umulh x10, x20, x3
adcs x6, x6, x10
umulh x10, x20, x5
adcs x26, x26, x10
umulh x20, x20, x16
adc x22, x22, x20
ldr x20, [x0, #160]
mul x10, x20, x9
adds x14, x14, x10
mul x10, x20, x13
adcs x25, x25, x10
mul x10, x20, x4
adcs x10, x17, x10
mul x17, x20, x3
adcs x17, x6, x17
mul x6, x20, x5
adcs x26, x26, x6
mul x6, x20, x16
adcs x22, x22, x6
adc x6, x1, x1
umulh x7, x20, x9
adds x25, x25, x7
umulh x7, x20, x13
adcs x7, x10, x7
umulh x10, x20, x4
adcs x10, x17, x10
umulh x17, x20, x3
adcs x17, x26, x17
umulh x26, x20, x5
adcs x26, x22, x26
umulh x20, x20, x16
adc x20, x6, x20
ldr x6, [x0, #152]
mul x22, x6, x9
adds x25, x25, x22
mul x22, x6, x13
adcs x7, x7, x22
mul x22, x6, x4
adcs x10, x10, x22
mul x22, x6, x3
adcs x22, x17, x22
mul x17, x6, x5
adcs x26, x26, x17
mul x17, x6, x16
adcs x17, x20, x17
adc x20, x1, x1
umulh x12, x6, x9
adds x12, x7, x12
umulh x7, x6, x13
adcs x7, x10, x7
umulh x10, x6, x4
adcs x10, x22, x10
umulh x22, x6, x3
adcs x22, x26, x22
umulh x26, x6, x5
adcs x17, x17, x26
umulh x6, x6, x16
adc x20, x20, x6
ldr x6, [x0, #144]
mul x26, x6, x9
adds x12, x12, x26
mul x26, x6, x13
adcs x26, x7, x26
mul x7, x6, x4
adcs x7, x10, x7
mul x10, x6, x3
adcs x10, x22, x10
mul x22, x6, x5
adcs x17, x17, x22
mul x22, x6, x16
adcs x22, x20, x22
adc x20, x1, x1
str x12, [x0, #152]
umulh x12, x6, x9
adds x12, x26, x12
umulh x13, x6, x13
adcs x13, x7, x13
umulh x4, x6, x4
adcs x10, x10, x4
umulh x3, x6, x3
adcs x17, x17, x3
umulh x5, x6, x5
adcs x5, x22, x5
umulh x16, x6, x16
adc x16, x20, x16
movz x20, #0, lsl #0
ldr x6, [x0, #0]
mul x22, x6, x8
mul x3, x6, x2
mul x4, x6, x27
mul x7, x6, x24
mul x26, x6, x23
str x25, [x0, #144]
umulh x25, x6, x11
adds x22, x22, x25
umulh x25, x6, x8
adcs x3, x3, x25
umulh x25, x6, x2
adcs x4, x4, x25
umulh x25, x6, x27
adcs x7, x7, x25
umulh x25, x6, x24
adcs x25, x26, x25
umulh x26, x6, x23
adc x26, x26, x20
mul x15, x15, x9
extr x9, x1, x16, #32
extr x6, x16, x5, #32
extr x20, x5, x17, #32
str x26, [x0, #160]
extr x26, x17, x10, #32
str x23, [x0, #168]
extr x23, x10, x13, #32
str x25, [x0, #176]
extr x25, x13, x12, #32
adds x15, x15, x12
adcs x21, x21, x13
adcs x19, x19, x10
adcs x14, x14, x17
str x15, [x0, #184]
ldr x15, [x0, #144]
adcs x15, x15, x5
str x24, [x0, #144]
ldr x24, [x0, #152]
adcs x24, x24, x16
str x7, [x0, #152]
adc x7, x1, x1
str x27, [x0, #240]
adds x27, x25, x12
adcs x13, x23, x13
adcs x10, x26, x10
adcs x17, x20, x17
adcs x5, x6, x5
adcs x16, x9, x16
str x9, [x0, #248]
adc x9, x1, x1
lsl x12, x12, #32
str x6, [x0, #256]
ldr x6, [x0, #8]
str x20, [x0, #264]
mul x20, x6, x11
adds x21, x21, x12
adcs x27, x19, x27
adcs x14, x14, x13
adcs x15, x15, x10
adcs x24, x24, x17
adcs x5, x7, x5
adcs x16, x16, x1
adcs x9, x9, x1
adds x20, x22, x20
mul x22, x6, x8
adcs x3, x3, x22
mul x22, x6, x2
adcs x4, x4, x22
ldr x22, [x0, #240]
mul x7, x6, x22
ldr x17, [x0, #152]
adcs x7, x17, x7
ldr x17, [x0, #144]
mul x10, x6, x17
ldr x13, [x0, #176]
adcs x13, x13, x10
ldr x10, [x0, #168]
mul x19, x6, x10
str x20, [x0, #152]
ldr x20, [x0, #160]
adcs x20, x20, x19
movz x19, #0, lsl #0
str x10, [x0, #168]
adc x10, x19, x19
ldr x19, [x0, #184]
subs x12, x19, x12
sbcs x25, x21, x25
sbcs x23, x27, x23
sbcs x14, x14, x26
ldr x26, [x0, #264]
sbcs x26, x15, x26
ldr x15, [x0, #256]
sbcs x24, x24, x15
ldr x15, [x0, #248]
sbcs x15, x5, x15
sbcs x16, x16, x1
sbcs x9, x9, x1
umulh x5, x6, x11
adds x5, x3, x5
umulh x3, x6, x8
adcs x4, x4, x3
umulh x3, x6, x2
adcs x7, x7, x3
umulh x3, x6, x22
adcs x13, x13, x3
umulh x3, x6, x17
adcs x20, x20, x3
ldr x3, [x0, #168]
umulh x6, x6, x3
adc x6, x10, x6
extr x10, x9, x16, #32
extr x27, x16, x15, #32
lsl x21, x15, #32
adds x19, x16, x21
str x24, [x0, #160]
adcs x24, x15, x27
adcs x16, x16, x10
str x26, [x0, #176]
adcs x26, x9, x1
sub x9, x10, x9
subs x15, x15, x21
sbcs x19, x19, x27
sbcs x24, x24, x9
sbcs x16, x16, x1
sbcs x26, x26, x1
ldr x9, [x0, #16]
mul x27, x9, x11
adds x5, x5, x27
mul x27, x9, x8
adcs x4, x4, x27
mul x27, x9, x2
adcs x7, x7, x27
mul x27, x9, x22
adcs x27, x13, x27
mul x13, x9, x17
adcs x20, x20, x13
mul x13, x9, x3
adcs x13, x6, x13
movz x6, #0, lsl #0
adc x21, x6, x6
adds x12, x12, x15
adcs x19, x25, x19
adcs x24, x23, x24
adcs x14, x14, x16
ldr x16, [x0, #176]
adcs x16, x16, x26
ldr x26, [x0, #160]
adcs x26, x26, x1
adc x23, x1, x1
movz x25, #1, lsl #0
and x25, x12, x25
umulh x15, x9, x11
sub x25, x1, x25
adds x4, x4, x15
umulh x15, x9, x8
adcs x7, x7, x15
umulh x15, x9, x2
adcs x27, x27, x15
umulh x15, x9, x22
adcs x20, x20, x15
umulh x15, x9, x17
adcs x13, x13, x15
umulh x9, x9, x3
adc x21, x21, x9
lsr x9, x25, #32
lsl x15, x25, #32
add x10, x25, x25
adds x9, x12, x9
adcs x15, x19, x15
adcs x10, x24, x10
str x5, [x0, #160]
adcs x5, x14, x25
adcs x6, x16, x25
adcs x25, x26, x25
str x21, [x0, #176]
adc x21, x23, x1
extr x9, x15, x9, #1
extr x15, x10, x15, #1
extr x10, x5, x10, #1
extr x5, x6, x5, #1
extr x6, x25, x6, #1
extr x25, x21, x25, #1
lsr x21, x21, #1
adds x9, x12, x9
adcs x19, x19, x15
adcs x10, x24, x10
adcs x5, x14, x5
adcs x16, x16, x6
adcs x26, x26, x25
adc x23, x23, x21
ldr x21, [x0, #24]
mul x25, x21, x11
adds x25, x4, x25
mul x4, x21, x8
adcs x7, x7, x4
mul x4, x21, x2
adcs x27, x27, x4
mul x4, x21, x22
adcs x4, x20, x4
mul x20, x21, x17
adcs x13, x13, x20
mul x20, x21, x3
ldr x6, [x0, #176]
adcs x6, x6, x20
movz x20, #0, lsl #0
adc x14, x20, x20
lsl x24, x23, #32
sub x15, x24, x23
subs x15, x1, x15
sbc x24, x24, x1
adds x15, x9, x15
adcs x19, x19, x24
adcs x23, x10, x23
adcs x5, x5, x1
adcs x16, x16, x1
adcs x26, x26, x1
adc x10, x1, x1
umulh x24, x21, x11
adds x7, x7, x24
umulh x24, x21, x8
adcs x24, x27, x24
umulh x27, x21, x2
adcs x4, x4, x27
umulh x27, x21, x22
adcs x13, x13, x27
umulh x27, x21, x17
adcs x6, x6, x27
umulh x21, x21, x3
adc x21, x14, x21
movn x14, #0, lsl #0
lsr x27, x14, #32
lsl x9, x14, #32
add x12, x14, x14
subs x27, x15, x27
sbcs x9, x19, x9
sbcs x12, x23, x12
str x25, [x0, #176]
sbcs x25, x5, x14
sbcs x20, x16, x14
sbcs x14, x26, x14
sbcs x1, x10, x1
csel x15, x27, x15, hs
csel x9, x9, x19, hs
csel x12, x12, x23, hs
csel x5, x25, x5, hs
csel x20, x20, x16, hs
csel x14, x14, x26, hs
ldr x26, [x0, #32]
mul x16, x26, x11
adds x16, x7, x16
mul x7, x26, x8
adcs x7, x24, x7
mul x24, x26, x2
adcs x4, x4, x24
mul x24, x26, x22
adcs x13, x13, x24
mul x24, x26, x17
adcs x24, x6, x24
mul x6, x26, x3
adcs x6, x21, x6
movz x21, #0, lsl #0
adc x25, x21, x21
movz x23, #0, lsl #0
mul x19, x15, x12
mul x27, x15, x5
mul x1, x15, x20
mul x10, x15, x14
str x16, [x0, #184]
umulh x16, x15, x9
adds x16, x19, x16
umulh x19, x15, x12
adcs x27, x27, x19
umulh x19, x15, x5
adcs x1, x1, x19
umulh x19, x15, x20
adcs x19, x10, x19
umulh x10, x15, x14
adc x10, x10, x23
str x16, [x0, #248]
umulh x16, x26, x11
adds x16, x7, x16
umulh x7, x26, x8
adcs x4, x4, x7
umulh x7, x26, x2
adcs x7, x13, x7
umulh x13, x26, x22
adcs x24, x24, x13
umulh x13, x26, x17
adcs x6, x6, x13
umulh x26, x26, x3
adc x25, x25, x26
mul x26, x9, x12
adds x27, x27, x26
mul x26, x9, x5
adcs x1, x1, x26
mul x26, x9, x20
adcs x26, x19, x26
mul x19, x9, x14
adcs x10, x10, x19
adc x19, x23, x23
ldr x13, [x0, #40]
str x27, [x0, #256]
mul x27, x13, x11
adds x16, x16, x27
mul x27, x13, x8
adcs x27, x4, x27
mul x4, x13, x2
adcs x4, x7, x4
mul x7, x13, x22
adcs x7, x24, x7
mul x24, x13, x17
adcs x24, x6, x24
mul x6, x13, x3
adcs x6, x25, x6
adc x25, x21, x21
str x15, [x0, #264]
umulh x15, x9, x12
adds x1, x1, x15
umulh x15, x9, x5
adcs x26, x26, x15
umulh x15, x9, x20
adcs x10, x10, x15
umulh x15, x9, x14
adc x15, x19, x15
mul x19, x12, x5
adds x19, x26, x19
mul x26, x12, x20
adcs x26, x10, x26
mul x10, x12, x14
adcs x10, x15, x10
adc x15, x23, x23
str x19, [x0, #272]
umulh x19, x13, x11
adds x19, x27, x19
umulh x27, x13, x8
adcs x27, x4, x27
umulh x4, x13, x2
adcs x4, x7, x4
umulh x7, x13, x22
adcs x7, x24, x7
umulh x24, x13, x17
adcs x24, x6, x24
umulh x13, x13, x3
adc x13, x25, x13
umulh x25, x12, x5
adds x26, x26, x25
umulh x25, x12, x20
adcs x10, x10, x25
umulh x25, x12, x14
adc x15, x15, x25
mul x25, x5, x20
adds x10, x10, x25
mul x25, x5, x14
adcs x15, x15, x25
adc x25, x23, x23
umulh x6, x5, x20
str x8, [x0, #280]
ldr x8, [x0, #0]
mul x8, x8, x11
str x3, [x0, #168]
extr x3, x21, x13, #32
str x17, [x0, #144]
extr x17, x13, x24, #32
str x22, [x0, #240]
extr x22, x24, x7, #32
str x2, [x0, #288]
extr x2, x7, x4, #32
str x11, [x0, #296]
extr x11, x4, x27, #32
str x12, [x0, #304]
extr x12, x27, x19, #32
adds x15, x15, x6
umulh x6, x5, x14
adc x25, x25, x6
adds x8, x8, x19
ldr x6, [x0, #152]
adcs x6, x6, x27
str x5, [x0, #152]
ldr x5, [x0, #160]
adcs x5, x5, x4
str x8, [x0, #160]
ldr x8, [x0, #176]
adcs x8, x8, x7
str x8, [x0, #176]
ldr x8, [x0, #184]
adcs x8, x8, x24
adcs x16, x16, x13
str x16, [x0, #184]
adc x16, x21, x21
str x16, [x0, #312]
adds x16, x12, x19
adcs x27, x11, x27
adcs x4, x2, x4
adcs x7, x22, x7
adcs x24, x17, x24
adcs x13, x3, x13
str x3, [x0, #320]
adc x3, x21, x21
str x17, [x0, #328]
mul x17, x20, x14
adds x25, x25, x17
umulh x17, x20, x14
adc x17, x17, x23
str x14, [x0, #336]
ldr x14, [x0, #264]
str x20, [x0, #344]
mul x20, x14, x9
adds x20, x20, x20
str x9, [x0, #352]
ldr x9, [x0, #248]
adcs x9, x9, x9
str x9, [x0, #248]
ldr x9, [x0, #256]
adcs x9, x9, x9
adcs x1, x1, x1
str x1, [x0, #256]
ldr x1, [x0, #272]
adcs x1, x1, x1
adcs x26, x26, x26
adcs x10, x10, x10
adcs x15, x15, x15
adcs x25, x25, x25
adcs x17, x17, x17
str x17, [x0, #272]
adc x17, x23, x23
lsl x19, x19, #32
adds x6, x6, x19
adcs x5, x5, x16
ldr x16, [x0, #176]
adcs x27, x16, x27
adcs x4, x8, x4
ldr x8, [x0, #184]
adcs x8, x8, x7
ldr x7, [x0, #312]
adcs x24, x7, x24
adcs x13, x13, x21
adcs x3, x3, x21
ldr x7, [x0, #160]
subs x7, x7, x19
sbcs x12, x6, x12
sbcs x5, x5, x11
sbcs x2, x27, x2
sbcs x4, x4, x22
ldr x22, [x0, #328]
sbcs x22, x8, x22
ldr x8, [x0, #320]
sbcs x8, x24, x8
sbcs x13, x13, x21
sbcs x3, x3, x21
umulh x24, x14, x14
adds x20, x20, x24
ldr x24, [x0, #352]
mul x27, x24, x24
ldr x11, [x0, #248]
adcs x11, x11, x27
umulh x27, x24, x24
adcs x27, x9, x27
ldr x9, [x0, #304]
mul x6, x9, x9
ldr x19, [x0, #256]
adcs x19, x19, x6
umulh x6, x9, x9
adcs x1, x1, x6
ldr x6, [x0, #152]
mul x16, x6, x6
adcs x26, x26, x16
umulh x16, x6, x6
adcs x16, x10, x16
ldr x10, [x0, #344]
str x6, [x0, #152]
mul x6, x10, x10
adcs x6, x15, x6
umulh x15, x10, x10
adcs x15, x25, x15
ldr x25, [x0, #336]
str x10, [x0, #344]
mul x10, x25, x25
str x9, [x0, #304]
ldr x9, [x0, #272]
adcs x10, x9, x10
umulh x9, x25, x25
adc x17, x17, x9
extr x9, x3, x13, #32
str x25, [x0, #336]
extr x25, x13, x8, #32
str x24, [x0, #352]
lsl x24, x8, #32
str x1, [x0, #160]
adds x1, x13, x24
str x19, [x0, #176]
adcs x19, x8, x25
adcs x13, x13, x9
str x27, [x0, #184]
adcs x27, x3, x21
sub x9, x9, x3
subs x24, x8, x24
sbcs x1, x1, x25
sbcs x19, x19, x9
sbcs x13, x13, x21
sbcs x27, x27, x21
adds x7, x7, x24
adcs x1, x12, x1
adcs x5, x5, x19
adcs x13, x2, x13
adcs x4, x4, x27
adcs x22, x22, x21
adc x27, x21, x21
mul x2, x14, x14
extr x19, x23, x17, #32
extr x12, x17, x10, #32
extr x24, x10, x15, #32
extr x9, x15, x6, #32
extr x25, x6, x16, #32
extr x8, x16, x26, #32
adds x2, x2, x26
adcs x20, x20, x16
adcs x11, x11, x6
ldr x3, [x0, #184]
adcs x3, x3, x15
str x14, [x0, #264]
ldr x14, [x0, #176]
adcs x14, x14, x10
str x2, [x0, #176]
ldr x2, [x0, #160]
adcs x2, x2, x17
str x2, [x0, #160]
adc x2, x23, x23
str x2, [x0, #184]
adds x2, x8, x26
adcs x16, x25, x16
adcs x6, x9, x6
adcs x15, x24, x15
adcs x10, x12, x10
adcs x17, x19, x17
str x19, [x0, #248]
adc x19, x23, x23
str x12, [x0, #256]
movn x12, #0, lsl #0
str x24, [x0, #272]
lsr x24, x12, #32
str x9, [x0, #312]
lsl x9, x12, #32
str x25, [x0, #320]
add x25, x12, x12
subs x7, x24, x7
sbcs x9, x9, x1
sbcs x5, x25, x5
sbcs x13, x12, x13
sbcs x4, x12, x4
sbcs x22, x12, x22
sbc x27, x21, x27
lsl x26, x26, #32
adds x20, x20, x26
adcs x11, x11, x2
adcs x3, x3, x16
adcs x6, x14, x6
ldr x14, [x0, #160]
adcs x15, x14, x15
ldr x14, [x0, #184]
adcs x14, x14, x10
adcs x17, x17, x23
adcs x19, x19, x23
lsr x10, x27, #32
lsl x16, x27, #32
add x2, x27, x27
adds x10, x7, x10
adcs x9, x9, x16
adcs x5, x5, x2
adcs x13, x13, x27
adcs x4, x4, x27
adcs x22, x22, x27
ldr x27, [x0, #176]
subs x26, x27, x26
sbcs x8, x20, x8
ldr x20, [x0, #320]
sbcs x11, x11, x20
ldr x20, [x0, #312]
sbcs x20, x3, x20
ldr x3, [x0, #272]
sbcs x6, x6, x3
ldr x3, [x0, #256]
sbcs x3, x15, x3
ldr x15, [x0, #248]
sbcs x14, x14, x15
sbcs x17, x17, x23
sbcs x19, x19, x23
adds x15, x10, x10
adcs x27, x9, x9
adcs x2, x5, x5
adcs x16, x13, x13
adcs x7, x4, x4
adcs x21, x22, x22
adc x12, x23, x23
adds x15, x26, x15
adcs x27, x8, x27
adcs x2, x11, x2
adcs x16, x20, x16
adcs x7, x6, x7
adcs x21, x3, x21
adcs x14, x14, x12
adcs x17, x17, x23
adcs x19, x19, x23
extr x12, x19, x17, #32
extr x3, x17, x14, #32
lsl x6, x14, #32
adds x20, x17, x6
adcs x11, x14, x3
adcs x17, x17, x12
adcs x8, x19, x23
sub x12, x12, x19
subs x14, x14, x6
sbcs x20, x20, x3
sbcs x12, x11, x12
sbcs x17, x17, x23
sbcs x8, x8, x23
adds x15, x15, x14
adcs x20, x27, x20
adcs x12, x2, x12
adcs x17, x16, x17
adcs x7, x7, x8
adcs x21, x21, x23
adc x8, x23, x23
movn x16, #0, lsl #0
lsr x2, x16, #32
lsl x27, x16, #32
add x14, x16, x16
subs x2, x15, x2
sbcs x27, x20, x27
sbcs x14, x12, x14
sbcs x11, x17, x16
sbcs x3, x7, x16
sbcs x16, x21, x16
sbcs x8, x8, x23
csel x2, x2, x15, hs
csel x27, x27, x20, hs
csel x12, x14, x12, hs
csel x11, x11, x17, hs
csel x3, x3, x7, hs
csel x21, x16, x21, hs
str x2, [x0, #0]
str x27, [x0, #8]
str x12, [x0, #16]
str x11, [x0, #24]
str x3, [x0, #32]
str x21, [x0, #40]
movz x16, #0, lsl #0
adds x2, x2, x10
adcs x9, x27, x9
adcs x12, x12, x5
adcs x13, x11, x13
adcs x3, x3, x4
adcs x21, x21, x22
adc x22, x16, x16
movn x4, #0, lsl #0
lsr x11, x4, #32
lsl x5, x4, #32
add x27, x4, x4
subs x11, x2, x11
sbcs x5, x9, x5
sbcs x27, x12, x27
sbcs x10, x13, x4
sbcs x7, x3, x4
sbcs x4, x21, x4
sbcs x16, x22, x16
csel x11, x11, x2, hs
csel x9, x5, x9, hs
csel x12, x27, x12, hs
csel x10, x10, x13, hs
csel x7, x7, x3, hs
csel x4, x4, x21, hs
movz x21, #0, lsl #0
ldr x3, [x0, #264]
mul x13, x3, x9
mul x27, x3, x12
mul x5, x3, x10
mul x2, x3, x7
mul x16, x3, x4
umulh x22, x3, x11
adds x22, x13, x22
umulh x13, x3, x9
adcs x27, x27, x13
umulh x13, x3, x12
adcs x13, x5, x13
umulh x5, x3, x10
adcs x5, x2, x5
umulh x2, x3, x7
adcs x2, x16, x2
umulh x16, x3, x4
adc x16, x16, x21
ldr x17, [x0, #352]
mul x14, x17, x11
movz x20, #0, lsl #0
ldr x15, [x0, #48]
ldr x8, [x0, #104]
mul x23, x15, x8
ldr x6, [x0, #112]
mul x19, x15, x6
ldr x26, [x0, #120]
mul x25, x15, x26
ldr x1, [x0, #128]
mul x24, x15, x1
str x3, [x0, #264]
ldr x3, [x0, #136]
str x11, [x0, #160]
mul x11, x15, x3
ldr x20, [x0, #96]
umulh x3, x15, x20
adds x22, x22, x14
mul x14, x17, x9
adcs x27, x27, x14
mul x14, x17, x12
adcs x13, x13, x14
mul x14, x17, x10
adcs x5, x5, x14
mul x14, x17, x7
adcs x14, x2, x14
mul x2, x17, x4
adcs x16, x16, x2
adc x2, x21, x21
adds x23, x23, x3
umulh x3, x15, x8
adcs x19, x19, x3
umulh x3, x15, x6
adcs x25, x25, x3
umulh x3, x15, x26
adcs x3, x24, x3
umulh x24, x15, x1
adcs x24, x11, x24
ldr x11, [x0, #136]
str x22, [x0, #176]
umulh x22, x15, x11
movz x15, #0, lsl #0
adc x22, x22, x15
ldr x21, [x0, #56]
str x2, [x0, #184]
mul x2, x21, x20
ldr x20, [x0, #160]
str x4, [x0, #248]
umulh x4, x17, x20
adds x23, x23, x2
mul x2, x21, x8
adcs x2, x19, x2
mul x19, x21, x6
adcs x25, x25, x19
mul x19, x21, x26
adcs x3, x3, x19
mul x19, x21, x1
adcs x24, x24, x19
mul x19, x21, x11
adcs x22, x22, x19
adc x19, x15, x15
adds x4, x27, x4
umulh x27, x17, x9
adcs x13, x13, x27
umulh x27, x17, x12
adcs x5, x5, x27
umulh x27, x17, x10
adcs x27, x14, x27
umulh x14, x17, x7
adcs x14, x16, x14
ldr x16, [x0, #248]
umulh x17, x17, x16
str x23, [x0, #256]
ldr x23, [x0, #184]
adc x23, x23, x17
ldr x17, [x0, #304]
mul x15, x17, x20
str x20, [x0, #160]
ldr x20, [x0, #96]
str x19, [x0, #184]
umulh x19, x21, x20
adds x15, x4, x15
mul x4, x17, x9
adcs x4, x13, x4
mul x13, x17, x12
adcs x5, x5, x13
mul x13, x17, x10
adcs x27, x27, x13
mul x13, x17, x7
adcs x14, x14, x13
mul x13, x17, x16
adcs x23, x23, x13
movz x13, #0, lsl #0
str x15, [x0, #272]
adc x15, x13, x13
adds x19, x2, x19
umulh x2, x21, x8
adcs x2, x25, x2
umulh x25, x21, x6
adcs x25, x3, x25
umulh x3, x21, x26
adcs x3, x24, x3
umulh x24, x21, x1
adcs x24, x22, x24
umulh x21, x21, x11
ldr x22, [x0, #184]
adc x22, x22, x21
ldr x21, [x0, #64]
mul x13, x21, x20
ldr x20, [x0, #160]
str x15, [x0, #184]
umulh x15, x17, x20
adds x19, x19, x13
mul x13, x21, x8
adcs x2, x2, x13
mul x13, x21, x6
adcs x25, x25, x13
mul x13, x21, x26
adcs x13, x3, x13
mul x3, x21, x1
adcs x3, x24, x3
mul x24, x21, x11
adcs x24, x22, x24
movz x22, #0, lsl #0
str x19, [x0, #312]
adc x19, x22, x22
adds x4, x4, x15
umulh x15, x17, x9
adcs x15, x5, x15
umulh x5, x17, x12
adcs x27, x27, x5
umulh x5, x17, x10
adcs x5, x14, x5
umulh x14, x17, x7
adcs x14, x23, x14
umulh x17, x17, x16
ldr x23, [x0, #184]
adc x23, x23, x17
ldr x17, [x0, #152]
mul x22, x17, x20
str x20, [x0, #160]
ldr x20, [x0, #96]
str x19, [x0, #184]
umulh x19, x21, x20
adds x4, x4, x22
mul x22, x17, x9
adcs x22, x15, x22
mul x15, x17, x12
adcs x15, x27, x15
mul x27, x17, x10
adcs x27, x5, x27
mul x5, x17, x7
adcs x14, x14, x5
mul x5, x17, x16
adcs x5, x23, x5
movz x23, #0, lsl #0
str x4, [x0, #304]
adc x4, x23, x23
adds x2, x2, x19
umulh x19, x21, x8
adcs x19, x25, x19
umulh x25, x21, x6
adcs x13, x13, x25
umulh x25, x21, x26
adcs x25, x3, x25
umulh x3, x21, x1
adcs x3, x24, x3
umulh x21, x21, x11
ldr x24, [x0, #184]
adc x21, x24, x21
ldr x24, [x0, #72]
mul x23, x24, x20
ldr x20, [x0, #160]
str x4, [x0, #184]
umulh x4, x17, x20
adds x2, x2, x23
mul x23, x24, x8
adcs x23, x19, x23
mul x19, x24, x6
adcs x19, x13, x19
mul x13, x24, x26
adcs x13, x25, x13
mul x25, x24, x1
adcs x3, x3, x25
mul x25, x24, x11
adcs x25, x21, x25
movz x21, #0, lsl #0
str x2, [x0, #320]
adc x2, x21, x21
adds x4, x22, x4
umulh x22, x17, x9
adcs x22, x15, x22
umulh x15, x17, x12
adcs x15, x27, x15
umulh x27, x17, x10
adcs x27, x14, x27
umulh x14, x17, x7
adcs x5, x5, x14
umulh x17, x17, x16
ldr x14, [x0, #184]
adc x14, x14, x17
ldr x17, [x0, #344]
mul x21, x17, x20
str x20, [x0, #160]
ldr x20, [x0, #96]
str x2, [x0, #152]
umulh x2, x24, x20
adds x4, x4, x21
mul x21, x17, x9
adcs x22, x22, x21
mul x21, x17, x12
adcs x15, x15, x21
mul x21, x17, x10
adcs x21, x27, x21
mul x27, x17, x7
adcs x27, x5, x27
mul x5, x17, x16
adcs x5, x14, x5
movz x14, #0, lsl #0
str x4, [x0, #184]
adc x4, x14, x14
adds x2, x23, x2
umulh x23, x24, x8
adcs x19, x19, x23
umulh x23, x24, x6
adcs x23, x13, x23
umulh x13, x24, x26
adcs x3, x3, x13
umulh x13, x24, x1
adcs x25, x25, x13
umulh x24, x24, x11
ldr x13, [x0, #152]
adc x24, x13, x24
ldr x13, [x0, #80]
mul x14, x13, x20
ldr x20, [x0, #160]
str x4, [x0, #152]
umulh x4, x17, x20
adds x2, x2, x14
mul x14, x13, x8
adcs x19, x19, x14
mul x14, x13, x6
adcs x23, x23, x14
mul x14, x13, x26
adcs x3, x3, x14
mul x14, x13, x1
adcs x25, x25, x14
mul x14, x13, x11
adcs x24, x24, x14
movz x14, #0, lsl #0
str x2, [x0, #328]
adc x2, x14, x14
adds x4, x22, x4
umulh x22, x17, x9
adcs x15, x15, x22
umulh x22, x17, x12
adcs x22, x21, x22
umulh x21, x17, x10
adcs x21, x27, x21
umulh x27, x17, x7
adcs x5, x5, x27
umulh x17, x17, x16
ldr x27, [x0, #152]
adc x17, x27, x17
ldr x27, [x0, #336]
mul x14, x27, x20
str x20, [x0, #160]
ldr x20, [x0, #96]
str x2, [x0, #152]
umulh x2, x13, x20
adds x14, x4, x14
mul x4, x27, x9
adcs x4, x15, x4
mul x15, x27, x12
adcs x22, x22, x15
mul x15, x27, x10
adcs x15, x21, x15
mul x21, x27, x7
adcs x5, x5, x21
mul x21, x27, x16
adcs x17, x17, x21
movz x21, #0, lsl #0
str x14, [x0, #344]
adc x14, x21, x21
adds x19, x19, x2
umulh x2, x13, x8
adcs x23, x23, x2
umulh x2, x13, x6
adcs x2, x3, x2
umulh x3, x13, x26
adcs x25, x25, x3
umulh x3, x13, x1
adcs x24, x24, x3
umulh x13, x13, x11
ldr x3, [x0, #152]
adc x13, x3, x13
ldr x3, [x0, #88]
mul x21, x3, x20
ldr x20, [x0, #160]
str x14, [x0, #152]
umulh x14, x27, x20
adds x21, x19, x21
mul x19, x3, x8
adcs x19, x23, x19
mul x23, x3, x6
adcs x2, x2, x23
mul x23, x3, x26
adcs x25, x25, x23
mul x23, x3, x1
adcs x23, x24, x23
mul x24, x3, x11
adcs x13, x13, x24
movz x24, #0, lsl #0
str x21, [x0, #352]
adc x21, x24, x24
adds x14, x4, x14
umulh x9, x27, x9
adcs x22, x22, x9
umulh x12, x27, x12
adcs x15, x15, x12
umulh x10, x27, x10
adcs x10, x5, x10
umulh x7, x27, x7
adcs x17, x17, x7
umulh x27, x27, x16
ldr x16, [x0, #152]
adc x16, x16, x27
ldr x27, [x0, #264]
mul x20, x27, x20
ldr x27, [x0, #96]
umulh x7, x3, x27
adds x7, x19, x7
umulh x8, x3, x8
adcs x2, x2, x8
umulh x6, x3, x6
adcs x6, x25, x6
umulh x26, x3, x26
adcs x26, x23, x26
umulh x1, x3, x1
adcs x1, x13, x1
umulh x11, x3, x11
adc x11, x21, x11
ldr x21, [x0, #48]
mul x21, x21, x27
extr x27, x24, x11, #32
extr x3, x11, x1, #32
extr x13, x1, x26, #32
extr x23, x26, x6, #32
extr x25, x6, x2, #32
extr x8, x2, x7, #32
adds x21, x21, x7
ldr x19, [x0, #256]
adcs x19, x19, x2
ldr x5, [x0, #312]
adcs x5, x5, x6
ldr x12, [x0, #320]
adcs x12, x12, x26
ldr x9, [x0, #328]
adcs x9, x9, x1
ldr x4, [x0, #352]
adcs x4, x4, x11
str x16, [x0, #152]
adc x16, x24, x24
str x17, [x0, #160]
adds x17, x8, x7
adcs x2, x25, x2
adcs x6, x23, x6
adcs x26, x13, x26
adcs x1, x3, x1
adcs x11, x27, x11
str x10, [x0, #248]
adc x10, x24, x24
lsl x7, x7, #32
adds x19, x19, x7
adcs x17, x5, x17
adcs x2, x12, x2
adcs x6, x9, x6
adcs x4, x4, x26
adcs x1, x16, x1
adcs x11, x11, x24
adcs x10, x10, x24
subs x7, x21, x7
sbcs x8, x19, x8
sbcs x17, x17, x25
sbcs x23, x2, x23
sbcs x6, x6, x13
sbcs x4, x4, x3
sbcs x27, x1, x27
sbcs x11, x11, x24
sbcs x10, x10, x24
extr x1, x10, x11, #32
extr x3, x11, x27, #32
lsl x13, x27, #32
adds x2, x11, x13
adcs x25, x27, x3
adcs x11, x11, x1
adcs x19, x10, x24
sub x10, x1, x10
subs x27, x27, x13
sbcs x3, x2, x3
sbcs x25, x25, x10
sbcs x11, x11, x24
sbcs x19, x19, x24
adds x27, x7, x27
adcs x8, x8, x3
adcs x25, x17, x25
adcs x11, x23, x11
adcs x6, x6, x19
adcs x4, x4, x24
adc x19, x24, x24
movn x23, #0, lsl #0
lsr x17, x23, #32
lsl x3, x23, #32
add x7, x23, x23
movn x10, #0, lsl #0
subs x27, x17, x27
sbcs x8, x3, x8
sbcs x25, x7, x25
sbcs x11, x23, x11
sbcs x6, x23, x6
sbcs x23, x23, x4
sbc x24, x24, x19
lsr x19, x10, #32
lsl x4, x10, #32
add x7, x10, x10
lsr x3, x24, #32
lsl x17, x24, #32
add x2, x24, x24
adds x3, x27, x3
adcs x8, x8, x17
adcs x25, x25, x2
adcs x11, x11, x24
adcs x6, x6, x24
adcs x24, x23, x24
str x3, [x0, #96]
str x8, [x0, #104]
str x25, [x0, #112]
str x11, [x0, #120]
str x6, [x0, #128]
str x24, [x0, #136]
movz x24, #0, lsl #0
ldr x6, [x0, #296]
ldr x11, [x0, #288]
mul x25, x6, x11
ldr x8, [x0, #240]
mul x3, x6, x8
ldr x23, [x0, #144]
mul x2, x6, x23
ldr x17, [x0, #168]
mul x27, x6, x17
ldr x13, [x0, #280]
umulh x1, x6, x13
adds x25, x25, x1
umulh x1, x6, x11
adcs x3, x3, x1
umulh x1, x6, x8
adcs x2, x2, x1
umulh x1, x6, x23
adcs x27, x27, x1
umulh x1, x6, x17
adc x1, x1, x24
mul x21, x13, x11
adds x21, x3, x21
mul x3, x13, x8
adcs x2, x2, x3
mul x3, x13, x23
adcs x3, x27, x3
mul x27, x13, x17
adcs x1, x1, x27
adc x27, x24, x24
umulh x16, x13, x11
adds x2, x2, x16
umulh x16, x13, x8
adcs x3, x3, x16
umulh x16, x13, x23
adcs x1, x1, x16
umulh x16, x13, x17
adc x27, x27, x16
mul x16, x11, x8
adds x3, x3, x16
mul x16, x11, x23
adcs x16, x1, x16
mul x1, x11, x17
adcs x27, x27, x1
adc x1, x24, x24
umulh x26, x11, x8
adds x16, x16, x26
umulh x26, x11, x23
adcs x26, x27, x26
umulh x27, x11, x17
adc x27, x1, x27
mul x1, x8, x23
adds x1, x26, x1
mul x26, x8, x17
adcs x26, x27, x26
adc x27, x24, x24
umulh x9, x8, x23
adds x26, x26, x9
umulh x9, x8, x17
adc x27, x27, x9
mul x9, x23, x17
adds x9, x27, x9
umulh x27, x23, x17
adc x27, x27, x24
mul x12, x6, x13
adds x12, x12, x12
adcs x25, x25, x25
adcs x21, x21, x21
adcs x2, x2, x2
adcs x3, x3, x3
adcs x16, x16, x16
adcs x1, x1, x1
adcs x26, x26, x26
adcs x9, x9, x9
adcs x27, x27, x27
adc x24, x24, x24
umulh x5, x6, x6
adds x12, x12, x5
mul x5, x13, x13
adcs x25, x25, x5
umulh x13, x13, x13
adcs x21, x21, x13
mul x13, x11, x11
adcs x2, x2, x13
umulh x11, x11, x11
adcs x3, x3, x11
mul x11, x8, x8
adcs x11, x16, x11
umulh x8, x8, x8
adcs x8, x1, x8
mul x1, x23, x23
adcs x1, x26, x1
umulh x23, x23, x23
adcs x9, x9, x23
mul x23, x17, x17
adcs x23, x27, x23
umulh x17, x17, x17
adc x24, x24, x17
mul x6, x6, x6
adds x6, x20, x6
ldr x20, [x0, #176]
adcs x20, x20, x12
ldr x12, [x0, #272]
adcs x25, x12, x25
ldr x12, [x0, #304]
adcs x12, x12, x21
ldr x21, [x0, #184]
adcs x2, x21, x2
ldr x21, [x0, #344]
adcs x3, x21, x3
adcs x14, x14, x11
adcs x22, x22, x8
adcs x15, x15, x1
ldr x1, [x0, #248]
adcs x9, x1, x9
ldr x1, [x0, #160]
adcs x1, x1, x23
ldr x23, [x0, #152]
adcs x23, x23, x24
movz x24, #0, lsl #0
adc x8, x24, x24
extr x11, x8, x23, #32
extr x21, x23, x1, #32
extr x17, x1, x9, #32
extr x27, x9, x15, #32
extr x26, x15, x22, #32
extr x16, x22, x14, #32
adds x6, x6, x14
adcs x20, x20, x22
adcs x25, x25, x15
adcs x12, x12, x9
adcs x2, x2, x1
adcs x3, x3, x23
adc x13, x8, x24
adds x5, x16, x14
adcs x22, x26, x22
adcs x15, x27, x15
adcs x9, x17, x9
adcs x1, x21, x1
adcs x23, x11, x23
adc x8, x8, x24
lsl x14, x14, #32
adds x20, x20, x14
adcs x5, x25, x5
adcs x22, x12, x22
adcs x2, x2, x15
adcs x3, x3, x9
adcs x13, x13, x1
adcs x23, x23, x24
adcs x8, x8, x24
subs x14, x6, x14
sbcs x16, x20, x16
sbcs x26, x5, x26
sbcs x22, x22, x27
sbcs x2, x2, x17
sbcs x21, x3, x21
sbcs x11, x13, x11
sbcs x23, x23, x24
sbcs x8, x8, x24
extr x13, x8, x23, #32
extr x3, x23, x11, #32
lsl x17, x11, #32
adds x27, x23, x17
adcs x5, x11, x3
adcs x23, x23, x13
adcs x20, x8, x24
sub x8, x13, x8
subs x17, x11, x17
sbcs x27, x27, x3
sbcs x5, x5, x8
sbcs x23, x23, x24
sbcs x20, x20, x24
adds x17, x14, x17
adcs x16, x16, x27
adcs x26, x26, x5
adcs x22, x22, x23
adcs x2, x2, x20
adcs x21, x21, x24
adc x20, x24, x24
subs x19, x17, x19
sbcs x4, x16, x4
sbcs x7, x26, x7
sbcs x23, x22, x10
sbcs x5, x2, x10
sbcs x10, x21, x10
sbcs x20, x20, x24
csel x19, x19, x17, hs
csel x16, x4, x16, hs
csel x26, x7, x26, hs
csel x22, x23, x22, hs
csel x5, x5, x2, hs
csel x21, x10, x21, hs
str x19, [x0, #48]
str x16, [x0, #56]
str x26, [x0, #64]
str x22, [x0, #72]
str x5, [x0, #80]
str x21, [x0, #88]
umov x19, v22.d[1]
ret
.p2align 6
.type vg_p384_plain_mul_neg_main, %function
vg_p384_plain_mul_neg_main:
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
subs x17, x14, x17
sbcs x22, x15, x22
sbcs x23, x21, x23
sbcs x11, x24, x11
sbcs x12, x24, x12
sbcs x13, x24, x13
sbc x24, x7, x6
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x24
adcs x12, x12, x24
adcs x13, x13, x24
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_sub_main, %function
vg_p384_plain_sub_main:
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
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_sqr_main, %function
vg_p384_plain_sqr_main:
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
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_add_main, %function
vg_p384_plain_add_main:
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
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_inv6_main, %function
vg_inv6_main:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
str x19, [x0, #3808]
movz x11, #1, lsl #0
movz x12, #0, lsl #0
movz x1, #1, lsl #0
movz x19, #15, lsl #0
ldr x2, [x0, #3816]
str x2, [x0, #3384]
ldr x2, [x0, #3824]
str x2, [x0, #3392]
ldr x2, [x0, #3832]
str x2, [x0, #3400]
ldr x2, [x0, #3840]
str x2, [x0, #3408]
ldr x2, [x0, #3848]
str x2, [x0, #3416]
ldr x2, [x0, #3856]
str x2, [x0, #3424]
str x12, [x0, #3432]
ldr x2, [x0, #3864]
str x2, [x0, #3448]
ldr x2, [x0, #3872]
str x2, [x0, #3456]
ldr x2, [x0, #3880]
str x2, [x0, #3464]
ldr x2, [x0, #3888]
str x2, [x0, #3472]
ldr x2, [x0, #3896]
str x2, [x0, #3480]
ldr x2, [x0, #3904]
str x2, [x0, #3488]
str x12, [x0, #3496]
str x12, [x0, #3512]
str x12, [x0, #3520]
str x12, [x0, #3528]
str x12, [x0, #3536]
str x12, [x0, #3544]
str x12, [x0, #3552]
str x12, [x0, #3560]
ldr x2, [x0, #3912]
str x2, [x0, #3576]
ldr x2, [x0, #3920]
str x2, [x0, #3584]
ldr x2, [x0, #3928]
str x2, [x0, #3592]
ldr x2, [x0, #3936]
str x2, [x0, #3600]
ldr x2, [x0, #3944]
str x2, [x0, #3608]
ldr x2, [x0, #3952]
str x2, [x0, #3616]
str x12, [x0, #3624]
str x21, [x0, #3640]
str x22, [x0, #3648]
str x23, [x0, #3656]
str x24, [x0, #3664]
str x25, [x0, #3672]
20:
sub x19, x19, #1
movz x11, #1, lsl #0
movz x12, #0, lsl #0
ldr x2, [x0, #3384]
ldr x3, [x0, #3448]
movz x4, #1, lsl #0
movz x5, #0, lsl #0
movz x6, #0, lsl #0
movz x7, #1, lsl #0
mov v31.d[0], x30
bl vg_divsteps59_main
umov x30, v31.d[0]
add x24, x0, #3376
add x21, x0, #3440
movz x22, #7, lsl #0
mov v31.d[0], x30
bl vg_inv_fg_main
umov x30, v31.d[0]
str x1, [x0, #3632]
add x21, x0, #3568
add x1, x0, #3816
movz x22, #6, lsl #0
ldr x8, [x0, #3960]
movz x24, #3504, lsl #0
add x0, x0, x24
mov v31.d[0], x30
bl vg_inv_ab_main
umov x30, v31.d[0]
movz x17, #3552, lsl #0
sub x0, x0, x17
ldr x1, [x0, #3632]
cbnz x19, 20b
ldr x21, [x0, #3640]
ldr x22, [x0, #3648]
ldr x23, [x0, #3656]
ldr x24, [x0, #3664]
ldr x25, [x0, #3672]
movz x12, #0, lsl #0
ldr x3, [x0, #3560]
lsr x9, x3, #63
sub x9, x12, x9
ldr x3, [x0, #3512]
ldr x2, [x0, #3816]
and x2, x2, x9
adds x3, x3, x2
str x3, [x0, #3512]
ldr x3, [x0, #3520]
ldr x2, [x0, #3824]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3520]
ldr x3, [x0, #3528]
ldr x2, [x0, #3832]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3528]
ldr x3, [x0, #3536]
ldr x2, [x0, #3840]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3536]
ldr x3, [x0, #3544]
ldr x2, [x0, #3848]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3544]
ldr x3, [x0, #3552]
ldr x2, [x0, #3856]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3552]
ldr x3, [x0, #3560]
add x2, x12, x12
adcs x3, x3, x2
str x3, [x0, #3560]
ldr x3, [x0, #3512]
ldr x2, [x0, #3816]
subs x3, x3, x2
str x3, [x0, #3512]
ldr x3, [x0, #3520]
ldr x2, [x0, #3824]
sbcs x3, x3, x2
str x3, [x0, #3520]
ldr x3, [x0, #3528]
ldr x2, [x0, #3832]
sbcs x3, x3, x2
str x3, [x0, #3528]
ldr x3, [x0, #3536]
ldr x2, [x0, #3840]
sbcs x3, x3, x2
str x3, [x0, #3536]
ldr x3, [x0, #3544]
ldr x2, [x0, #3848]
sbcs x3, x3, x2
str x3, [x0, #3544]
ldr x3, [x0, #3552]
ldr x2, [x0, #3856]
sbcs x3, x3, x2
str x3, [x0, #3552]
ldr x3, [x0, #3560]
add x2, x12, x12
sbcs x3, x3, x2
str x3, [x0, #3560]
ldr x3, [x0, #3560]
lsr x9, x3, #63
sub x9, x12, x9
ldr x3, [x0, #3512]
ldr x2, [x0, #3816]
and x2, x2, x9
adds x3, x3, x2
str x3, [x0, #3512]
ldr x3, [x0, #3520]
ldr x2, [x0, #3824]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3520]
ldr x3, [x0, #3528]
ldr x2, [x0, #3832]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3528]
ldr x3, [x0, #3536]
ldr x2, [x0, #3840]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3536]
ldr x3, [x0, #3544]
ldr x2, [x0, #3848]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3544]
ldr x3, [x0, #3552]
ldr x2, [x0, #3856]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3552]
ldr x3, [x0, #3560]
add x2, x12, x12
adcs x3, x3, x2
str x3, [x0, #3560]
str x12, [x0, #3448]
str x12, [x0, #3456]
str x12, [x0, #3464]
str x12, [x0, #3472]
str x12, [x0, #3480]
str x12, [x0, #3488]
movz x7, #0, lsl #0
ldr x8, [x0, #3448]
ldr x9, [x0, #3456]
ldr x10, [x0, #3464]
ldr x11, [x0, #3472]
ldr x12, [x0, #3480]
ldr x13, [x0, #3488]
ldr x2, [x0, #3512]
subs x8, x8, x2
ldr x2, [x0, #3520]
sbcs x9, x9, x2
ldr x2, [x0, #3528]
sbcs x10, x10, x2
ldr x2, [x0, #3536]
sbcs x11, x11, x2
ldr x2, [x0, #3544]
sbcs x12, x12, x2
ldr x2, [x0, #3552]
sbcs x13, x13, x2
sbc x17, x7, x7
ldr x2, [x0, #3816]
and x2, x2, x17
adds x8, x8, x2
ldr x2, [x0, #3824]
and x2, x2, x17
adcs x9, x9, x2
ldr x2, [x0, #3832]
and x2, x2, x17
adcs x10, x10, x2
ldr x2, [x0, #3840]
and x2, x2, x17
adcs x11, x11, x2
ldr x2, [x0, #3848]
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #3856]
and x2, x2, x17
adcs x13, x13, x2
str x8, [x0, #1456]
str x9, [x0, #1464]
str x10, [x0, #1472]
str x11, [x0, #1480]
str x12, [x0, #1488]
str x13, [x0, #1496]
movz x12, #0, lsl #0
ldr x3, [x0, #3432]
lsr x3, x3, #63
sub x3, x12, x3
ldr x1, [x0, #3512]
ldr x2, [x0, #1456]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1456]
ldr x1, [x0, #3520]
ldr x2, [x0, #1464]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1464]
ldr x1, [x0, #3528]
ldr x2, [x0, #1472]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1472]
ldr x1, [x0, #3536]
ldr x2, [x0, #1480]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1480]
ldr x1, [x0, #3544]
ldr x2, [x0, #1488]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1488]
ldr x1, [x0, #3552]
ldr x2, [x0, #1496]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1496]
ldr x19, [x0, #3808]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_divsteps59_main, %function
vg_divsteps59_main:
movz x13, #16384, lsl #16
movk x13, #8192, lsl #32
movk x13, #8192, lsl #48
movz x17, #16384, lsl #0
movz x12, #1, lsl #0
sub x1, x12, x1
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mov x4, x8
mov x5, x11
mov x6, x10
mov x7, x9
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mul x16, x10, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x9, x6, x16
mul x16, x10, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x9, x7, x16
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mul x16, x10, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x9, x6, x16
mul x16, x10, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x9, x7, x16
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x9, x9, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x10, x9, #47
sub x10, x10, x17
ubfx x9, x9, #31, #16
sub x9, x9, x17
mul x16, x9, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x10, x6, x16
mul x16, x9, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x10, x7, x16
movz x12, #1, lsl #0
sub x1, x12, x1
ret
.p2align 6
.type vg_inv_fg_main, %function
vg_inv_fg_main:
asr x9, x4, #63
asr x10, x5, #63
asr x11, x6, #63
asr x12, x7, #63
movz x13, #0, lsl #0
movz x14, #0, lsl #0
20:
ldr x2, [x24, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
umulh x16, x4, x2
and x17, x2, x9
sub x16, x16, x17
mul x17, x5, x3
adds x8, x8, x17
umulh x17, x5, x3
adc x16, x16, x17
and x17, x3, x10
sub x16, x16, x17
asr x17, x13, #63
adds x8, x8, x13
adc x13, x16, x17
extr x17, x8, x15, #59
str x17, [x24, #0]
mov x15, x8
mul x8, x6, x2
umulh x16, x6, x2
and x17, x2, x11
sub x16, x16, x17
mul x17, x7, x3
adds x8, x8, x17
umulh x17, x7, x3
adc x16, x16, x17
and x17, x3, x12
sub x16, x16, x17
asr x17, x14, #63
adds x8, x8, x14
adc x14, x16, x17
extr x17, x8, x23, #59
str x17, [x21, #0]
mov x23, x8
add x24, x24, #8
add x21, x21, #8
sub x22, x22, #1
cbnz x22, 20b
asr x17, x15, #59
str x17, [x24, #0]
asr x17, x23, #59
str x17, [x21, #0]
ret
.p2align 6
.type vg_inv_ab_main, %function
vg_inv_ab_main:
asr x9, x4, #63
asr x10, x5, #63
asr x11, x6, #63
asr x12, x7, #63
movz x13, #0, lsl #0
movz x14, #0, lsl #0
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x24, x4, x2
madd x24, x5, x3, x24
mul x24, x24, x8
mul x25, x6, x2
madd x25, x7, x3, x25
mul x25, x25, x8
movz x15, #0, lsl #0
movz x23, #0, lsl #0
20:
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
umulh x16, x4, x2
and x17, x2, x9
sub x16, x16, x17
mul x17, x5, x3
adds x8, x8, x17
umulh x17, x5, x3
adc x16, x16, x17
and x17, x3, x10
sub x16, x16, x17
asr x17, x13, #63
adds x8, x8, x13
adc x13, x16, x17
ldr x17, [x1, #0]
mul x16, x24, x17
umulh x17, x24, x17
adds x16, x16, x15
csinc x17, x17, x17, lo
adds x8, x8, x16
csinc x15, x17, x17, lo
str x8, [x0, #0]
mul x8, x6, x2
umulh x16, x6, x2
and x17, x2, x11
sub x16, x16, x17
mul x17, x7, x3
adds x8, x8, x17
umulh x17, x7, x3
adc x16, x16, x17
and x17, x3, x12
sub x16, x16, x17
asr x17, x14, #63
adds x8, x8, x14
adc x14, x16, x17
ldr x17, [x1, #0]
mul x16, x25, x17
umulh x17, x25, x17
adds x16, x16, x23
csinc x17, x17, x17, lo
adds x8, x8, x16
csinc x23, x17, x17, lo
str x8, [x21, #0]
add x0, x0, #8
add x21, x21, #8
add x1, x1, #8
sub x22, x22, #1
cbnz x22, 20b
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
madd x8, x5, x3, x8
add x8, x8, x13
asr x16, x8, #63
adds x8, x8, x15
csinc x16, x16, x16, lo
str x8, [x0, #0]
str x16, [x0, #8]
mul x8, x6, x2
madd x8, x7, x3, x8
add x8, x8, x14
asr x16, x8, #63
adds x8, x8, x23
csinc x16, x16, x16, lo
str x8, [x21, #0]
str x16, [x21, #8]
ret
.p2align 6
.type vg_p384_table_back_main, %function
vg_p384_table_back_main:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v31.d[0], x30
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2208
mov v22.d[0], x26
add x26, x0, #2208
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #2256
mov v22.d[0], x26
add x26, x0, #2256
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1104
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2112
mov v22.d[0], x26
add x26, x0, #2112
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #2160
mov v22.d[0], x26
add x26, x0, #2160
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1056
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #2016
mov v22.d[0], x26
add x26, x0, #2016
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #2064
mov v22.d[0], x26
add x26, x0, #2064
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1008
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #1920
mov v22.d[0], x26
add x26, x0, #1920
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #1968
mov v22.d[0], x26
add x26, x0, #1968
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #960
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #1824
mov v22.d[0], x26
add x26, x0, #1824
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #1872
mov v22.d[0], x26
add x26, x0, #1872
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #912
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #1728
mov v22.d[0], x26
add x26, x0, #1728
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #1776
mov v22.d[0], x26
add x26, x0, #1776
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #864
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #1632
mov v22.d[0], x26
add x26, x0, #1632
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #1680
mov v22.d[0], x26
add x26, x0, #1680
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #816
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_main
add x26, x0, #1536
mov v22.d[0], x26
add x26, x0, #1536
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_main
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #1584
add x27, x0, #144
bl vg_p384_plain_mul_main
umov x30, v31.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_plain_sqr_add_main, %function
vg_p384_plain_sqr_add_main:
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
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_mul_wide_main, %function
vg_p384_plain_mul_wide_main:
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
.p2align 6
.type vg_p384_plain_mul_add_main, %function
vg_p384_plain_mul_add_main:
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
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_clear_regs_main, %function
vg_clear_regs_main:
movz x1, #0, lsl #0
movz x2, #0, lsl #0
movz x3, #0, lsl #0
movz x4, #0, lsl #0
movz x5, #0, lsl #0
movz x6, #0, lsl #0
movz x7, #0, lsl #0
movz x8, #0, lsl #0
movz x10, #0, lsl #0
movz x11, #0, lsl #0
movz x12, #0, lsl #0
movz x13, #0, lsl #0
movz x14, #0, lsl #0
movz x15, #0, lsl #0
movz x16, #0, lsl #0
movz x17, #0, lsl #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
movi v7.2d, #0
movi v16.2d, #0
movi v17.2d, #0
movi v18.2d, #0
movi v19.2d, #0
movi v20.2d, #0
movi v21.2d, #0
movi v22.2d, #0
movi v23.2d, #0
movi v24.2d, #0
movi v25.2d, #0
movi v26.2d, #0
movi v27.2d, #0
movi v28.2d, #0
movi v29.2d, #0
movi v30.2d, #0
movi v31.2d, #0
tst x1, x1
ret

.text
.globl vg_ecdh_p384_q0
.p2align 6
.type vg_ecdh_p384_q0, %function
vg_ecdh_p384_q0:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
add x4, x3, #0
add x6, x2, #0
add x3, x1, #0
add x2, x2, #1
stp x19, x20, [x4, #0]
stp x21, x22, [x4, #16]
stp x23, x24, [x4, #32]
stp x25, x30, [x4, #48]
add x20, x0, #0
add x0, x4, #0
bl vg_p384_setup_q0
ldr x30, [x0, #56]
movz x19, #48, lsl #0
movz x5, #1, lsl #0
20:
sub x19, x19, #1
add x16, x0, x19
ldrb w1, [x16, #1552]
lsl x17, x19, #3
add x17, x0, x17
and x2, x1, x5
strb w2, [x17, #2224]
lsr x2, x1, #1
and x2, x2, x5
strb w2, [x17, #2225]
lsr x2, x1, #2
and x2, x2, x5
strb w2, [x17, #2226]
lsr x2, x1, #3
and x2, x2, x5
strb w2, [x17, #2227]
lsr x2, x1, #4
and x2, x2, x5
strb w2, [x17, #2228]
lsr x2, x1, #5
and x2, x2, x5
strb w2, [x17, #2229]
lsr x2, x1, #6
and x2, x2, x5
strb w2, [x17, #2230]
lsr x2, x1, #7
and x2, x2, x5
strb w2, [x17, #2231]
cbnz x19, 20b
movz x1, #1, lsl #0
movk x1, #65534, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #1936]
movz x1, #2, lsl #32
str x1, [x0, #1944]
movz x1, #65534, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #1952]
movz x1, #2, lsl #32
str x1, [x0, #1960]
movz x1, #1, lsl #0
str x1, [x0, #1968]
str xzr, [x0, #1976]
movz x1, #11724, lsl #0
movk x1, #40257, lsl #16
movk x1, #34929, lsl #32
movk x1, #2065, lsl #48
str x1, [x0, #1984]
movz x1, #13036, lsl #0
movk x1, #31308, lsl #16
movk x1, #44504, lsl #32
movk x1, #63273, lsl #48
str x1, [x0, #1992]
movz x1, #558, lsl #0
movk x1, #6432, lsl #16
movk x1, #8347, lsl #32
movk x1, #30706, lsl #48
str x1, [x0, #2000]
movz x1, #35554, lsl #0
movk x1, #38035, lsl #16
movk x1, #19438, lsl #32
movk x1, #58167, lsl #48
str x1, [x0, #2008]
movz x1, #8340, lsl #0
movk x1, #7938, lsl #16
movk x1, #8692, lsl #32
movk x1, #46635, lsl #48
str x1, [x0, #2016]
movz x1, #49145, lsl #0
movk x1, #24655, lsl #16
movk x1, #4427, lsl #32
movk x1, #52488, lsl #48
str x1, [x0, #2024]
add x2, x6, #49
ldr x5, [x2, #40]
rev x5, x5
str x5, [x0, #1792]
ldr x5, [x2, #32]
rev x5, x5
str x5, [x0, #1800]
ldr x5, [x2, #24]
rev x5, x5
str x5, [x0, #1808]
ldr x5, [x2, #16]
rev x5, x5
str x5, [x0, #1816]
ldr x5, [x2, #8]
rev x5, x5
str x5, [x0, #1824]
ldr x5, [x2, #0]
rev x5, x5
str x5, [x0, #1832]
movz x7, #0, lsl #0
ldrb w1, [x6, #0]
movz x5, #4, lsl #0
eor x1, x1, x5
movz x5, #1, lsl #0
subs x16, x1, x5
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
mov v28.d[0], x30
bl vg_p384_check_point_q0
umov x30, v28.d[0]
ldr x1, [x0, #304]
str x1, [x0, #4720]
ldr x1, [x0, #312]
str x1, [x0, #4728]
ldr x1, [x0, #320]
str x1, [x0, #4736]
ldr x1, [x0, #328]
str x1, [x0, #4744]
ldr x1, [x0, #336]
str x1, [x0, #4752]
ldr x1, [x0, #344]
str x1, [x0, #4760]
ldr x1, [x0, #1888]
str x1, [x0, #4768]
ldr x1, [x0, #1896]
str x1, [x0, #4776]
ldr x1, [x0, #1904]
str x1, [x0, #4784]
ldr x1, [x0, #1912]
str x1, [x0, #4792]
ldr x1, [x0, #1920]
str x1, [x0, #4800]
ldr x1, [x0, #1928]
str x1, [x0, #4808]
ldr x1, [x0, #2128]
str x1, [x0, #4816]
ldr x1, [x0, #2136]
str x1, [x0, #4824]
ldr x1, [x0, #2144]
str x1, [x0, #4832]
ldr x1, [x0, #2152]
str x1, [x0, #4840]
ldr x1, [x0, #2160]
str x1, [x0, #4848]
ldr x1, [x0, #2168]
str x1, [x0, #4856]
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
bl vg_p384_table_head_q0
add x26, x0, #1152
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2208
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1152
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2208
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2256
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2304
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2304
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #2352
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1152
bl vg_p384_plain_mul_q0
add x26, x0, #1200
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2304
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1200
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2304
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2352
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2400
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2400
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #2448
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1200
bl vg_p384_plain_mul_q0
add x26, x0, #1248
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2400
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1248
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2400
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2448
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2496
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2496
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #2544
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1248
bl vg_p384_plain_mul_q0
add x26, x0, #1296
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2496
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1296
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2496
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2544
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2592
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2592
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #2640
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1296
bl vg_p384_plain_mul_q0
add x26, x0, #1344
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2592
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1344
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2592
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2640
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2688
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2688
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #2736
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1344
bl vg_p384_plain_mul_q0
add x26, x0, #1392
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2688
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1392
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2688
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2736
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2784
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2784
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #2832
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1392
bl vg_p384_plain_mul_q0
add x26, x0, #1440
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2784
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1440
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2784
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2832
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2880
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2880
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #2928
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1440
bl vg_p384_plain_mul_q0
add x26, x0, #1488
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2880
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1488
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2880
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2928
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2976
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2976
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #3024
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1488
bl vg_p384_plain_mul_q0
add x26, x0, #96
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #624
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
add x26, x0, #576
movz x1, #1, lsl #0
movz x2, #0, lsl #0
stp x1, x2, [x26, #0]
stp x2, x2, [x26, #16]
stp x2, x2, [x26, #32]
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2976
mov v22.d[0], x26
add x26, x0, #2976
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #3024
mov v22.d[0], x26
add x26, x0, #3024
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #3024
mov v22.d[0], x26
add x26, x0, #3024
add x27, x0, #3024
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1488
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2880
mov v22.d[0], x26
add x26, x0, #2880
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2928
mov v22.d[0], x26
add x26, x0, #2928
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2928
mov v22.d[0], x26
add x26, x0, #2928
add x27, x0, #2928
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1440
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2784
mov v22.d[0], x26
add x26, x0, #2784
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2832
mov v22.d[0], x26
add x26, x0, #2832
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2832
mov v22.d[0], x26
add x26, x0, #2832
add x27, x0, #2832
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1392
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2688
mov v22.d[0], x26
add x26, x0, #2688
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2736
mov v22.d[0], x26
add x26, x0, #2736
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2736
mov v22.d[0], x26
add x26, x0, #2736
add x27, x0, #2736
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1344
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2592
mov v22.d[0], x26
add x26, x0, #2592
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2640
mov v22.d[0], x26
add x26, x0, #2640
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2640
mov v22.d[0], x26
add x26, x0, #2640
add x27, x0, #2640
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1296
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2496
mov v22.d[0], x26
add x26, x0, #2496
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2544
mov v22.d[0], x26
add x26, x0, #2544
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2544
mov v22.d[0], x26
add x26, x0, #2544
add x27, x0, #2544
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1248
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2400
mov v22.d[0], x26
add x26, x0, #2400
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2448
mov v22.d[0], x26
add x26, x0, #2448
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2448
mov v22.d[0], x26
add x26, x0, #2448
add x27, x0, #2448
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1200
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2304
mov v22.d[0], x26
add x26, x0, #2304
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2352
mov v22.d[0], x26
add x26, x0, #2352
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2352
mov v22.d[0], x26
add x26, x0, #2352
add x27, x0, #2352
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1152
bl vg_p384_plain_mul_q0
bl vg_p384_table_back_q0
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
and x3, x17, x3
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x14, x17, hs
csel x22, x15, x22, hs
csel x23, x21, x23, hs
csel x11, x4, x11, hs
csel x12, x5, x12, hs
csel x13, x6, x13, hs
adds x17, x17, x1
adcs x22, x22, x2
adcs x23, x23, x8
adcs x11, x11, x9
adcs x12, x12, x10
adcs x13, x13, x16
adc x6, x7, x7
extr x24, x6, x13, #2
extr x16, x13, x12, #2
extr x10, x12, x11, #2
extr x9, x11, x23, #2
extr x8, x23, x22, #2
extr x2, x22, x17, #2
lsl x1, x17, #62
add x26, x0, #576
stp x2, x8, [x26, #0]
stp x9, x10, [x26, #16]
stp x16, x24, [x26, #32]
str x1, [x0, #768]
add x26, x0, #1536
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #0
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #624
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_sub_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #384
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #240
bl vg_p384_plain_mul_wide_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #144
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #1584
bl vg_p384_plain_sub_q0
add x26, x0, #96
movz x1, #1, lsl #0
movz x2, #0, lsl #0
stp x1, x2, [x26, #0]
stp x2, x2, [x26, #16]
stp x2, x2, [x26, #32]
movz x16, #77, lsl #0
mov v30.d[0], x16
21:
umov x4, v30.d[0]
umov x5, v30.d[1]
ldr x6, [x0, #768]
add x26, x0, #576
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
lsr x24, x13, #59
extr x16, x13, x12, #59
extr x10, x12, x11, #59
extr x9, x11, x23, #59
extr x8, x23, x22, #59
extr x2, x22, x17, #59
extr x1, x17, x6, #59
lsl x14, x6, #5
str x14, [x0, #768]
add x26, x0, #576
stp x1, x2, [x26, #0]
stp x8, x9, [x26, #16]
stp x10, x16, [x26, #32]
lsr x3, x24, #4
sub x3, x3, #1
eor x1, x24, x3
movz x2, #15, lsl #0
and x1, x1, x2
lsr x3, x3, #63
dup v24.2d, x1
add x16, x0, #1536
movz x17, #1, lsl #0
dup v20.2d, x17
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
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
add x26, x0, #528
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
mov v30.d[0], x4
mov v30.d[1], x5
bl vg_p384_plain_double_q0
bl vg_p384_plain_double_q0
bl vg_p384_plain_double_q0
bl vg_p384_plain_double_q0
bl vg_p384_plain_double_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #480
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #528
add x27, x0, #192
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #0
bl vg_p384_plain_sub_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #240
bl vg_p384_plain_mul_neg_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #240
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #0
bl vg_p384_plain_half_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #288
bl vg_p384_plain_sqr_add_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #288
bl vg_p384_plain_add_q0
add x26, x0, #384
mov v22.d[0], x26
add x26, x0, #336
add x27, x0, #48
bl vg_p384_plain_mul_wide_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #240
bl vg_p384_plain_mul_add_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #384
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_wide_q0
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 21b
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #624
bl vg_p384_plain_mul_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #0
bl vg_p384_plain_sqr_q0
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
str x1, [x0, #832]
ldr x1, [x0, #4152]
str x1, [x0, #840]
ldr x1, [x0, #4160]
str x1, [x0, #848]
ldr x1, [x0, #4168]
str x1, [x0, #856]
ldr x1, [x0, #4176]
str x1, [x0, #864]
ldr x1, [x0, #4184]
str x1, [x0, #872]
ldr x1, [x0, #64]
str x1, [x0, #3816]
ldr x1, [x0, #72]
str x1, [x0, #3824]
ldr x1, [x0, #80]
str x1, [x0, #3832]
ldr x1, [x0, #88]
str x1, [x0, #3840]
ldr x1, [x0, #96]
str x1, [x0, #3848]
ldr x1, [x0, #104]
str x1, [x0, #3856]
ldr x1, [x0, #832]
str x1, [x0, #3864]
ldr x1, [x0, #840]
str x1, [x0, #3872]
ldr x1, [x0, #848]
str x1, [x0, #3880]
ldr x1, [x0, #856]
str x1, [x0, #3888]
ldr x1, [x0, #864]
str x1, [x0, #3896]
ldr x1, [x0, #872]
str x1, [x0, #3904]
str xzr, [x0, #3912]
movz x1, #2048, lsl #0
movk x1, #61440, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #3920]
movz x1, #2047, lsl #0
movk x1, #4096, lsl #32
str x1, [x0, #3928]
movz x1, #61440, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #3936]
movz x1, #2047, lsl #0
movk x1, #4096, lsl #32
str x1, [x0, #3944]
movz x1, #2048, lsl #0
str x1, [x0, #3952]
movz x1, #1, lsl #0
movk x1, #1, lsl #32
str x1, [x0, #3960]
mov v29.d[0], x30
bl vg_inv6_q0
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1696, lsl #0
movz x2, #736, lsl #0
movz x3, #1456, lsl #0
bl vg_p384_mul_mod_p_q0
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1744, lsl #0
movz x2, #1696, lsl #0
movz x3, #256, lsl #0
bl vg_p384_mul_mod_p_q0
umov x30, v29.d[0]
movz x7, #0, lsl #0
ldr x1, [x0, #1600]
ldr x2, [x0, #112]
subs x16, x1, x2
ldr x1, [x0, #1608]
ldr x2, [x0, #120]
sbcs x16, x1, x2
ldr x1, [x0, #1616]
ldr x2, [x0, #128]
sbcs x16, x1, x2
ldr x1, [x0, #1624]
ldr x2, [x0, #136]
sbcs x16, x1, x2
ldr x1, [x0, #1632]
ldr x2, [x0, #144]
sbcs x16, x1, x2
ldr x1, [x0, #1640]
ldr x2, [x0, #152]
sbcs x16, x1, x2
sbc x2, x7, x7
add x4, x2, #0
movz x7, #0, lsl #0
ldr x1, [x0, #1600]
ldr x2, [x0, #1608]
orr x1, x1, x2
ldr x2, [x0, #1616]
orr x1, x1, x2
ldr x2, [x0, #1624]
orr x1, x1, x2
ldr x2, [x0, #1632]
orr x1, x1, x2
ldr x2, [x0, #1640]
orr x1, x1, x2
subs x16, x7, x1
sbc x2, x7, x7
and x2, x2, x4
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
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
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
ldr x3, [x0, #2176]
ldr x1, [x0, #1744]
and x1, x1, x3
rev x1, x1
str x1, [x20, #40]
ldr x1, [x0, #1752]
and x1, x1, x3
rev x1, x1
str x1, [x20, #32]
ldr x1, [x0, #1760]
and x1, x1, x3
rev x1, x1
str x1, [x20, #24]
ldr x1, [x0, #1768]
and x1, x1, x3
rev x1, x1
str x1, [x20, #16]
ldr x1, [x0, #1776]
and x1, x1, x3
rev x1, x1
str x1, [x20, #8]
ldr x1, [x0, #1784]
and x1, x1, x3
rev x1, x1
str x1, [x20, #0]
ldp x19, x20, [x0, #0]
ldp x21, x22, [x0, #16]
ldp x23, x24, [x0, #32]
ldp x25, x30, [x0, #48]
movz x1, #1, lsl #0
and x0, x3, x1
add x9, x30, #0
bl vg_clear_regs_q0
add x30, x9, #0
add w0, w0, #0
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_setup_q0, %function
vg_p384_setup_q0:
ldr x5, [x3, #40]
rev x5, x5
str x5, [x0, #1552]
ldr x5, [x3, #32]
rev x5, x5
str x5, [x0, #1560]
ldr x5, [x3, #24]
rev x5, x5
str x5, [x0, #1568]
ldr x5, [x3, #16]
rev x5, x5
str x5, [x0, #1576]
ldr x5, [x3, #8]
rev x5, x5
str x5, [x0, #1584]
ldr x5, [x3, #0]
rev x5, x5
str x5, [x0, #1592]
ldr x5, [x1, #40]
rev x5, x5
str x5, [x0, #1600]
ldr x5, [x1, #32]
rev x5, x5
str x5, [x0, #1608]
ldr x5, [x1, #24]
rev x5, x5
str x5, [x0, #1616]
ldr x5, [x1, #16]
rev x5, x5
str x5, [x0, #1624]
ldr x5, [x1, #8]
rev x5, x5
str x5, [x0, #1632]
ldr x5, [x1, #0]
rev x5, x5
str x5, [x0, #1640]
ldr x5, [x2, #40]
rev x5, x5
str x5, [x0, #1648]
ldr x5, [x2, #32]
rev x5, x5
str x5, [x0, #1656]
ldr x5, [x2, #24]
rev x5, x5
str x5, [x0, #1664]
ldr x5, [x2, #16]
rev x5, x5
str x5, [x0, #1672]
ldr x5, [x2, #8]
rev x5, x5
str x5, [x0, #1680]
ldr x5, [x2, #0]
rev x5, x5
str x5, [x0, #1688]
movz x1, #65535, lsl #0
movk x1, #65535, lsl #16
str x1, [x0, #64]
str x1, [x0, #312]
str x1, [x0, #792]
movz x1, #65535, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #72]
movn x1, #1, lsl #0
str x1, [x0, #80]
movn x1, #0, lsl #48
str x1, [x0, #88]
str x1, [x0, #96]
str x1, [x0, #104]
str x1, [x0, #136]
str x1, [x0, #144]
str x1, [x0, #152]
str x1, [x0, #376]
str x1, [x0, #384]
str x1, [x0, #392]
movz x1, #10611, lsl #0
movk x1, #52421, lsl #16
movk x1, #6506, lsl #32
movk x1, #60652, lsl #48
str x1, [x0, #112]
movz x1, #42874, lsl #0
movk x1, #18608, lsl #16
movk x1, #3506, lsl #32
movk x1, #22554, lsl #48
str x1, [x0, #120]
movz x1, #11743, lsl #0
movk x1, #62519, lsl #16
movk x1, #19841, lsl #32
movk x1, #51043, lsl #48
str x1, [x0, #128]
movz x1, #0, lsl #48
str x1, [x0, #208]
str x1, [x0, #216]
str x1, [x0, #224]
str x1, [x0, #232]
str x1, [x0, #240]
str x1, [x0, #248]
str x1, [x0, #264]
str x1, [x0, #272]
str x1, [x0, #280]
str x1, [x0, #288]
str x1, [x0, #296]
str x1, [x0, #328]
str x1, [x0, #336]
str x1, [x0, #344]
str x1, [x0, #616]
str x1, [x0, #624]
str x1, [x0, #632]
str x1, [x0, #736]
str x1, [x0, #744]
str x1, [x0, #752]
str x1, [x0, #760]
str x1, [x0, #768]
str x1, [x0, #776]
str x1, [x0, #808]
str x1, [x0, #816]
str x1, [x0, #824]
str x1, [x0, #832]
str x1, [x0, #840]
str x1, [x0, #848]
str x1, [x0, #856]
str x1, [x0, #864]
str x1, [x0, #872]
movz x1, #1, lsl #0
str x1, [x0, #256]
str x1, [x0, #320]
str x1, [x0, #800]
movn x1, #65534, lsl #0
movk x1, #0, lsl #16
str x1, [x0, #304]
str x1, [x0, #784]
movz x1, #65532, lsl #0
movk x1, #65535, lsl #16
movk x1, #3, lsl #32
str x1, [x0, #352]
movz x1, #65532, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #360]
movn x1, #4, lsl #0
str x1, [x0, #368]
movz x1, #11724, lsl #0
movk x1, #40257, lsl #16
movk x1, #34929, lsl #32
movk x1, #2065, lsl #48
str x1, [x0, #400]
movz x1, #13036, lsl #0
movk x1, #31308, lsl #16
movk x1, #44504, lsl #32
movk x1, #63273, lsl #48
str x1, [x0, #408]
movz x1, #558, lsl #0
movk x1, #6432, lsl #16
movk x1, #8347, lsl #32
movk x1, #30706, lsl #48
str x1, [x0, #416]
movz x1, #35554, lsl #0
movk x1, #38035, lsl #16
movk x1, #19438, lsl #32
movk x1, #58167, lsl #48
str x1, [x0, #424]
movz x1, #8340, lsl #0
movk x1, #7938, lsl #16
movk x1, #8692, lsl #32
movk x1, #46635, lsl #48
str x1, [x0, #432]
movz x1, #49145, lsl #0
movk x1, #24655, lsl #16
movk x1, #4427, lsl #32
movk x1, #52488, lsl #48
str x1, [x0, #440]
movz x1, #46376, lsl #0
movk x1, #18880, lsl #16
movk x1, #30054, lsl #32
movk x1, #15824, lsl #48
str x1, [x0, #448]
movz x1, #52792, lsl #0
movk x1, #41174, lsl #16
movk x1, #30946, lsl #32
movk x1, #8419, lsl #48
str x1, [x0, #456]
movz x1, #19822, lsl #0
movk x1, #21531, lsl #16
movk x1, #15100, lsl #32
movk x1, #34716, lsl #48
str x1, [x0, #464]
movz x1, #3839, lsl #0
movk x1, #22947, lsl #16
movk x1, #34436, lsl #32
movk x1, #25684, lsl #48
str x1, [x0, #472]
movz x1, #56875, lsl #0
movk x1, #24910, lsl #16
movk x1, #63267, lsl #32
movk x1, #33071, lsl #48
str x1, [x0, #480]
movz x1, #5395, lsl #0
movk x1, #10654, lsl #16
movk x1, #44482, lsl #32
movk x1, #19770, lsl #48
str x1, [x0, #488]
movz x1, #42238, lsl #0
movk x1, #19203, lsl #16
movk x1, #15789, lsl #32
movk x1, #8964, lsl #48
str x1, [x0, #496]
movz x1, #43436, lsl #0
movk x1, #31668, lsl #16
movk x1, #43199, lsl #32
movk x1, #41407, lsl #48
str x1, [x0, #504]
movz x1, #45136, lsl #0
movk x1, #11907, lsl #16
movk x1, #59222, lsl #32
movk x1, #35757, lsl #48
str x1, [x0, #512]
movz x1, #65497, lsl #0
movk x1, #26868, lsl #16
movk x1, #21017, lsl #32
movk x1, #50883, lsl #48
str x1, [x0, #520]
movz x1, #43072, lsl #0
movk x1, #14697, lsl #16
movk x1, #550, lsl #32
movk x1, #56704, lsl #48
str x1, [x0, #528]
movz x1, #50665, lsl #0
movk x1, #23061, lsl #16
movk x1, #43970, lsl #32
movk x1, #11128, lsl #48
str x1, [x0, #536]
movz x1, #2473, lsl #0
movk x1, #6580, lsl #16
movk x1, #39716, lsl #32
movk x1, #11569, lsl #48
str x1, [x0, #544]
movz x1, #42009, lsl #0
movk x1, #57114, lsl #16
movk x1, #33253, lsl #32
movk x1, #65341, lsl #48
str x1, [x0, #552]
movz x1, #10567, lsl #0
movk x1, #64696, lsl #16
movk x1, #18490, lsl #32
movk x1, #48190, lsl #48
str x1, [x0, #560]
movz x1, #7365, lsl #0
movk x1, #19115, lsl #16
movk x1, #18711, lsl #32
movk x1, #54285, lsl #48
str x1, [x0, #568]
movz x1, #26773, lsl #0
movk x1, #10278, lsl #16
movk x1, #23418, lsl #32
movk x1, #16304, lsl #48
str x1, [x0, #576]
movz x1, #48929, lsl #0
movk x1, #11065, lsl #16
movk x1, #60929, lsl #32
movk x1, #3204, lsl #48
str x1, [x0, #584]
movz x1, #54925, lsl #0
movk x1, #13114, lsl #16
movk x1, #59029, lsl #32
movk x1, #4883, lsl #48
str x1, [x0, #592]
movz x1, #22661, lsl #0
movk x1, #46927, lsl #16
movk x1, #62029, lsl #32
movk x1, #42981, lsl #48
str x1, [x0, #600]
movz x1, #53792, lsl #0
movk x1, #3016, lsl #16
movk x1, #45694, lsl #32
movk x1, #14492, lsl #48
str x1, [x0, #608]
movn x1, #0, lsl #48
str x1, [x0, #2176]
ret
.p2align 6
.type vg_p384_check_point_q0, %function
vg_p384_check_point_q0:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
movz x7, #0, lsl #0
ldr x1, [x0, #1648]
ldr x2, [x0, #64]
subs x16, x1, x2
ldr x1, [x0, #1656]
ldr x2, [x0, #72]
sbcs x16, x1, x2
ldr x1, [x0, #1664]
ldr x2, [x0, #80]
sbcs x16, x1, x2
ldr x1, [x0, #1672]
ldr x2, [x0, #88]
sbcs x16, x1, x2
ldr x1, [x0, #1680]
ldr x2, [x0, #96]
sbcs x16, x1, x2
ldr x1, [x0, #1688]
ldr x2, [x0, #104]
sbcs x16, x1, x2
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
movz x7, #0, lsl #0
ldr x1, [x0, #1792]
ldr x2, [x0, #64]
subs x16, x1, x2
ldr x1, [x0, #1800]
ldr x2, [x0, #72]
sbcs x16, x1, x2
ldr x1, [x0, #1808]
ldr x2, [x0, #80]
sbcs x16, x1, x2
ldr x1, [x0, #1816]
ldr x2, [x0, #88]
sbcs x16, x1, x2
ldr x1, [x0, #1824]
ldr x2, [x0, #96]
sbcs x16, x1, x2
ldr x1, [x0, #1832]
ldr x2, [x0, #104]
sbcs x16, x1, x2
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
mov v29.d[0], x30
movz x1, #1696, lsl #0
movz x2, #1648, lsl #0
movz x3, #1936, lsl #0
bl vg_p384_mul_mod_p_q0
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1744, lsl #0
movz x2, #1792, lsl #0
movz x3, #1936, lsl #0
bl vg_p384_mul_mod_p_q0
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1840, lsl #0
movz x2, #1744, lsl #0
movz x3, #1744, lsl #0
bl vg_p384_sqr_mod_p_q0
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2032, lsl #0
movz x2, #1696, lsl #0
movz x3, #1696, lsl #0
bl vg_p384_sqr_mod_p_q0
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2080, lsl #0
movz x2, #2032, lsl #0
movz x3, #1696, lsl #0
bl vg_p384_mul_mod_p_q0
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2032, lsl #0
movz x2, #352, lsl #0
movz x3, #1696, lsl #0
bl vg_p384_mul_mod_p_q0
umov x30, v29.d[0]
movz x7, #0, lsl #0
ldr x8, [x0, #2080]
ldr x9, [x0, #2088]
ldr x10, [x0, #2096]
ldr x11, [x0, #2104]
ldr x12, [x0, #2112]
ldr x13, [x0, #2120]
ldr x2, [x0, #2032]
adds x8, x8, x2
ldr x2, [x0, #2040]
adcs x9, x9, x2
ldr x2, [x0, #2048]
adcs x10, x10, x2
ldr x2, [x0, #2056]
adcs x11, x11, x2
ldr x2, [x0, #2064]
adcs x12, x12, x2
ldr x2, [x0, #2072]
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
str x8, [x0, #1888]
str x9, [x0, #1896]
str x10, [x0, #1904]
str x11, [x0, #1912]
str x12, [x0, #1920]
str x13, [x0, #1928]
movz x7, #0, lsl #0
ldr x8, [x0, #1888]
ldr x9, [x0, #1896]
ldr x10, [x0, #1904]
ldr x11, [x0, #1912]
ldr x12, [x0, #1920]
ldr x13, [x0, #1928]
ldr x2, [x0, #1984]
adds x8, x8, x2
ldr x2, [x0, #1992]
adcs x9, x9, x2
ldr x2, [x0, #2000]
adcs x10, x10, x2
ldr x2, [x0, #2008]
adcs x11, x11, x2
ldr x2, [x0, #2016]
adcs x12, x12, x2
ldr x2, [x0, #2024]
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
str x8, [x0, #2080]
str x9, [x0, #2088]
str x10, [x0, #2096]
str x11, [x0, #2104]
str x12, [x0, #2112]
str x13, [x0, #2120]
movz x7, #0, lsl #0
ldr x8, [x0, #1840]
ldr x9, [x0, #1848]
ldr x10, [x0, #1856]
ldr x11, [x0, #1864]
ldr x12, [x0, #1872]
ldr x13, [x0, #1880]
ldr x2, [x0, #2080]
subs x8, x8, x2
ldr x2, [x0, #2088]
sbcs x9, x9, x2
ldr x2, [x0, #2096]
sbcs x10, x10, x2
ldr x2, [x0, #2104]
sbcs x11, x11, x2
ldr x2, [x0, #2112]
sbcs x12, x12, x2
ldr x2, [x0, #2120]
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
str x8, [x0, #2032]
str x9, [x0, #2040]
str x10, [x0, #2048]
str x11, [x0, #2056]
str x12, [x0, #2064]
str x13, [x0, #2072]
movz x7, #0, lsl #0
ldr x1, [x0, #2032]
ldr x2, [x0, #2040]
orr x1, x1, x2
ldr x2, [x0, #2048]
orr x1, x1, x2
ldr x2, [x0, #2056]
orr x1, x1, x2
ldr x2, [x0, #2064]
orr x1, x1, x2
ldr x2, [x0, #2072]
orr x1, x1, x2
movz x5, #1, lsl #0
subs x16, x1, x5
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
ldr x3, [x0, #2176]
ldr x1, [x0, #448]
ldr x2, [x0, #1696]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1888]
ldr x1, [x0, #456]
ldr x2, [x0, #1704]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1896]
ldr x1, [x0, #464]
ldr x2, [x0, #1712]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1904]
ldr x1, [x0, #472]
ldr x2, [x0, #1720]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1912]
ldr x1, [x0, #480]
ldr x2, [x0, #1728]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1920]
ldr x1, [x0, #488]
ldr x2, [x0, #1736]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1928]
ldr x1, [x0, #496]
ldr x2, [x0, #1744]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2128]
ldr x1, [x0, #504]
ldr x2, [x0, #1752]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2136]
ldr x1, [x0, #512]
ldr x2, [x0, #1760]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2144]
ldr x1, [x0, #520]
ldr x2, [x0, #1768]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2152]
ldr x1, [x0, #528]
ldr x2, [x0, #1776]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2160]
ldr x1, [x0, #536]
ldr x2, [x0, #1784]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2168]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_mul_mod_p_q0, %function
vg_p384_mul_mod_p_q0:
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
mov v19.d[1], x19
add x19, x0, x1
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
str x8, [x19, #0]
str x9, [x19, #8]
str x10, [x19, #16]
str x22, [x19, #24]
str x11, [x19, #32]
str x12, [x19, #40]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x19, v19.d[1]
ret
.p2align 6
.type vg_p384_sqr_mod_p_q0, %function
vg_p384_sqr_mod_p_q0:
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
mov v19.d[1], x19
add x19, x0, x1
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
str x8, [x19, #0]
str x9, [x19, #8]
str x10, [x19, #16]
str x22, [x19, #24]
str x11, [x19, #32]
str x12, [x19, #40]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x19, v19.d[1]
ret
.p2align 6
.type vg_p384_table_head_q0, %function
vg_p384_table_head_q0:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v31.d[0], x30
add x26, x0, #624
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #96
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #624
bl vg_p384_plain_mul_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #624
bl vg_p384_plain_mul_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #624
bl vg_p384_plain_mul_q0
add x26, x0, #1536
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #624
bl vg_p384_plain_mul_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #48
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_sub_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #384
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #240
bl vg_p384_plain_mul_wide_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #144
bl vg_p384_plain_sub_q0
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #1536
mov v22.d[0], x26
add x26, x0, #1536
add x27, x0, #1584
bl vg_p384_plain_mul_q0
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #1584
add x27, x0, #1584
bl vg_p384_plain_mul_neg_q0
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #1584
add x27, x0, #0
bl vg_p384_plain_half_q0
bl vg_p384_plain_double_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #0
bl vg_p384_plain_half_q0
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1536
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1536
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1584
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #1632
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1632
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #1680
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #816
bl vg_p384_plain_mul_q0
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1632
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1632
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1680
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #1728
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1728
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #1776
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #864
bl vg_p384_plain_mul_q0
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1728
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #912
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1728
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1776
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #1824
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1824
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #1872
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #912
bl vg_p384_plain_mul_q0
add x26, x0, #960
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1824
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #960
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1824
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1872
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #1920
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1920
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #1968
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #960
bl vg_p384_plain_mul_q0
add x26, x0, #1008
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1920
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1008
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1920
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1968
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2016
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2016
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #2064
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1008
bl vg_p384_plain_mul_q0
add x26, x0, #1056
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2016
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1056
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2016
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2064
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2112
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2112
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #2160
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1056
bl vg_p384_plain_mul_q0
add x26, x0, #1104
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2112
bl vg_p384_plain_sub_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1104
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2112
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2160
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q0
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2208
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2208
bl vg_p384_plain_sub_q0
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q0
add x26, x0, #2256
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q0
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1104
bl vg_p384_plain_mul_q0
umov x30, v31.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_plain_mul_q0, %function
vg_p384_plain_mul_q0:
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
movz x10, #1, lsl #0
lsl x1, x4, #32
extr x2, x5, x4, #32
extr x3, x6, x5, #32
extr x8, x7, x6, #32
adds x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adcs x14, x14, x5
adcs x15, x15, x6
adc x9, x7, x7
subs x11, x11, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x4
adcs x3, x3, x10
adc x8, x8, x7
adds x12, x12, x1
adcs x13, x13, x2
adcs x14, x14, x3
adcs x15, x15, x8
adcs x21, x21, x9
adc x4, x7, x7
lsl x1, x14, #32
extr x2, x15, x14, #32
extr x3, x21, x15, #32
extr x8, x4, x21, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x15
adcs x12, x12, x21
adc x9, x4, x7
subs x17, x17, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x14
adcs x3, x3, x4
adc x8, x8, x7
adds x22, x22, x1
adcs x23, x23, x2
adcs x11, x11, x3
adcs x12, x12, x8
adcs x13, x13, x9
sbc x24, x7, x7
lsr x14, x24, #32
sub x15, x7, x14
lsr x21, x24, #63
subs x17, x17, x15
sbcs x22, x22, x14
sbcs x23, x23, x21
sbcs x11, x11, x7
sbcs x12, x12, x7
sbcs x13, x13, x7
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_add_q0, %function
vg_p384_plain_add_q0:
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
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_sqr_q0, %function
vg_p384_plain_sqr_q0:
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
lsr x6, x5, #63
extr x5, x5, x4, #63
extr x4, x4, x21, #63
extr x21, x21, x15, #63
extr x15, x15, x14, #63
extr x14, x14, x13, #63
extr x13, x13, x12, #63
extr x12, x12, x11, #63
extr x11, x11, x23, #63
extr x23, x23, x22, #63
lsl x22, x22, #1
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
movz x10, #1, lsl #0
lsl x1, x4, #32
extr x2, x5, x4, #32
extr x3, x6, x5, #32
extr x8, x7, x6, #32
adds x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adcs x14, x14, x5
adcs x15, x15, x6
adc x9, x7, x7
subs x11, x11, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x4
adcs x3, x3, x10
adc x8, x8, x7
adds x12, x12, x1
adcs x13, x13, x2
adcs x14, x14, x3
adcs x15, x15, x8
adcs x21, x21, x9
adc x4, x7, x7
lsl x1, x14, #32
extr x2, x15, x14, #32
extr x3, x21, x15, #32
extr x8, x4, x21, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x15
adcs x12, x12, x21
adc x9, x4, x7
subs x17, x17, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x14
adcs x3, x3, x4
adc x8, x8, x7
adds x22, x22, x1
adcs x23, x23, x2
adcs x11, x11, x3
adcs x12, x12, x8
adcs x13, x13, x9
sbc x24, x7, x7
lsr x14, x24, #32
sub x15, x7, x14
lsr x21, x24, #63
subs x17, x17, x15
sbcs x22, x22, x14
sbcs x23, x23, x21
sbcs x11, x11, x7
sbcs x12, x12, x7
sbcs x13, x13, x7
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_sub_q0, %function
vg_p384_plain_sub_q0:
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
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_mul_wide_q0, %function
vg_p384_plain_mul_wide_q0:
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
.p2align 6
.type vg_p384_plain_mul_neg_q0, %function
vg_p384_plain_mul_neg_q0:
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
movz x10, #1, lsl #0
lsl x1, x4, #32
extr x2, x5, x4, #32
extr x3, x6, x5, #32
extr x8, x7, x6, #32
adds x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adcs x14, x14, x5
adcs x15, x15, x6
adc x9, x7, x7
subs x11, x11, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x4
adcs x3, x3, x10
adc x8, x8, x7
adds x12, x12, x1
adcs x13, x13, x2
adcs x14, x14, x3
adcs x15, x15, x8
adcs x21, x21, x9
adc x4, x7, x7
lsl x1, x14, #32
extr x2, x15, x14, #32
extr x3, x21, x15, #32
extr x8, x4, x21, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x15
adcs x12, x12, x21
adc x9, x4, x7
subs x17, x17, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x14
adcs x3, x3, x4
adc x8, x8, x7
adds x22, x22, x1
adcs x23, x23, x2
adcs x11, x11, x3
adcs x12, x12, x8
adcs x13, x13, x9
adc x24, x7, x7
sub x24, x7, x24
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x17, x14, x17
sbcs x22, x15, x22
sbcs x23, x21, x23
sbcs x11, x24, x11
sbcs x12, x24, x12
sbcs x13, x24, x13
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_half_q0, %function
vg_p384_plain_half_q0:
movz x7, #0, lsl #0
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movz x5, #1, lsl #0
and x24, x17, x5
sub x24, x7, x24
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x24
adcs x12, x12, x24
adcs x13, x13, x24
adc x3, x7, x7
extr x17, x22, x17, #1
extr x22, x23, x22, #1
extr x23, x11, x23, #1
extr x11, x12, x11, #1
extr x12, x13, x12, #1
extr x13, x3, x13, #1
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_double_q0, %function
vg_p384_plain_double_q0:
ins v22.d[1], x19
ins v22.d[0], x30
mov x7, #0
ldp x1, x2, [x0, #48]
ldp x3, x4, [x0, #64]
mul x5, x1, x3
umulh x6, x1, x2
adds x5, x5, x6
mul x6, x1, x4
umulh x8, x1, x3
adcs x6, x6, x8
ldp x8, x9, [x0, #80]
mul x10, x1, x8
umulh x11, x1, x4
adcs x10, x10, x11
mul x11, x1, x9
umulh x12, x1, x8
adcs x11, x11, x12
umulh x12, x1, x9
adc x12, x12, x7
mul x13, x2, x3
adds x6, x6, x13
mul x13, x2, x4
adcs x10, x10, x13
mul x13, x2, x8
adcs x11, x11, x13
mul x13, x2, x9
adcs x12, x12, x13
adc x13, x7, x7
umulh x14, x2, x3
adds x10, x10, x14
umulh x14, x2, x4
adcs x11, x11, x14
umulh x14, x2, x8
adcs x12, x12, x14
umulh x14, x2, x9
adc x13, x13, x14
mul x14, x3, x4
adds x11, x11, x14
mul x14, x3, x8
adcs x12, x12, x14
mul x14, x3, x9
adcs x13, x13, x14
adc x14, x7, x7
umulh x15, x3, x4
adds x12, x12, x15
umulh x15, x3, x8
adcs x13, x13, x15
umulh x15, x3, x9
adc x14, x14, x15
mul x15, x4, x8
adds x13, x13, x15
mul x15, x4, x9
adcs x14, x14, x15
adc x15, x7, x7
umulh x16, x4, x8
adds x14, x14, x16
umulh x16, x4, x9
adc x15, x15, x16
mul x16, x8, x9
adds x15, x15, x16
mul x16, x1, x2
umulh x17, x8, x9
adc x17, x17, x7
lsl x19, x16, #1
umulh x20, x1, x1
adds x19, x19, x20
extr x16, x5, x16, #63
mul x20, x2, x2
adcs x16, x16, x20
extr x5, x6, x5, #63
umulh x20, x2, x2
adcs x5, x5, x20
extr x6, x10, x6, #63
mul x20, x3, x3
adcs x6, x6, x20
extr x10, x11, x10, #63
umulh x20, x3, x3
adcs x10, x10, x20
extr x11, x12, x11, #63
mul x20, x4, x4
adcs x11, x11, x20
extr x12, x13, x12, #63
umulh x20, x4, x4
adcs x12, x12, x20
extr x13, x14, x13, #63
mul x20, x8, x8
adcs x13, x13, x20
extr x14, x15, x14, #63
umulh x20, x8, x8
adcs x14, x14, x20
extr x15, x17, x15, #63
mul x20, x9, x9
adcs x15, x15, x20
lsr x17, x17, #63
umulh x20, x9, x9
adc x17, x17, x20
ldp x20, x21, [x0, #144]
mul x22, x20, x2
umulh x23, x20, x1
adds x22, x22, x23
mul x23, x20, x3
umulh x24, x20, x2
adcs x23, x23, x24
mul x24, x20, x4
umulh x25, x20, x3
adcs x24, x24, x25
mul x25, x20, x8
umulh x26, x20, x4
adcs x25, x25, x26
mul x26, x20, x9
umulh x27, x20, x8
adcs x26, x26, x27
umulh x27, x20, x9
adc x27, x27, x7
adds x5, x5, x14
adcs x6, x6, x15
adcs x10, x10, x17
adcs x11, x11, x15
adcs x12, x12, x17
adc x30, x7, x7
mul x20, x21, x1
adds x20, x22, x20
mul x22, x21, x2
adcs x22, x23, x22
mul x23, x21, x3
adcs x23, x24, x23
mul x24, x21, x4
adcs x24, x25, x24
mul x25, x21, x8
adcs x25, x26, x25
mul x26, x21, x9
adcs x26, x27, x26
adc x27, x7, x7
str x20, [x0, #192]
lsl x20, x14, #32
subs x5, x5, x20
str x5, [x0, #200]
extr x5, x15, x14, #32
sbcs x20, x20, x5
extr x15, x17, x15, #32
sbcs x5, x5, x15
extr x17, x7, x17, #32
sbcs x15, x15, x17
sbc x17, x17, x7
str x16, [x0, #208]
umulh x16, x21, x1
adds x16, x22, x16
umulh x22, x21, x2
adcs x22, x23, x22
umulh x23, x21, x3
adcs x23, x24, x23
umulh x24, x21, x4
adcs x24, x25, x24
umulh x25, x21, x8
adcs x25, x26, x25
umulh x21, x21, x9
adc x21, x27, x21
ldp x26, x27, [x0, #160]
mul x27, x26, x1
adds x16, x16, x27
mul x27, x26, x2
adcs x22, x22, x27
mul x27, x26, x3
adcs x23, x23, x27
mul x27, x26, x4
adcs x24, x24, x27
mul x27, x26, x8
adcs x25, x25, x27
mul x27, x26, x9
adcs x21, x21, x27
adc x27, x7, x7
adds x5, x5, x14
movz x14, #1
adcs x15, x15, x14
adc x17, x17, x7
str x14, [x0, #216]
umulh x14, x26, x1
adds x14, x22, x14
umulh x22, x26, x2
adcs x22, x23, x22
umulh x23, x26, x3
adcs x23, x24, x23
umulh x24, x26, x4
adcs x24, x25, x24
umulh x25, x26, x8
adcs x21, x21, x25
umulh x25, x26, x9
adc x25, x27, x25
adds x6, x6, x20
adcs x5, x10, x5
adcs x10, x11, x15
adcs x11, x12, x17
adcs x12, x13, x30
adc x13, x7, x7
ldp x15, x17, [x0, #168]
mul x20, x15, x1
adds x14, x14, x20
mul x20, x15, x2
adcs x20, x22, x20
mul x22, x15, x3
adcs x22, x23, x22
mul x23, x15, x4
adcs x23, x24, x23
mul x24, x15, x8
adcs x21, x21, x24
mul x24, x15, x9
adcs x24, x25, x24
adc x25, x7, x7
mul x26, x1, x1
adds x26, x26, x10
adcs x19, x19, x11
ldp x30, x27, [x0, #200]
adcs x27, x27, x12
adcs x30, x30, x11
adcs x6, x6, x12
str x14, [x0, #200]
adc x14, x13, x7
str x16, [x0, #208]
umulh x16, x15, x1
adds x16, x20, x16
umulh x20, x15, x2
adcs x20, x22, x20
umulh x22, x15, x3
adcs x22, x23, x22
umulh x23, x15, x4
adcs x21, x21, x23
umulh x23, x15, x8
adcs x23, x24, x23
umulh x15, x15, x9
adc x15, x25, x15
mul x24, x17, x1
adds x16, x16, x24
mul x24, x17, x2
adcs x20, x20, x24
mul x24, x17, x3
adcs x22, x22, x24
mul x24, x17, x4
adcs x21, x21, x24
mul x24, x17, x8
adcs x23, x23, x24
mul x24, x17, x9
adcs x15, x15, x24
adc x24, x7, x7
lsl x25, x10, #32
subs x26, x26, x25
str x26, [x0, #224]
extr x26, x11, x10, #32
sbcs x25, x25, x26
extr x11, x12, x11, #32
sbcs x26, x26, x11
extr x12, x13, x12, #32
sbcs x11, x11, x12
sbc x12, x12, x7
str x16, [x0, #232]
umulh x16, x17, x1
adds x16, x20, x16
umulh x20, x17, x2
adcs x20, x22, x20
umulh x22, x17, x3
adcs x21, x21, x22
umulh x22, x17, x4
adcs x22, x23, x22
umulh x23, x17, x8
adcs x15, x15, x23
umulh x17, x17, x9
adc x17, x24, x17
adds x10, x26, x10
adcs x11, x11, x13
adc x12, x12, x7
ldp x13, x23, [x0, #184]
mul x24, x13, x1
adds x16, x16, x24
mul x24, x13, x2
adcs x20, x20, x24
mul x24, x13, x3
adcs x21, x21, x24
mul x24, x13, x4
adcs x22, x22, x24
mul x24, x13, x8
adcs x15, x15, x24
mul x24, x13, x9
adcs x17, x17, x24
adc x24, x7, x7
adds x19, x19, x25
adcs x10, x27, x10
adcs x11, x30, x11
adcs x6, x6, x12
adcs x5, x5, x14
sbc x12, x7, x7
umulh x14, x13, x1
adds x14, x20, x14
umulh x20, x13, x2
adcs x20, x21, x20
umulh x21, x13, x3
adcs x21, x22, x21
umulh x22, x13, x4
adcs x15, x15, x22
umulh x22, x13, x8
adcs x17, x17, x22
umulh x13, x13, x9
adc x13, x24, x13
ldr x22, [x0, #144]
mul x22, x22, x1
ldp x24, x25, [x0, #384]
adds x22, x22, x24
adcs x23, x23, x25
ldp x25, x24, [x0, #200]
ldp x26, x27, [x0, #400]
adcs x24, x24, x26
adcs x25, x25, x27
ldp x27, x26, [x0, #224]
ldp x30, x9, [x0, #416]
adcs x26, x26, x30
adcs x9, x16, x9
ldp x16, x30, [x0, #432]
adcs x14, x14, x16
adcs x16, x20, x30
ldp x20, x30, [x0, #448]
adcs x20, x21, x20
adcs x15, x15, x30
ldp x21, x30, [x0, #464]
adcs x17, x17, x21
adcs x13, x13, x30
lsr x21, x12, #32
adc x30, x7, x7
sub x8, x7, x21
subs x8, x27, x8
sbcs x19, x19, x21
lsr x12, x12, #63
sbcs x10, x10, x12
sbcs x11, x11, x7
sbcs x6, x6, x7
sbcs x5, x5, x7
ldp x12, x21, [x0, #0]
mul x27, x12, x19
umulh x4, x12, x8
adds x4, x27, x4
mul x27, x12, x10
umulh x3, x12, x19
adcs x3, x27, x3
mul x27, x12, x11
umulh x1, x12, x10
adcs x1, x27, x1
mul x27, x12, x6
umulh x2, x12, x11
adcs x2, x27, x2
mul x27, x12, x5
str x24, [x0, #224]
umulh x24, x12, x6
adcs x24, x27, x24
umulh x27, x12, x5
adc x27, x27, x7
adds x25, x25, x15
adcs x26, x26, x17
adcs x9, x9, x13
adcs x14, x14, x17
adcs x16, x16, x13
adc x12, x30, x7
str x23, [x0, #232]
mul x23, x21, x8
adds x4, x4, x23
mul x23, x21, x19
adcs x3, x3, x23
mul x23, x21, x10
adcs x1, x1, x23
mul x23, x21, x11
adcs x2, x2, x23
mul x23, x21, x6
adcs x23, x24, x23
mul x24, x21, x5
adcs x24, x27, x24
adc x27, x7, x7
str x4, [x0, #200]
lsl x4, x15, #32
subs x25, x25, x4
str x25, [x0, #208]
extr x25, x17, x15, #32
sbcs x4, x4, x25
extr x17, x13, x17, #32
sbcs x25, x25, x17
extr x13, x30, x13, #32
sbcs x17, x17, x13
sbc x13, x13, x7
str x22, [x0, #192]
umulh x22, x21, x8
adds x3, x3, x22
umulh x22, x21, x19
adcs x1, x1, x22
umulh x22, x21, x10
adcs x2, x2, x22
umulh x22, x21, x11
adcs x22, x23, x22
umulh x23, x21, x6
adcs x23, x24, x23
umulh x21, x21, x5
adc x21, x27, x21
adds x15, x25, x15
ldp x24, x25, [x0, #216]
add x27, x24, x30
adcs x17, x17, x27
adc x13, x13, x7
ldp x27, x30, [x0, #16]
mul x24, x27, x8
adds x3, x3, x24
mul x24, x27, x19
adcs x1, x1, x24
mul x24, x27, x10
adcs x2, x2, x24
mul x24, x27, x11
adcs x22, x22, x24
mul x24, x27, x6
adcs x23, x23, x24
mul x24, x27, x5
adcs x21, x21, x24
adc x24, x7, x7
adds x4, x26, x4
adcs x9, x9, x15
adcs x14, x14, x17
adcs x13, x16, x13
adcs x12, x20, x12
adc x15, x7, x7
umulh x16, x27, x8
adds x1, x1, x16
umulh x16, x27, x19
adcs x2, x2, x16
umulh x16, x27, x10
adcs x16, x22, x16
umulh x17, x27, x11
adcs x17, x23, x17
umulh x20, x27, x6
adcs x20, x21, x20
umulh x21, x27, x5
adc x21, x24, x21
ldr x22, [x0, #192]
adds x22, x22, x14
ldr x23, [x0, #232]
adcs x23, x23, x13
adcs x24, x25, x12
ldr x25, [x0, #208]
adcs x25, x25, x13
adcs x4, x4, x12
adc x26, x15, x7
mul x27, x30, x8
adds x1, x1, x27
mul x27, x30, x19
adcs x2, x2, x27
mul x27, x30, x10
adcs x16, x16, x27
mul x27, x30, x11
adcs x17, x17, x27
mul x27, x30, x6
adcs x20, x20, x27
mul x27, x30, x5
adcs x21, x21, x27
adc x27, x7, x7
str x3, [x0, #208]
umulh x3, x30, x8
adds x2, x2, x3
umulh x3, x30, x19
adcs x3, x16, x3
umulh x16, x30, x10
adcs x16, x17, x16
umulh x17, x30, x11
adcs x17, x20, x17
umulh x20, x30, x6
adcs x20, x21, x20
umulh x21, x30, x5
adc x21, x27, x21
lsl x27, x14, #32
subs x22, x22, x27
extr x30, x13, x14, #32
sbcs x27, x27, x30
extr x13, x12, x13, #32
sbcs x30, x30, x13
extr x12, x15, x12, #32
sbcs x13, x13, x12
sbc x12, x12, x7
str x1, [x0, #224]
ldr x1, [x0, #32]
str x22, [x0, #232]
mul x22, x1, x8
adds x2, x2, x22
mul x22, x1, x19
adcs x3, x3, x22
mul x22, x1, x10
adcs x16, x16, x22
mul x22, x1, x11
adcs x17, x17, x22
mul x22, x1, x6
adcs x20, x20, x22
mul x22, x1, x5
adcs x21, x21, x22
adc x22, x7, x7
adds x14, x30, x14
adcs x13, x13, x15
adc x12, x12, x7
umulh x15, x1, x8
adds x3, x3, x15
umulh x15, x1, x19
adcs x15, x16, x15
umulh x16, x1, x10
adcs x16, x17, x16
umulh x17, x1, x11
adcs x17, x20, x17
umulh x20, x1, x6
adcs x20, x21, x20
umulh x1, x1, x5
adc x1, x22, x1
adds x21, x23, x27
adcs x14, x24, x14
adcs x13, x25, x13
adcs x4, x4, x12
adcs x9, x9, x26
sbc x12, x7, x7
ldr x22, [x0, #40]
mul x23, x22, x8
adds x3, x3, x23
mul x23, x22, x19
adcs x15, x15, x23
mul x23, x22, x10
adcs x16, x16, x23
mul x23, x22, x11
adcs x17, x17, x23
mul x23, x22, x6
adcs x20, x20, x23
mul x23, x22, x5
adcs x1, x1, x23
lsr x23, x12, #32
adc x24, x7, x7
sub x25, x7, x23
ldp x27, x26, [x0, #224]
subs x25, x26, x25
sbcs x21, x21, x23
lsr x12, x12, #63
stp x25, x21, [x0, #144]
sbcs x12, x14, x12
sbcs x13, x13, x7
stp x12, x13, [x0, #160]
sbcs x4, x4, x7
sbcs x9, x9, x7
umulh x14, x22, x8
stp x4, x9, [x0, #176]
adds x14, x15, x14
umulh x15, x22, x19
adcs x15, x16, x15
umulh x16, x22, x10
adcs x16, x17, x16
umulh x17, x22, x11
adcs x17, x20, x17
umulh x20, x22, x6
adcs x1, x1, x20
umulh x20, x22, x5
adc x20, x24, x20
mul x22, x25, x12
umulh x23, x25, x21
adds x22, x22, x23
mul x23, x25, x13
umulh x24, x25, x12
adcs x23, x23, x24
mul x24, x25, x4
umulh x26, x25, x13
adcs x24, x24, x26
mul x26, x25, x9
umulh x30, x25, x4
adcs x26, x26, x30
umulh x30, x25, x9
adc x30, x30, x7
adds x27, x27, x17
adcs x2, x2, x1
adcs x3, x3, x20
adcs x14, x14, x1
adcs x15, x15, x20
str x5, [x0, #224]
adc x5, x7, x7
str x6, [x0, #232]
lsl x6, x17, #32
subs x27, x27, x6
str x11, [x0, #192]
extr x11, x1, x17, #32
sbcs x6, x6, x11
extr x1, x20, x1, #32
sbcs x11, x11, x1
extr x20, x7, x20, #32
sbcs x1, x1, x20
sbc x20, x20, x7
str x19, [x0, #240]
mul x19, x21, x12
adds x19, x23, x19
mul x23, x21, x13
adcs x23, x24, x23
mul x24, x21, x4
adcs x24, x26, x24
mul x26, x21, x9
adcs x26, x30, x26
adc x30, x7, x7
adds x11, x11, x17
str x10, [x0, #248]
ldp x10, x17, [x0, #208]
adcs x1, x1, x17
adc x20, x20, x7
umulh x17, x21, x12
adds x17, x23, x17
umulh x23, x21, x13
adcs x23, x24, x23
umulh x24, x21, x4
adcs x24, x26, x24
umulh x26, x21, x9
adc x26, x30, x26
adds x2, x2, x6
adcs x3, x3, x11
adcs x1, x14, x1
adcs x6, x15, x20
adcs x5, x16, x5
adc x11, x7, x7
mul x14, x12, x13
adds x14, x23, x14
mul x15, x12, x4
adcs x15, x24, x15
mul x16, x12, x9
adcs x16, x26, x16
adc x20, x7, x7
ldr x23, [x0, #0]
mul x23, x23, x8
adds x23, x23, x1
ldr x24, [x0, #200]
adcs x24, x24, x6
adcs x10, x10, x5
adcs x26, x27, x6
adcs x2, x2, x5
adc x27, x11, x7
umulh x30, x12, x13
adds x15, x15, x30
umulh x30, x12, x4
adcs x16, x16, x30
umulh x30, x12, x9
adc x20, x20, x30
mul x30, x13, x4
adds x16, x16, x30
mul x30, x13, x9
adcs x20, x20, x30
adc x30, x7, x7
str x8, [x0, #208]
lsl x8, x1, #32
subs x23, x23, x8
extr x12, x6, x1, #32
sbcs x8, x8, x12
extr x6, x5, x6, #32
sbcs x12, x12, x6
extr x5, x11, x5, #32
sbcs x6, x6, x5
sbc x5, x5, x7
str x23, [x0, #200]
umulh x23, x13, x4
adds x20, x20, x23
umulh x23, x13, x9
adc x23, x30, x23
mul x30, x4, x9
adds x23, x23, x30
umulh x30, x4, x9
adc x30, x30, x7
adds x1, x12, x1
adcs x6, x6, x11
adc x5, x5, x7
adds x8, x24, x8
adcs x1, x10, x1
adcs x6, x26, x6
adcs x2, x2, x5
adcs x3, x3, x27
mul x5, x25, x21
adc x10, x7, x7
lsl x11, x5, #1
umulh x12, x25, x25
adds x11, x11, x12
extr x5, x22, x5, #63
mul x12, x21, x21
adcs x5, x5, x12
extr x12, x19, x22, #63
umulh x22, x21, x21
adcs x12, x12, x22
extr x19, x17, x19, #63
ldr x22, [x0, #160]
mul x24, x22, x22
adcs x19, x19, x24
extr x17, x14, x17, #63
umulh x24, x22, x22
adcs x17, x17, x24
extr x14, x15, x14, #63
mul x24, x13, x13
adcs x14, x14, x24
extr x15, x16, x15, #63
umulh x24, x13, x13
adcs x15, x15, x24
extr x16, x20, x16, #63
mul x24, x4, x4
adcs x16, x16, x24
extr x20, x23, x20, #63
umulh x24, x4, x4
adcs x20, x20, x24
extr x23, x30, x23, #63
mul x24, x9, x9
adcs x23, x23, x24
sub x10, x7, x10
lsr x24, x30, #63
umulh x26, x9, x9
adc x24, x24, x26
lsr x26, x10, #32
ldr x27, [x0, #200]
subs x26, x26, x27
lsl x27, x10, #32
sbcs x8, x27, x8
add x27, x10, x10
sbcs x1, x27, x1
sbcs x6, x10, x6
sbcs x2, x10, x2
sbcs x3, x10, x3
ldp x27, x10, [x0, #88]
ldp x9, x30, [x0, #48]
mul x4, x10, x30
umulh x13, x10, x9
adds x4, x4, x13
ldp x13, x22, [x0, #64]
mul x21, x10, x13
str x16, [x0, #200]
umulh x16, x10, x30
adcs x16, x21, x16
mul x21, x10, x22
umulh x25, x10, x13
adcs x21, x21, x25
ldr x25, [x0, #80]
str x15, [x0, #256]
mul x15, x10, x25
str x14, [x0, #264]
umulh x14, x10, x22
adcs x14, x15, x14
mul x15, x10, x27
str x24, [x0, #272]
umulh x24, x10, x25
adcs x15, x15, x24
umulh x24, x10, x27
adc x24, x24, x7
adds x10, x26, x26
str x26, [x0, #280]
adcs x26, x8, x8
str x8, [x0, #288]
adcs x8, x1, x1
str x1, [x0, #296]
adcs x1, x6, x6
str x6, [x0, #304]
adcs x6, x2, x2
str x2, [x0, #312]
adcs x2, x3, x3
str x3, [x0, #320]
adc x3, x7, x7
str x23, [x0, #328]
ldr x23, [x0, #104]
str x20, [x0, #336]
mul x20, x23, x9
adds x4, x4, x20
mul x20, x23, x30
adcs x16, x16, x20
mul x20, x23, x13
adcs x20, x21, x20
mul x21, x23, x22
adcs x14, x14, x21
mul x21, x23, x25
adcs x15, x15, x21
mul x21, x23, x27
adcs x21, x24, x21
adc x24, x7, x7
str x4, [x0, #344]
ldr x4, [x0, #144]
mul x27, x4, x4
adds x10, x27, x10
adcs x11, x11, x26
adcs x5, x5, x8
adcs x1, x12, x1
adcs x6, x19, x6
adcs x2, x17, x2
ldr x8, [x0, #216]
adc x3, x8, x3
umulh x12, x23, x9
adds x12, x16, x12
umulh x16, x23, x30
adcs x16, x20, x16
umulh x17, x23, x13
adcs x14, x14, x17
umulh x17, x23, x22
adcs x15, x15, x17
umulh x17, x23, x25
adcs x17, x21, x17
ldr x19, [x0, #88]
umulh x20, x23, x19
adc x20, x24, x20
ldp x23, x21, [x0, #328]
adds x1, x1, x21
adcs x6, x6, x23
ldp x26, x24, [x0, #264]
adcs x2, x2, x24
adcs x26, x26, x23
ldr x27, [x0, #256]
adcs x27, x27, x24
adc x4, x7, x7
ldr x8, [x0, #112]
str x5, [x0, #256]
mul x5, x8, x9
adds x5, x12, x5
mul x12, x8, x30
adcs x12, x16, x12
mul x16, x8, x13
adcs x14, x14, x16
mul x16, x8, x22
adcs x15, x15, x16
mul x16, x8, x25
adcs x16, x17, x16
mul x17, x8, x19
adcs x17, x20, x17
adc x20, x7, x7
str x5, [x0, #264]
lsl x5, x21, #32
subs x1, x1, x5
str x1, [x0, #352]
extr x1, x23, x21, #32
sbcs x5, x5, x1
extr x23, x24, x23, #32
sbcs x1, x1, x23
extr x24, x7, x24, #32
sbcs x23, x23, x24
sbc x24, x24, x7
str x11, [x0, #272]
umulh x11, x8, x9
adds x11, x12, x11
umulh x12, x8, x30
adcs x12, x14, x12
umulh x14, x8, x13
adcs x14, x15, x14
umulh x15, x8, x22
adcs x15, x16, x15
umulh x16, x8, x25
adcs x16, x17, x16
umulh x8, x8, x19
adc x8, x20, x8
adds x1, x1, x21
adcs x3, x23, x3
adc x17, x24, x7
ldp x20, x21, [x0, #120]
mul x23, x20, x9
adds x11, x11, x23
mul x23, x20, x30
adcs x12, x12, x23
mul x23, x20, x13
adcs x14, x14, x23
mul x23, x20, x22
adcs x15, x15, x23
mul x23, x20, x25
adcs x16, x16, x23
mul x23, x20, x19
adcs x8, x8, x23
adc x23, x7, x7
adds x5, x6, x5
adcs x1, x2, x1
adcs x2, x26, x3
adcs x3, x27, x17
ldr x6, [x0, #200]
adcs x4, x6, x4
adc x6, x7, x7
umulh x17, x20, x9
adds x12, x12, x17
umulh x17, x20, x30
adcs x14, x14, x17
umulh x17, x20, x13
adcs x15, x15, x17
umulh x17, x20, x22
adcs x16, x16, x17
umulh x17, x20, x25
adcs x8, x8, x17
umulh x17, x20, x19
adc x17, x23, x17
adds x10, x10, x2
ldr x20, [x0, #272]
adcs x20, x20, x3
ldr x23, [x0, #256]
adcs x23, x23, x4
ldr x24, [x0, #352]
adcs x24, x24, x3
adcs x5, x5, x4
adc x26, x6, x7
mul x27, x21, x9
adds x12, x12, x27
mul x27, x21, x30
adcs x14, x14, x27
mul x27, x21, x13
adcs x15, x15, x27
mul x27, x21, x22
adcs x16, x16, x27
mul x27, x21, x25
adcs x8, x8, x27
mul x27, x21, x19
adcs x17, x17, x27
adc x27, x7, x7
str x12, [x0, #352]
lsl x12, x2, #32
subs x10, x10, x12
str x11, [x0, #256]
extr x11, x3, x2, #32
sbcs x12, x12, x11
extr x3, x4, x3, #32
sbcs x11, x11, x3
extr x4, x6, x4, #32
sbcs x3, x3, x4
sbc x4, x4, x7
str x10, [x0, #272]
umulh x10, x21, x9
adds x10, x14, x10
umulh x14, x21, x30
adcs x14, x15, x14
umulh x15, x21, x13
adcs x15, x16, x15
umulh x16, x21, x22
adcs x8, x8, x16
umulh x16, x21, x25
adcs x16, x17, x16
umulh x17, x21, x19
adc x17, x27, x17
adds x2, x11, x2
adcs x3, x3, x6
adc x4, x4, x7
adds x6, x20, x12
adcs x2, x23, x2
adcs x3, x24, x3
adcs x4, x5, x4
adcs x1, x1, x26
sbc x5, x7, x7
ldr x11, [x0, #136]
mul x12, x11, x9
adds x10, x10, x12
mul x12, x11, x30
adcs x12, x14, x12
mul x14, x11, x13
adcs x14, x15, x14
mul x15, x11, x22
adcs x8, x8, x15
mul x15, x11, x25
adcs x15, x16, x15
mul x16, x11, x19
adcs x16, x17, x16
lsr x17, x5, #32
adc x20, x7, x7
sub x21, x7, x17
ldp x23, x24, [x0, #272]
subs x21, x23, x21
sbcs x6, x6, x17
lsr x5, x5, #63
stp x21, x6, [x0, #0]
sbcs x2, x2, x5
sbcs x3, x3, x7
stp x2, x3, [x0, #16]
sbcs x4, x4, x7
sbcs x1, x1, x7
stp x4, x1, [x0, #32]
adds x5, x21, x24
ldp x17, x21, [x0, #288]
adcs x6, x6, x17
adcs x2, x2, x21
ldp x17, x21, [x0, #304]
adcs x3, x3, x17
adcs x4, x4, x21
ldr x17, [x0, #320]
adcs x1, x1, x17
movn x17, #0
adc x21, x7, x7
lsr x23, x17, #32
subs x23, x5, x23
lsl x24, x17, #32
sbcs x24, x6, x24
add x26, x17, x17
sbcs x26, x2, x26
sbcs x27, x3, x17
sbcs x19, x4, x17
sbcs x17, x1, x17
sbcs x21, x21, x7
csel x5, x23, x5, cs
csel x6, x24, x6, cs
csel x2, x26, x2, cs
csel x3, x27, x3, cs
csel x4, x19, x4, cs
csel x1, x17, x1, cs
umulh x17, x11, x9
adds x12, x12, x17
umulh x17, x11, x30
adcs x14, x14, x17
umulh x13, x11, x13
adcs x8, x8, x13
umulh x13, x11, x22
adcs x13, x15, x13
umulh x15, x11, x25
adcs x15, x16, x15
ldr x16, [x0, #88]
umulh x11, x11, x16
adc x11, x20, x11
ldp x16, x17, [x0, #208]
ldp x20, x19, [x0, #240]
mul x21, x16, x19
umulh x22, x16, x20
adds x21, x21, x22
ldr x22, [x0, #192]
mul x23, x16, x22
umulh x24, x16, x19
adcs x23, x23, x24
ldp x25, x24, [x0, #224]
mul x26, x16, x24
umulh x27, x16, x22
adcs x26, x26, x27
mul x27, x16, x25
umulh x30, x16, x24
adcs x27, x27, x30
umulh x30, x16, x25
adc x30, x30, x7
ldr x16, [x0, #256]
adds x16, x16, x13
str x1, [x0, #256]
ldr x1, [x0, #352]
adcs x1, x1, x15
adcs x10, x10, x11
adcs x12, x12, x15
adcs x14, x14, x11
str x4, [x0, #352]
adc x4, x7, x7
str x3, [x0, #320]
lsl x3, x13, #32
subs x16, x16, x3
str x2, [x0, #312]
extr x2, x15, x13, #32
sbcs x3, x3, x2
extr x15, x11, x15, #32
sbcs x2, x2, x15
extr x11, x7, x11, #32
sbcs x15, x15, x11
sbc x11, x11, x7
str x5, [x0, #304]
mul x5, x20, x19
adds x5, x23, x5
mul x23, x20, x22
adcs x23, x26, x23
mul x26, x20, x24
adcs x26, x27, x26
mul x27, x20, x25
adcs x27, x30, x27
adc x30, x7, x7
adds x2, x2, x13
adcs x13, x15, x17
adc x11, x11, x7
umulh x15, x20, x19
adds x15, x23, x15
umulh x23, x20, x22
adcs x23, x26, x23
umulh x26, x20, x24
adcs x26, x27, x26
umulh x27, x20, x25
adc x27, x30, x27
adds x1, x1, x3
adcs x2, x10, x2
adcs x3, x12, x13
adcs x10, x14, x11
adcs x4, x8, x4
adc x8, x7, x7
mul x11, x19, x22
adds x11, x23, x11
mul x12, x19, x24
adcs x12, x26, x12
mul x13, x19, x25
adcs x13, x27, x13
adc x14, x7, x7
ldr x23, [x0, #96]
mul x9, x23, x9
adds x9, x9, x3
ldr x23, [x0, #344]
adcs x23, x23, x10
ldr x26, [x0, #264]
adcs x26, x26, x4
adcs x16, x16, x10
adcs x1, x1, x4
adc x27, x8, x7
umulh x30, x19, x22
adds x12, x12, x30
umulh x30, x19, x24
adcs x13, x13, x30
umulh x30, x19, x25
adc x14, x14, x30
mul x30, x22, x24
adds x13, x13, x30
mul x30, x22, x25
adcs x14, x14, x30
adc x30, x7, x7
lsl x17, x3, #32
subs x9, x9, x17
str x6, [x0, #264]
extr x6, x10, x3, #32
sbcs x17, x17, x6
extr x10, x4, x10, #32
sbcs x6, x6, x10
extr x4, x8, x4, #32
sbcs x10, x10, x4
sbc x4, x4, x7
umulh x19, x22, x24
adds x14, x14, x19
umulh x19, x22, x25
adc x19, x30, x19
mul x30, x24, x25
adds x19, x19, x30
umulh x30, x24, x25
adc x30, x30, x7
adds x3, x6, x3
adcs x6, x10, x8
adc x4, x4, x7
adds x8, x23, x17
adcs x3, x26, x3
adcs x6, x16, x6
adcs x1, x1, x4
adcs x2, x2, x27
ldr x4, [x0, #208]
mul x10, x4, x20
sbc x16, x7, x7
lsl x17, x10, #1
umulh x23, x4, x4
adds x17, x17, x23
extr x10, x21, x10, #63
mul x23, x20, x20
adcs x10, x10, x23
extr x21, x5, x21, #63
umulh x20, x20, x20
adcs x20, x21, x20
extr x5, x15, x5, #63
ldr x21, [x0, #248]
mul x23, x21, x21
adcs x5, x5, x23
extr x15, x11, x15, #63
umulh x21, x21, x21
adcs x15, x15, x21
extr x11, x12, x11, #63
mul x21, x22, x22
adcs x11, x11, x21
extr x12, x13, x12, #63
umulh x21, x22, x22
adcs x12, x12, x21
extr x13, x14, x13, #63
mul x21, x24, x24
adcs x13, x13, x21
extr x14, x19, x14, #63
umulh x21, x24, x24
adcs x14, x14, x21
extr x19, x30, x19, #63
mul x21, x25, x25
adcs x19, x19, x21
lsr x21, x16, #32
lsr x22, x30, #63
umulh x23, x25, x25
adc x22, x22, x23
sub x23, x7, x21
subs x9, x9, x23
sbcs x8, x8, x21
lsr x16, x16, #63
stp x9, x8, [x0, #96]
sbcs x3, x3, x16
sbcs x6, x6, x7
stp x3, x6, [x0, #112]
sbcs x1, x1, x7
sbcs x2, x2, x7
ldp x3, x6, [x0, #144]
ldp x9, x8, [x0, #256]
mul x16, x3, x8
ldp x21, x23, [x0, #304]
umulh x24, x3, x21
stp x1, x2, [x0, #128]
adds x1, x16, x24
mul x2, x3, x23
umulh x16, x3, x8
adcs x2, x2, x16
ldr x16, [x0, #320]
mul x24, x3, x16
umulh x25, x3, x23
adcs x24, x24, x25
ldr x25, [x0, #352]
mul x26, x3, x25
umulh x27, x3, x16
adcs x26, x26, x27
mul x27, x3, x9
umulh x30, x3, x25
adcs x27, x27, x30
umulh x30, x3, x9
adc x30, x30, x7
mul x4, x6, x21
adds x1, x1, x4
mul x4, x6, x8
adcs x2, x2, x4
mul x4, x6, x23
adcs x4, x24, x4
mul x24, x6, x16
adcs x24, x26, x24
mul x26, x6, x25
adcs x26, x27, x26
mul x27, x6, x9
adcs x27, x30, x27
adc x30, x7, x7
umulh x3, x6, x21
adds x2, x2, x3
umulh x3, x6, x8
adcs x3, x4, x3
umulh x4, x6, x23
adcs x4, x24, x4
umulh x24, x6, x16
adcs x24, x26, x24
umulh x26, x6, x25
adcs x26, x27, x26
umulh x6, x6, x9
adc x6, x30, x6
ldp x27, x30, [x0, #160]
str x22, [x0, #224]
mul x22, x27, x21
adds x2, x2, x22
mul x22, x27, x8
adcs x3, x3, x22
mul x22, x27, x23
adcs x4, x4, x22
mul x22, x27, x16
adcs x22, x24, x22
mul x24, x27, x25
adcs x24, x26, x24
mul x26, x27, x9
adcs x6, x6, x26
adc x26, x7, x7
str x19, [x0, #232]
umulh x19, x27, x21
adds x3, x3, x19
umulh x19, x27, x8
adcs x4, x4, x19
umulh x19, x27, x23
adcs x19, x22, x19
umulh x22, x27, x16
adcs x22, x24, x22
umulh x24, x27, x25
adcs x6, x6, x24
umulh x24, x27, x9
adc x24, x26, x24
mul x26, x30, x21
adds x3, x3, x26
mul x26, x30, x8
adcs x4, x4, x26
mul x26, x30, x23
adcs x19, x19, x26
mul x26, x30, x16
adcs x22, x22, x26
mul x26, x30, x25
adcs x6, x6, x26
mul x26, x30, x9
adcs x24, x24, x26
adc x26, x7, x7
umulh x27, x30, x21
adds x4, x4, x27
umulh x27, x30, x8
adcs x19, x19, x27
umulh x27, x30, x23
adcs x22, x22, x27
umulh x27, x30, x16
adcs x6, x6, x27
umulh x27, x30, x25
adcs x24, x24, x27
umulh x27, x30, x9
adc x26, x26, x27
ldp x27, x30, [x0, #176]
str x14, [x0, #192]
mul x14, x27, x21
adds x4, x4, x14
mul x14, x27, x8
adcs x14, x19, x14
mul x19, x27, x23
adcs x19, x22, x19
mul x22, x27, x16
adcs x6, x6, x22
mul x22, x27, x25
adcs x22, x24, x22
mul x24, x27, x9
adcs x24, x26, x24
adc x26, x7, x7
str x13, [x0, #248]
umulh x13, x27, x21
adds x13, x14, x13
umulh x14, x27, x8
adcs x14, x19, x14
umulh x19, x27, x23
adcs x6, x6, x19
umulh x19, x27, x16
adcs x19, x22, x19
umulh x22, x27, x25
adcs x22, x24, x22
umulh x24, x27, x9
adc x24, x26, x24
mul x26, x30, x21
adds x13, x13, x26
mul x26, x30, x8
adcs x14, x14, x26
mul x26, x30, x23
adcs x6, x6, x26
mul x26, x30, x16
adcs x19, x19, x26
mul x26, x30, x25
adcs x22, x22, x26
mul x26, x30, x9
adcs x24, x24, x26
adc x26, x7, x7
umulh x27, x30, x21
adds x14, x14, x27
umulh x27, x30, x8
adcs x6, x6, x27
umulh x27, x30, x23
adcs x19, x19, x27
umulh x27, x30, x16
adcs x22, x22, x27
umulh x27, x30, x25
adcs x24, x24, x27
ldr x27, [x0, #144]
mul x27, x27, x21
umulh x30, x30, x9
adc x26, x26, x30
ldr x30, [x0, #208]
mul x30, x30, x30
lsl x9, x27, #1
adds x9, x9, x30
extr x27, x1, x27, #63
adcs x17, x27, x17
extr x1, x2, x1, #63
adcs x1, x1, x10
extr x2, x3, x2, #63
adcs x2, x2, x20
extr x3, x4, x3, #63
adcs x3, x3, x5
extr x4, x13, x4, #63
adcs x4, x4, x15
extr x5, x14, x13, #63
adcs x5, x5, x11
extr x10, x6, x14, #63
adcs x10, x10, x12
extr x6, x19, x6, #63
ldp x11, x12, [x0, #248]
adcs x6, x6, x11
extr x11, x22, x19, #63
ldr x13, [x0, #192]
adcs x11, x11, x13
extr x13, x24, x22, #63
ldp x15, x14, [x0, #224]
adcs x13, x13, x14
extr x14, x26, x24, #63
adcs x14, x14, x15
lsr x15, x26, #63
adc x15, x15, x7
mul x19, x21, x23
umulh x20, x21, x8
adds x19, x19, x20
mul x20, x21, x16
umulh x22, x21, x23
adcs x20, x20, x22
mul x22, x21, x25
umulh x24, x21, x16
adcs x22, x22, x24
mul x24, x21, x12
umulh x26, x21, x25
adcs x24, x24, x26
umulh x26, x21, x12
adc x26, x26, x7
adds x2, x2, x11
adcs x3, x3, x13
adcs x4, x4, x14
adcs x5, x5, x13
adcs x10, x10, x14
adc x27, x15, x7
lsl x30, x11, #32
subs x2, x2, x30
extr x21, x13, x11, #32
sbcs x30, x30, x21
extr x13, x14, x13, #32
sbcs x21, x21, x13
extr x14, x15, x14, #32
sbcs x13, x13, x14
sbc x14, x14, x7
str x19, [x0, #224]
mul x19, x8, x23
adds x19, x20, x19
mul x20, x8, x16
adcs x20, x22, x20
mul x22, x8, x25
adcs x22, x24, x22
mul x24, x8, x12
adcs x24, x26, x24
adc x26, x7, x7
adds x11, x21, x11
ldr x21, [x0, #216]
add x15, x21, x15
adcs x13, x13, x15
adc x14, x14, x7
umulh x15, x8, x23
adds x15, x20, x15
umulh x20, x8, x16
adcs x20, x22, x20
umulh x21, x8, x25
adcs x21, x24, x21
umulh x22, x8, x12
adc x22, x26, x22
adds x3, x3, x30
adcs x4, x4, x11
adcs x5, x5, x13
adcs x10, x10, x14
adcs x6, x6, x27
adc x11, x7, x7
mul x13, x23, x16
adds x13, x20, x13
mul x14, x23, x25
adcs x14, x21, x14
mul x20, x23, x12
adcs x20, x22, x20
adc x21, x7, x7
adds x9, x9, x5
adcs x17, x17, x10
adcs x1, x1, x6
adcs x2, x2, x10
adcs x3, x3, x6
adc x22, x11, x7
umulh x24, x23, x16
adds x14, x14, x24
umulh x24, x23, x25
adcs x20, x20, x24
umulh x24, x23, x12
adc x21, x21, x24
mul x24, x16, x25
adds x20, x20, x24
mul x24, x16, x12
adcs x21, x21, x24
adc x24, x7, x7
lsl x26, x5, #32
subs x9, x9, x26
extr x27, x10, x5, #32
sbcs x26, x26, x27
extr x10, x6, x10, #32
sbcs x27, x27, x10
extr x6, x11, x6, #32
sbcs x10, x10, x6
sbc x6, x6, x7
umulh x30, x16, x25
adds x21, x21, x30
umulh x30, x16, x12
adc x24, x24, x30
mul x30, x25, x12
adds x24, x24, x30
umulh x30, x25, x12
adc x30, x30, x7
adds x5, x27, x5
adcs x10, x10, x11
adc x6, x6, x7
adds x11, x17, x26
adcs x1, x1, x5
adcs x2, x2, x10
adcs x3, x3, x6
adcs x4, x4, x22
ldr x5, [x0, #304]
mul x6, x5, x8
sbc x10, x7, x7
lsl x17, x6, #1
umulh x22, x5, x5
adds x17, x17, x22
ldr x22, [x0, #224]
extr x6, x22, x6, #63
mul x26, x8, x8
adcs x6, x6, x26
extr x22, x19, x22, #63
umulh x8, x8, x8
adcs x8, x22, x8
extr x19, x15, x19, #63
mul x22, x23, x23
stp x6, x8, [x0, #400]
adcs x6, x19, x22
extr x8, x13, x15, #63
umulh x15, x23, x23
adcs x8, x8, x15
extr x13, x14, x13, #63
mul x15, x16, x16
stp x6, x8, [x0, #416]
adcs x6, x13, x15
extr x8, x20, x14, #63
umulh x13, x16, x16
adcs x8, x8, x13
extr x13, x21, x20, #63
mul x14, x25, x25
stp x6, x8, [x0, #432]
adcs x6, x13, x14
extr x8, x24, x21, #63
umulh x13, x25, x25
adcs x8, x8, x13
extr x13, x30, x24, #63
mul x14, x12, x12
stp x6, x8, [x0, #448]
adcs x6, x13, x14
lsr x8, x10, #32
lsr x13, x30, #63
umulh x12, x12, x12
adc x12, x13, x12
sub x13, x7, x8
stp x6, x12, [x0, #464]
subs x6, x9, x13
sbcs x8, x11, x8
lsr x9, x10, #63
stp x6, x8, [x0, #48]
sbcs x1, x1, x9
sbcs x2, x2, x7
stp x1, x2, [x0, #64]
sbcs x1, x3, x7
mul x2, x5, x5
stp x2, x17, [x0, #384]
sbcs x2, x4, x7
stp x1, x2, [x0, #80]
umov x19, v22.d[1]
umov x30, v22.d[0]
ret
.p2align 6
.type vg_p384_table_back_q0, %function
vg_p384_table_back_q0:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v31.d[0], x30
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2208
mov v22.d[0], x26
add x26, x0, #2208
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2256
mov v22.d[0], x26
add x26, x0, #2256
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2256
mov v22.d[0], x26
add x26, x0, #2256
add x27, x0, #2256
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1104
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2112
mov v22.d[0], x26
add x26, x0, #2112
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2160
mov v22.d[0], x26
add x26, x0, #2160
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2160
mov v22.d[0], x26
add x26, x0, #2160
add x27, x0, #2160
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1056
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #2016
mov v22.d[0], x26
add x26, x0, #2016
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2064
mov v22.d[0], x26
add x26, x0, #2064
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #2064
mov v22.d[0], x26
add x26, x0, #2064
add x27, x0, #2064
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1008
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #1920
mov v22.d[0], x26
add x26, x0, #1920
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #1968
mov v22.d[0], x26
add x26, x0, #1968
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #1968
mov v22.d[0], x26
add x26, x0, #1968
add x27, x0, #1968
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #960
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #1824
mov v22.d[0], x26
add x26, x0, #1824
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #1872
mov v22.d[0], x26
add x26, x0, #1872
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #1872
mov v22.d[0], x26
add x26, x0, #1872
add x27, x0, #1872
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #912
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #1728
mov v22.d[0], x26
add x26, x0, #1728
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #1776
mov v22.d[0], x26
add x26, x0, #1776
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #1776
mov v22.d[0], x26
add x26, x0, #1776
add x27, x0, #1776
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #864
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #1632
mov v22.d[0], x26
add x26, x0, #1632
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #1680
mov v22.d[0], x26
add x26, x0, #1680
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #1680
mov v22.d[0], x26
add x26, x0, #1680
add x27, x0, #1680
bl vg_p384_plain_add_q0
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #816
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q0
add x26, x0, #1536
mov v22.d[0], x26
add x26, x0, #1536
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #1584
add x27, x0, #144
bl vg_p384_plain_mul_q0
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #1584
add x27, x0, #1584
bl vg_p384_plain_add_q0
umov x30, v31.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_plain_sqr_add_q0, %function
vg_p384_plain_sqr_add_q0:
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
lsr x6, x5, #63
extr x5, x5, x4, #63
extr x4, x4, x21, #63
extr x21, x21, x15, #63
extr x15, x15, x14, #63
extr x14, x14, x13, #63
extr x13, x13, x12, #63
extr x12, x12, x11, #63
extr x11, x11, x23, #63
extr x23, x23, x22, #63
lsl x22, x22, #1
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
movz x10, #1, lsl #0
adc x10, x10, x24
lsl x1, x4, #32
extr x2, x5, x4, #32
extr x3, x6, x5, #32
extr x8, x7, x6, #32
adds x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adcs x14, x14, x5
adcs x15, x15, x6
adc x9, x7, x7
subs x11, x11, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x4
adcs x3, x3, x10
adc x8, x8, x7
adds x12, x12, x1
adcs x13, x13, x2
adcs x14, x14, x3
adcs x15, x15, x8
adcs x21, x21, x9
adc x4, x7, x7
lsl x1, x14, #32
extr x2, x15, x14, #32
extr x3, x21, x15, #32
extr x8, x4, x21, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x15
adcs x12, x12, x21
adc x9, x4, x7
subs x17, x17, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x14
adcs x3, x3, x4
adc x8, x8, x7
adds x22, x22, x1
adcs x23, x23, x2
adcs x11, x11, x3
adcs x12, x12, x8
adcs x13, x13, x9
sbc x24, x7, x7
lsr x14, x24, #32
sub x15, x7, x14
lsr x21, x24, #63
subs x17, x17, x15
sbcs x22, x22, x14
sbcs x23, x23, x21
sbcs x11, x11, x7
sbcs x12, x12, x7
sbcs x13, x13, x7
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_mul_add_q0, %function
vg_p384_plain_mul_add_q0:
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
movz x10, #1, lsl #0
add x10, x10, x20
lsl x1, x4, #32
extr x2, x5, x4, #32
extr x3, x6, x5, #32
extr x8, x20, x6, #32
adds x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adcs x14, x14, x5
adcs x15, x15, x6
adc x9, x20, x7
subs x11, x11, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x4
adcs x3, x3, x10
adc x8, x8, x7
adds x12, x12, x1
adcs x13, x13, x2
adcs x14, x14, x3
adcs x15, x15, x8
adcs x21, x21, x9
adc x4, x7, x7
lsl x1, x14, #32
extr x2, x15, x14, #32
extr x3, x21, x15, #32
extr x8, x4, x21, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x15
adcs x12, x12, x21
adc x9, x4, x7
subs x17, x17, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x14
adcs x3, x3, x4
adc x8, x8, x7
adds x22, x22, x1
adcs x23, x23, x2
adcs x11, x11, x3
adcs x12, x12, x8
adcs x13, x13, x9
sbc x24, x7, x7
lsr x14, x24, #32
sub x15, x7, x14
lsr x21, x24, #63
subs x17, x17, x15
sbcs x22, x22, x14
sbcs x23, x23, x21
sbcs x11, x11, x7
sbcs x12, x12, x7
sbcs x13, x13, x7
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_inv6_q0, %function
vg_inv6_q0:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
str x19, [x0, #3808]
movz x11, #1, lsl #0
movz x12, #0, lsl #0
movz x1, #1, lsl #0
movz x19, #15, lsl #0
ldr x2, [x0, #3816]
str x2, [x0, #3384]
ldr x2, [x0, #3824]
str x2, [x0, #3392]
ldr x2, [x0, #3832]
str x2, [x0, #3400]
ldr x2, [x0, #3840]
str x2, [x0, #3408]
ldr x2, [x0, #3848]
str x2, [x0, #3416]
ldr x2, [x0, #3856]
str x2, [x0, #3424]
str x12, [x0, #3432]
ldr x2, [x0, #3864]
str x2, [x0, #3448]
ldr x2, [x0, #3872]
str x2, [x0, #3456]
ldr x2, [x0, #3880]
str x2, [x0, #3464]
ldr x2, [x0, #3888]
str x2, [x0, #3472]
ldr x2, [x0, #3896]
str x2, [x0, #3480]
ldr x2, [x0, #3904]
str x2, [x0, #3488]
str x12, [x0, #3496]
str x12, [x0, #3512]
str x12, [x0, #3520]
str x12, [x0, #3528]
str x12, [x0, #3536]
str x12, [x0, #3544]
str x12, [x0, #3552]
str x12, [x0, #3560]
ldr x2, [x0, #3912]
str x2, [x0, #3576]
ldr x2, [x0, #3920]
str x2, [x0, #3584]
ldr x2, [x0, #3928]
str x2, [x0, #3592]
ldr x2, [x0, #3936]
str x2, [x0, #3600]
ldr x2, [x0, #3944]
str x2, [x0, #3608]
ldr x2, [x0, #3952]
str x2, [x0, #3616]
str x12, [x0, #3624]
str x21, [x0, #3640]
str x22, [x0, #3648]
str x23, [x0, #3656]
str x24, [x0, #3664]
str x25, [x0, #3672]
20:
sub x19, x19, #1
movz x11, #1, lsl #0
movz x12, #0, lsl #0
ldr x2, [x0, #3384]
ldr x3, [x0, #3448]
movz x4, #1, lsl #0
movz x5, #0, lsl #0
movz x6, #0, lsl #0
movz x7, #1, lsl #0
mov v31.d[0], x30
bl vg_divsteps59_q0
umov x30, v31.d[0]
add x24, x0, #3376
add x21, x0, #3440
movz x22, #7, lsl #0
mov v31.d[0], x30
bl vg_inv_fg_q0
umov x30, v31.d[0]
str x1, [x0, #3632]
add x21, x0, #3568
add x1, x0, #3816
movz x22, #6, lsl #0
ldr x8, [x0, #3960]
movz x24, #3504, lsl #0
add x0, x0, x24
mov v31.d[0], x30
bl vg_inv_ab_q0
umov x30, v31.d[0]
movz x17, #3552, lsl #0
sub x0, x0, x17
ldr x1, [x0, #3632]
cbnz x19, 20b
ldr x21, [x0, #3640]
ldr x22, [x0, #3648]
ldr x23, [x0, #3656]
ldr x24, [x0, #3664]
ldr x25, [x0, #3672]
movz x12, #0, lsl #0
ldr x3, [x0, #3560]
lsr x9, x3, #63
sub x9, x12, x9
ldr x3, [x0, #3512]
ldr x2, [x0, #3816]
and x2, x2, x9
adds x3, x3, x2
str x3, [x0, #3512]
ldr x3, [x0, #3520]
ldr x2, [x0, #3824]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3520]
ldr x3, [x0, #3528]
ldr x2, [x0, #3832]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3528]
ldr x3, [x0, #3536]
ldr x2, [x0, #3840]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3536]
ldr x3, [x0, #3544]
ldr x2, [x0, #3848]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3544]
ldr x3, [x0, #3552]
ldr x2, [x0, #3856]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3552]
ldr x3, [x0, #3560]
add x2, x12, x12
adcs x3, x3, x2
str x3, [x0, #3560]
ldr x3, [x0, #3512]
ldr x2, [x0, #3816]
subs x3, x3, x2
str x3, [x0, #3512]
ldr x3, [x0, #3520]
ldr x2, [x0, #3824]
sbcs x3, x3, x2
str x3, [x0, #3520]
ldr x3, [x0, #3528]
ldr x2, [x0, #3832]
sbcs x3, x3, x2
str x3, [x0, #3528]
ldr x3, [x0, #3536]
ldr x2, [x0, #3840]
sbcs x3, x3, x2
str x3, [x0, #3536]
ldr x3, [x0, #3544]
ldr x2, [x0, #3848]
sbcs x3, x3, x2
str x3, [x0, #3544]
ldr x3, [x0, #3552]
ldr x2, [x0, #3856]
sbcs x3, x3, x2
str x3, [x0, #3552]
ldr x3, [x0, #3560]
add x2, x12, x12
sbcs x3, x3, x2
str x3, [x0, #3560]
ldr x3, [x0, #3560]
lsr x9, x3, #63
sub x9, x12, x9
ldr x3, [x0, #3512]
ldr x2, [x0, #3816]
and x2, x2, x9
adds x3, x3, x2
str x3, [x0, #3512]
ldr x3, [x0, #3520]
ldr x2, [x0, #3824]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3520]
ldr x3, [x0, #3528]
ldr x2, [x0, #3832]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3528]
ldr x3, [x0, #3536]
ldr x2, [x0, #3840]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3536]
ldr x3, [x0, #3544]
ldr x2, [x0, #3848]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3544]
ldr x3, [x0, #3552]
ldr x2, [x0, #3856]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3552]
ldr x3, [x0, #3560]
add x2, x12, x12
adcs x3, x3, x2
str x3, [x0, #3560]
str x12, [x0, #3448]
str x12, [x0, #3456]
str x12, [x0, #3464]
str x12, [x0, #3472]
str x12, [x0, #3480]
str x12, [x0, #3488]
movz x7, #0, lsl #0
ldr x8, [x0, #3448]
ldr x9, [x0, #3456]
ldr x10, [x0, #3464]
ldr x11, [x0, #3472]
ldr x12, [x0, #3480]
ldr x13, [x0, #3488]
ldr x2, [x0, #3512]
subs x8, x8, x2
ldr x2, [x0, #3520]
sbcs x9, x9, x2
ldr x2, [x0, #3528]
sbcs x10, x10, x2
ldr x2, [x0, #3536]
sbcs x11, x11, x2
ldr x2, [x0, #3544]
sbcs x12, x12, x2
ldr x2, [x0, #3552]
sbcs x13, x13, x2
sbc x17, x7, x7
ldr x2, [x0, #3816]
and x2, x2, x17
adds x8, x8, x2
ldr x2, [x0, #3824]
and x2, x2, x17
adcs x9, x9, x2
ldr x2, [x0, #3832]
and x2, x2, x17
adcs x10, x10, x2
ldr x2, [x0, #3840]
and x2, x2, x17
adcs x11, x11, x2
ldr x2, [x0, #3848]
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #3856]
and x2, x2, x17
adcs x13, x13, x2
str x8, [x0, #1456]
str x9, [x0, #1464]
str x10, [x0, #1472]
str x11, [x0, #1480]
str x12, [x0, #1488]
str x13, [x0, #1496]
movz x12, #0, lsl #0
ldr x3, [x0, #3432]
lsr x3, x3, #63
sub x3, x12, x3
ldr x1, [x0, #3512]
ldr x2, [x0, #1456]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1456]
ldr x1, [x0, #3520]
ldr x2, [x0, #1464]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1464]
ldr x1, [x0, #3528]
ldr x2, [x0, #1472]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1472]
ldr x1, [x0, #3536]
ldr x2, [x0, #1480]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1480]
ldr x1, [x0, #3544]
ldr x2, [x0, #1488]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1488]
ldr x1, [x0, #3552]
ldr x2, [x0, #1496]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1496]
ldr x19, [x0, #3808]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_divsteps59_q0, %function
vg_divsteps59_q0:
movz x13, #16384, lsl #16
movk x13, #8192, lsl #32
movk x13, #8192, lsl #48
movz x17, #16384, lsl #0
movz x12, #1, lsl #0
sub x1, x12, x1
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mov x4, x8
mov x5, x11
mov x6, x10
mov x7, x9
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mul x16, x10, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x9, x6, x16
mul x16, x10, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x9, x7, x16
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mul x16, x10, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x9, x6, x16
mul x16, x10, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x9, x7, x16
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x9, x9, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x10, x9, #47
sub x10, x10, x17
ubfx x9, x9, #31, #16
sub x9, x9, x17
mul x16, x9, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x10, x6, x16
mul x16, x9, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x10, x7, x16
movz x12, #1, lsl #0
sub x1, x12, x1
ret
.p2align 6
.type vg_inv_fg_q0, %function
vg_inv_fg_q0:
asr x9, x4, #63
asr x10, x5, #63
asr x11, x6, #63
asr x12, x7, #63
movz x13, #0, lsl #0
movz x14, #0, lsl #0
20:
ldr x2, [x24, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
umulh x16, x4, x2
and x17, x2, x9
sub x16, x16, x17
mul x17, x5, x3
adds x8, x8, x17
umulh x17, x5, x3
adc x16, x16, x17
and x17, x3, x10
sub x16, x16, x17
asr x17, x13, #63
adds x8, x8, x13
adc x13, x16, x17
extr x17, x8, x15, #59
str x17, [x24, #0]
mov x15, x8
mul x8, x6, x2
umulh x16, x6, x2
and x17, x2, x11
sub x16, x16, x17
mul x17, x7, x3
adds x8, x8, x17
umulh x17, x7, x3
adc x16, x16, x17
and x17, x3, x12
sub x16, x16, x17
asr x17, x14, #63
adds x8, x8, x14
adc x14, x16, x17
extr x17, x8, x23, #59
str x17, [x21, #0]
mov x23, x8
add x24, x24, #8
add x21, x21, #8
sub x22, x22, #1
cbnz x22, 20b
asr x17, x15, #59
str x17, [x24, #0]
asr x17, x23, #59
str x17, [x21, #0]
ret
.p2align 6
.type vg_inv_ab_q0, %function
vg_inv_ab_q0:
asr x9, x4, #63
asr x10, x5, #63
asr x11, x6, #63
asr x12, x7, #63
movz x13, #0, lsl #0
movz x14, #0, lsl #0
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x24, x4, x2
madd x24, x5, x3, x24
mul x24, x24, x8
mul x25, x6, x2
madd x25, x7, x3, x25
mul x25, x25, x8
movz x15, #0, lsl #0
movz x23, #0, lsl #0
20:
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
umulh x16, x4, x2
and x17, x2, x9
sub x16, x16, x17
mul x17, x5, x3
adds x8, x8, x17
umulh x17, x5, x3
adc x16, x16, x17
and x17, x3, x10
sub x16, x16, x17
asr x17, x13, #63
adds x8, x8, x13
adc x13, x16, x17
ldr x17, [x1, #0]
mul x16, x24, x17
umulh x17, x24, x17
adds x16, x16, x15
csinc x17, x17, x17, lo
adds x8, x8, x16
csinc x15, x17, x17, lo
str x8, [x0, #0]
mul x8, x6, x2
umulh x16, x6, x2
and x17, x2, x11
sub x16, x16, x17
mul x17, x7, x3
adds x8, x8, x17
umulh x17, x7, x3
adc x16, x16, x17
and x17, x3, x12
sub x16, x16, x17
asr x17, x14, #63
adds x8, x8, x14
adc x14, x16, x17
ldr x17, [x1, #0]
mul x16, x25, x17
umulh x17, x25, x17
adds x16, x16, x23
csinc x17, x17, x17, lo
adds x8, x8, x16
csinc x23, x17, x17, lo
str x8, [x21, #0]
add x0, x0, #8
add x21, x21, #8
add x1, x1, #8
sub x22, x22, #1
cbnz x22, 20b
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
madd x8, x5, x3, x8
add x8, x8, x13
asr x16, x8, #63
adds x8, x8, x15
csinc x16, x16, x16, lo
str x8, [x0, #0]
str x16, [x0, #8]
mul x8, x6, x2
madd x8, x7, x3, x8
add x8, x8, x14
asr x16, x8, #63
adds x8, x8, x23
csinc x16, x16, x16, lo
str x8, [x21, #0]
str x16, [x21, #8]
ret
.p2align 6
.type vg_clear_regs_q0, %function
vg_clear_regs_q0:
movz x1, #0, lsl #0
movz x2, #0, lsl #0
movz x3, #0, lsl #0
movz x4, #0, lsl #0
movz x5, #0, lsl #0
movz x6, #0, lsl #0
movz x7, #0, lsl #0
movz x8, #0, lsl #0
movz x10, #0, lsl #0
movz x11, #0, lsl #0
movz x12, #0, lsl #0
movz x13, #0, lsl #0
movz x14, #0, lsl #0
movz x15, #0, lsl #0
movz x16, #0, lsl #0
movz x17, #0, lsl #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
movi v7.2d, #0
movi v16.2d, #0
movi v17.2d, #0
movi v18.2d, #0
movi v19.2d, #0
movi v20.2d, #0
movi v21.2d, #0
movi v22.2d, #0
movi v23.2d, #0
movi v24.2d, #0
movi v25.2d, #0
movi v26.2d, #0
movi v27.2d, #0
movi v28.2d, #0
movi v29.2d, #0
movi v30.2d, #0
movi v31.2d, #0
tst x1, x1
ret

.text
.globl vg_ecdh_p384_q3
.p2align 6
.type vg_ecdh_p384_q3, %function
vg_ecdh_p384_q3:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
add x4, x3, #0
add x6, x2, #0
add x3, x1, #0
add x2, x2, #1
stp x19, x20, [x4, #0]
stp x21, x22, [x4, #16]
stp x23, x24, [x4, #32]
stp x25, x30, [x4, #48]
add x20, x0, #0
add x0, x4, #0
bl vg_p384_setup_q3
ldr x30, [x0, #56]
movz x19, #48, lsl #0
movz x5, #1, lsl #0
20:
sub x19, x19, #1
add x16, x0, x19
ldrb w1, [x16, #1552]
lsl x17, x19, #3
add x17, x0, x17
and x2, x1, x5
strb w2, [x17, #2224]
lsr x2, x1, #1
and x2, x2, x5
strb w2, [x17, #2225]
lsr x2, x1, #2
and x2, x2, x5
strb w2, [x17, #2226]
lsr x2, x1, #3
and x2, x2, x5
strb w2, [x17, #2227]
lsr x2, x1, #4
and x2, x2, x5
strb w2, [x17, #2228]
lsr x2, x1, #5
and x2, x2, x5
strb w2, [x17, #2229]
lsr x2, x1, #6
and x2, x2, x5
strb w2, [x17, #2230]
lsr x2, x1, #7
and x2, x2, x5
strb w2, [x17, #2231]
cbnz x19, 20b
movz x1, #1, lsl #0
movk x1, #65534, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #1936]
movz x1, #2, lsl #32
str x1, [x0, #1944]
movz x1, #65534, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #1952]
movz x1, #2, lsl #32
str x1, [x0, #1960]
movz x1, #1, lsl #0
str x1, [x0, #1968]
str xzr, [x0, #1976]
movz x1, #11724, lsl #0
movk x1, #40257, lsl #16
movk x1, #34929, lsl #32
movk x1, #2065, lsl #48
str x1, [x0, #1984]
movz x1, #13036, lsl #0
movk x1, #31308, lsl #16
movk x1, #44504, lsl #32
movk x1, #63273, lsl #48
str x1, [x0, #1992]
movz x1, #558, lsl #0
movk x1, #6432, lsl #16
movk x1, #8347, lsl #32
movk x1, #30706, lsl #48
str x1, [x0, #2000]
movz x1, #35554, lsl #0
movk x1, #38035, lsl #16
movk x1, #19438, lsl #32
movk x1, #58167, lsl #48
str x1, [x0, #2008]
movz x1, #8340, lsl #0
movk x1, #7938, lsl #16
movk x1, #8692, lsl #32
movk x1, #46635, lsl #48
str x1, [x0, #2016]
movz x1, #49145, lsl #0
movk x1, #24655, lsl #16
movk x1, #4427, lsl #32
movk x1, #52488, lsl #48
str x1, [x0, #2024]
add x2, x6, #49
ldr x5, [x2, #40]
rev x5, x5
str x5, [x0, #1792]
ldr x5, [x2, #32]
rev x5, x5
str x5, [x0, #1800]
ldr x5, [x2, #24]
rev x5, x5
str x5, [x0, #1808]
ldr x5, [x2, #16]
rev x5, x5
str x5, [x0, #1816]
ldr x5, [x2, #8]
rev x5, x5
str x5, [x0, #1824]
ldr x5, [x2, #0]
rev x5, x5
str x5, [x0, #1832]
movz x7, #0, lsl #0
ldrb w1, [x6, #0]
movz x5, #4, lsl #0
eor x1, x1, x5
movz x5, #1, lsl #0
subs x16, x1, x5
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
mov v28.d[0], x30
bl vg_p384_check_point_q3
umov x30, v28.d[0]
ldr x1, [x0, #304]
str x1, [x0, #4720]
ldr x1, [x0, #312]
str x1, [x0, #4728]
ldr x1, [x0, #320]
str x1, [x0, #4736]
ldr x1, [x0, #328]
str x1, [x0, #4744]
ldr x1, [x0, #336]
str x1, [x0, #4752]
ldr x1, [x0, #344]
str x1, [x0, #4760]
ldr x1, [x0, #1888]
str x1, [x0, #4768]
ldr x1, [x0, #1896]
str x1, [x0, #4776]
ldr x1, [x0, #1904]
str x1, [x0, #4784]
ldr x1, [x0, #1912]
str x1, [x0, #4792]
ldr x1, [x0, #1920]
str x1, [x0, #4800]
ldr x1, [x0, #1928]
str x1, [x0, #4808]
ldr x1, [x0, #2128]
str x1, [x0, #4816]
ldr x1, [x0, #2136]
str x1, [x0, #4824]
ldr x1, [x0, #2144]
str x1, [x0, #4832]
ldr x1, [x0, #2152]
str x1, [x0, #4840]
ldr x1, [x0, #2160]
str x1, [x0, #4848]
ldr x1, [x0, #2168]
str x1, [x0, #4856]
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
bl vg_p384_table_head_q3
add x26, x0, #1152
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2208
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1152
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2208
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2256
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2304
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2304
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #2352
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1152
bl vg_p384_plain_mul_q3
add x26, x0, #1200
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2304
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1200
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2304
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2352
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2400
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2400
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #2448
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1200
bl vg_p384_plain_mul_q3
add x26, x0, #1248
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2400
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1248
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2400
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2448
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2496
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2496
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #2544
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1248
bl vg_p384_plain_mul_q3
add x26, x0, #1296
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2496
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1296
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2496
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2544
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2592
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2592
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #2640
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1296
bl vg_p384_plain_mul_q3
add x26, x0, #1344
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2592
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1344
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2592
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2640
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2688
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2688
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #2736
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1344
bl vg_p384_plain_mul_q3
add x26, x0, #1392
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2688
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1392
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2688
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2736
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2784
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2784
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #2832
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1392
bl vg_p384_plain_mul_q3
add x26, x0, #1440
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2784
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1440
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2784
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2832
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2880
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2880
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #2928
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1440
bl vg_p384_plain_mul_q3
add x26, x0, #1488
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2880
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1488
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2880
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2928
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2976
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2976
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #3024
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1488
bl vg_p384_plain_mul_q3
add x26, x0, #96
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #624
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
add x26, x0, #576
movz x1, #1, lsl #0
movz x2, #0, lsl #0
stp x1, x2, [x26, #0]
stp x2, x2, [x26, #16]
stp x2, x2, [x26, #32]
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2976
mov v22.d[0], x26
add x26, x0, #2976
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #3024
mov v22.d[0], x26
add x26, x0, #3024
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #3024
mov v22.d[0], x26
add x26, x0, #3024
add x27, x0, #3024
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1488
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2880
mov v22.d[0], x26
add x26, x0, #2880
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2928
mov v22.d[0], x26
add x26, x0, #2928
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2928
mov v22.d[0], x26
add x26, x0, #2928
add x27, x0, #2928
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1440
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2784
mov v22.d[0], x26
add x26, x0, #2784
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2832
mov v22.d[0], x26
add x26, x0, #2832
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2832
mov v22.d[0], x26
add x26, x0, #2832
add x27, x0, #2832
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1392
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2688
mov v22.d[0], x26
add x26, x0, #2688
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2736
mov v22.d[0], x26
add x26, x0, #2736
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2736
mov v22.d[0], x26
add x26, x0, #2736
add x27, x0, #2736
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1344
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2592
mov v22.d[0], x26
add x26, x0, #2592
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2640
mov v22.d[0], x26
add x26, x0, #2640
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2640
mov v22.d[0], x26
add x26, x0, #2640
add x27, x0, #2640
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1296
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2496
mov v22.d[0], x26
add x26, x0, #2496
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2544
mov v22.d[0], x26
add x26, x0, #2544
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2544
mov v22.d[0], x26
add x26, x0, #2544
add x27, x0, #2544
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1248
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2400
mov v22.d[0], x26
add x26, x0, #2400
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2448
mov v22.d[0], x26
add x26, x0, #2448
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2448
mov v22.d[0], x26
add x26, x0, #2448
add x27, x0, #2448
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1200
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2304
mov v22.d[0], x26
add x26, x0, #2304
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2352
mov v22.d[0], x26
add x26, x0, #2352
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2352
mov v22.d[0], x26
add x26, x0, #2352
add x27, x0, #2352
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1152
bl vg_p384_plain_mul_q3
bl vg_p384_table_back_q3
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
and x3, x17, x3
movz x20, #1, lsl #0
subs x3, x3, x20
csel x17, x14, x17, hs
csel x22, x15, x22, hs
csel x23, x21, x23, hs
csel x11, x4, x11, hs
csel x12, x5, x12, hs
csel x13, x6, x13, hs
adds x17, x17, x1
adcs x22, x22, x2
adcs x23, x23, x8
adcs x11, x11, x9
adcs x12, x12, x10
adcs x13, x13, x16
adc x6, x7, x7
extr x24, x6, x13, #2
extr x16, x13, x12, #2
extr x10, x12, x11, #2
extr x9, x11, x23, #2
extr x8, x23, x22, #2
extr x2, x22, x17, #2
lsl x1, x17, #62
add x26, x0, #576
stp x2, x8, [x26, #0]
stp x9, x10, [x26, #16]
stp x16, x24, [x26, #32]
str x1, [x0, #768]
add x26, x0, #1536
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #0
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #624
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_sub_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #384
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #240
bl vg_p384_plain_mul_wide_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #144
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #1584
bl vg_p384_plain_sub_q3
add x26, x0, #96
movz x1, #1, lsl #0
movz x2, #0, lsl #0
stp x1, x2, [x26, #0]
stp x2, x2, [x26, #16]
stp x2, x2, [x26, #32]
movz x16, #77, lsl #0
mov v30.d[0], x16
21:
umov x4, v30.d[0]
umov x5, v30.d[1]
ldr x6, [x0, #768]
add x26, x0, #576
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
lsr x24, x13, #59
extr x16, x13, x12, #59
extr x10, x12, x11, #59
extr x9, x11, x23, #59
extr x8, x23, x22, #59
extr x2, x22, x17, #59
extr x1, x17, x6, #59
lsl x14, x6, #5
str x14, [x0, #768]
add x26, x0, #576
stp x1, x2, [x26, #0]
stp x8, x9, [x26, #16]
stp x10, x16, [x26, #32]
lsr x3, x24, #4
sub x3, x3, #1
eor x1, x24, x3
movz x2, #15, lsl #0
and x1, x1, x2
lsr x3, x3, #63
dup v24.2d, x1
add x16, x0, #1536
movz x17, #1, lsl #0
dup v20.2d, x17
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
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
add x16, x16, #96
add x16, x0, #480
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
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
add x26, x0, #528
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
mov v30.d[0], x4
mov v30.d[1], x5
bl vg_p384_plain_double_q3
bl vg_p384_plain_double_q3
bl vg_p384_plain_double_q3
bl vg_p384_plain_double_q3
bl vg_p384_plain_double_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #480
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #528
add x27, x0, #192
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #0
bl vg_p384_plain_sub_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #240
bl vg_p384_plain_mul_neg_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #240
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #0
bl vg_p384_plain_half_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #288
bl vg_p384_plain_sqr_add_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #288
bl vg_p384_plain_add_q3
add x26, x0, #384
mov v22.d[0], x26
add x26, x0, #336
add x27, x0, #48
bl vg_p384_plain_mul_wide_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #240
bl vg_p384_plain_mul_add_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #384
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_wide_q3
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 21b
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #624
bl vg_p384_plain_mul_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #0
bl vg_p384_plain_sqr_q3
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
str x1, [x0, #832]
ldr x1, [x0, #4152]
str x1, [x0, #840]
ldr x1, [x0, #4160]
str x1, [x0, #848]
ldr x1, [x0, #4168]
str x1, [x0, #856]
ldr x1, [x0, #4176]
str x1, [x0, #864]
ldr x1, [x0, #4184]
str x1, [x0, #872]
ldr x1, [x0, #64]
str x1, [x0, #3816]
ldr x1, [x0, #72]
str x1, [x0, #3824]
ldr x1, [x0, #80]
str x1, [x0, #3832]
ldr x1, [x0, #88]
str x1, [x0, #3840]
ldr x1, [x0, #96]
str x1, [x0, #3848]
ldr x1, [x0, #104]
str x1, [x0, #3856]
ldr x1, [x0, #832]
str x1, [x0, #3864]
ldr x1, [x0, #840]
str x1, [x0, #3872]
ldr x1, [x0, #848]
str x1, [x0, #3880]
ldr x1, [x0, #856]
str x1, [x0, #3888]
ldr x1, [x0, #864]
str x1, [x0, #3896]
ldr x1, [x0, #872]
str x1, [x0, #3904]
str xzr, [x0, #3912]
movz x1, #2048, lsl #0
movk x1, #61440, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #3920]
movz x1, #2047, lsl #0
movk x1, #4096, lsl #32
str x1, [x0, #3928]
movz x1, #61440, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #3936]
movz x1, #2047, lsl #0
movk x1, #4096, lsl #32
str x1, [x0, #3944]
movz x1, #2048, lsl #0
str x1, [x0, #3952]
movz x1, #1, lsl #0
movk x1, #1, lsl #32
str x1, [x0, #3960]
mov v29.d[0], x30
bl vg_inv6_q3
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1696, lsl #0
movz x2, #736, lsl #0
movz x3, #1456, lsl #0
bl vg_p384_mul_mod_p_q3
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1744, lsl #0
movz x2, #1696, lsl #0
movz x3, #256, lsl #0
bl vg_p384_mul_mod_p_q3
umov x30, v29.d[0]
movz x7, #0, lsl #0
ldr x1, [x0, #1600]
ldr x2, [x0, #112]
subs x16, x1, x2
ldr x1, [x0, #1608]
ldr x2, [x0, #120]
sbcs x16, x1, x2
ldr x1, [x0, #1616]
ldr x2, [x0, #128]
sbcs x16, x1, x2
ldr x1, [x0, #1624]
ldr x2, [x0, #136]
sbcs x16, x1, x2
ldr x1, [x0, #1632]
ldr x2, [x0, #144]
sbcs x16, x1, x2
ldr x1, [x0, #1640]
ldr x2, [x0, #152]
sbcs x16, x1, x2
sbc x2, x7, x7
add x4, x2, #0
movz x7, #0, lsl #0
ldr x1, [x0, #1600]
ldr x2, [x0, #1608]
orr x1, x1, x2
ldr x2, [x0, #1616]
orr x1, x1, x2
ldr x2, [x0, #1624]
orr x1, x1, x2
ldr x2, [x0, #1632]
orr x1, x1, x2
ldr x2, [x0, #1640]
orr x1, x1, x2
subs x16, x7, x1
sbc x2, x7, x7
and x2, x2, x4
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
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
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
ldr x3, [x0, #2176]
ldr x1, [x0, #1744]
and x1, x1, x3
rev x1, x1
str x1, [x20, #40]
ldr x1, [x0, #1752]
and x1, x1, x3
rev x1, x1
str x1, [x20, #32]
ldr x1, [x0, #1760]
and x1, x1, x3
rev x1, x1
str x1, [x20, #24]
ldr x1, [x0, #1768]
and x1, x1, x3
rev x1, x1
str x1, [x20, #16]
ldr x1, [x0, #1776]
and x1, x1, x3
rev x1, x1
str x1, [x20, #8]
ldr x1, [x0, #1784]
and x1, x1, x3
rev x1, x1
str x1, [x20, #0]
ldp x19, x20, [x0, #0]
ldp x21, x22, [x0, #16]
ldp x23, x24, [x0, #32]
ldp x25, x30, [x0, #48]
movz x1, #1, lsl #0
and x0, x3, x1
add x9, x30, #0
bl vg_clear_regs_q3
add x30, x9, #0
add w0, w0, #0
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_setup_q3, %function
vg_p384_setup_q3:
ldr x5, [x3, #40]
rev x5, x5
str x5, [x0, #1552]
ldr x5, [x3, #32]
rev x5, x5
str x5, [x0, #1560]
ldr x5, [x3, #24]
rev x5, x5
str x5, [x0, #1568]
ldr x5, [x3, #16]
rev x5, x5
str x5, [x0, #1576]
ldr x5, [x3, #8]
rev x5, x5
str x5, [x0, #1584]
ldr x5, [x3, #0]
rev x5, x5
str x5, [x0, #1592]
ldr x5, [x1, #40]
rev x5, x5
str x5, [x0, #1600]
ldr x5, [x1, #32]
rev x5, x5
str x5, [x0, #1608]
ldr x5, [x1, #24]
rev x5, x5
str x5, [x0, #1616]
ldr x5, [x1, #16]
rev x5, x5
str x5, [x0, #1624]
ldr x5, [x1, #8]
rev x5, x5
str x5, [x0, #1632]
ldr x5, [x1, #0]
rev x5, x5
str x5, [x0, #1640]
ldr x5, [x2, #40]
rev x5, x5
str x5, [x0, #1648]
ldr x5, [x2, #32]
rev x5, x5
str x5, [x0, #1656]
ldr x5, [x2, #24]
rev x5, x5
str x5, [x0, #1664]
ldr x5, [x2, #16]
rev x5, x5
str x5, [x0, #1672]
ldr x5, [x2, #8]
rev x5, x5
str x5, [x0, #1680]
ldr x5, [x2, #0]
rev x5, x5
str x5, [x0, #1688]
movz x1, #65535, lsl #0
movk x1, #65535, lsl #16
str x1, [x0, #64]
str x1, [x0, #312]
str x1, [x0, #792]
movz x1, #65535, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #72]
movn x1, #1, lsl #0
str x1, [x0, #80]
movn x1, #0, lsl #48
str x1, [x0, #88]
str x1, [x0, #96]
str x1, [x0, #104]
str x1, [x0, #136]
str x1, [x0, #144]
str x1, [x0, #152]
str x1, [x0, #376]
str x1, [x0, #384]
str x1, [x0, #392]
movz x1, #10611, lsl #0
movk x1, #52421, lsl #16
movk x1, #6506, lsl #32
movk x1, #60652, lsl #48
str x1, [x0, #112]
movz x1, #42874, lsl #0
movk x1, #18608, lsl #16
movk x1, #3506, lsl #32
movk x1, #22554, lsl #48
str x1, [x0, #120]
movz x1, #11743, lsl #0
movk x1, #62519, lsl #16
movk x1, #19841, lsl #32
movk x1, #51043, lsl #48
str x1, [x0, #128]
movz x1, #0, lsl #48
str x1, [x0, #208]
str x1, [x0, #216]
str x1, [x0, #224]
str x1, [x0, #232]
str x1, [x0, #240]
str x1, [x0, #248]
str x1, [x0, #264]
str x1, [x0, #272]
str x1, [x0, #280]
str x1, [x0, #288]
str x1, [x0, #296]
str x1, [x0, #328]
str x1, [x0, #336]
str x1, [x0, #344]
str x1, [x0, #616]
str x1, [x0, #624]
str x1, [x0, #632]
str x1, [x0, #736]
str x1, [x0, #744]
str x1, [x0, #752]
str x1, [x0, #760]
str x1, [x0, #768]
str x1, [x0, #776]
str x1, [x0, #808]
str x1, [x0, #816]
str x1, [x0, #824]
str x1, [x0, #832]
str x1, [x0, #840]
str x1, [x0, #848]
str x1, [x0, #856]
str x1, [x0, #864]
str x1, [x0, #872]
movz x1, #1, lsl #0
str x1, [x0, #256]
str x1, [x0, #320]
str x1, [x0, #800]
movn x1, #65534, lsl #0
movk x1, #0, lsl #16
str x1, [x0, #304]
str x1, [x0, #784]
movz x1, #65532, lsl #0
movk x1, #65535, lsl #16
movk x1, #3, lsl #32
str x1, [x0, #352]
movz x1, #65532, lsl #32
movk x1, #65535, lsl #48
str x1, [x0, #360]
movn x1, #4, lsl #0
str x1, [x0, #368]
movz x1, #11724, lsl #0
movk x1, #40257, lsl #16
movk x1, #34929, lsl #32
movk x1, #2065, lsl #48
str x1, [x0, #400]
movz x1, #13036, lsl #0
movk x1, #31308, lsl #16
movk x1, #44504, lsl #32
movk x1, #63273, lsl #48
str x1, [x0, #408]
movz x1, #558, lsl #0
movk x1, #6432, lsl #16
movk x1, #8347, lsl #32
movk x1, #30706, lsl #48
str x1, [x0, #416]
movz x1, #35554, lsl #0
movk x1, #38035, lsl #16
movk x1, #19438, lsl #32
movk x1, #58167, lsl #48
str x1, [x0, #424]
movz x1, #8340, lsl #0
movk x1, #7938, lsl #16
movk x1, #8692, lsl #32
movk x1, #46635, lsl #48
str x1, [x0, #432]
movz x1, #49145, lsl #0
movk x1, #24655, lsl #16
movk x1, #4427, lsl #32
movk x1, #52488, lsl #48
str x1, [x0, #440]
movz x1, #46376, lsl #0
movk x1, #18880, lsl #16
movk x1, #30054, lsl #32
movk x1, #15824, lsl #48
str x1, [x0, #448]
movz x1, #52792, lsl #0
movk x1, #41174, lsl #16
movk x1, #30946, lsl #32
movk x1, #8419, lsl #48
str x1, [x0, #456]
movz x1, #19822, lsl #0
movk x1, #21531, lsl #16
movk x1, #15100, lsl #32
movk x1, #34716, lsl #48
str x1, [x0, #464]
movz x1, #3839, lsl #0
movk x1, #22947, lsl #16
movk x1, #34436, lsl #32
movk x1, #25684, lsl #48
str x1, [x0, #472]
movz x1, #56875, lsl #0
movk x1, #24910, lsl #16
movk x1, #63267, lsl #32
movk x1, #33071, lsl #48
str x1, [x0, #480]
movz x1, #5395, lsl #0
movk x1, #10654, lsl #16
movk x1, #44482, lsl #32
movk x1, #19770, lsl #48
str x1, [x0, #488]
movz x1, #42238, lsl #0
movk x1, #19203, lsl #16
movk x1, #15789, lsl #32
movk x1, #8964, lsl #48
str x1, [x0, #496]
movz x1, #43436, lsl #0
movk x1, #31668, lsl #16
movk x1, #43199, lsl #32
movk x1, #41407, lsl #48
str x1, [x0, #504]
movz x1, #45136, lsl #0
movk x1, #11907, lsl #16
movk x1, #59222, lsl #32
movk x1, #35757, lsl #48
str x1, [x0, #512]
movz x1, #65497, lsl #0
movk x1, #26868, lsl #16
movk x1, #21017, lsl #32
movk x1, #50883, lsl #48
str x1, [x0, #520]
movz x1, #43072, lsl #0
movk x1, #14697, lsl #16
movk x1, #550, lsl #32
movk x1, #56704, lsl #48
str x1, [x0, #528]
movz x1, #50665, lsl #0
movk x1, #23061, lsl #16
movk x1, #43970, lsl #32
movk x1, #11128, lsl #48
str x1, [x0, #536]
movz x1, #2473, lsl #0
movk x1, #6580, lsl #16
movk x1, #39716, lsl #32
movk x1, #11569, lsl #48
str x1, [x0, #544]
movz x1, #42009, lsl #0
movk x1, #57114, lsl #16
movk x1, #33253, lsl #32
movk x1, #65341, lsl #48
str x1, [x0, #552]
movz x1, #10567, lsl #0
movk x1, #64696, lsl #16
movk x1, #18490, lsl #32
movk x1, #48190, lsl #48
str x1, [x0, #560]
movz x1, #7365, lsl #0
movk x1, #19115, lsl #16
movk x1, #18711, lsl #32
movk x1, #54285, lsl #48
str x1, [x0, #568]
movz x1, #26773, lsl #0
movk x1, #10278, lsl #16
movk x1, #23418, lsl #32
movk x1, #16304, lsl #48
str x1, [x0, #576]
movz x1, #48929, lsl #0
movk x1, #11065, lsl #16
movk x1, #60929, lsl #32
movk x1, #3204, lsl #48
str x1, [x0, #584]
movz x1, #54925, lsl #0
movk x1, #13114, lsl #16
movk x1, #59029, lsl #32
movk x1, #4883, lsl #48
str x1, [x0, #592]
movz x1, #22661, lsl #0
movk x1, #46927, lsl #16
movk x1, #62029, lsl #32
movk x1, #42981, lsl #48
str x1, [x0, #600]
movz x1, #53792, lsl #0
movk x1, #3016, lsl #16
movk x1, #45694, lsl #32
movk x1, #14492, lsl #48
str x1, [x0, #608]
movn x1, #0, lsl #48
str x1, [x0, #2176]
ret
.p2align 6
.type vg_p384_check_point_q3, %function
vg_p384_check_point_q3:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
movz x7, #0, lsl #0
ldr x1, [x0, #1648]
ldr x2, [x0, #64]
subs x16, x1, x2
ldr x1, [x0, #1656]
ldr x2, [x0, #72]
sbcs x16, x1, x2
ldr x1, [x0, #1664]
ldr x2, [x0, #80]
sbcs x16, x1, x2
ldr x1, [x0, #1672]
ldr x2, [x0, #88]
sbcs x16, x1, x2
ldr x1, [x0, #1680]
ldr x2, [x0, #96]
sbcs x16, x1, x2
ldr x1, [x0, #1688]
ldr x2, [x0, #104]
sbcs x16, x1, x2
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
movz x7, #0, lsl #0
ldr x1, [x0, #1792]
ldr x2, [x0, #64]
subs x16, x1, x2
ldr x1, [x0, #1800]
ldr x2, [x0, #72]
sbcs x16, x1, x2
ldr x1, [x0, #1808]
ldr x2, [x0, #80]
sbcs x16, x1, x2
ldr x1, [x0, #1816]
ldr x2, [x0, #88]
sbcs x16, x1, x2
ldr x1, [x0, #1824]
ldr x2, [x0, #96]
sbcs x16, x1, x2
ldr x1, [x0, #1832]
ldr x2, [x0, #104]
sbcs x16, x1, x2
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
mov v29.d[0], x30
movz x1, #1696, lsl #0
movz x2, #1648, lsl #0
movz x3, #1936, lsl #0
bl vg_p384_mul_mod_p_q3
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1744, lsl #0
movz x2, #1792, lsl #0
movz x3, #1936, lsl #0
bl vg_p384_mul_mod_p_q3
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #1840, lsl #0
movz x2, #1744, lsl #0
movz x3, #1744, lsl #0
bl vg_p384_sqr_mod_p_q3
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2032, lsl #0
movz x2, #1696, lsl #0
movz x3, #1696, lsl #0
bl vg_p384_sqr_mod_p_q3
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2080, lsl #0
movz x2, #2032, lsl #0
movz x3, #1696, lsl #0
bl vg_p384_mul_mod_p_q3
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2032, lsl #0
movz x2, #352, lsl #0
movz x3, #1696, lsl #0
bl vg_p384_mul_mod_p_q3
umov x30, v29.d[0]
movz x7, #0, lsl #0
ldr x8, [x0, #2080]
ldr x9, [x0, #2088]
ldr x10, [x0, #2096]
ldr x11, [x0, #2104]
ldr x12, [x0, #2112]
ldr x13, [x0, #2120]
ldr x2, [x0, #2032]
adds x8, x8, x2
ldr x2, [x0, #2040]
adcs x9, x9, x2
ldr x2, [x0, #2048]
adcs x10, x10, x2
ldr x2, [x0, #2056]
adcs x11, x11, x2
ldr x2, [x0, #2064]
adcs x12, x12, x2
ldr x2, [x0, #2072]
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
str x8, [x0, #1888]
str x9, [x0, #1896]
str x10, [x0, #1904]
str x11, [x0, #1912]
str x12, [x0, #1920]
str x13, [x0, #1928]
movz x7, #0, lsl #0
ldr x8, [x0, #1888]
ldr x9, [x0, #1896]
ldr x10, [x0, #1904]
ldr x11, [x0, #1912]
ldr x12, [x0, #1920]
ldr x13, [x0, #1928]
ldr x2, [x0, #1984]
adds x8, x8, x2
ldr x2, [x0, #1992]
adcs x9, x9, x2
ldr x2, [x0, #2000]
adcs x10, x10, x2
ldr x2, [x0, #2008]
adcs x11, x11, x2
ldr x2, [x0, #2016]
adcs x12, x12, x2
ldr x2, [x0, #2024]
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
str x8, [x0, #2080]
str x9, [x0, #2088]
str x10, [x0, #2096]
str x11, [x0, #2104]
str x12, [x0, #2112]
str x13, [x0, #2120]
movz x7, #0, lsl #0
ldr x8, [x0, #1840]
ldr x9, [x0, #1848]
ldr x10, [x0, #1856]
ldr x11, [x0, #1864]
ldr x12, [x0, #1872]
ldr x13, [x0, #1880]
ldr x2, [x0, #2080]
subs x8, x8, x2
ldr x2, [x0, #2088]
sbcs x9, x9, x2
ldr x2, [x0, #2096]
sbcs x10, x10, x2
ldr x2, [x0, #2104]
sbcs x11, x11, x2
ldr x2, [x0, #2112]
sbcs x12, x12, x2
ldr x2, [x0, #2120]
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
str x8, [x0, #2032]
str x9, [x0, #2040]
str x10, [x0, #2048]
str x11, [x0, #2056]
str x12, [x0, #2064]
str x13, [x0, #2072]
movz x7, #0, lsl #0
ldr x1, [x0, #2032]
ldr x2, [x0, #2040]
orr x1, x1, x2
ldr x2, [x0, #2048]
orr x1, x1, x2
ldr x2, [x0, #2056]
orr x1, x1, x2
ldr x2, [x0, #2064]
orr x1, x1, x2
ldr x2, [x0, #2072]
orr x1, x1, x2
movz x5, #1, lsl #0
subs x16, x1, x5
sbc x2, x7, x7
ldr x1, [x0, #2176]
and x1, x1, x2
str x1, [x0, #2176]
ldr x3, [x0, #2176]
ldr x1, [x0, #448]
ldr x2, [x0, #1696]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1888]
ldr x1, [x0, #456]
ldr x2, [x0, #1704]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1896]
ldr x1, [x0, #464]
ldr x2, [x0, #1712]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1904]
ldr x1, [x0, #472]
ldr x2, [x0, #1720]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1912]
ldr x1, [x0, #480]
ldr x2, [x0, #1728]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1920]
ldr x1, [x0, #488]
ldr x2, [x0, #1736]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1928]
ldr x1, [x0, #496]
ldr x2, [x0, #1744]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2128]
ldr x1, [x0, #504]
ldr x2, [x0, #1752]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2136]
ldr x1, [x0, #512]
ldr x2, [x0, #1760]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2144]
ldr x1, [x0, #520]
ldr x2, [x0, #1768]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2152]
ldr x1, [x0, #528]
ldr x2, [x0, #1776]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2160]
ldr x1, [x0, #536]
ldr x2, [x0, #1784]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2168]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_mul_mod_p_q3, %function
vg_p384_mul_mod_p_q3:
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
mov v19.d[1], x19
add x19, x0, x1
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
str x8, [x19, #0]
str x9, [x19, #8]
str x10, [x19, #16]
str x22, [x19, #24]
str x11, [x19, #32]
str x12, [x19, #40]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x19, v19.d[1]
ret
.p2align 6
.type vg_p384_sqr_mod_p_q3, %function
vg_p384_sqr_mod_p_q3:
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
mov v19.d[1], x19
add x19, x0, x1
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
str x8, [x19, #0]
str x9, [x19, #8]
str x10, [x19, #16]
str x22, [x19, #24]
str x11, [x19, #32]
str x12, [x19, #40]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x19, v19.d[1]
ret
.p2align 6
.type vg_p384_table_head_q3, %function
vg_p384_table_head_q3:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v31.d[0], x30
add x26, x0, #624
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
add x26, x0, #96
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #624
bl vg_p384_plain_mul_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #720
add x27, x0, #624
bl vg_p384_plain_mul_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #624
bl vg_p384_plain_mul_q3
add x26, x0, #1536
mov v22.d[0], x26
add x26, x0, #672
add x27, x0, #624
bl vg_p384_plain_mul_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #48
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_sub_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #384
mov v22.d[0], x26
add x26, x0, #192
add x27, x0, #240
bl vg_p384_plain_mul_wide_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #144
bl vg_p384_plain_sub_q3
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #1536
mov v22.d[0], x26
add x26, x0, #1536
add x27, x0, #1584
bl vg_p384_plain_mul_q3
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #1584
add x27, x0, #1584
bl vg_p384_plain_mul_neg_q3
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #1584
add x27, x0, #0
bl vg_p384_plain_half_q3
bl vg_p384_plain_double_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #0
bl vg_p384_plain_half_q3
add x26, x0, #816
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1536
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #816
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1536
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1584
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #1632
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1632
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #1680
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #816
bl vg_p384_plain_mul_q3
add x26, x0, #864
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1632
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #864
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1632
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1680
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #1728
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1728
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #1776
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #864
bl vg_p384_plain_mul_q3
add x26, x0, #912
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1728
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #912
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1728
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1776
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #1824
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1824
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #1872
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #912
bl vg_p384_plain_mul_q3
add x26, x0, #960
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1824
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #960
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1824
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1872
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #1920
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1920
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #1968
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #960
bl vg_p384_plain_mul_q3
add x26, x0, #1008
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #1920
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1008
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #1920
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #1968
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2016
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2016
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #2064
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1008
bl vg_p384_plain_mul_q3
add x26, x0, #1056
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2016
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1056
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2016
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2064
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2112
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2112
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #2160
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1056
bl vg_p384_plain_mul_q3
add x26, x0, #1104
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2112
bl vg_p384_plain_sub_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #1104
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #192
mov v22.d[0], x26
add x26, x0, #2112
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #0
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #240
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #2160
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_sub_q3
add x26, x0, #48
mov v22.d[0], x26
add x26, x0, #48
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #336
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #192
bl vg_p384_plain_add_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2208
mov v22.d[0], x26
add x26, x0, #144
add x27, x0, #336
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #0
add x27, x0, #2208
bl vg_p384_plain_sub_q3
add x26, x0, #288
mov v22.d[0], x26
add x26, x0, #240
add x27, x0, #288
bl vg_p384_plain_mul_q3
add x26, x0, #2256
mov v22.d[0], x26
add x26, x0, #288
add x27, x0, #48
bl vg_p384_plain_sub_q3
add x26, x0, #96
mov v22.d[0], x26
add x26, x0, #96
add x27, x0, #1104
bl vg_p384_plain_mul_q3
umov x30, v31.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_plain_mul_q3, %function
vg_p384_plain_mul_q3:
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
movz x10, #1, lsl #0
lsl x1, x4, #32
extr x2, x5, x4, #32
extr x3, x6, x5, #32
extr x8, x7, x6, #32
adds x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adcs x14, x14, x5
adcs x15, x15, x6
adc x9, x7, x7
subs x11, x11, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x4
adcs x3, x3, x10
adc x8, x8, x7
adds x12, x12, x1
adcs x13, x13, x2
adcs x14, x14, x3
adcs x15, x15, x8
adcs x21, x21, x9
adc x4, x7, x7
lsl x1, x14, #32
extr x2, x15, x14, #32
extr x3, x21, x15, #32
extr x8, x4, x21, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x15
adcs x12, x12, x21
adc x9, x4, x7
subs x17, x17, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x14
adcs x3, x3, x4
adc x8, x8, x7
adds x22, x22, x1
adcs x23, x23, x2
adcs x11, x11, x3
adcs x12, x12, x8
adcs x13, x13, x9
sbc x24, x7, x7
lsr x14, x24, #32
sub x15, x7, x14
lsr x21, x24, #63
subs x17, x17, x15
sbcs x22, x22, x14
sbcs x23, x23, x21
sbcs x11, x11, x7
sbcs x12, x12, x7
sbcs x13, x13, x7
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_add_q3, %function
vg_p384_plain_add_q3:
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
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_sqr_q3, %function
vg_p384_plain_sqr_q3:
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
lsr x6, x5, #63
extr x5, x5, x4, #63
extr x4, x4, x21, #63
extr x21, x21, x15, #63
extr x15, x15, x14, #63
extr x14, x14, x13, #63
extr x13, x13, x12, #63
extr x12, x12, x11, #63
extr x11, x11, x23, #63
extr x23, x23, x22, #63
lsl x22, x22, #1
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
movz x10, #1, lsl #0
lsl x1, x4, #32
extr x2, x5, x4, #32
extr x3, x6, x5, #32
extr x8, x7, x6, #32
adds x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adcs x14, x14, x5
adcs x15, x15, x6
adc x9, x7, x7
subs x11, x11, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x4
adcs x3, x3, x10
adc x8, x8, x7
adds x12, x12, x1
adcs x13, x13, x2
adcs x14, x14, x3
adcs x15, x15, x8
adcs x21, x21, x9
adc x4, x7, x7
lsl x1, x14, #32
extr x2, x15, x14, #32
extr x3, x21, x15, #32
extr x8, x4, x21, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x15
adcs x12, x12, x21
adc x9, x4, x7
subs x17, x17, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x14
adcs x3, x3, x4
adc x8, x8, x7
adds x22, x22, x1
adcs x23, x23, x2
adcs x11, x11, x3
adcs x12, x12, x8
adcs x13, x13, x9
sbc x24, x7, x7
lsr x14, x24, #32
sub x15, x7, x14
lsr x21, x24, #63
subs x17, x17, x15
sbcs x22, x22, x14
sbcs x23, x23, x21
sbcs x11, x11, x7
sbcs x12, x12, x7
sbcs x13, x13, x7
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_sub_q3, %function
vg_p384_plain_sub_q3:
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
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_mul_wide_q3, %function
vg_p384_plain_mul_wide_q3:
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
.p2align 6
.type vg_p384_plain_mul_neg_q3, %function
vg_p384_plain_mul_neg_q3:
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
movz x10, #1, lsl #0
lsl x1, x4, #32
extr x2, x5, x4, #32
extr x3, x6, x5, #32
extr x8, x7, x6, #32
adds x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adcs x14, x14, x5
adcs x15, x15, x6
adc x9, x7, x7
subs x11, x11, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x4
adcs x3, x3, x10
adc x8, x8, x7
adds x12, x12, x1
adcs x13, x13, x2
adcs x14, x14, x3
adcs x15, x15, x8
adcs x21, x21, x9
adc x4, x7, x7
lsl x1, x14, #32
extr x2, x15, x14, #32
extr x3, x21, x15, #32
extr x8, x4, x21, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x15
adcs x12, x12, x21
adc x9, x4, x7
subs x17, x17, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x14
adcs x3, x3, x4
adc x8, x8, x7
adds x22, x22, x1
adcs x23, x23, x2
adcs x11, x11, x3
adcs x12, x12, x8
adcs x13, x13, x9
adc x24, x7, x7
sub x24, x7, x24
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
subs x17, x14, x17
sbcs x22, x15, x22
sbcs x23, x21, x23
sbcs x11, x24, x11
sbcs x12, x24, x12
sbcs x13, x24, x13
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_half_q3, %function
vg_p384_plain_half_q3:
movz x7, #0, lsl #0
ldp x17, x22, [x26, #0]
ldp x23, x11, [x26, #16]
ldp x12, x13, [x26, #32]
movz x5, #1, lsl #0
and x24, x17, x5
sub x24, x7, x24
lsr x14, x24, #32
lsl x15, x24, #32
add x21, x24, x24
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x24
adcs x12, x12, x24
adcs x13, x13, x24
adc x3, x7, x7
extr x17, x22, x17, #1
extr x22, x23, x22, #1
extr x23, x11, x23, #1
extr x11, x12, x11, #1
extr x12, x13, x12, #1
extr x13, x3, x13, #1
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_double_q3, %function
vg_p384_plain_double_q3:
ins v22.d[1], x19
ins v22.d[0], x30
mov x7, #0
ldp x1, x2, [x0, #48]
ldp x3, x4, [x0, #64]
mul x5, x1, x3
umulh x6, x1, x2
mul x8, x1, x4
umulh x9, x1, x3
ldp x10, x11, [x0, #80]
mul x12, x1, x10
umulh x13, x1, x4
mul x14, x1, x11
umulh x15, x1, x10
adds x5, x5, x6
umulh x6, x1, x11
adcs x8, x8, x9
mul x9, x2, x3
adcs x12, x12, x13
mul x13, x2, x4
adcs x14, x14, x15
mul x15, x2, x10
adc x6, x6, x7
mul x16, x2, x11
adds x8, x8, x9
adcs x9, x12, x13
umulh x12, x2, x3
adcs x13, x14, x15
umulh x14, x2, x4
adcs x6, x6, x16
umulh x15, x2, x10
adc x16, x7, x7
umulh x17, x2, x11
adds x9, x9, x12
mul x12, x3, x4
adcs x13, x13, x14
mul x14, x3, x10
adcs x6, x6, x15
mul x15, x3, x11
adc x16, x16, x17
adds x12, x13, x12
umulh x13, x3, x4
adcs x6, x6, x14
umulh x14, x3, x10
adcs x15, x16, x15
umulh x16, x3, x11
adc x17, x7, x7
mul x19, x4, x10
adds x6, x6, x13
mul x13, x4, x11
adcs x14, x15, x14
adc x15, x17, x16
umulh x16, x4, x10
adds x14, x14, x19
umulh x17, x4, x11
adcs x13, x15, x13
mul x15, x10, x11
adc x19, x7, x7
mul x20, x1, x2
umulh x21, x10, x11
adds x13, x13, x16
lsl x16, x20, #1
umulh x22, x1, x1
adc x17, x19, x17
extr x19, x5, x20, #63
mul x20, x2, x2
adds x15, x17, x15
extr x5, x8, x5, #63
umulh x17, x2, x2
adc x21, x21, x7
extr x8, x9, x8, #63
mul x23, x3, x3
adds x16, x16, x22
extr x9, x12, x9, #63
umulh x22, x3, x3
adcs x19, x19, x20
extr x12, x6, x12, #63
mul x20, x4, x4
adcs x5, x5, x17
extr x6, x14, x6, #63
umulh x17, x4, x4
adcs x8, x8, x23
extr x14, x13, x14, #63
mul x23, x10, x10
adcs x9, x9, x22
extr x13, x15, x13, #63
umulh x22, x10, x10
adcs x12, x12, x20
extr x15, x21, x15, #63
mul x20, x11, x11
adcs x6, x6, x17
lsr x17, x21, #63
umulh x21, x11, x11
adcs x14, x14, x23
ldp x23, x24, [x0, #144]
mul x25, x23, x2
umulh x26, x23, x1
adcs x13, x13, x22
mul x22, x23, x3
umulh x27, x23, x2
adcs x15, x15, x20
mul x20, x23, x4
umulh x30, x23, x3
adc x17, x17, x21
mul x21, x23, x10
str x19, [x0, #192]
umulh x19, x23, x4
adds x25, x25, x26
mul x26, x23, x11
str x16, [x0, #200]
umulh x16, x23, x10
adcs x22, x22, x27
umulh x27, x23, x11
adcs x20, x20, x30
adcs x19, x21, x19
adcs x16, x26, x16
adc x21, x27, x7
adds x5, x5, x13
adcs x8, x8, x15
adcs x9, x9, x17
mul x26, x24, x1
adcs x12, x12, x15
mul x27, x24, x2
adcs x6, x6, x17
mul x30, x24, x3
adc x23, x7, x7
str x14, [x0, #208]
mul x14, x24, x4
adds x25, x25, x26
mul x26, x24, x10
adcs x22, x22, x27
mul x27, x24, x11
adcs x20, x20, x30
adcs x14, x19, x14
lsl x19, x13, #32
adcs x16, x16, x26
extr x26, x15, x13, #32
adcs x21, x21, x27
extr x15, x17, x15, #32
adc x27, x7, x7
extr x17, x7, x17, #32
subs x5, x5, x19
sbcs x19, x19, x26
umulh x30, x24, x1
sbcs x26, x26, x15
str x25, [x0, #216]
umulh x25, x24, x2
sbcs x15, x15, x17
str x5, [x0, #224]
umulh x5, x24, x3
sbc x17, x17, x7
str x23, [x0, #232]
umulh x23, x24, x4
adds x22, x22, x30
umulh x30, x24, x10
adcs x20, x20, x25
umulh x24, x24, x11
adcs x5, x14, x5
ldp x14, x25, [x0, #160]
mul x25, x14, x1
adcs x16, x16, x23
mul x23, x14, x2
adcs x21, x21, x30
mul x30, x14, x3
adc x24, x27, x24
mul x27, x14, x4
adds x22, x22, x25
mul x25, x14, x10
adcs x20, x20, x23
mul x23, x14, x11
adcs x5, x5, x30
adcs x16, x16, x27
adcs x21, x21, x25
movz x25, #1
adcs x23, x24, x23
adc x24, x7, x7
umulh x27, x14, x1
adds x13, x26, x13
umulh x26, x14, x2
adcs x15, x15, x25
umulh x30, x14, x3
adc x17, x17, x7
str x25, [x0, #240]
umulh x25, x14, x4
adds x20, x20, x27
umulh x27, x14, x10
adcs x5, x5, x26
umulh x14, x14, x11
adcs x16, x16, x30
adcs x21, x21, x25
adcs x23, x23, x27
adc x14, x24, x14
adds x8, x8, x19
adcs x9, x9, x13
adcs x12, x12, x15
ldp x13, x15, [x0, #168]
mul x19, x13, x1
adcs x6, x6, x17
mul x17, x13, x2
ldp x25, x24, [x0, #200]
ldp x27, x26, [x0, #224]
adcs x24, x24, x26
mul x26, x13, x3
adc x30, x7, x7
str x22, [x0, #232]
mul x22, x13, x4
adds x19, x20, x19
mul x20, x13, x10
adcs x5, x5, x17
mul x17, x13, x11
adcs x16, x16, x26
adcs x21, x21, x22
mul x22, x1, x1
adcs x20, x23, x20
adcs x14, x14, x17
adc x17, x7, x7
adds x22, x22, x12
adcs x23, x25, x6
ldr x25, [x0, #192]
adcs x25, x25, x24
umulh x26, x13, x1
adcs x27, x27, x6
str x19, [x0, #224]
umulh x19, x13, x2
adcs x8, x8, x24
str x9, [x0, #192]
umulh x9, x13, x3
str x8, [x0, #200]
adc x8, x30, x7
str x8, [x0, #208]
umulh x8, x13, x4
adds x5, x5, x26
umulh x26, x13, x10
adcs x16, x16, x19
umulh x13, x13, x11
adcs x9, x21, x9
mul x19, x15, x1
adcs x8, x20, x8
mul x20, x15, x2
adcs x14, x14, x26
mul x21, x15, x3
adc x13, x17, x13
mul x17, x15, x4
adds x5, x5, x19
mul x19, x15, x10
adcs x16, x16, x20
mul x20, x15, x11
adcs x9, x9, x21
adcs x8, x8, x17
lsl x17, x12, #32
adcs x14, x14, x19
extr x19, x6, x12, #32
adcs x13, x13, x20
extr x6, x24, x6, #32
adc x20, x7, x7
extr x21, x30, x24, #32
subs x22, x22, x17
sbcs x17, x17, x19
umulh x24, x15, x1
sbcs x19, x19, x6
umulh x26, x15, x2
sbcs x6, x6, x21
str x22, [x0, #248]
umulh x22, x15, x3
sbc x21, x21, x7
str x5, [x0, #256]
umulh x5, x15, x4
adds x16, x16, x24
umulh x24, x15, x10
adcs x9, x9, x26
umulh x15, x15, x11
adcs x8, x8, x22
adcs x5, x14, x5
adcs x13, x13, x24
adc x14, x20, x15
ldp x15, x20, [x0, #184]
mul x22, x15, x1
adds x12, x19, x12
mul x19, x15, x2
adcs x6, x6, x30
mul x24, x15, x3
adc x21, x21, x7
mul x26, x15, x4
adds x16, x16, x22
mul x22, x15, x10
adcs x9, x9, x19
mul x19, x15, x11
adcs x8, x8, x24
adcs x5, x5, x26
adcs x13, x13, x22
adcs x14, x14, x19
adc x19, x7, x7
adds x17, x23, x17
adcs x12, x25, x12
adcs x6, x27, x6
umulh x22, x15, x1
ldp x23, x24, [x0, #200]
adcs x21, x23, x21
umulh x23, x15, x2
adcs x20, x20, x24
umulh x24, x15, x3
sbc x25, x7, x7
umulh x26, x15, x4
adds x9, x9, x22
umulh x22, x15, x10
adcs x8, x8, x23
umulh x15, x15, x11
adcs x5, x5, x24
ldr x23, [x0, #144]
mul x23, x23, x1
adcs x13, x13, x26
adcs x14, x14, x22
adc x15, x19, x15
ldp x19, x22, [x0, #384]
adds x19, x23, x19
ldp x23, x24, [x0, #216]
adcs x22, x23, x22
ldr x23, [x0, #232]
ldp x26, x27, [x0, #400]
adcs x23, x23, x26
adcs x24, x24, x27
ldp x27, x26, [x0, #248]
ldp x30, x11, [x0, #416]
adcs x26, x26, x30
adcs x11, x16, x11
ldp x16, x30, [x0, #432]
adcs x9, x9, x16
adcs x8, x8, x30
ldp x16, x30, [x0, #448]
adcs x5, x5, x16
lsr x16, x25, #32
adcs x13, x13, x30
sub x30, x7, x16
ldp x10, x4, [x0, #464]
adcs x10, x14, x10
adcs x4, x15, x4
lsr x14, x25, #63
adc x15, x7, x7
subs x25, x27, x30
sbcs x16, x17, x16
sbcs x12, x12, x14
ldp x14, x17, [x0, #0]
mul x27, x14, x16
umulh x30, x14, x25
sbcs x6, x6, x7
mul x3, x14, x12
umulh x1, x14, x16
sbcs x21, x21, x7
mul x2, x14, x6
str x23, [x0, #248]
umulh x23, x14, x12
sbcs x20, x20, x7
str x22, [x0, #256]
mul x22, x14, x21
str x19, [x0, #224]
umulh x19, x14, x6
adds x27, x27, x30
mul x30, x14, x20
str x5, [x0, #232]
umulh x5, x14, x21
adcs x1, x3, x1
umulh x3, x14, x20
adcs x2, x2, x23
adcs x19, x22, x19
adcs x5, x30, x5
adc x3, x3, x7
adds x22, x24, x13
adcs x23, x26, x10
adcs x11, x11, x4
mul x24, x17, x25
adcs x9, x9, x10
mul x26, x17, x16
adcs x8, x8, x4
mul x30, x17, x12
adc x14, x15, x7
str x14, [x0, #216]
mul x14, x17, x6
adds x24, x27, x24
mul x27, x17, x21
adcs x1, x1, x26
mul x26, x17, x20
adcs x2, x2, x30
adcs x14, x19, x14
lsl x19, x13, #32
adcs x5, x5, x27
extr x27, x10, x13, #32
adcs x3, x3, x26
extr x10, x4, x10, #32
adc x26, x7, x7
extr x4, x15, x4, #32
subs x22, x22, x19
sbcs x19, x19, x27
umulh x30, x17, x25
sbcs x27, x27, x10
str x24, [x0, #208]
umulh x24, x17, x16
sbcs x10, x10, x4
str x22, [x0, #192]
umulh x22, x17, x12
sbc x4, x4, x7
str x8, [x0, #200]
umulh x8, x17, x6
adds x1, x1, x30
umulh x30, x17, x21
adcs x2, x2, x24
umulh x17, x17, x20
adcs x14, x14, x22
adcs x5, x5, x8
ldp x8, x22, [x0, #240]
add x15, x8, x15
adcs x3, x3, x30
adc x17, x26, x17
ldp x24, x26, [x0, #16]
mul x30, x24, x25
adds x13, x27, x13
mul x27, x24, x16
adcs x10, x10, x15
mul x15, x24, x12
adc x4, x4, x7
mul x8, x24, x6
adds x1, x1, x30
mul x30, x24, x21
adcs x2, x2, x27
mul x27, x24, x20
adcs x14, x14, x15
adcs x5, x5, x8
adcs x3, x3, x30
adcs x8, x17, x27
adc x15, x7, x7
adds x17, x23, x19
adcs x11, x11, x13
adcs x9, x9, x10
umulh x10, x24, x25
ldp x19, x13, [x0, #192]
adcs x4, x13, x4
umulh x13, x24, x16
ldp x27, x23, [x0, #224]
ldr x30, [x0, #216]
adcs x23, x23, x30
umulh x30, x24, x12
str x1, [x0, #216]
adc x1, x7, x7
str x11, [x0, #232]
umulh x11, x24, x6
adds x2, x2, x10
umulh x10, x24, x21
adcs x13, x14, x13
umulh x14, x24, x20
adcs x5, x5, x30
adcs x3, x3, x11
adcs x8, x8, x10
adc x10, x15, x14
adds x11, x27, x9
ldr x14, [x0, #256]
adcs x14, x14, x4
adcs x15, x22, x23
mul x22, x26, x25
adcs x19, x19, x4
mul x24, x26, x16
adcs x17, x17, x23
mul x27, x26, x12
adc x30, x1, x7
str x30, [x0, #192]
mul x30, x26, x6
adds x2, x2, x22
mul x22, x26, x21
adcs x13, x13, x24
mul x24, x26, x20
adcs x5, x5, x27
adcs x3, x3, x30
umulh x27, x26, x25
adcs x8, x8, x22
umulh x22, x26, x16
adcs x10, x10, x24
umulh x24, x26, x12
adc x30, x7, x7
str x2, [x0, #248]
umulh x2, x26, x6
adds x13, x13, x27
umulh x27, x26, x21
adcs x5, x5, x22
umulh x22, x26, x20
adcs x3, x3, x24
lsl x24, x9, #32
adcs x2, x8, x2
extr x8, x4, x9, #32
adcs x10, x10, x27
extr x4, x23, x4, #32
adc x22, x30, x22
extr x23, x1, x23, #32
subs x11, x11, x24
sbcs x24, x24, x8
ldp x26, x27, [x0, #32]
mul x30, x26, x25
sbcs x8, x8, x4
mul x27, x26, x16
sbcs x4, x4, x23
str x11, [x0, #256]
mul x11, x26, x12
sbc x23, x23, x7
str x17, [x0, #224]
mul x17, x26, x6
adds x13, x13, x30
mul x30, x26, x21
adcs x5, x5, x27
mul x27, x26, x20
adcs x3, x3, x11
adcs x2, x2, x17
adcs x10, x10, x30
adcs x11, x22, x27
adc x17, x7, x7
umulh x22, x26, x25
adds x8, x8, x9
umulh x9, x26, x16
adcs x1, x4, x1
umulh x4, x26, x12
adc x23, x23, x7
umulh x27, x26, x6
adds x5, x5, x22
umulh x22, x26, x21
adcs x3, x3, x9
umulh x9, x26, x20
adcs x2, x2, x4
adcs x4, x10, x27
adcs x10, x11, x22
adc x9, x17, x9
adds x11, x14, x24
adcs x8, x15, x8
adcs x1, x19, x1
ldr x14, [x0, #40]
mul x15, x14, x25
ldp x17, x19, [x0, #224]
adcs x17, x17, x23
mul x22, x14, x16
ldr x23, [x0, #192]
adcs x19, x19, x23
mul x23, x14, x12
sbc x24, x7, x7
mul x26, x14, x6
adds x5, x5, x15
mul x15, x14, x21
adcs x3, x3, x22
mul x22, x14, x20
adcs x2, x2, x23
lsr x23, x24, #32
adcs x4, x4, x26
sub x26, x7, x23
adcs x10, x10, x15
adcs x9, x9, x22
lsr x15, x24, #63
adc x22, x7, x7
ldp x27, x24, [x0, #248]
subs x24, x24, x26
sbcs x11, x11, x23
stp x24, x11, [x0, #144]
sbcs x8, x8, x15
umulh x15, x14, x25
sbcs x1, x1, x7
umulh x23, x14, x16
stp x8, x1, [x0, #160]
sbcs x17, x17, x7
umulh x26, x14, x12
sbcs x19, x19, x7
umulh x30, x14, x6
stp x17, x19, [x0, #176]
adds x3, x3, x15
umulh x15, x14, x21
adcs x2, x2, x23
umulh x14, x14, x20
adcs x4, x4, x26
mul x23, x24, x8
umulh x26, x24, x11
adcs x10, x10, x30
mul x30, x24, x1
str x20, [x0, #256]
umulh x20, x24, x8
adcs x9, x9, x15
mul x15, x24, x17
str x21, [x0, #192]
umulh x21, x24, x1
adc x14, x22, x14
mul x22, x24, x19
str x6, [x0, #232]
umulh x6, x24, x17
adds x23, x23, x26
umulh x26, x24, x19
adcs x20, x30, x20
adcs x15, x15, x21
adcs x6, x22, x6
adc x21, x26, x7
adds x22, x27, x10
adcs x13, x13, x9
adcs x5, x5, x14
lsl x26, x10, #32
adcs x3, x3, x9
extr x27, x9, x10, #32
adcs x2, x2, x14
extr x9, x14, x9, #32
adc x30, x7, x7
extr x14, x7, x14, #32
subs x22, x22, x26
sbcs x26, x26, x27
str x16, [x0, #248]
mul x16, x11, x8
sbcs x27, x27, x9
str x12, [x0, #224]
mul x12, x11, x1
sbcs x9, x9, x14
mul x24, x11, x17
sbc x14, x14, x7
str x23, [x0, #200]
mul x23, x11, x19
adds x16, x20, x16
adcs x12, x15, x12
adcs x6, x6, x24
adcs x15, x21, x23
adc x20, x7, x7
umulh x21, x11, x8
adds x10, x27, x10
umulh x23, x11, x1
ldr x24, [x0, #240]
adcs x9, x9, x24
umulh x27, x11, x17
adc x14, x14, x7
umulh x24, x11, x19
adds x12, x12, x21
adcs x6, x6, x23
adcs x15, x15, x27
adc x20, x20, x24
adds x13, x13, x26
adcs x5, x5, x10
adcs x3, x3, x9
mul x9, x8, x1
adcs x2, x2, x14
mul x10, x8, x17
adcs x4, x4, x30
mul x14, x8, x19
adc x21, x7, x7
adds x6, x6, x9
ldr x9, [x0, #0]
mul x9, x9, x25
adcs x10, x15, x10
adcs x14, x20, x14
adc x15, x7, x7
adds x9, x9, x3
ldp x20, x23, [x0, #208]
adcs x20, x20, x2
adcs x23, x23, x4
umulh x24, x8, x1
adcs x22, x22, x2
umulh x26, x8, x17
adcs x13, x13, x4
umulh x27, x8, x19
adc x30, x21, x7
str x25, [x0, #216]
mul x25, x1, x17
adds x10, x10, x24
mul x24, x1, x19
adcs x14, x14, x26
adc x15, x15, x27
lsl x26, x3, #32
adds x14, x14, x25
extr x25, x2, x3, #32
adcs x15, x15, x24
extr x2, x4, x2, #32
adc x24, x7, x7
extr x4, x21, x4, #32
subs x9, x9, x26
sbcs x26, x26, x25
umulh x27, x1, x17
sbcs x25, x25, x2
str x9, [x0, #208]
umulh x9, x1, x19
sbcs x2, x2, x4
mul x1, x17, x19
sbc x4, x4, x7
umulh x8, x17, x19
adds x15, x15, x27
adc x9, x24, x9
adds x1, x9, x1
adc x8, x8, x7
adds x3, x25, x3
adcs x2, x2, x21
adc x4, x4, x7
adds x9, x20, x26
adcs x3, x23, x3
ldr x20, [x0, #144]
mul x21, x20, x11
adcs x2, x22, x2
lsl x22, x21, #1
umulh x23, x20, x20
adcs x4, x13, x4
ldp x13, x24, [x0, #200]
extr x21, x13, x21, #63
mul x25, x11, x11
adcs x5, x5, x30
extr x13, x16, x13, #63
umulh x26, x11, x11
adc x27, x7, x7
extr x16, x12, x16, #63
ldp x30, x11, [x0, #160]
mul x20, x30, x30
adds x22, x22, x23
extr x12, x6, x12, #63
umulh x23, x30, x30
adcs x21, x21, x25
extr x6, x10, x6, #63
mul x25, x11, x11
adcs x13, x13, x26
extr x10, x14, x10, #63
umulh x26, x11, x11
adcs x16, x16, x20
extr x14, x15, x14, #63
mul x20, x17, x17
adcs x12, x12, x23
extr x15, x1, x15, #63
umulh x23, x17, x17
adcs x6, x6, x25
extr x1, x8, x1, #63
mul x25, x19, x19
adcs x10, x10, x26
sub x26, x7, x27
lsr x8, x8, #63
umulh x27, x19, x19
adcs x14, x14, x20
lsr x20, x26, #32
adcs x15, x15, x23
lsl x23, x26, #32
adcs x1, x1, x25
add x25, x26, x26
adc x8, x8, x27
subs x20, x20, x24
sbcs x9, x23, x9
sbcs x3, x25, x3
ldp x24, x23, [x0, #88]
ldp x27, x25, [x0, #48]
mul x19, x23, x25
umulh x17, x23, x27
sbcs x2, x26, x2
ldp x11, x30, [x0, #64]
str x14, [x0, #208]
mul x14, x23, x11
str x10, [x0, #200]
umulh x10, x23, x25
sbcs x4, x26, x4
str x6, [x0, #264]
mul x6, x23, x30
str x8, [x0, #272]
umulh x8, x23, x11
sbcs x5, x26, x5
ldr x26, [x0, #80]
str x1, [x0, #280]
mul x1, x23, x26
str x15, [x0, #288]
umulh x15, x23, x30
adds x17, x19, x17
mul x19, x23, x24
str x12, [x0, #296]
umulh x12, x23, x26
adcs x10, x14, x10
umulh x14, x23, x24
adcs x6, x6, x8
adcs x1, x1, x15
adcs x8, x19, x12
adc x12, x14, x7
adds x14, x20, x20
adcs x15, x9, x9
adcs x19, x3, x3
adcs x23, x2, x2
str x2, [x0, #304]
ldr x2, [x0, #104]
str x3, [x0, #312]
mul x3, x2, x27
str x9, [x0, #320]
adcs x9, x4, x4
str x4, [x0, #328]
mul x4, x2, x25
str x20, [x0, #336]
adcs x20, x5, x5
str x5, [x0, #344]
mul x5, x2, x11
adc x11, x7, x7
mul x25, x2, x30
adds x3, x17, x3
mul x17, x2, x26
adcs x4, x10, x4
mul x10, x2, x24
adcs x5, x6, x5
adcs x1, x1, x25
ldr x6, [x0, #144]
mul x25, x6, x6
adcs x8, x8, x17
adcs x10, x12, x10
adc x12, x7, x7
adds x14, x25, x14
adcs x15, x22, x15
adcs x17, x21, x19
adcs x13, x13, x23
umulh x19, x2, x27
adcs x9, x16, x9
ldp x16, x21, [x0, #56]
umulh x22, x2, x16
ldp x25, x23, [x0, #288]
adcs x20, x23, x20
umulh x23, x2, x21
ldr x6, [x0, #240]
adc x11, x6, x11
umulh x6, x2, x30
adds x4, x4, x19
umulh x19, x2, x26
adcs x5, x5, x22
umulh x2, x2, x24
adcs x1, x1, x23
adcs x6, x8, x6
adcs x8, x10, x19
adc x2, x12, x2
adds x10, x13, x25
ldp x13, x12, [x0, #272]
adcs x9, x9, x12
adcs x19, x20, x13
ldp x20, x22, [x0, #112]
mul x23, x20, x27
str x3, [x0, #296]
ldr x3, [x0, #264]
adcs x3, x3, x12
str x17, [x0, #264]
mul x17, x20, x16
str x15, [x0, #352]
ldr x15, [x0, #200]
adcs x15, x15, x13
str x14, [x0, #200]
mul x14, x20, x21
adc x22, x7, x7
str x22, [x0, #360]
mul x22, x20, x30
adds x4, x4, x23
mul x23, x20, x26
adcs x5, x5, x17
mul x17, x20, x24
adcs x1, x1, x14
adcs x6, x6, x22
lsl x14, x25, #32
adcs x8, x8, x23
extr x22, x12, x25, #32
adcs x2, x2, x17
extr x12, x13, x12, #32
adc x17, x7, x7
extr x13, x7, x13, #32
subs x10, x10, x14
sbcs x14, x14, x22
umulh x23, x20, x27
sbcs x22, x22, x12
str x4, [x0, #272]
umulh x4, x20, x16
sbcs x12, x12, x13
str x10, [x0, #280]
umulh x10, x20, x21
sbc x13, x13, x7
str x15, [x0, #368]
umulh x15, x20, x30
adds x5, x5, x23
umulh x23, x20, x26
adcs x1, x1, x4
umulh x4, x20, x24
adcs x6, x6, x10
adcs x8, x8, x15
adcs x2, x2, x23
adc x4, x17, x4
ldp x10, x15, [x0, #120]
mul x17, x10, x27
adds x20, x22, x25
mul x22, x10, x16
adcs x11, x12, x11
mul x12, x10, x21
adc x13, x13, x7
mul x23, x10, x30
adds x5, x5, x17
mul x17, x10, x26
adcs x1, x1, x22
mul x22, x10, x24
adcs x6, x6, x12
adcs x8, x8, x23
adcs x2, x2, x17
adcs x4, x4, x22
adc x12, x7, x7
adds x9, x9, x14
adcs x14, x19, x20
adcs x3, x3, x11
umulh x11, x10, x27
ldp x19, x17, [x0, #360]
adcs x13, x17, x13
umulh x17, x10, x16
ldp x22, x20, [x0, #200]
adcs x19, x20, x19
umulh x20, x10, x21
adc x23, x7, x7
umulh x25, x10, x30
adds x1, x1, x11
umulh x11, x10, x26
adcs x6, x6, x17
umulh x10, x10, x24
adcs x8, x8, x20
adcs x2, x2, x25
adcs x4, x4, x11
adc x10, x12, x10
adds x11, x22, x3
ldr x12, [x0, #352]
adcs x12, x12, x13
ldr x17, [x0, #264]
adcs x17, x17, x19
mul x20, x15, x27
ldr x22, [x0, #280]
adcs x22, x22, x13
mul x25, x15, x16
adcs x9, x9, x19
str x5, [x0, #280]
mul x5, x15, x21
adc x21, x23, x7
str x14, [x0, #264]
mul x14, x15, x30
adds x1, x1, x20
mul x20, x15, x26
adcs x6, x6, x25
mul x25, x15, x24
adcs x5, x8, x5
adcs x2, x2, x14
lsl x8, x3, #32
adcs x4, x4, x20
extr x14, x13, x3, #32
adcs x10, x10, x25
extr x13, x19, x13, #32
adc x20, x7, x7
extr x19, x23, x19, #32
subs x11, x11, x8
sbcs x8, x8, x14
umulh x25, x15, x27
sbcs x14, x14, x13
str x1, [x0, #352]
umulh x1, x15, x16
sbcs x13, x13, x19
ldr x16, [x0, #64]
str x11, [x0, #200]
umulh x11, x15, x16
sbc x19, x19, x7
umulh x16, x15, x30
adds x6, x6, x25
umulh x25, x15, x26
adcs x1, x5, x1
umulh x5, x15, x24
adcs x2, x2, x11
adcs x4, x4, x16
adcs x10, x10, x25
adc x5, x20, x5
adds x3, x14, x3
adcs x11, x13, x23
adc x13, x19, x7
adds x8, x12, x8
adcs x3, x17, x3
adcs x11, x22, x11
ldr x12, [x0, #136]
mul x14, x12, x27
adcs x9, x9, x13
ldp x13, x15, [x0, #56]
mul x16, x12, x13
ldr x17, [x0, #264]
adcs x17, x17, x21
mul x19, x12, x15
sbc x20, x7, x7
mul x21, x12, x30
adds x6, x6, x14
mul x14, x12, x26
adcs x1, x1, x16
mul x16, x12, x24
adcs x2, x2, x19
lsr x19, x20, #32
adcs x4, x4, x21
sub x21, x7, x19
adcs x10, x10, x14
adcs x5, x5, x16
lsr x14, x20, #63
adc x16, x7, x7
ldr x20, [x0, #200]
subs x20, x20, x21
sbcs x8, x8, x19
stp x20, x8, [x0, #0]
sbcs x3, x3, x14
sbcs x11, x11, x7
stp x3, x11, [x0, #16]
sbcs x9, x9, x7
sbcs x14, x17, x7
stp x9, x14, [x0, #32]
ldp x19, x17, [x0, #328]
adds x17, x20, x17
ldp x21, x20, [x0, #312]
adcs x8, x8, x20
adcs x3, x3, x21
movn x20, #0
ldr x21, [x0, #304]
adcs x11, x11, x21
lsr x21, x20, #32
adcs x9, x9, x19
lsl x19, x20, #32
ldr x22, [x0, #344]
adcs x14, x14, x22
add x22, x20, x20
adc x23, x7, x7
subs x21, x17, x21
sbcs x19, x8, x19
sbcs x22, x3, x22
umulh x25, x12, x27
sbcs x27, x11, x20
umulh x13, x12, x13
str x6, [x0, #344]
sbcs x6, x9, x20
umulh x15, x12, x15
sbcs x20, x14, x20
umulh x30, x12, x30
sbcs x23, x23, x7
umulh x23, x12, x26
csel x17, x21, x17, cs
umulh x12, x12, x24
csel x8, x19, x8, cs
ldp x19, x21, [x0, #216]
mul x24, x19, x21
csel x3, x22, x3, cs
ldp x22, x26, [x0, #248]
str x3, [x0, #328]
umulh x3, x19, x22
csel x11, x27, x11, cs
csel x6, x6, x9, cs
ldr x9, [x0, #232]
mul x27, x19, x9
csel x14, x20, x14, cs
adds x1, x1, x25
umulh x20, x19, x21
adcs x2, x2, x13
ldr x13, [x0, #192]
mul x25, x19, x13
adcs x4, x4, x15
adcs x10, x10, x30
umulh x15, x19, x9
adcs x5, x5, x23
adc x12, x16, x12
mul x16, x19, x26
umulh x23, x19, x13
adds x3, x24, x3
umulh x24, x19, x26
adcs x20, x27, x20
adcs x15, x25, x15
adcs x16, x16, x23
adc x23, x24, x7
ldr x24, [x0, #280]
adds x24, x24, x10
mul x25, x22, x21
ldp x30, x27, [x0, #344]
adcs x27, x27, x5
mul x19, x22, x9
adcs x30, x30, x12
str x14, [x0, #344]
lsl x14, x10, #32
str x6, [x0, #352]
mul x6, x22, x13
adcs x1, x1, x5
str x11, [x0, #280]
extr x11, x5, x10, #32
adcs x2, x2, x12
extr x5, x12, x5, #32
str x17, [x0, #304]
mul x17, x22, x26
str x8, [x0, #312]
adc x8, x7, x7
extr x12, x7, x12, #32
subs x24, x24, x14
sbcs x14, x14, x11
sbcs x11, x11, x5
str x3, [x0, #320]
umulh x3, x22, x21
sbcs x5, x5, x12
str x24, [x0, #336]
umulh x24, x22, x9
sbc x12, x12, x7
str x4, [x0, #200]
umulh x4, x22, x13
adds x20, x20, x25
umulh x25, x22, x26
adcs x15, x15, x19
adcs x6, x16, x6
adcs x16, x23, x17
adc x17, x7, x7
adds x10, x11, x10
ldr x11, [x0, #240]
adcs x5, x5, x11
adc x12, x12, x7
mul x19, x21, x9
adds x3, x15, x3
mul x15, x21, x13
adcs x6, x6, x24
mul x23, x21, x26
adcs x4, x16, x4
adc x16, x17, x25
ldr x17, [x0, #96]
ldr x24, [x0, #48]
mul x17, x17, x24
adds x14, x27, x14
adcs x10, x30, x10
adcs x1, x1, x5
adcs x2, x2, x12
ldr x5, [x0, #200]
adcs x5, x5, x8
adc x8, x7, x7
umulh x12, x21, x9
adds x6, x6, x19
umulh x19, x21, x13
adcs x4, x4, x15
umulh x15, x21, x26
adcs x16, x16, x23
mul x23, x9, x13
adc x24, x7, x7
mul x25, x9, x26
adds x17, x17, x1
ldr x27, [x0, #296]
adcs x27, x27, x2
ldr x30, [x0, #272]
adcs x30, x30, x5
ldr x11, [x0, #336]
adcs x11, x11, x2
adcs x14, x14, x5
adc x21, x8, x7
adds x4, x4, x12
umulh x12, x9, x13
adcs x16, x16, x19
umulh x19, x9, x26
adc x15, x24, x15
lsl x24, x1, #32
mul x9, x13, x26
adds x16, x16, x23
extr x23, x2, x1, #32
str x16, [x0, #336]
umulh x16, x13, x26
adcs x15, x15, x25
extr x2, x5, x2, #32
adc x25, x7, x7
extr x5, x8, x5, #32
subs x17, x17, x24
sbcs x24, x24, x23
sbcs x23, x23, x2
sbcs x2, x2, x5
sbc x5, x5, x7
adds x12, x15, x12
adc x15, x25, x19
ldp x19, x25, [x0, #216]
mul x26, x19, x22
adds x9, x15, x9
umulh x15, x19, x19
adc x16, x16, x7
mul x19, x22, x22
adds x1, x23, x1
umulh x22, x22, x22
adcs x2, x2, x8
mul x8, x25, x25
adc x5, x5, x7
umulh x23, x25, x25
adds x24, x27, x24
ldr x25, [x0, #232]
mul x27, x25, x25
adcs x1, x30, x1
umulh x25, x25, x25
adcs x2, x11, x2
lsl x11, x26, #1
adcs x5, x14, x5
ldp x14, x30, [x0, #320]
extr x26, x14, x26, #63
mul x30, x13, x13
adcs x10, x10, x21
extr x14, x20, x14, #63
sbc x21, x7, x7
extr x20, x3, x20, #63
umulh x13, x13, x13
adds x11, x11, x15
extr x3, x6, x3, #63
ldr x15, [x0, #256]
str x11, [x0, #192]
mul x11, x15, x15
adcs x19, x26, x19
extr x6, x4, x6, #63
adcs x14, x14, x22
ldp x26, x22, [x0, #328]
extr x4, x22, x4, #63
umulh x15, x15, x15
adcs x8, x20, x8
extr x20, x12, x22, #63
adcs x3, x3, x23
extr x12, x9, x12, #63
adcs x6, x6, x27
extr x9, x16, x9, #63
adcs x4, x4, x25
lsr x22, x21, #32
lsr x16, x16, #63
ldp x23, x25, [x0, #144]
str x4, [x0, #336]
ldp x4, x27, [x0, #304]
str x6, [x0, #256]
mul x6, x23, x27
str x3, [x0, #320]
umulh x3, x23, x4
adcs x20, x20, x30
sub x30, x7, x22
str x20, [x0, #232]
mul x20, x23, x26
adcs x12, x12, x13
adcs x9, x9, x11
lsr x11, x21, #63
umulh x13, x23, x27
adc x15, x16, x15
subs x16, x17, x30
ldr x17, [x0, #280]
mul x21, x23, x17
sbcs x22, x24, x22
umulh x24, x23, x26
stp x16, x22, [x0, #96]
sbcs x1, x1, x11
sbcs x2, x2, x7
ldp x16, x11, [x0, #344]
mul x22, x23, x11
stp x1, x2, [x0, #112]
sbcs x1, x5, x7
sbcs x2, x10, x7
umulh x5, x23, x17
stp x1, x2, [x0, #128]
adds x1, x6, x3
mul x2, x23, x16
umulh x3, x23, x11
adcs x6, x20, x13
umulh x10, x23, x16
adcs x13, x21, x24
mul x20, x25, x4
adcs x5, x22, x5
mul x21, x25, x27
adcs x2, x2, x3
mul x3, x25, x26
adc x10, x10, x7
mul x22, x25, x17
adds x1, x1, x20
mul x20, x25, x11
adcs x6, x6, x21
mul x21, x25, x16
adcs x3, x13, x3
adcs x5, x5, x22
umulh x13, x25, x4
adcs x2, x2, x20
umulh x20, x25, x27
adcs x10, x10, x21
umulh x21, x25, x26
adc x22, x7, x7
umulh x24, x25, x17
adds x6, x6, x13
umulh x13, x25, x11
adcs x3, x3, x20
umulh x20, x25, x16
adcs x5, x5, x21
ldp x21, x25, [x0, #160]
mul x30, x21, x4
adcs x2, x2, x24
mul x24, x21, x27
adcs x10, x10, x13
mul x13, x21, x26
adc x20, x22, x20
mul x22, x21, x17
adds x6, x6, x30
mul x30, x21, x11
adcs x3, x3, x24
mul x24, x21, x16
adcs x5, x5, x13
adcs x2, x2, x22
umulh x13, x21, x4
adcs x10, x10, x30
umulh x22, x21, x27
adcs x20, x20, x24
umulh x24, x21, x26
adc x30, x7, x7
umulh x23, x21, x17
adds x3, x3, x13
umulh x13, x21, x11
adcs x5, x5, x22
umulh x21, x21, x16
adcs x2, x2, x24
mul x22, x25, x4
adcs x10, x10, x23
mul x23, x25, x27
adcs x13, x20, x13
mul x20, x25, x26
adc x21, x30, x21
mul x24, x25, x17
adds x3, x3, x22
mul x22, x25, x11
adcs x5, x5, x23
mul x23, x25, x16
adcs x2, x2, x20
adcs x10, x10, x24
umulh x20, x25, x4
adcs x13, x13, x22
umulh x22, x25, x27
adcs x21, x21, x23
umulh x23, x25, x26
adc x24, x7, x7
umulh x30, x25, x17
adds x5, x5, x20
umulh x20, x25, x11
adcs x2, x2, x22
umulh x22, x25, x16
adcs x10, x10, x23
ldp x23, x25, [x0, #176]
str x15, [x0, #224]
mul x15, x23, x4
adcs x13, x13, x30
mul x30, x23, x27
adcs x20, x21, x20
mul x21, x23, x26
adc x22, x24, x22
mul x24, x23, x17
adds x5, x5, x15
mul x15, x23, x11
adcs x2, x2, x30
mul x30, x23, x16
adcs x10, x10, x21
adcs x13, x13, x24
umulh x21, x23, x4
adcs x15, x20, x15
umulh x20, x23, x27
adcs x22, x22, x30
umulh x24, x23, x26
adc x30, x7, x7
str x9, [x0, #248]
umulh x9, x23, x17
adds x2, x2, x21
umulh x21, x23, x11
adcs x10, x10, x20
umulh x20, x23, x16
adcs x13, x13, x24
mul x23, x25, x4
adcs x9, x15, x9
mul x15, x25, x27
adcs x21, x22, x21
mul x22, x25, x26
adc x20, x30, x20
mul x24, x25, x17
adds x2, x2, x23
mul x23, x25, x11
adcs x10, x10, x15
mul x15, x25, x16
adcs x13, x13, x22
adcs x9, x9, x24
umulh x22, x25, x4
adcs x21, x21, x23
umulh x23, x25, x27
adcs x15, x20, x15
umulh x20, x25, x26
adc x24, x7, x7
umulh x30, x25, x17
adds x10, x10, x22
umulh x22, x25, x11
adcs x13, x13, x23
ldr x23, [x0, #144]
mul x23, x23, x4
umulh x25, x25, x16
adcs x9, x9, x20
ldr x20, [x0, #216]
mul x20, x20, x20
lsl x16, x23, #1
adcs x21, x21, x30
extr x23, x1, x23, #63
adcs x15, x15, x22
extr x1, x6, x1, #63
adc x22, x24, x25
extr x6, x3, x6, #63
adds x16, x16, x20
extr x3, x5, x3, #63
ldr x20, [x0, #192]
adcs x20, x23, x20
extr x5, x2, x5, #63
adcs x1, x1, x19
extr x2, x10, x2, #63
adcs x6, x6, x14
extr x10, x13, x10, #63
adcs x3, x3, x8
extr x8, x9, x13, #63
ldr x13, [x0, #320]
adcs x5, x5, x13
extr x9, x21, x9, #63
ldp x14, x13, [x0, #248]
adcs x2, x2, x13
extr x13, x15, x21, #63
ldp x19, x21, [x0, #336]
adcs x10, x10, x19
extr x15, x22, x15, #63
ldp x23, x19, [x0, #224]
adcs x8, x8, x19
lsr x19, x22, #63
adcs x9, x9, x12
mul x12, x4, x26
umulh x22, x4, x27
adcs x13, x13, x14
mul x14, x4, x17
umulh x24, x4, x26
adcs x15, x15, x23
mul x23, x4, x11
umulh x25, x4, x17
adc x19, x19, x7
mul x30, x4, x21
str x1, [x0, #224]
umulh x1, x4, x11
adds x12, x12, x22
umulh x22, x4, x21
adcs x14, x14, x24
adcs x23, x23, x25
adcs x1, x30, x1
adc x22, x22, x7
adds x6, x6, x9
adcs x3, x3, x13
adcs x5, x5, x15
lsl x24, x9, #32
adcs x2, x2, x13
extr x25, x13, x9, #32
adcs x10, x10, x15
extr x13, x15, x13, #32
adc x30, x19, x7
extr x15, x19, x15, #32
subs x6, x6, x24
sbcs x24, x24, x25
mul x4, x27, x26
sbcs x25, x25, x13
str x12, [x0, #248]
mul x12, x27, x17
sbcs x13, x13, x15
str x6, [x0, #232]
mul x6, x27, x11
sbc x15, x15, x7
str x20, [x0, #336]
mul x20, x27, x21
adds x4, x14, x4
adcs x12, x23, x12
adcs x1, x1, x6
ldp x14, x6, [x0, #232]
add x6, x6, x19
adcs x19, x22, x20
adc x20, x7, x7
umulh x22, x27, x26
adds x9, x25, x9
umulh x23, x27, x17
adcs x6, x13, x6
umulh x13, x27, x11
adc x15, x15, x7
umulh x25, x27, x21
adds x12, x12, x22
adcs x1, x1, x23
adcs x13, x19, x13
adc x19, x20, x25
adds x3, x3, x24
adcs x5, x5, x9
adcs x2, x2, x6
mul x6, x26, x17
adcs x9, x10, x15
mul x10, x26, x11
adcs x8, x8, x30
mul x15, x26, x21
adc x20, x7, x7
adds x1, x1, x6
adcs x6, x13, x10
adcs x10, x19, x15
adc x13, x7, x7
adds x15, x16, x2
ldr x16, [x0, #336]
adcs x16, x16, x9
ldr x19, [x0, #224]
adcs x19, x19, x8
umulh x22, x26, x17
adcs x14, x14, x9
umulh x23, x26, x11
adcs x3, x3, x8
umulh x24, x26, x21
adc x25, x20, x7
mul x30, x17, x11
adds x6, x6, x22
mul x22, x17, x21
adcs x10, x10, x23
adc x13, x13, x24
lsl x23, x2, #32
adds x10, x10, x30
extr x24, x9, x2, #32
adcs x13, x13, x22
extr x9, x8, x9, #32
adc x22, x7, x7
extr x8, x20, x8, #32
subs x15, x15, x23
sbcs x23, x23, x24
umulh x30, x17, x11
sbcs x24, x24, x9
str x15, [x0, #232]
umulh x15, x17, x21
sbcs x9, x9, x8
mul x17, x11, x21
sbc x8, x8, x7
umulh x26, x11, x21
adds x13, x13, x30
adc x15, x22, x15
adds x15, x15, x17
adc x17, x26, x7
adds x2, x24, x2
adcs x9, x9, x20
adc x8, x8, x7
adds x16, x16, x23
adcs x2, x19, x2
ldr x19, [x0, #304]
mul x20, x19, x27
adcs x9, x14, x9
lsl x14, x20, #1
umulh x22, x19, x19
adcs x3, x3, x8
ldr x8, [x0, #248]
extr x20, x8, x20, #63
mul x23, x27, x27
adcs x5, x5, x25
extr x8, x4, x8, #63
umulh x24, x27, x27
sbc x25, x7, x7
extr x4, x12, x4, #63
ldr x26, [x0, #328]
mul x27, x26, x26
adds x14, x14, x22
extr x12, x1, x12, #63
umulh x22, x26, x26
adcs x20, x20, x23
extr x1, x6, x1, #63
ldr x23, [x0, #280]
mul x26, x23, x23
adcs x8, x8, x24
extr x6, x10, x6, #63
umulh x23, x23, x23
stp x20, x8, [x0, #400]
adcs x4, x4, x27
extr x8, x13, x10, #63
mul x10, x11, x11
adcs x12, x12, x22
extr x13, x15, x13, #63
umulh x11, x11, x11
stp x4, x12, [x0, #416]
adcs x1, x1, x26
extr x4, x17, x15, #63
mul x12, x21, x21
adcs x6, x6, x23
lsr x15, x25, #32
lsr x17, x17, #63
umulh x20, x21, x21
stp x1, x6, [x0, #432]
adcs x1, x8, x10
sub x6, x7, x15
adcs x8, x13, x11
stp x1, x8, [x0, #448]
adcs x1, x4, x12
lsr x4, x25, #63
adc x8, x17, x20
stp x1, x8, [x0, #464]
ldr x1, [x0, #232]
subs x1, x1, x6
sbcs x6, x16, x15
mul x8, x19, x19
stp x1, x6, [x0, #48]
stp x8, x14, [x0, #384]
sbcs x1, x2, x4
sbcs x2, x9, x7
stp x1, x2, [x0, #64]
sbcs x1, x3, x7
sbcs x2, x5, x7
stp x1, x2, [x0, #80]
umov x19, v22.d[1]
umov x30, v22.d[0]
ret
.p2align 6
.type vg_p384_table_back_q3, %function
vg_p384_table_back_q3:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v31.d[0], x30
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2208
mov v22.d[0], x26
add x26, x0, #2208
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2256
mov v22.d[0], x26
add x26, x0, #2256
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2256
mov v22.d[0], x26
add x26, x0, #2256
add x27, x0, #2256
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1104
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2112
mov v22.d[0], x26
add x26, x0, #2112
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2160
mov v22.d[0], x26
add x26, x0, #2160
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2160
mov v22.d[0], x26
add x26, x0, #2160
add x27, x0, #2160
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1056
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #2016
mov v22.d[0], x26
add x26, x0, #2016
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2064
mov v22.d[0], x26
add x26, x0, #2064
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #2064
mov v22.d[0], x26
add x26, x0, #2064
add x27, x0, #2064
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #1008
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #1920
mov v22.d[0], x26
add x26, x0, #1920
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #1968
mov v22.d[0], x26
add x26, x0, #1968
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #1968
mov v22.d[0], x26
add x26, x0, #1968
add x27, x0, #1968
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #960
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #1824
mov v22.d[0], x26
add x26, x0, #1824
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #1872
mov v22.d[0], x26
add x26, x0, #1872
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #1872
mov v22.d[0], x26
add x26, x0, #1872
add x27, x0, #1872
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #912
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #1728
mov v22.d[0], x26
add x26, x0, #1728
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #1776
mov v22.d[0], x26
add x26, x0, #1776
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #1776
mov v22.d[0], x26
add x26, x0, #1776
add x27, x0, #1776
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #864
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #1632
mov v22.d[0], x26
add x26, x0, #1632
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #1680
mov v22.d[0], x26
add x26, x0, #1680
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #1680
mov v22.d[0], x26
add x26, x0, #1680
add x27, x0, #1680
bl vg_p384_plain_add_q3
add x26, x0, #576
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #816
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #0
bl vg_p384_plain_sqr_q3
add x26, x0, #1536
mov v22.d[0], x26
add x26, x0, #1536
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #144
mov v22.d[0], x26
add x26, x0, #576
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #1584
add x27, x0, #144
bl vg_p384_plain_mul_q3
add x26, x0, #1584
mov v22.d[0], x26
add x26, x0, #1584
add x27, x0, #1584
bl vg_p384_plain_add_q3
umov x30, v31.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_p384_plain_sqr_add_q3, %function
vg_p384_plain_sqr_add_q3:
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
lsr x6, x5, #63
extr x5, x5, x4, #63
extr x4, x4, x21, #63
extr x21, x21, x15, #63
extr x15, x15, x14, #63
extr x14, x14, x13, #63
extr x13, x13, x12, #63
extr x12, x12, x11, #63
extr x11, x11, x23, #63
extr x23, x23, x22, #63
lsl x22, x22, #1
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
movz x10, #1, lsl #0
adc x10, x10, x24
lsl x1, x4, #32
extr x2, x5, x4, #32
extr x3, x6, x5, #32
extr x8, x7, x6, #32
adds x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adcs x14, x14, x5
adcs x15, x15, x6
adc x9, x7, x7
subs x11, x11, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x4
adcs x3, x3, x10
adc x8, x8, x7
adds x12, x12, x1
adcs x13, x13, x2
adcs x14, x14, x3
adcs x15, x15, x8
adcs x21, x21, x9
adc x4, x7, x7
lsl x1, x14, #32
extr x2, x15, x14, #32
extr x3, x21, x15, #32
extr x8, x4, x21, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x15
adcs x12, x12, x21
adc x9, x4, x7
subs x17, x17, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x14
adcs x3, x3, x4
adc x8, x8, x7
adds x22, x22, x1
adcs x23, x23, x2
adcs x11, x11, x3
adcs x12, x12, x8
adcs x13, x13, x9
sbc x24, x7, x7
lsr x14, x24, #32
sub x15, x7, x14
lsr x21, x24, #63
subs x17, x17, x15
sbcs x22, x22, x14
sbcs x23, x23, x21
sbcs x11, x11, x7
sbcs x12, x12, x7
sbcs x13, x13, x7
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_p384_plain_mul_add_q3, %function
vg_p384_plain_mul_add_q3:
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
movz x10, #1, lsl #0
add x10, x10, x20
lsl x1, x4, #32
extr x2, x5, x4, #32
extr x3, x6, x5, #32
extr x8, x20, x6, #32
adds x11, x11, x4
adcs x12, x12, x5
adcs x13, x13, x6
adcs x14, x14, x5
adcs x15, x15, x6
adc x9, x20, x7
subs x11, x11, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x4
adcs x3, x3, x10
adc x8, x8, x7
adds x12, x12, x1
adcs x13, x13, x2
adcs x14, x14, x3
adcs x15, x15, x8
adcs x21, x21, x9
adc x4, x7, x7
lsl x1, x14, #32
extr x2, x15, x14, #32
extr x3, x21, x15, #32
extr x8, x4, x21, #32
adds x17, x17, x14
adcs x22, x22, x15
adcs x23, x23, x21
adcs x11, x11, x15
adcs x12, x12, x21
adc x9, x4, x7
subs x17, x17, x1
sbcs x1, x1, x2
sbcs x2, x2, x3
sbcs x3, x3, x8
sbc x8, x8, x7
adds x2, x2, x14
adcs x3, x3, x4
adc x8, x8, x7
adds x22, x22, x1
adcs x23, x23, x2
adcs x11, x11, x3
adcs x12, x12, x8
adcs x13, x13, x9
sbc x24, x7, x7
lsr x14, x24, #32
sub x15, x7, x14
lsr x21, x24, #63
subs x17, x17, x15
sbcs x22, x22, x14
sbcs x23, x23, x21
sbcs x11, x11, x7
sbcs x12, x12, x7
sbcs x13, x13, x7
umov x26, v22.d[0]
stp x17, x22, [x26, #0]
stp x23, x11, [x26, #16]
stp x12, x13, [x26, #32]
ret
.p2align 6
.type vg_inv6_q3, %function
vg_inv6_q3:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
str x19, [x0, #3808]
movz x11, #1, lsl #0
movz x12, #0, lsl #0
movz x1, #1, lsl #0
movz x19, #15, lsl #0
ldr x2, [x0, #3816]
str x2, [x0, #3384]
ldr x2, [x0, #3824]
str x2, [x0, #3392]
ldr x2, [x0, #3832]
str x2, [x0, #3400]
ldr x2, [x0, #3840]
str x2, [x0, #3408]
ldr x2, [x0, #3848]
str x2, [x0, #3416]
ldr x2, [x0, #3856]
str x2, [x0, #3424]
str x12, [x0, #3432]
ldr x2, [x0, #3864]
str x2, [x0, #3448]
ldr x2, [x0, #3872]
str x2, [x0, #3456]
ldr x2, [x0, #3880]
str x2, [x0, #3464]
ldr x2, [x0, #3888]
str x2, [x0, #3472]
ldr x2, [x0, #3896]
str x2, [x0, #3480]
ldr x2, [x0, #3904]
str x2, [x0, #3488]
str x12, [x0, #3496]
str x12, [x0, #3512]
str x12, [x0, #3520]
str x12, [x0, #3528]
str x12, [x0, #3536]
str x12, [x0, #3544]
str x12, [x0, #3552]
str x12, [x0, #3560]
ldr x2, [x0, #3912]
str x2, [x0, #3576]
ldr x2, [x0, #3920]
str x2, [x0, #3584]
ldr x2, [x0, #3928]
str x2, [x0, #3592]
ldr x2, [x0, #3936]
str x2, [x0, #3600]
ldr x2, [x0, #3944]
str x2, [x0, #3608]
ldr x2, [x0, #3952]
str x2, [x0, #3616]
str x12, [x0, #3624]
str x21, [x0, #3640]
str x22, [x0, #3648]
str x23, [x0, #3656]
str x24, [x0, #3664]
str x25, [x0, #3672]
20:
sub x19, x19, #1
movz x11, #1, lsl #0
movz x12, #0, lsl #0
ldr x2, [x0, #3384]
ldr x3, [x0, #3448]
movz x4, #1, lsl #0
movz x5, #0, lsl #0
movz x6, #0, lsl #0
movz x7, #1, lsl #0
mov v31.d[0], x30
bl vg_divsteps59_q3
umov x30, v31.d[0]
add x24, x0, #3376
add x21, x0, #3440
movz x22, #7, lsl #0
mov v31.d[0], x30
bl vg_inv_fg_q3
umov x30, v31.d[0]
str x1, [x0, #3632]
add x21, x0, #3568
add x1, x0, #3816
movz x22, #6, lsl #0
ldr x8, [x0, #3960]
movz x24, #3504, lsl #0
add x0, x0, x24
mov v31.d[0], x30
bl vg_inv_ab_q3
umov x30, v31.d[0]
movz x17, #3552, lsl #0
sub x0, x0, x17
ldr x1, [x0, #3632]
cbnz x19, 20b
ldr x21, [x0, #3640]
ldr x22, [x0, #3648]
ldr x23, [x0, #3656]
ldr x24, [x0, #3664]
ldr x25, [x0, #3672]
movz x12, #0, lsl #0
ldr x3, [x0, #3560]
lsr x9, x3, #63
sub x9, x12, x9
ldr x3, [x0, #3512]
ldr x2, [x0, #3816]
and x2, x2, x9
adds x3, x3, x2
str x3, [x0, #3512]
ldr x3, [x0, #3520]
ldr x2, [x0, #3824]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3520]
ldr x3, [x0, #3528]
ldr x2, [x0, #3832]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3528]
ldr x3, [x0, #3536]
ldr x2, [x0, #3840]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3536]
ldr x3, [x0, #3544]
ldr x2, [x0, #3848]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3544]
ldr x3, [x0, #3552]
ldr x2, [x0, #3856]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3552]
ldr x3, [x0, #3560]
add x2, x12, x12
adcs x3, x3, x2
str x3, [x0, #3560]
ldr x3, [x0, #3512]
ldr x2, [x0, #3816]
subs x3, x3, x2
str x3, [x0, #3512]
ldr x3, [x0, #3520]
ldr x2, [x0, #3824]
sbcs x3, x3, x2
str x3, [x0, #3520]
ldr x3, [x0, #3528]
ldr x2, [x0, #3832]
sbcs x3, x3, x2
str x3, [x0, #3528]
ldr x3, [x0, #3536]
ldr x2, [x0, #3840]
sbcs x3, x3, x2
str x3, [x0, #3536]
ldr x3, [x0, #3544]
ldr x2, [x0, #3848]
sbcs x3, x3, x2
str x3, [x0, #3544]
ldr x3, [x0, #3552]
ldr x2, [x0, #3856]
sbcs x3, x3, x2
str x3, [x0, #3552]
ldr x3, [x0, #3560]
add x2, x12, x12
sbcs x3, x3, x2
str x3, [x0, #3560]
ldr x3, [x0, #3560]
lsr x9, x3, #63
sub x9, x12, x9
ldr x3, [x0, #3512]
ldr x2, [x0, #3816]
and x2, x2, x9
adds x3, x3, x2
str x3, [x0, #3512]
ldr x3, [x0, #3520]
ldr x2, [x0, #3824]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3520]
ldr x3, [x0, #3528]
ldr x2, [x0, #3832]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3528]
ldr x3, [x0, #3536]
ldr x2, [x0, #3840]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3536]
ldr x3, [x0, #3544]
ldr x2, [x0, #3848]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3544]
ldr x3, [x0, #3552]
ldr x2, [x0, #3856]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #3552]
ldr x3, [x0, #3560]
add x2, x12, x12
adcs x3, x3, x2
str x3, [x0, #3560]
str x12, [x0, #3448]
str x12, [x0, #3456]
str x12, [x0, #3464]
str x12, [x0, #3472]
str x12, [x0, #3480]
str x12, [x0, #3488]
movz x7, #0, lsl #0
ldr x8, [x0, #3448]
ldr x9, [x0, #3456]
ldr x10, [x0, #3464]
ldr x11, [x0, #3472]
ldr x12, [x0, #3480]
ldr x13, [x0, #3488]
ldr x2, [x0, #3512]
subs x8, x8, x2
ldr x2, [x0, #3520]
sbcs x9, x9, x2
ldr x2, [x0, #3528]
sbcs x10, x10, x2
ldr x2, [x0, #3536]
sbcs x11, x11, x2
ldr x2, [x0, #3544]
sbcs x12, x12, x2
ldr x2, [x0, #3552]
sbcs x13, x13, x2
sbc x17, x7, x7
ldr x2, [x0, #3816]
and x2, x2, x17
adds x8, x8, x2
ldr x2, [x0, #3824]
and x2, x2, x17
adcs x9, x9, x2
ldr x2, [x0, #3832]
and x2, x2, x17
adcs x10, x10, x2
ldr x2, [x0, #3840]
and x2, x2, x17
adcs x11, x11, x2
ldr x2, [x0, #3848]
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #3856]
and x2, x2, x17
adcs x13, x13, x2
str x8, [x0, #1456]
str x9, [x0, #1464]
str x10, [x0, #1472]
str x11, [x0, #1480]
str x12, [x0, #1488]
str x13, [x0, #1496]
movz x12, #0, lsl #0
ldr x3, [x0, #3432]
lsr x3, x3, #63
sub x3, x12, x3
ldr x1, [x0, #3512]
ldr x2, [x0, #1456]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1456]
ldr x1, [x0, #3520]
ldr x2, [x0, #1464]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1464]
ldr x1, [x0, #3528]
ldr x2, [x0, #1472]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1472]
ldr x1, [x0, #3536]
ldr x2, [x0, #1480]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1480]
ldr x1, [x0, #3544]
ldr x2, [x0, #1488]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1488]
ldr x1, [x0, #3552]
ldr x2, [x0, #1496]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #1496]
ldr x19, [x0, #3808]
ldp x29, x30, [sp], #16
ret
.p2align 6
.type vg_divsteps59_q3, %function
vg_divsteps59_q3:
movz x13, #16384, lsl #16
movk x13, #8192, lsl #32
movk x13, #8192, lsl #48
movz x17, #16384, lsl #0
movz x12, #1, lsl #0
sub x1, x12, x1
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mov x4, x8
mov x5, x11
mov x6, x10
mov x7, x9
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mul x16, x10, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x9, x6, x16
mul x16, x10, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x9, x7, x16
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mul x16, x10, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x9, x6, x16
mul x16, x10, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x9, x7, x16
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x9, x9, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x10, x9, #47
sub x10, x10, x17
ubfx x9, x9, #31, #16
sub x9, x9, x17
mul x16, x9, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x10, x6, x16
mul x16, x9, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x10, x7, x16
movz x12, #1, lsl #0
sub x1, x12, x1
ret
.p2align 6
.type vg_inv_fg_q3, %function
vg_inv_fg_q3:
asr x9, x4, #63
asr x10, x5, #63
asr x11, x6, #63
asr x12, x7, #63
movz x13, #0, lsl #0
movz x14, #0, lsl #0
20:
ldr x2, [x24, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
umulh x16, x4, x2
and x17, x2, x9
sub x16, x16, x17
mul x17, x5, x3
adds x8, x8, x17
umulh x17, x5, x3
adc x16, x16, x17
and x17, x3, x10
sub x16, x16, x17
asr x17, x13, #63
adds x8, x8, x13
adc x13, x16, x17
extr x17, x8, x15, #59
str x17, [x24, #0]
mov x15, x8
mul x8, x6, x2
umulh x16, x6, x2
and x17, x2, x11
sub x16, x16, x17
mul x17, x7, x3
adds x8, x8, x17
umulh x17, x7, x3
adc x16, x16, x17
and x17, x3, x12
sub x16, x16, x17
asr x17, x14, #63
adds x8, x8, x14
adc x14, x16, x17
extr x17, x8, x23, #59
str x17, [x21, #0]
mov x23, x8
add x24, x24, #8
add x21, x21, #8
sub x22, x22, #1
cbnz x22, 20b
asr x17, x15, #59
str x17, [x24, #0]
asr x17, x23, #59
str x17, [x21, #0]
ret
.p2align 6
.type vg_inv_ab_q3, %function
vg_inv_ab_q3:
asr x9, x4, #63
asr x10, x5, #63
asr x11, x6, #63
asr x12, x7, #63
movz x13, #0, lsl #0
movz x14, #0, lsl #0
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x24, x4, x2
madd x24, x5, x3, x24
mul x24, x24, x8
mul x25, x6, x2
madd x25, x7, x3, x25
mul x25, x25, x8
movz x15, #0, lsl #0
movz x23, #0, lsl #0
20:
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
umulh x16, x4, x2
and x17, x2, x9
sub x16, x16, x17
mul x17, x5, x3
adds x8, x8, x17
umulh x17, x5, x3
adc x16, x16, x17
and x17, x3, x10
sub x16, x16, x17
asr x17, x13, #63
adds x8, x8, x13
adc x13, x16, x17
ldr x17, [x1, #0]
mul x16, x24, x17
umulh x17, x24, x17
adds x16, x16, x15
csinc x17, x17, x17, lo
adds x8, x8, x16
csinc x15, x17, x17, lo
str x8, [x0, #0]
mul x8, x6, x2
umulh x16, x6, x2
and x17, x2, x11
sub x16, x16, x17
mul x17, x7, x3
adds x8, x8, x17
umulh x17, x7, x3
adc x16, x16, x17
and x17, x3, x12
sub x16, x16, x17
asr x17, x14, #63
adds x8, x8, x14
adc x14, x16, x17
ldr x17, [x1, #0]
mul x16, x25, x17
umulh x17, x25, x17
adds x16, x16, x23
csinc x17, x17, x17, lo
adds x8, x8, x16
csinc x23, x17, x17, lo
str x8, [x21, #0]
add x0, x0, #8
add x21, x21, #8
add x1, x1, #8
sub x22, x22, #1
cbnz x22, 20b
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
madd x8, x5, x3, x8
add x8, x8, x13
asr x16, x8, #63
adds x8, x8, x15
csinc x16, x16, x16, lo
str x8, [x0, #0]
str x16, [x0, #8]
mul x8, x6, x2
madd x8, x7, x3, x8
add x8, x8, x14
asr x16, x8, #63
adds x8, x8, x23
csinc x16, x16, x16, lo
str x8, [x21, #0]
str x16, [x21, #8]
ret
.p2align 6
.type vg_clear_regs_q3, %function
vg_clear_regs_q3:
movz x1, #0, lsl #0
movz x2, #0, lsl #0
movz x3, #0, lsl #0
movz x4, #0, lsl #0
movz x5, #0, lsl #0
movz x6, #0, lsl #0
movz x7, #0, lsl #0
movz x8, #0, lsl #0
movz x10, #0, lsl #0
movz x11, #0, lsl #0
movz x12, #0, lsl #0
movz x13, #0, lsl #0
movz x14, #0, lsl #0
movz x15, #0, lsl #0
movz x16, #0, lsl #0
movz x17, #0, lsl #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
movi v7.2d, #0
movi v16.2d, #0
movi v17.2d, #0
movi v18.2d, #0
movi v19.2d, #0
movi v20.2d, #0
movi v21.2d, #0
movi v22.2d, #0
movi v23.2d, #0
movi v24.2d, #0
movi v25.2d, #0
movi v26.2d, #0
movi v27.2d, #0
movi v28.2d, #0
movi v29.2d, #0
movi v30.2d, #0
movi v31.2d, #0
tst x1, x1
ret

