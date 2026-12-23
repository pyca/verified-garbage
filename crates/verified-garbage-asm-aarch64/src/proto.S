.text
.p2align 6
.globl vgp_ce10
vgp_ce10:
adrp x9, vgp_tab
add x9, x9, :lo12:vgp_tab
ldr q16, [x9, #0]
ldr q17, [x9, #16]
ldr q18, [x9, #32]
ldr q19, [x9, #48]
ldr q20, [x9, #64]
ldr q21, [x9, #80]
mov x11, #8
77:
ldp q0,q1,[x0],#32
ldp q2,q3,[x0],#32
ldp q4,q5,[x1],#32
ldp q6,q7,[x1],#32
add v0.8h,v0.8h,v4.8h
add v1.8h,v1.8h,v5.8h
add v2.8h,v2.8h,v6.8h
add v3.8h,v3.8h,v7.8h
add v22.8h,v0.8h,v0.8h
add v24.8h,v1.8h,v1.8h
add v26.8h,v2.8h,v2.8h
add v28.8h,v3.8h,v3.8h
add v22.8h,v22.8h,v22.8h
add v24.8h,v24.8h,v24.8h
add v26.8h,v26.8h,v26.8h
add v28.8h,v28.8h,v28.8h
sqdmulh v22.8h,v22.8h,v16.8h
sqdmulh v24.8h,v24.8h,v16.8h
sqdmulh v26.8h,v26.8h,v16.8h
sqdmulh v28.8h,v28.8h,v16.8h
add v22.8h,v22.8h,v18.8h
add v24.8h,v24.8h,v18.8h
add v26.8h,v26.8h,v18.8h
add v28.8h,v28.8h,v18.8h
ushr v22.8h,v22.8h,#3
ushr v24.8h,v24.8h,#3
ushr v26.8h,v26.8h,#3
ushr v28.8h,v28.8h,#3
shl v23.8h,v0.8h,#10
shl v25.8h,v1.8h,#10
shl v27.8h,v2.8h,#10
shl v29.8h,v3.8h,#10
sub v23.8h,v19.8h,v23.8h
sub v25.8h,v19.8h,v25.8h
sub v27.8h,v19.8h,v27.8h
sub v29.8h,v19.8h,v29.8h
mla v23.8h,v22.8h,v17.8h
mla v25.8h,v24.8h,v17.8h
mla v27.8h,v26.8h,v17.8h
mla v29.8h,v28.8h,v17.8h
usra v22.8h,v23.8h,#15
usra v24.8h,v25.8h,#15
usra v26.8h,v27.8h,#15
usra v28.8h,v29.8h,#15
shl v22.8h,v22.8h,#6
shl v24.8h,v24.8h,#6
shl v26.8h,v26.8h,#6
shl v28.8h,v28.8h,#6
trn1 v23.8h,v22.8h,v22.8h
trn1 v25.8h,v24.8h,v24.8h
trn1 v27.8h,v26.8h,v26.8h
trn1 v29.8h,v28.8h,v28.8h
sri v22.4s,v23.4s,#10
sri v24.4s,v25.4s,#10
sri v26.4s,v27.4s,#10
sri v28.4s,v29.4s,#10
trn1 v23.4s,v22.4s,v22.4s
trn1 v25.4s,v24.4s,v24.4s
trn1 v27.4s,v26.4s,v26.4s
trn1 v29.4s,v28.4s,v28.4s
sri v22.2d,v23.2d,#20
sri v24.2d,v25.2d,#20
sri v26.2d,v27.2d,#20
sri v28.2d,v29.2d,#20
mov v23.16b,v24.16b
mov v27.16b,v28.16b
tbl v0.16b,{v22.16b,v23.16b},v20.16b
tbl v1.16b,{v22.16b,v23.16b},v21.16b
tbl v2.16b,{v26.16b,v27.16b},v20.16b
tbl v3.16b,{v26.16b,v27.16b},v21.16b
str q0,[x2]
str q1,[x2,#4]
str q2,[x2,#20]
str q3,[x2,#24]
add x2,x2,#40
sub x11, x11, #1
cbnz x11, 77b
ret
.p2align 6
.globl vgp_ce4
vgp_ce4:
adrp x9, vgp_tab
add x9, x9, :lo12:vgp_tab
ldr q16, [x9, #96]
ldr q17, [x9, #112]
mov x11, #8
77:
ldp q0,q1,[x0],#32
ldp q2,q3,[x0],#32
ldp q4,q5,[x1],#32
ldp q6,q7,[x1],#32
add v0.8h,v0.8h,v4.8h
add v1.8h,v1.8h,v5.8h
add v2.8h,v2.8h,v6.8h
add v3.8h,v3.8h,v7.8h
add v22.8h,v0.8h,v0.8h
add v24.8h,v1.8h,v1.8h
add v26.8h,v2.8h,v2.8h
add v28.8h,v3.8h,v3.8h
sqdmulh v0.8h,v0.8h,v16.8h
sqdmulh v1.8h,v1.8h,v16.8h
sqdmulh v2.8h,v2.8h,v16.8h
sqdmulh v3.8h,v3.8h,v16.8h
add v0.8h,v0.8h,v17.8h
add v1.8h,v1.8h,v17.8h
add v2.8h,v2.8h,v17.8h
add v3.8h,v3.8h,v17.8h
ushr v0.8h,v0.8h,#7
ushr v1.8h,v1.8h,#7
ushr v2.8h,v2.8h,#7
ushr v3.8h,v3.8h,#7
uzp1 v0.16b,v0.16b,v1.16b
uzp1 v2.16b,v2.16b,v3.16b
uzp1 v4.16b,v0.16b,v2.16b
uzp2 v5.16b,v0.16b,v2.16b
sli v4.16b,v5.16b,#4
str q4,[x2],#16
sub x11, x11, #1
cbnz x11, 77b
ret
.p2align 6
.globl vgp_sc1
vgp_sc1:
adrp x9, vgp_tab
add x9, x9, :lo12:vgp_tab
ldr q16, [x9, #96]
ldr q17, [x9, #128]
ldr q18, [x9, #16]
ldr q19, [x9, #144]
mov x11, #8
77:
ldp q0,q1,[x0],#32
ldp q2,q3,[x0],#32
ldp q4,q5,[x1],#32
ldp q6,q7,[x1],#32
add v0.8h,v0.8h,v18.8h
add v1.8h,v1.8h,v18.8h
add v2.8h,v2.8h,v18.8h
add v3.8h,v3.8h,v18.8h
sub v0.8h,v0.8h,v4.8h
sub v1.8h,v1.8h,v5.8h
sub v2.8h,v2.8h,v6.8h
sub v3.8h,v3.8h,v7.8h
sqdmulh v0.8h,v0.8h,v16.8h
sqdmulh v1.8h,v1.8h,v16.8h
sqdmulh v2.8h,v2.8h,v16.8h
sqdmulh v3.8h,v3.8h,v16.8h
add v0.8h,v0.8h,v17.8h
add v1.8h,v1.8h,v17.8h
add v2.8h,v2.8h,v17.8h
add v3.8h,v3.8h,v17.8h
ushr v0.8h,v0.8h,#10
ushr v1.8h,v1.8h,#10
ushr v2.8h,v2.8h,#10
ushr v3.8h,v3.8h,#10
uzp1 v0.16b,v0.16b,v1.16b
uzp1 v1.16b,v2.16b,v3.16b
shl v0.16b,v0.16b,#7
trn1 v4.16b,v0.16b,v0.16b
sri v0.8h,v4.8h,#1
trn1 v4.8h,v0.8h,v0.8h
sri v0.4s,v4.4s,#2
trn1 v4.4s,v0.4s,v0.4s
sri v0.2d,v4.2d,#4
shl v1.16b,v1.16b,#7
trn1 v4.16b,v1.16b,v1.16b
sri v1.8h,v4.8h,#1
trn1 v4.8h,v1.8h,v1.8h
sri v1.4s,v4.4s,#2
trn1 v4.4s,v1.4s,v1.4s
sri v1.2d,v4.2d,#4
tbl v0.16b,{v0.16b,v1.16b},v19.16b
str s0,[x2],#4
sub x11, x11, #1
cbnz x11, 77b
ret
.p2align 6
.globl vgp_dd10
vgp_dd10:
adrp x9, vgp_tab
add x9, x9, :lo12:vgp_tab
ldr q16, [x9, #192]
ldr q17, [x9, #208]
ldr q18, [x9, #16]
ldr q20, [x9, #160]
ldr q21, [x9, #176]
mov x11, #8
77:
ldr q4,[x0]
ldr q5,[x0,#4]
ldr q6,[x0,#20]
ldr q7,[x0,#24]
add x0,x0,#40
tbl v0.16b,{v4.16b},v20.16b
tbl v1.16b,{v5.16b},v21.16b
tbl v2.16b,{v6.16b},v20.16b
tbl v3.16b,{v7.16b},v21.16b
mul v0.8h,v0.8h,v16.8h
mul v1.8h,v1.8h,v16.8h
mul v2.8h,v2.8h,v16.8h
mul v3.8h,v3.8h,v16.8h
ushr v0.8h,v0.8h,#1
ushr v1.8h,v1.8h,#1
ushr v2.8h,v2.8h,#1
ushr v3.8h,v3.8h,#1
and v0.16b,v0.16b,v17.16b
and v1.16b,v1.16b,v17.16b
and v2.16b,v2.16b,v17.16b
and v3.16b,v3.16b,v17.16b
sqrdmulh v0.8h,v0.8h,v18.8h
sqrdmulh v1.8h,v1.8h,v18.8h
sqrdmulh v2.8h,v2.8h,v18.8h
sqrdmulh v3.8h,v3.8h,v18.8h
stp q0,q1,[x1],#32
stp q2,q3,[x1],#32
sub x11, x11, #1
cbnz x11, 77b
ret
.p2align 6
.globl vgp_dd4
vgp_dd4:
adrp x9, vgp_tab
add x9, x9, :lo12:vgp_tab
ldr q16, [x9, #288]
ldr q17, [x9, #304]
ldr q18, [x9, #16]
ldr q20, [x9, #224]
ldr q21, [x9, #240]
ldr q22, [x9, #256]
ldr q23, [x9, #272]
mov x11, #8
77:
ldr q4,[x0],#16
tbl v0.16b,{v4.16b},v20.16b
tbl v1.16b,{v4.16b},v21.16b
tbl v2.16b,{v4.16b},v22.16b
tbl v3.16b,{v4.16b},v23.16b
mul v0.8h,v0.8h,v16.8h
mul v1.8h,v1.8h,v16.8h
mul v2.8h,v2.8h,v16.8h
mul v3.8h,v3.8h,v16.8h
ushr v0.8h,v0.8h,#1
ushr v1.8h,v1.8h,#1
ushr v2.8h,v2.8h,#1
ushr v3.8h,v3.8h,#1
and v0.16b,v0.16b,v17.16b
and v1.16b,v1.16b,v17.16b
and v2.16b,v2.16b,v17.16b
and v3.16b,v3.16b,v17.16b
sqrdmulh v0.8h,v0.8h,v18.8h
sqrdmulh v1.8h,v1.8h,v18.8h
sqrdmulh v2.8h,v2.8h,v18.8h
sqrdmulh v3.8h,v3.8h,v18.8h
stp q0,q1,[x1],#32
stp q2,q3,[x1],#32
sub x11, x11, #1
cbnz x11, 77b
ret
.p2align 6
.globl vgp_dd1
vgp_dd1:
adrp x9, vgp_tab
add x9, x9, :lo12:vgp_tab
ldr q16, [x9, #384]
ldr q17, [x9, #400]
ldr q18, [x9, #16]
ldr q20, [x9, #320]
ldr q21, [x9, #336]
ldr q22, [x9, #352]
ldr q23, [x9, #368]
mov x11, #8
77:
ldr s4,[x0],#4
tbl v0.16b,{v4.16b},v20.16b
tbl v1.16b,{v4.16b},v21.16b
tbl v2.16b,{v4.16b},v22.16b
tbl v3.16b,{v4.16b},v23.16b
mul v0.8h,v0.8h,v16.8h
mul v1.8h,v1.8h,v16.8h
mul v2.8h,v2.8h,v16.8h
mul v3.8h,v3.8h,v16.8h
ushr v0.8h,v0.8h,#1
ushr v1.8h,v1.8h,#1
ushr v2.8h,v2.8h,#1
ushr v3.8h,v3.8h,#1
and v0.16b,v0.16b,v17.16b
and v1.16b,v1.16b,v17.16b
and v2.16b,v2.16b,v17.16b
and v3.16b,v3.16b,v17.16b
sqrdmulh v0.8h,v0.8h,v18.8h
sqrdmulh v1.8h,v1.8h,v18.8h
sqrdmulh v2.8h,v2.8h,v18.8h
sqrdmulh v3.8h,v3.8h,v18.8h
stp q0,q1,[x1],#32
stp q2,q3,[x1],#32
sub x11, x11, #1
cbnz x11, 77b
ret
.p2align 6
.globl vgp_dec12
vgp_dec12:
adrp x9, vgp_tab
add x9, x9, :lo12:vgp_tab
ldr q16, [x9, #416]
ldr q17, [x9, #16]
ldr q20, [x9, #432]
ldr q21, [x9, #448]
mov x11, #8
77:
ldr q4,[x0]
ldr q5,[x0,#8]
ldr q6,[x0,#24]
ldr q7,[x0,#32]
add x0,x0,#48
tbl v0.16b,{v4.16b},v20.16b
tbl v1.16b,{v5.16b},v21.16b
tbl v2.16b,{v6.16b},v20.16b
tbl v3.16b,{v7.16b},v21.16b
ushr v22.8h,v0.8h,#4
ushr v23.8h,v1.8h,#4
ushr v24.8h,v2.8h,#4
ushr v25.8h,v3.8h,#4
bit v22.16b,v0.16b,v16.16b
bit v23.16b,v1.16b,v16.16b
bit v24.16b,v2.16b,v16.16b
bit v25.16b,v3.16b,v16.16b
cmhs v0.8h,v22.8h,v17.8h
cmhs v1.8h,v23.8h,v17.8h
cmhs v2.8h,v24.8h,v17.8h
cmhs v3.8h,v25.8h,v17.8h
and v0.16b,v0.16b,v17.16b
and v1.16b,v1.16b,v17.16b
and v2.16b,v2.16b,v17.16b
and v3.16b,v3.16b,v17.16b
sub v0.8h,v22.8h,v0.8h
sub v1.8h,v23.8h,v1.8h
sub v2.8h,v24.8h,v2.8h
sub v3.8h,v25.8h,v3.8h
stp q0,q1,[x1],#32
stp q2,q3,[x1],#32
sub x11, x11, #1
cbnz x11, 77b
ret
.p2align 6
.globl vgp_enc12
vgp_enc12:
adrp x9, vgp_tab
add x9, x9, :lo12:vgp_tab
ldr q20, [x9, #464]
ldr q21, [x9, #480]
mov x11, #8
77:
ldp q0,q1,[x0],#32
ldp q2,q3,[x0],#32
ushr v4.4s,v0.4s,#16
ushr v5.4s,v1.4s,#16
ushr v6.4s,v2.4s,#16
ushr v7.4s,v3.4s,#16
sli v0.4s,v4.4s,#12
sli v1.4s,v5.4s,#12
sli v2.4s,v6.4s,#12
sli v3.4s,v7.4s,#12
tbl v4.16b,{v0.16b,v1.16b},v20.16b
tbl v5.16b,{v0.16b,v1.16b},v21.16b
tbl v6.16b,{v2.16b,v3.16b},v20.16b
tbl v7.16b,{v2.16b,v3.16b},v21.16b
str q4,[x1]
str q5,[x1,#8]
str q6,[x1,#24]
str q7,[x1,#32]
add x1,x1,#48
sub x11, x11, #1
cbnz x11, 77b
ret
.p2align 6
.globl vgp_cbd2
vgp_cbd2:
adrp x9, vgp_tab
add x9, x9, :lo12:vgp_tab
ldr q16, [x9, #496]
ldr q17, [x9, #512]
ldr q18, [x9, #528]
mov x11, #8
77:
ldr q0,[x0],#16
ushr v1.16b,v0.16b,#4
and v0.16b,v0.16b,v18.16b
tbl v2.16b,{v16.16b},v0.16b
tbl v3.16b,{v17.16b},v0.16b
tbl v4.16b,{v16.16b},v1.16b
tbl v5.16b,{v17.16b},v1.16b
zip1 v6.16b,v2.16b,v3.16b
zip2 v7.16b,v2.16b,v3.16b
zip1 v0.16b,v4.16b,v5.16b
zip2 v1.16b,v4.16b,v5.16b
zip1 v2.8h,v6.8h,v0.8h
zip2 v3.8h,v6.8h,v0.8h
zip1 v4.8h,v7.8h,v1.8h
zip2 v5.8h,v7.8h,v1.8h
stp q2,q3,[x1],#32
stp q4,q5,[x1],#32
sub x11, x11, #1
cbnz x11, 77b
ret
.section .rodata.vgp,"a"
.p2align 6
vgp_tab:
.byte 190,78,190,78,190,78,190,78,190,78,190,78,190,78,190,78
.byte 1,13,1,13,1,13,1,13,1,13,1,13,1,13,1,13
.byte 4,0,4,0,4,0,4,0,4,0,4,0,4,0,4,0
.byte 128,6,128,6,128,6,128,6,128,6,128,6,128,6,128,6
.byte 3,4,5,6,7,11,12,13,14,15,19,20,21,22,23,27
.byte 7,11,12,13,14,15,19,20,21,22,23,27,28,29,30,31
.byte 191,78,191,78,191,78,191,78,191,78,191,78,191,78,191,78
.byte 64,0,64,0,64,0,64,0,64,0,64,0,64,0,64,0
.byte 0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2
.byte 7,15,23,31,0,0,0,0,0,0,0,0,0,0,0,0
.byte 0,1,1,2,2,3,3,4,5,6,6,7,7,8,8,9
.byte 6,7,7,8,8,9,9,10,11,12,12,13,13,14,14,15
.byte 64,0,16,0,4,0,1,0,64,0,16,0,4,0,1,0
.byte 224,127,224,127,224,127,224,127,224,127,224,127,224,127,224,127
.byte 255,0,255,0,255,1,255,1,255,2,255,2,255,3,255,3
.byte 255,4,255,4,255,5,255,5,255,6,255,6,255,7,255,7
.byte 255,8,255,8,255,9,255,9,255,10,255,10,255,11,255,11
.byte 255,12,255,12,255,13,255,13,255,14,255,14,255,15,255,15
.byte 16,0,1,0,16,0,1,0,16,0,1,0,16,0,1,0
.byte 0,120,0,120,0,120,0,120,0,120,0,120,0,120,0,120
.byte 255,0,255,0,255,0,255,0,255,0,255,0,255,0,255,0
.byte 255,1,255,1,255,1,255,1,255,1,255,1,255,1,255,1
.byte 255,2,255,2,255,2,255,2,255,2,255,2,255,2,255,2
.byte 255,3,255,3,255,3,255,3,255,3,255,3,255,3,255,3
.byte 128,0,64,0,32,0,16,0,8,0,4,0,2,0,1,0
.byte 0,64,0,64,0,64,0,64,0,64,0,64,0,64,0,64
.byte 255,15,0,0,255,15,0,0,255,15,0,0,255,15,0,0
.byte 0,1,1,2,3,4,4,5,6,7,7,8,9,10,10,11
.byte 4,5,5,6,7,8,8,9,10,11,11,12,13,14,14,15
.byte 0,1,2,4,5,6,8,9,10,12,13,14,16,17,18,20
.byte 10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30
.byte 0,1,1,2,0,0,0,1,0,0,0,1,255,0,0,0
.byte 0,0,0,0,13,0,0,0,13,0,0,0,12,13,13,0
.byte 15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15
.text
