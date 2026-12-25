mldsa_i2:
adrp x1, {VG_MLDSA_INV_FOLDED}
add x1, x1, {VG_MLDSA_INV_FOLDED}
movz w9, #57345, lsl #0
movk w9, #127, lsl #16
dup v31.4s, w9
add x0, x0, #1024
add x1, x1, #3840
sub x0, x0, #1024
add x2, x0, #0
movz x12, #8, lsl #0
ldr q27, [x1, #0]
ldr q28, [x1, #32]
dup v17.4s, v27.s[0]
dup v18.4s, v28.s[0]
dup v19.4s, v27.s[1]
dup v20.4s, v28.s[1]
dup v21.4s, v27.s[2]
dup v22.4s, v28.s[2]
dup v23.4s, v27.s[3]
dup v24.4s, v28.s[3]
ldr q27, [x1, #16]
ldr q28, [x1, #48]
dup v25.4s, v27.s[0]
dup v26.4s, v28.s[0]
trn2 v29.4s, v27.4s, v28.4s
movz w9, #16382, lsl #0
movk w9, #0, lsl #16
dup v30.4s, w9
movz w9, #3587, lsl #0
movk w9, #64, lsl #16
mov v30.s[1], w9
movz w9, #24764, lsl #0
movk w9, #123, lsl #16
mov v30.s[2], w9
movz w9, #39663, lsl #0
movk w9, #31615, lsl #16
mov v30.s[3], w9
21:
ldr q1, [x2, #128]
ldr q4, [x2, #512]
ldr q3, [x2, #384]
ldr q5, [x2, #640]
ldr q0, [x2, #0]
sub v16.4s, v0.4s, v1.4s
add v0.4s, v0.4s, v1.4s
sqdmulh v1.4s, v16.4s, v18.4s
mul v16.4s, v16.4s, v17.4s
ldr q6, [x2, #768]
dup v27.4s, v29.s[0]
mls v16.4s, v1.4s, v31.4s
ldr q2, [x2, #256]
sub v1.4s, v2.4s, v3.4s
add v2.4s, v2.4s, v3.4s
sqdmulh v3.4s, v1.4s, v20.4s
mul v1.4s, v1.4s, v19.4s
mls v1.4s, v3.4s, v31.4s
sub v3.4s, v4.4s, v5.4s
add v4.4s, v4.4s, v5.4s
ldr q7, [x2, #896]
sqdmulh v5.4s, v3.4s, v22.4s
mul v3.4s, v3.4s, v21.4s
mls v3.4s, v5.4s, v31.4s
sub v5.4s, v6.4s, v7.4s
add v6.4s, v6.4s, v7.4s
sqdmulh v7.4s, v5.4s, v24.4s
mul v5.4s, v5.4s, v23.4s
mls v5.4s, v7.4s, v31.4s
sub v7.4s, v0.4s, v2.4s
add v0.4s, v0.4s, v2.4s
sqdmulh v2.4s, v7.4s, v26.4s
mul v7.4s, v7.4s, v25.4s
mls v7.4s, v2.4s, v31.4s
sub v2.4s, v16.4s, v1.4s
add v16.4s, v16.4s, v1.4s
sqdmulh v1.4s, v2.4s, v26.4s
mul v2.4s, v2.4s, v25.4s
mls v2.4s, v1.4s, v31.4s
sub v1.4s, v4.4s, v6.4s
add v4.4s, v4.4s, v6.4s
dup v28.4s, v29.s[1]
sqdmulh v6.4s, v1.4s, v28.4s
mul v1.4s, v1.4s, v27.4s
mls v1.4s, v6.4s, v31.4s
sub v6.4s, v3.4s, v5.4s
add v3.4s, v3.4s, v5.4s
sqdmulh v5.4s, v6.4s, v28.4s
mul v6.4s, v6.4s, v27.4s
mls v6.4s, v5.4s, v31.4s
sub v5.4s, v0.4s, v4.4s
add v0.4s, v0.4s, v4.4s
dup v28.4s, v30.s[3]
sqdmulh v4.4s, v5.4s, v28.4s
dup v27.4s, v30.s[2]
mul v5.4s, v5.4s, v27.4s
mls v5.4s, v4.4s, v31.4s
sub v4.4s, v16.4s, v3.4s
add v16.4s, v16.4s, v3.4s
sqdmulh v3.4s, v4.4s, v28.4s
mul v4.4s, v4.4s, v27.4s
mls v4.4s, v3.4s, v31.4s
sub v3.4s, v7.4s, v1.4s
add v7.4s, v7.4s, v1.4s
sqdmulh v1.4s, v3.4s, v28.4s
mul v3.4s, v3.4s, v27.4s
mls v3.4s, v1.4s, v31.4s
sub v1.4s, v2.4s, v6.4s
add v2.4s, v2.4s, v6.4s
sqdmulh v6.4s, v1.4s, v28.4s
dup v28.4s, v30.s[1]
mul v1.4s, v1.4s, v27.4s
dup v27.4s, v30.s[0]
mls v1.4s, v6.4s, v31.4s
sqdmulh v6.4s, v0.4s, v28.4s
mul v0.4s, v0.4s, v27.4s
mls v0.4s, v6.4s, v31.4s
sqdmulh v6.4s, v16.4s, v28.4s
mul v16.4s, v16.4s, v27.4s
mls v16.4s, v6.4s, v31.4s
sqdmulh v6.4s, v7.4s, v28.4s
mul v7.4s, v7.4s, v27.4s
mls v7.4s, v6.4s, v31.4s
sqdmulh v6.4s, v2.4s, v28.4s
mul v2.4s, v2.4s, v27.4s
mls v2.4s, v6.4s, v31.4s
add v6.4s, v0.4s, v31.4s
umin v0.4s, v0.4s, v6.4s
sub v6.4s, v0.4s, v31.4s
umin v0.4s, v0.4s, v6.4s
add v6.4s, v16.4s, v31.4s
umin v16.4s, v16.4s, v6.4s
sub v6.4s, v16.4s, v31.4s
umin v16.4s, v16.4s, v6.4s
add v6.4s, v7.4s, v31.4s
umin v7.4s, v7.4s, v6.4s
sub v6.4s, v7.4s, v31.4s
str q0, [x2, #0]
str q16, [x2, #128]
umin v7.4s, v7.4s, v6.4s
add v6.4s, v2.4s, v31.4s
umin v2.4s, v2.4s, v6.4s
sub v6.4s, v2.4s, v31.4s
umin v2.4s, v2.4s, v6.4s
add v6.4s, v5.4s, v31.4s
umin v5.4s, v5.4s, v6.4s
sub v6.4s, v5.4s, v31.4s
umin v5.4s, v5.4s, v6.4s
add v6.4s, v4.4s, v31.4s
umin v4.4s, v4.4s, v6.4s
str q2, [x2, #384]
sub v6.4s, v4.4s, v31.4s
umin v4.4s, v4.4s, v6.4s
str q7, [x2, #256]
add v6.4s, v3.4s, v31.4s
str q4, [x2, #640]
umin v3.4s, v3.4s, v6.4s
sub v6.4s, v3.4s, v31.4s
umin v3.4s, v3.4s, v6.4s
add v6.4s, v1.4s, v31.4s
umin v1.4s, v1.4s, v6.4s
str q3, [x2, #768]
sub v6.4s, v1.4s, v31.4s
umin v1.4s, v1.4s, v6.4s
str q1, [x2, #896]
str q5, [x2, #512]
add x2, x2, #16
sub x12, x12, #1
cbnz x12, 21b
ret
.p2align 6
