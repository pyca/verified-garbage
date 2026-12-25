mldsa_p5:
mov x13, x1
mov x14, x2
movz w10, #8193
movk w10, #896, lsl #16
dup v30.4s, w10
movz w9, #57345
movk w9, #127, lsl #16
dup v31.4s, w9
movz x11, #16
20:
ldr q24, [x13, #0]
ldr q26, [x14, #0]
smull v20.2d, v24.2s, v26.2s
smull2 v16.2d, v24.4s, v26.4s
ldr q24, [x13, #1024]
ldr q26, [x14, #1024]
smlal v20.2d, v24.2s, v26.2s
smlal2 v16.2d, v24.4s, v26.4s
ldr q24, [x13, #2048]
ldr q26, [x14, #2048]
smlal v20.2d, v24.2s, v26.2s
smlal2 v16.2d, v24.4s, v26.4s
ldr q24, [x13, #3072]
ldr q26, [x14, #3072]
smlal v20.2d, v24.2s, v26.2s
smlal2 v16.2d, v24.4s, v26.4s
ldr q24, [x13, #4096]
ldr q26, [x14, #4096]
smlal v20.2d, v24.2s, v26.2s
smlal2 v16.2d, v24.4s, v26.4s
uzp1 v0.4s, v20.4s, v16.4s
uzp2 v16.4s, v20.4s, v16.4s
mul v0.4s, v0.4s, v30.4s
sqdmulh v0.4s, v0.4s, v31.4s
sshr v0.4s, v0.4s, #1
sub v16.4s, v16.4s, v0.4s
str q16, [x0, #0]
ldr q25, [x13, #16]
ldr q27, [x14, #16]
smull v21.2d, v25.2s, v27.2s
smull2 v17.2d, v25.4s, v27.4s
ldr q25, [x13, #1040]
ldr q27, [x14, #1040]
smlal v21.2d, v25.2s, v27.2s
smlal2 v17.2d, v25.4s, v27.4s
ldr q25, [x13, #2064]
ldr q27, [x14, #2064]
smlal v21.2d, v25.2s, v27.2s
smlal2 v17.2d, v25.4s, v27.4s
ldr q25, [x13, #3088]
ldr q27, [x14, #3088]
smlal v21.2d, v25.2s, v27.2s
smlal2 v17.2d, v25.4s, v27.4s
ldr q25, [x13, #4112]
ldr q27, [x14, #4112]
smlal v21.2d, v25.2s, v27.2s
smlal2 v17.2d, v25.4s, v27.4s
uzp1 v1.4s, v21.4s, v17.4s
uzp2 v17.4s, v21.4s, v17.4s
mul v1.4s, v1.4s, v30.4s
sqdmulh v1.4s, v1.4s, v31.4s
sshr v1.4s, v1.4s, #1
sub v17.4s, v17.4s, v1.4s
str q17, [x0, #16]
ldr q24, [x13, #32]
ldr q26, [x14, #32]
smull v22.2d, v24.2s, v26.2s
smull2 v18.2d, v24.4s, v26.4s
ldr q24, [x13, #1056]
ldr q26, [x14, #1056]
smlal v22.2d, v24.2s, v26.2s
smlal2 v18.2d, v24.4s, v26.4s
ldr q24, [x13, #2080]
ldr q26, [x14, #2080]
smlal v22.2d, v24.2s, v26.2s
smlal2 v18.2d, v24.4s, v26.4s
ldr q24, [x13, #3104]
ldr q26, [x14, #3104]
smlal v22.2d, v24.2s, v26.2s
smlal2 v18.2d, v24.4s, v26.4s
ldr q24, [x13, #4128]
ldr q26, [x14, #4128]
smlal v22.2d, v24.2s, v26.2s
smlal2 v18.2d, v24.4s, v26.4s
uzp1 v2.4s, v22.4s, v18.4s
uzp2 v18.4s, v22.4s, v18.4s
mul v2.4s, v2.4s, v30.4s
sqdmulh v2.4s, v2.4s, v31.4s
sshr v2.4s, v2.4s, #1
sub v18.4s, v18.4s, v2.4s
str q18, [x0, #32]
ldr q25, [x13, #48]
ldr q27, [x14, #48]
smull v23.2d, v25.2s, v27.2s
smull2 v19.2d, v25.4s, v27.4s
ldr q25, [x13, #1072]
ldr q27, [x14, #1072]
smlal v23.2d, v25.2s, v27.2s
smlal2 v19.2d, v25.4s, v27.4s
ldr q25, [x13, #2096]
ldr q27, [x14, #2096]
smlal v23.2d, v25.2s, v27.2s
smlal2 v19.2d, v25.4s, v27.4s
ldr q25, [x13, #3120]
ldr q27, [x14, #3120]
smlal v23.2d, v25.2s, v27.2s
smlal2 v19.2d, v25.4s, v27.4s
ldr q25, [x13, #4144]
ldr q27, [x14, #4144]
smlal v23.2d, v25.2s, v27.2s
smlal2 v19.2d, v25.4s, v27.4s
uzp1 v3.4s, v23.4s, v19.4s
uzp2 v19.4s, v23.4s, v19.4s
mul v3.4s, v3.4s, v30.4s
sqdmulh v3.4s, v3.4s, v31.4s
sshr v3.4s, v3.4s, #1
sub v19.4s, v19.4s, v3.4s
str q19, [x0, #48]
add x13, x13, #64
add x14, x14, #64
add x0, x0, #64
sub x11, x11, #1
cbnz x11, 20b
ret
