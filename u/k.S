#ifdef __APPLE__
#define SY(x) _##x
#else
#define SY(x) x
#endif
.text
.globl SY(mulp)
.p2align 4
SY(mulp):
stp d8,d9,[sp,#-64]!
stp d10,d11,[sp,#16]
stp d12,d13,[sp,#32]
stp d14,d15,[sp,#48]
sub x3,sp,#32
ldp q0,q1,[x1,#0]
ldp q2,q3,[x1,#32]
ldp q4,q5,[x1,#64]
ldp q6,q7,[x1,#96]
ldr q8,[x1,#128]
ldp q9,q10,[x2,#0]
ldp q11,q12,[x2,#32]
ldp q13,q14,[x2,#64]
ldp q15,q16,[x2,#96]
ldr q17,[x2,#128]
ext v18.16b,v9.16b,v9.16b,#8
ext v19.16b,v10.16b,v10.16b,#8
ext v20.16b,v11.16b,v11.16b,#8
ext v21.16b,v12.16b,v12.16b,#8
ext v22.16b,v13.16b,v13.16b,#8
ext v23.16b,v14.16b,v14.16b,#8
ext v24.16b,v15.16b,v15.16b,#8
ext v25.16b,v16.16b,v16.16b,#8
ext v26.16b,v17.16b,v17.16b,#8
smull2 v31.2d, v0.4s, v17.4s
smull v29.2d, v0.2s, v9.2s
smlal v31.2d, v1.2s, v17.2s
smlal2 v31.2d, v1.4s, v16.4s
smlal v31.2d, v2.2s, v16.2s
smlal2 v31.2d, v2.4s, v15.4s
smlal v31.2d, v3.2s, v15.2s
smlal2 v31.2d, v3.4s, v14.4s
smlal v31.2d, v4.2s, v14.2s
smlal2 v31.2d, v4.4s, v13.4s
smlal v31.2d, v5.2s, v13.2s
smlal2 v31.2d, v5.4s, v12.4s
smlal v31.2d, v6.2s, v12.2s
smlal2 v31.2d, v6.4s, v11.4s
smlal v31.2d, v7.2s, v11.2s
smlal2 v31.2d, v7.4s, v10.4s
smlal v31.2d, v8.2s, v10.2s
smlal2 v31.2d, v8.4s, v9.4s
add v31.2d,v31.2d,v31.2d
add v29.2d,v29.2d,v31.2d
smull v31.2d, v5.2s, v26.2s
smull v30.2d, v0.2s, v22.2s
smlal2 v31.2d, v5.4s, v26.4s
smlal2 v30.2d, v0.4s, v22.4s
smlal v31.2d, v6.2s, v25.2s
smlal v30.2d, v1.2s, v21.2s
smlal2 v31.2d, v6.4s, v25.4s
smlal2 v30.2d, v1.4s, v21.4s
smlal v31.2d, v7.2s, v24.2s
smlal v30.2d, v2.2s, v20.2s
smlal2 v31.2d, v7.4s, v24.4s
smlal2 v30.2d, v2.4s, v20.4s
smlal v31.2d, v8.2s, v23.2s
smlal v30.2d, v3.2s, v19.2s
smlal2 v31.2d, v8.4s, v23.4s
smlal2 v30.2d, v3.4s, v19.4s
smlal v30.2d, v4.2s, v18.2s
smlal2 v30.2d, v4.4s, v18.4s
add v31.2d,v31.2d,v31.2d
add v30.2d,v30.2d,v31.2d
str q30,[x3]
smull v31.2d, v1.2s, v26.2s
smull v27.2d, v0.2s, v18.2s
smlal2 v31.2d, v1.4s, v26.4s
smlal2 v27.2d, v0.4s, v18.4s
smlal v31.2d, v2.2s, v25.2s
smlal2 v31.2d, v2.4s, v25.4s
smlal v31.2d, v3.2s, v24.2s
smlal2 v31.2d, v3.4s, v24.4s
smlal v31.2d, v4.2s, v23.2s
smlal2 v31.2d, v4.4s, v23.4s
smlal v31.2d, v5.2s, v22.2s
smlal2 v31.2d, v5.4s, v22.4s
smlal v31.2d, v6.2s, v21.2s
smlal2 v31.2d, v6.4s, v21.4s
smlal v31.2d, v7.2s, v20.2s
smlal2 v31.2d, v7.4s, v20.4s
smlal v31.2d, v8.2s, v19.2s
smlal2 v31.2d, v8.4s, v19.4s
add v31.2d,v31.2d,v31.2d
add v27.2d,v27.2d,v31.2d
srsra v27.2d,v29.2d,#29
uzp1 v29.4s,v29.4s,v27.4s
shl v29.4s,v29.4s,#3
sshr v29.4s,v29.4s,#3
str q29,[x0,#0]
smull2 v31.2d, v5.4s, v17.4s
smull v28.2d, v0.2s, v14.2s
smlal v31.2d, v6.2s, v17.2s
smlal2 v28.2d, v0.4s, v13.4s
smlal2 v31.2d, v6.4s, v16.4s
smlal v28.2d, v1.2s, v13.2s
smlal v31.2d, v7.2s, v16.2s
smlal2 v28.2d, v1.4s, v12.4s
smlal2 v31.2d, v7.4s, v15.4s
smlal v28.2d, v2.2s, v12.2s
smlal v31.2d, v8.2s, v15.2s
smlal2 v28.2d, v2.4s, v11.4s
smlal2 v31.2d, v8.4s, v14.4s
smlal v28.2d, v3.2s, v11.2s
smlal2 v28.2d, v3.4s, v10.4s
smlal v28.2d, v4.2s, v10.2s
smlal2 v28.2d, v4.4s, v9.4s
smlal v28.2d, v5.2s, v9.2s
add v31.2d,v31.2d,v31.2d
add v28.2d,v28.2d,v31.2d
srsra v28.2d,v30.2d,#29
smull2 v31.2d, v1.4s, v17.4s
smull v29.2d, v0.2s, v10.2s
smlal v31.2d, v2.2s, v17.2s
smlal2 v29.2d, v0.4s, v9.4s
smlal2 v31.2d, v2.4s, v16.4s
smlal v29.2d, v1.2s, v9.2s
smlal v31.2d, v3.2s, v16.2s
smlal2 v31.2d, v3.4s, v15.4s
smlal v31.2d, v4.2s, v15.2s
smlal2 v31.2d, v4.4s, v14.4s
smlal v31.2d, v5.2s, v14.2s
smlal2 v31.2d, v5.4s, v13.4s
smlal v31.2d, v6.2s, v13.2s
smlal2 v31.2d, v6.4s, v12.4s
smlal v31.2d, v7.2s, v12.2s
smlal2 v31.2d, v7.4s, v11.4s
smlal v31.2d, v8.2s, v11.2s
smlal2 v31.2d, v8.4s, v10.4s
add v31.2d,v31.2d,v31.2d
add v29.2d,v29.2d,v31.2d
srsra v29.2d,v27.2d,#29
smull v31.2d, v6.2s, v26.2s
smull v30.2d, v0.2s, v23.2s
smlal2 v31.2d, v6.4s, v26.4s
smlal2 v30.2d, v0.4s, v23.4s
smlal v31.2d, v7.2s, v25.2s
smlal v30.2d, v1.2s, v22.2s
smlal2 v31.2d, v7.4s, v25.4s
smlal2 v30.2d, v1.4s, v22.4s
smlal v31.2d, v8.2s, v24.2s
smlal v30.2d, v2.2s, v21.2s
smlal2 v31.2d, v8.4s, v24.4s
smlal2 v30.2d, v2.4s, v21.4s
smlal v30.2d, v3.2s, v20.2s
smlal2 v30.2d, v3.4s, v20.4s
smlal v30.2d, v4.2s, v19.2s
smlal2 v30.2d, v4.4s, v19.4s
smlal v30.2d, v5.2s, v18.2s
smlal2 v30.2d, v5.4s, v18.4s
add v31.2d,v31.2d,v31.2d
add v30.2d,v30.2d,v31.2d
srsra v30.2d,v28.2d,#29
uzp1 v28.4s,v28.4s,v30.4s
shl v28.4s,v28.4s,#3
sshr v28.4s,v28.4s,#3
str q28,[x0,#80]
smull v31.2d, v2.2s, v26.2s
smull v27.2d, v0.2s, v19.2s
smlal2 v31.2d, v2.4s, v26.4s
smlal2 v27.2d, v0.4s, v19.4s
smlal v31.2d, v3.2s, v25.2s
smlal v27.2d, v1.2s, v18.2s
smlal2 v31.2d, v3.4s, v25.4s
smlal2 v27.2d, v1.4s, v18.4s
smlal v31.2d, v4.2s, v24.2s
smlal2 v31.2d, v4.4s, v24.4s
smlal v31.2d, v5.2s, v23.2s
smlal2 v31.2d, v5.4s, v23.4s
smlal v31.2d, v6.2s, v22.2s
smlal2 v31.2d, v6.4s, v22.4s
smlal v31.2d, v7.2s, v21.2s
smlal2 v31.2d, v7.4s, v21.4s
smlal v31.2d, v8.2s, v20.2s
smlal2 v31.2d, v8.4s, v20.4s
add v31.2d,v31.2d,v31.2d
add v27.2d,v27.2d,v31.2d
srsra v27.2d,v29.2d,#29
uzp1 v29.4s,v29.4s,v27.4s
shl v29.4s,v29.4s,#3
sshr v29.4s,v29.4s,#3
str q29,[x0,#16]
smull2 v31.2d, v6.4s, v17.4s
smull v28.2d, v0.2s, v15.2s
smlal v31.2d, v7.2s, v17.2s
smlal2 v28.2d, v0.4s, v14.4s
smlal2 v31.2d, v7.4s, v16.4s
smlal v28.2d, v1.2s, v14.2s
smlal v31.2d, v8.2s, v16.2s
smlal2 v28.2d, v1.4s, v13.4s
smlal2 v31.2d, v8.4s, v15.4s
smlal v28.2d, v2.2s, v13.2s
smlal2 v28.2d, v2.4s, v12.4s
smlal v28.2d, v3.2s, v12.2s
smlal2 v28.2d, v3.4s, v11.4s
smlal v28.2d, v4.2s, v11.2s
smlal2 v28.2d, v4.4s, v10.4s
smlal v28.2d, v5.2s, v10.2s
smlal2 v28.2d, v5.4s, v9.4s
smlal v28.2d, v6.2s, v9.2s
add v31.2d,v31.2d,v31.2d
add v28.2d,v28.2d,v31.2d
srsra v28.2d,v30.2d,#29
smull2 v31.2d, v2.4s, v17.4s
smull v29.2d, v0.2s, v11.2s
smlal v31.2d, v3.2s, v17.2s
smlal2 v29.2d, v0.4s, v10.4s
smlal2 v31.2d, v3.4s, v16.4s
smlal v29.2d, v1.2s, v10.2s
smlal v31.2d, v4.2s, v16.2s
smlal2 v29.2d, v1.4s, v9.4s
smlal2 v31.2d, v4.4s, v15.4s
smlal v29.2d, v2.2s, v9.2s
smlal v31.2d, v5.2s, v15.2s
smlal2 v31.2d, v5.4s, v14.4s
smlal v31.2d, v6.2s, v14.2s
smlal2 v31.2d, v6.4s, v13.4s
smlal v31.2d, v7.2s, v13.2s
smlal2 v31.2d, v7.4s, v12.4s
smlal v31.2d, v8.2s, v12.2s
smlal2 v31.2d, v8.4s, v11.4s
add v31.2d,v31.2d,v31.2d
add v29.2d,v29.2d,v31.2d
srsra v29.2d,v27.2d,#29
smull v31.2d, v7.2s, v26.2s
smull v30.2d, v0.2s, v24.2s
smlal2 v31.2d, v7.4s, v26.4s
smlal2 v30.2d, v0.4s, v24.4s
smlal v31.2d, v8.2s, v25.2s
smlal v30.2d, v1.2s, v23.2s
smlal2 v31.2d, v8.4s, v25.4s
smlal2 v30.2d, v1.4s, v23.4s
smlal v30.2d, v2.2s, v22.2s
smlal2 v30.2d, v2.4s, v22.4s
smlal v30.2d, v3.2s, v21.2s
smlal2 v30.2d, v3.4s, v21.4s
smlal v30.2d, v4.2s, v20.2s
smlal2 v30.2d, v4.4s, v20.4s
smlal v30.2d, v5.2s, v19.2s
smlal2 v30.2d, v5.4s, v19.4s
smlal v30.2d, v6.2s, v18.2s
smlal2 v30.2d, v6.4s, v18.4s
add v31.2d,v31.2d,v31.2d
add v30.2d,v30.2d,v31.2d
srsra v30.2d,v28.2d,#29
uzp1 v28.4s,v28.4s,v30.4s
shl v28.4s,v28.4s,#3
sshr v28.4s,v28.4s,#3
str q28,[x0,#96]
smull v31.2d, v3.2s, v26.2s
smull v27.2d, v0.2s, v20.2s
smlal2 v31.2d, v3.4s, v26.4s
smlal2 v27.2d, v0.4s, v20.4s
smlal v31.2d, v4.2s, v25.2s
smlal v27.2d, v1.2s, v19.2s
smlal2 v31.2d, v4.4s, v25.4s
smlal2 v27.2d, v1.4s, v19.4s
smlal v31.2d, v5.2s, v24.2s
smlal v27.2d, v2.2s, v18.2s
smlal2 v31.2d, v5.4s, v24.4s
smlal2 v27.2d, v2.4s, v18.4s
smlal v31.2d, v6.2s, v23.2s
smlal2 v31.2d, v6.4s, v23.4s
smlal v31.2d, v7.2s, v22.2s
smlal2 v31.2d, v7.4s, v22.4s
smlal v31.2d, v8.2s, v21.2s
smlal2 v31.2d, v8.4s, v21.4s
add v31.2d,v31.2d,v31.2d
add v27.2d,v27.2d,v31.2d
srsra v27.2d,v29.2d,#29
uzp1 v29.4s,v29.4s,v27.4s
shl v29.4s,v29.4s,#3
sshr v29.4s,v29.4s,#3
str q29,[x0,#32]
smull2 v31.2d, v7.4s, v17.4s
smull v28.2d, v0.2s, v16.2s
smlal v31.2d, v8.2s, v17.2s
smlal2 v28.2d, v0.4s, v15.4s
smlal2 v31.2d, v8.4s, v16.4s
smlal v28.2d, v1.2s, v15.2s
smlal2 v28.2d, v1.4s, v14.4s
smlal v28.2d, v2.2s, v14.2s
smlal2 v28.2d, v2.4s, v13.4s
smlal v28.2d, v3.2s, v13.2s
smlal2 v28.2d, v3.4s, v12.4s
smlal v28.2d, v4.2s, v12.2s
smlal2 v28.2d, v4.4s, v11.4s
smlal v28.2d, v5.2s, v11.2s
smlal2 v28.2d, v5.4s, v10.4s
smlal v28.2d, v6.2s, v10.2s
smlal2 v28.2d, v6.4s, v9.4s
smlal v28.2d, v7.2s, v9.2s
add v31.2d,v31.2d,v31.2d
add v28.2d,v28.2d,v31.2d
srsra v28.2d,v30.2d,#29
smull2 v31.2d, v3.4s, v17.4s
smull v29.2d, v0.2s, v12.2s
smlal v31.2d, v4.2s, v17.2s
smlal2 v29.2d, v0.4s, v11.4s
smlal2 v31.2d, v4.4s, v16.4s
smlal v29.2d, v1.2s, v11.2s
smlal v31.2d, v5.2s, v16.2s
smlal2 v29.2d, v1.4s, v10.4s
smlal2 v31.2d, v5.4s, v15.4s
smlal v29.2d, v2.2s, v10.2s
smlal v31.2d, v6.2s, v15.2s
smlal2 v29.2d, v2.4s, v9.4s
smlal2 v31.2d, v6.4s, v14.4s
smlal v29.2d, v3.2s, v9.2s
smlal v31.2d, v7.2s, v14.2s
smlal2 v31.2d, v7.4s, v13.4s
smlal v31.2d, v8.2s, v13.2s
smlal2 v31.2d, v8.4s, v12.4s
add v31.2d,v31.2d,v31.2d
add v29.2d,v29.2d,v31.2d
srsra v29.2d,v27.2d,#29
smull v31.2d, v8.2s, v26.2s
smull v30.2d, v0.2s, v25.2s
smlal2 v31.2d, v8.4s, v26.4s
smlal2 v30.2d, v0.4s, v25.4s
smlal v30.2d, v1.2s, v24.2s
smlal2 v30.2d, v1.4s, v24.4s
smlal v30.2d, v2.2s, v23.2s
smlal2 v30.2d, v2.4s, v23.4s
smlal v30.2d, v3.2s, v22.2s
smlal2 v30.2d, v3.4s, v22.4s
smlal v30.2d, v4.2s, v21.2s
smlal2 v30.2d, v4.4s, v21.4s
smlal v30.2d, v5.2s, v20.2s
smlal2 v30.2d, v5.4s, v20.4s
smlal v30.2d, v6.2s, v19.2s
smlal2 v30.2d, v6.4s, v19.4s
smlal v30.2d, v7.2s, v18.2s
smlal2 v30.2d, v7.4s, v18.4s
add v31.2d,v31.2d,v31.2d
add v30.2d,v30.2d,v31.2d
srsra v30.2d,v28.2d,#29
uzp1 v28.4s,v28.4s,v30.4s
shl v28.4s,v28.4s,#3
sshr v28.4s,v28.4s,#3
str q28,[x0,#112]
smull v31.2d, v4.2s, v26.2s
smull v27.2d, v0.2s, v21.2s
smlal2 v31.2d, v4.4s, v26.4s
smlal2 v27.2d, v0.4s, v21.4s
smlal v31.2d, v5.2s, v25.2s
smlal v27.2d, v1.2s, v20.2s
smlal2 v31.2d, v5.4s, v25.4s
smlal2 v27.2d, v1.4s, v20.4s
smlal v31.2d, v6.2s, v24.2s
smlal v27.2d, v2.2s, v19.2s
smlal2 v31.2d, v6.4s, v24.4s
smlal2 v27.2d, v2.4s, v19.4s
smlal v31.2d, v7.2s, v23.2s
smlal v27.2d, v3.2s, v18.2s
smlal2 v31.2d, v7.4s, v23.4s
smlal2 v27.2d, v3.4s, v18.4s
smlal v31.2d, v8.2s, v22.2s
smlal2 v31.2d, v8.4s, v22.4s
add v31.2d,v31.2d,v31.2d
add v27.2d,v27.2d,v31.2d
srsra v27.2d,v29.2d,#29
uzp1 v29.4s,v29.4s,v27.4s
shl v29.4s,v29.4s,#3
sshr v29.4s,v29.4s,#3
str q29,[x0,#48]
smull2 v31.2d, v8.4s, v17.4s
smull v28.2d, v0.2s, v17.2s
smlal2 v28.2d, v0.4s, v16.4s
smlal v28.2d, v1.2s, v16.2s
smlal2 v28.2d, v1.4s, v15.4s
smlal v28.2d, v2.2s, v15.2s
smlal2 v28.2d, v2.4s, v14.4s
smlal v28.2d, v3.2s, v14.2s
smlal2 v28.2d, v3.4s, v13.4s
smlal v28.2d, v4.2s, v13.2s
smlal2 v28.2d, v4.4s, v12.4s
smlal v28.2d, v5.2s, v12.2s
smlal2 v28.2d, v5.4s, v11.4s
smlal v28.2d, v6.2s, v11.2s
smlal2 v28.2d, v6.4s, v10.4s
smlal v28.2d, v7.2s, v10.2s
smlal2 v28.2d, v7.4s, v9.4s
smlal v28.2d, v8.2s, v9.2s
add v31.2d,v31.2d,v31.2d
add v28.2d,v28.2d,v31.2d
srsra v28.2d,v30.2d,#29
smull2 v31.2d, v4.4s, v17.4s
smull v29.2d, v0.2s, v13.2s
smlal v31.2d, v5.2s, v17.2s
smlal2 v29.2d, v0.4s, v12.4s
smlal2 v31.2d, v5.4s, v16.4s
smlal v29.2d, v1.2s, v12.2s
smlal v31.2d, v6.2s, v16.2s
smlal2 v29.2d, v1.4s, v11.4s
smlal2 v31.2d, v6.4s, v15.4s
smlal v29.2d, v2.2s, v11.2s
smlal v31.2d, v7.2s, v15.2s
smlal2 v29.2d, v2.4s, v10.4s
smlal2 v31.2d, v7.4s, v14.4s
smlal v29.2d, v3.2s, v10.2s
smlal v31.2d, v8.2s, v14.2s
smlal2 v29.2d, v3.4s, v9.4s
smlal2 v31.2d, v8.4s, v13.4s
smlal v29.2d, v4.2s, v9.2s
add v31.2d,v31.2d,v31.2d
add v29.2d,v29.2d,v31.2d
srsra v29.2d,v27.2d,#29
str q29,[x3,#16]
smull v30.2d, v0.2s, v26.2s
smlal2 v30.2d, v0.4s, v26.4s
smlal v30.2d, v1.2s, v25.2s
smlal2 v30.2d, v1.4s, v25.4s
smlal v30.2d, v2.2s, v24.2s
smlal2 v30.2d, v2.4s, v24.4s
smlal v30.2d, v3.2s, v23.2s
smlal2 v30.2d, v3.4s, v23.4s
smlal v30.2d, v4.2s, v22.2s
smlal2 v30.2d, v4.4s, v22.4s
smlal v30.2d, v5.2s, v21.2s
smlal2 v30.2d, v5.4s, v21.4s
smlal v30.2d, v6.2s, v20.2s
smlal2 v30.2d, v6.4s, v20.4s
smlal v30.2d, v7.2s, v19.2s
smlal2 v30.2d, v7.4s, v19.4s
smlal v30.2d, v8.2s, v18.2s
smlal2 v30.2d, v8.4s, v18.4s
srsra v30.2d,v28.2d,#29
uzp1 v28.4s,v28.4s,v30.4s
shl v28.4s,v28.4s,#3
sshr v28.4s,v28.4s,#3
str q28,[x0,#128]
srshr v0.2d,v30.2d,#29
add v0.2d,v0.2d,v0.2d
srshr v1.2d,v29.2d,#29
ldr q2,[x0]
saddw v0.2d,v0.2d,v2.2s
ldp q3,q4,[x3]
shl v3.2d,v3.2d,#35
ssra v1.2d,v3.2d,#35
srshr v5.2d,v0.2d,#29
srshr v6.2d,v1.2d,#29
uzp1 v0.4s,v0.4s,v0.4s
shl v0.4s,v0.4s,#3
sshr v0.4s,v0.4s,#3
uzp1 v4.4s,v4.4s,v1.4s
shl v4.4s,v4.4s,#3
sshr v4.4s,v4.4s,#3
str q4,[x0,#64]
xtn v5.2s,v5.2d
xtn v6.2s,v6.2d
ins v2.d[0],v0.d[0]
ins v5.d[1],v5.d[0]
movi v7.2d,#0
ins v5.d[0],v7.d[0]
add v2.4s,v2.4s,v5.4s
str q2,[x0]
ldr q2,[x0,#80]
add v2.4s,v2.4s,v6.4s
str q2,[x0,#80]
ldp d14,d15,[sp,#48]
ldp d12,d13,[sp,#32]
ldp d10,d11,[sp,#16]
ldp d8,d9,[sp],#64
ret
.globl SY(sqrp)
.p2align 4
SY(sqrp):
stp d8,d9,[sp,#-64]!
stp d10,d11,[sp,#16]
stp d12,d13,[sp,#32]
stp d14,d15,[sp,#48]
sub x3,sp,#32
ldp q0,q1,[x1,#0]
ldp q2,q3,[x1,#32]
ldp q4,q5,[x1,#64]
ldp q6,q7,[x1,#96]
ldr q8,[x1,#128]
ext v18.16b,v0.16b,v0.16b,#8
ext v19.16b,v1.16b,v1.16b,#8
ext v20.16b,v2.16b,v2.16b,#8
ext v21.16b,v3.16b,v3.16b,#8
ext v22.16b,v4.16b,v4.16b,#8
ext v23.16b,v5.16b,v5.16b,#8
ext v24.16b,v6.16b,v6.16b,#8
ext v25.16b,v7.16b,v7.16b,#8
ext v26.16b,v8.16b,v8.16b,#8
smull2 v31.2d, v0.4s, v8.4s
smlal v31.2d, v1.2s, v8.2s
smlal2 v31.2d, v1.4s, v7.4s
smlal v31.2d, v2.2s, v7.2s
smlal2 v31.2d, v2.4s, v6.4s
smlal v31.2d, v3.2s, v6.2s
smlal2 v31.2d, v3.4s, v5.4s
smlal v31.2d, v4.2s, v5.2s
add v31.2d,v31.2d,v31.2d
smlal2 v31.2d, v4.4s, v4.4s
add v29.2d,v31.2d,v31.2d
smlal v29.2d, v0.2s, v0.2s
smull v31.2d, v5.2s, v26.2s
smlal2 v31.2d, v5.4s, v26.4s
smlal v31.2d, v6.2s, v25.2s
smlal2 v31.2d, v6.4s, v25.4s
add v31.2d,v31.2d,v31.2d
smull v30.2d, v0.2s, v22.2s
smlal2 v30.2d, v0.4s, v22.4s
smlal v30.2d, v1.2s, v21.2s
smlal2 v30.2d, v1.4s, v21.4s
smlal v30.2d, v2.2s, v20.2s
add v30.2d,v30.2d,v31.2d
add v30.2d,v30.2d,v30.2d
str q30,[x3]
smull v31.2d, v1.2s, v26.2s
smlal2 v31.2d, v1.4s, v26.4s
smlal v31.2d, v2.2s, v25.2s
smlal2 v31.2d, v2.4s, v25.4s
smlal v31.2d, v3.2s, v24.2s
smlal2 v31.2d, v3.4s, v24.4s
smlal v31.2d, v4.2s, v23.2s
smlal2 v31.2d, v4.4s, v23.4s
add v31.2d,v31.2d,v31.2d
smull v27.2d, v0.2s, v18.2s
add v27.2d,v27.2d,v31.2d
add v27.2d,v27.2d,v27.2d
srsra v27.2d,v29.2d,#29
uzp1 v29.4s,v29.4s,v27.4s
shl v29.4s,v29.4s,#3
sshr v29.4s,v29.4s,#3
str q29,[x0,#0]
smull2 v31.2d, v5.4s, v8.4s
smlal v31.2d, v6.2s, v8.2s
smlal2 v31.2d, v6.4s, v7.4s
add v31.2d,v31.2d,v31.2d
smlal v31.2d, v7.2s, v7.2s
smull v28.2d, v0.2s, v5.2s
smlal2 v28.2d, v0.4s, v4.4s
smlal v28.2d, v1.2s, v4.2s
smlal2 v28.2d, v1.4s, v3.4s
smlal v28.2d, v2.2s, v3.2s
add v28.2d,v28.2d,v31.2d
add v28.2d,v28.2d,v28.2d
smlal2 v28.2d, v2.4s, v2.4s
srsra v28.2d,v30.2d,#29
smull2 v31.2d, v1.4s, v8.4s
smlal v31.2d, v2.2s, v8.2s
smlal2 v31.2d, v2.4s, v7.4s
smlal v31.2d, v3.2s, v7.2s
smlal2 v31.2d, v3.4s, v6.4s
smlal v31.2d, v4.2s, v6.2s
smlal2 v31.2d, v4.4s, v5.4s
add v31.2d,v31.2d,v31.2d
smlal v31.2d, v5.2s, v5.2s
smull v29.2d, v0.2s, v1.2s
add v29.2d,v29.2d,v31.2d
add v29.2d,v29.2d,v29.2d
smlal2 v29.2d, v0.4s, v0.4s
srsra v29.2d,v27.2d,#29
smull v31.2d, v6.2s, v26.2s
smlal2 v31.2d, v6.4s, v26.4s
smlal v31.2d, v7.2s, v25.2s
add v31.2d,v31.2d,v31.2d
smull v30.2d, v0.2s, v23.2s
smlal2 v30.2d, v0.4s, v23.4s
smlal v30.2d, v1.2s, v22.2s
smlal2 v30.2d, v1.4s, v22.4s
smlal v30.2d, v2.2s, v21.2s
smlal2 v30.2d, v2.4s, v21.4s
add v30.2d,v30.2d,v31.2d
add v30.2d,v30.2d,v30.2d
srsra v30.2d,v28.2d,#29
uzp1 v28.4s,v28.4s,v30.4s
shl v28.4s,v28.4s,#3
sshr v28.4s,v28.4s,#3
str q28,[x0,#80]
smull v31.2d, v2.2s, v26.2s
smlal2 v31.2d, v2.4s, v26.4s
smlal v31.2d, v3.2s, v25.2s
smlal2 v31.2d, v3.4s, v25.4s
smlal v31.2d, v4.2s, v24.2s
smlal2 v31.2d, v4.4s, v24.4s
smlal v31.2d, v5.2s, v23.2s
add v31.2d,v31.2d,v31.2d
smull v27.2d, v0.2s, v19.2s
smlal2 v27.2d, v0.4s, v19.4s
add v27.2d,v27.2d,v31.2d
add v27.2d,v27.2d,v27.2d
srsra v27.2d,v29.2d,#29
uzp1 v29.4s,v29.4s,v27.4s
shl v29.4s,v29.4s,#3
sshr v29.4s,v29.4s,#3
str q29,[x0,#16]
smull2 v31.2d, v6.4s, v8.4s
smlal v31.2d, v7.2s, v8.2s
add v31.2d,v31.2d,v31.2d
smlal2 v31.2d, v7.4s, v7.4s
smull v28.2d, v0.2s, v6.2s
smlal2 v28.2d, v0.4s, v5.4s
smlal v28.2d, v1.2s, v5.2s
smlal2 v28.2d, v1.4s, v4.4s
smlal v28.2d, v2.2s, v4.2s
smlal2 v28.2d, v2.4s, v3.4s
add v28.2d,v28.2d,v31.2d
add v28.2d,v28.2d,v28.2d
smlal v28.2d, v3.2s, v3.2s
srsra v28.2d,v30.2d,#29
smull2 v31.2d, v2.4s, v8.4s
smlal v31.2d, v3.2s, v8.2s
smlal2 v31.2d, v3.4s, v7.4s
smlal v31.2d, v4.2s, v7.2s
smlal2 v31.2d, v4.4s, v6.4s
smlal v31.2d, v5.2s, v6.2s
add v31.2d,v31.2d,v31.2d
smlal2 v31.2d, v5.4s, v5.4s
smull v29.2d, v0.2s, v2.2s
smlal2 v29.2d, v0.4s, v1.4s
add v29.2d,v29.2d,v31.2d
add v29.2d,v29.2d,v29.2d
smlal v29.2d, v1.2s, v1.2s
srsra v29.2d,v27.2d,#29
smull v31.2d, v7.2s, v26.2s
smlal2 v31.2d, v7.4s, v26.4s
add v31.2d,v31.2d,v31.2d
smull v30.2d, v0.2s, v24.2s
smlal2 v30.2d, v0.4s, v24.4s
smlal v30.2d, v1.2s, v23.2s
smlal2 v30.2d, v1.4s, v23.4s
smlal v30.2d, v2.2s, v22.2s
smlal2 v30.2d, v2.4s, v22.4s
smlal v30.2d, v3.2s, v21.2s
add v30.2d,v30.2d,v31.2d
add v30.2d,v30.2d,v30.2d
srsra v30.2d,v28.2d,#29
uzp1 v28.4s,v28.4s,v30.4s
shl v28.4s,v28.4s,#3
sshr v28.4s,v28.4s,#3
str q28,[x0,#96]
smull v31.2d, v3.2s, v26.2s
smlal2 v31.2d, v3.4s, v26.4s
smlal v31.2d, v4.2s, v25.2s
smlal2 v31.2d, v4.4s, v25.4s
smlal v31.2d, v5.2s, v24.2s
smlal2 v31.2d, v5.4s, v24.4s
add v31.2d,v31.2d,v31.2d
smull v27.2d, v0.2s, v20.2s
smlal2 v27.2d, v0.4s, v20.4s
smlal v27.2d, v1.2s, v19.2s
add v27.2d,v27.2d,v31.2d
add v27.2d,v27.2d,v27.2d
srsra v27.2d,v29.2d,#29
uzp1 v29.4s,v29.4s,v27.4s
shl v29.4s,v29.4s,#3
sshr v29.4s,v29.4s,#3
str q29,[x0,#32]
smull2 v31.2d, v7.4s, v8.4s
add v31.2d,v31.2d,v31.2d
smlal v31.2d, v8.2s, v8.2s
smull v28.2d, v0.2s, v7.2s
smlal2 v28.2d, v0.4s, v6.4s
smlal v28.2d, v1.2s, v6.2s
smlal2 v28.2d, v1.4s, v5.4s
smlal v28.2d, v2.2s, v5.2s
smlal2 v28.2d, v2.4s, v4.4s
smlal v28.2d, v3.2s, v4.2s
add v28.2d,v28.2d,v31.2d
add v28.2d,v28.2d,v28.2d
smlal2 v28.2d, v3.4s, v3.4s
srsra v28.2d,v30.2d,#29
smull2 v31.2d, v3.4s, v8.4s
smlal v31.2d, v4.2s, v8.2s
smlal2 v31.2d, v4.4s, v7.4s
smlal v31.2d, v5.2s, v7.2s
smlal2 v31.2d, v5.4s, v6.4s
add v31.2d,v31.2d,v31.2d
smlal v31.2d, v6.2s, v6.2s
smull v29.2d, v0.2s, v3.2s
smlal2 v29.2d, v0.4s, v2.4s
smlal v29.2d, v1.2s, v2.2s
add v29.2d,v29.2d,v31.2d
add v29.2d,v29.2d,v29.2d
smlal2 v29.2d, v1.4s, v1.4s
srsra v29.2d,v27.2d,#29
smull v31.2d, v8.2s, v26.2s
add v31.2d,v31.2d,v31.2d
smull v30.2d, v0.2s, v25.2s
smlal2 v30.2d, v0.4s, v25.4s
smlal v30.2d, v1.2s, v24.2s
smlal2 v30.2d, v1.4s, v24.4s
smlal v30.2d, v2.2s, v23.2s
smlal2 v30.2d, v2.4s, v23.4s
smlal v30.2d, v3.2s, v22.2s
smlal2 v30.2d, v3.4s, v22.4s
add v30.2d,v30.2d,v31.2d
add v30.2d,v30.2d,v30.2d
srsra v30.2d,v28.2d,#29
uzp1 v28.4s,v28.4s,v30.4s
shl v28.4s,v28.4s,#3
sshr v28.4s,v28.4s,#3
str q28,[x0,#112]
smull v31.2d, v4.2s, v26.2s
smlal2 v31.2d, v4.4s, v26.4s
smlal v31.2d, v5.2s, v25.2s
smlal2 v31.2d, v5.4s, v25.4s
smlal v31.2d, v6.2s, v24.2s
add v31.2d,v31.2d,v31.2d
smull v27.2d, v0.2s, v21.2s
smlal2 v27.2d, v0.4s, v21.4s
smlal v27.2d, v1.2s, v20.2s
smlal2 v27.2d, v1.4s, v20.4s
add v27.2d,v27.2d,v31.2d
add v27.2d,v27.2d,v27.2d
srsra v27.2d,v29.2d,#29
uzp1 v29.4s,v29.4s,v27.4s
shl v29.4s,v29.4s,#3
sshr v29.4s,v29.4s,#3
str q29,[x0,#48]
smull2 v31.2d, v8.4s, v8.4s
smull v28.2d, v0.2s, v8.2s
smlal2 v28.2d, v0.4s, v7.4s
smlal v28.2d, v1.2s, v7.2s
smlal2 v28.2d, v1.4s, v6.4s
smlal v28.2d, v2.2s, v6.2s
smlal2 v28.2d, v2.4s, v5.4s
smlal v28.2d, v3.2s, v5.2s
smlal2 v28.2d, v3.4s, v4.4s
add v28.2d,v28.2d,v31.2d
add v28.2d,v28.2d,v28.2d
smlal v28.2d, v4.2s, v4.2s
srsra v28.2d,v30.2d,#29
smull2 v31.2d, v4.4s, v8.4s
smlal v31.2d, v5.2s, v8.2s
smlal2 v31.2d, v5.4s, v7.4s
smlal v31.2d, v6.2s, v7.2s
add v31.2d,v31.2d,v31.2d
smlal2 v31.2d, v6.4s, v6.4s
smull v29.2d, v0.2s, v4.2s
smlal2 v29.2d, v0.4s, v3.4s
smlal v29.2d, v1.2s, v3.2s
smlal2 v29.2d, v1.4s, v2.4s
add v29.2d,v29.2d,v31.2d
add v29.2d,v29.2d,v29.2d
smlal v29.2d, v2.2s, v2.2s
srsra v29.2d,v27.2d,#29
str q29,[x3,#16]
smull v30.2d, v0.2s, v26.2s
smlal2 v30.2d, v0.4s, v26.4s
smlal v30.2d, v1.2s, v25.2s
smlal2 v30.2d, v1.4s, v25.4s
smlal v30.2d, v2.2s, v24.2s
smlal2 v30.2d, v2.4s, v24.4s
smlal v30.2d, v3.2s, v23.2s
smlal2 v30.2d, v3.4s, v23.4s
smlal v30.2d, v4.2s, v22.2s
add v30.2d,v30.2d,v30.2d
srsra v30.2d,v28.2d,#29
uzp1 v28.4s,v28.4s,v30.4s
shl v28.4s,v28.4s,#3
sshr v28.4s,v28.4s,#3
str q28,[x0,#128]
srshr v0.2d,v30.2d,#29
add v0.2d,v0.2d,v0.2d
srshr v1.2d,v29.2d,#29
ldr q2,[x0]
saddw v0.2d,v0.2d,v2.2s
ldp q3,q4,[x3]
shl v3.2d,v3.2d,#35
ssra v1.2d,v3.2d,#35
srshr v5.2d,v0.2d,#29
srshr v6.2d,v1.2d,#29
uzp1 v0.4s,v0.4s,v0.4s
shl v0.4s,v0.4s,#3
sshr v0.4s,v0.4s,#3
uzp1 v4.4s,v4.4s,v1.4s
shl v4.4s,v4.4s,#3
sshr v4.4s,v4.4s,#3
str q4,[x0,#64]
xtn v5.2s,v5.2d
xtn v6.2s,v6.2d
ins v2.d[0],v0.d[0]
ins v5.d[1],v5.d[0]
movi v7.2d,#0
ins v5.d[0],v7.d[0]
add v2.4s,v2.4s,v5.4s
str q2,[x0]
ldr q2,[x0,#80]
add v2.4s,v2.4s,v6.4s
str q2,[x0,#80]
ldp d14,d15,[sp,#48]
ldp d12,d13,[sp,#32]
ldp d10,d11,[sp,#16]
ldp d8,d9,[sp],#64
ret
