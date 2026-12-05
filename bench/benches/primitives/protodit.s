.p2align 6
.global pd_m384_dit
pd_m384_dit:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
	.inst 0xd503415f
1:
	ldr x0, [sp, #96]
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// add x26, x0, #480
	.inst 0x9107801a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// add x26, x0, #528
	.inst 0x9108401a
	// ldp x1, x2, [x26, #0]
	.inst 0xa9400b41
	// ldp x8, x9, [x26, #16]
	.inst 0xa9412748
	// ldp x10, x16, [x26, #32]
	.inst 0xa942434a
	// subs x14, x1, x17
	.inst 0xeb11002e
	// sbcs x15, x2, x22
	.inst 0xfa16004f
	// sbcs x21, x8, x23
	.inst 0xfa170115
	// sbcs x4, x9, x11
	.inst 0xfa0b0124
	// sbcs x5, x10, x12
	.inst 0xfa0c0145
	// sbcs x6, x16, x13
	.inst 0xfa0d0206
	// movz x3, #1, lsl #0
	.inst 0xd2800023
	// and x3, x17, x3
	.inst 0x8a030223
	// movz x20, #1, lsl #0
	.inst 0xd2800034
	// subs x3, x3, x20
	.inst 0xeb140063
	// csel x17, x14, x17, hs
	.inst 0x9a9121d1
	// csel x22, x15, x22, hs
	.inst 0x9a9621f6
	// csel x23, x21, x23, hs
	.inst 0x9a9722b7
	// csel x11, x4, x11, hs
	.inst 0x9a8b208b
	// csel x12, x5, x12, hs
	.inst 0x9a8c20ac
	// csel x13, x6, x13, hs
	.inst 0x9a8d20cd
	// adds x17, x17, x1
	.inst 0xab010231
	// adcs x22, x22, x2
	.inst 0xba0202d6
	// adcs x23, x23, x8
	.inst 0xba0802f7
	// adcs x11, x11, x9
	.inst 0xba09016b
	// adcs x12, x12, x10
	.inst 0xba0a018c
	// adcs x13, x13, x16
	.inst 0xba1001ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// extr x24, x6, x13, #1
	.inst 0x93cd04d8
	// extr x16, x13, x12, #1
	.inst 0x93cc05b0
	// extr x10, x12, x11, #1
	.inst 0x93cb058a
	// extr x9, x11, x23, #1
	.inst 0x93d70569
	// extr x8, x23, x22, #1
	.inst 0x93d606e8
	// extr x2, x22, x17, #1
	.inst 0x93d106c2
	// lsl x1, x17, #63
	.inst 0xd3410221
	// add x28, x0, #576
	.inst 0x9109001c
	// stp x2, x8, [x28, #0]
	.inst 0xa9002382
	// stp x9, x10, [x28, #16]
	.inst 0xa9012b89
	// stp x16, x24, [x28, #32]
	.inst 0xa9026390
	// add x26, x0, #624
	.inst 0x9109c01a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// add x28, x0, #96
	.inst 0x9101801c
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #672
	.inst 0x910a801a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #720
	.inst 0x910b401a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// movz x16, #96, lsl #0
	.inst 0xd2800c10
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	20:
	// umov x4, v30.d[0]
	.inst 0x4e083fc4
	// umov x5, v30.d[1]
	.inst 0x4e183fc5
	// add x26, x0, #576
	.inst 0x9109001a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// lsr x24, x13, #60
	.inst 0xd37cfdb8
	// extr x16, x13, x12, #60
	.inst 0x93ccf1b0
	// extr x10, x12, x11, #60
	.inst 0x93cbf18a
	// extr x9, x11, x23, #60
	.inst 0x93d7f169
	// extr x8, x23, x22, #60
	.inst 0x93d6f2e8
	// extr x2, x22, x17, #60
	.inst 0x93d1f2c2
	// lsl x1, x17, #4
	.inst 0xd37cee21
	// add x28, x0, #576
	.inst 0x9109001c
	// stp x1, x2, [x28, #0]
	.inst 0xa9000b81
	// stp x8, x9, [x28, #16]
	.inst 0xa9012788
	// stp x10, x16, [x28, #32]
	.inst 0xa902438a
	// lsr x3, x24, #3
	.inst 0xd343ff03
	// sub x3, x3, #1
	.inst 0xd1000463
	// eor x1, x24, x3
	.inst 0xca030301
	// movz x2, #7, lsl #0
	.inst 0xd28000e2
	// and x1, x1, x2
	.inst 0x8a020021
	// lsr x3, x3, #63
	.inst 0xd37ffc63
	// dup v24.2d, x1
	.inst 0x4e080c38
	// add x16, x0, #1536
	.inst 0x91180010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// dup v20.2d, x17
	.inst 0x4e080e34
	// movi v19.2d, #0
	.inst 0x6f00e413
	// movi v0.2d, #0
	.inst 0x6f00e400
	// movi v1.2d, #0
	.inst 0x6f00e401
	// movi v2.2d, #0
	.inst 0x6f00e402
	// movi v3.2d, #0
	.inst 0x6f00e403
	// movi v4.2d, #0
	.inst 0x6f00e404
	// movi v5.2d, #0
	.inst 0x6f00e405
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// add x16, x0, #480
	.inst 0x91078010
	// str q0, [x16, #0]
	.inst 0x3d800200
	// str q1, [x16, #16]
	.inst 0x3d800601
	// str q2, [x16, #32]
	.inst 0x3d800a02
	// str q3, [x16, #48]
	.inst 0x3d800e03
	// str q4, [x16, #64]
	.inst 0x3d801204
	// str q5, [x16, #80]
	.inst 0x3d801605
	// add x26, x0, #528
	.inst 0x9108401a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// movn x24, #0, lsl #0
	.inst 0x92800018
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// subs x1, x14, x17
	.inst 0xeb1101c1
	// sbcs x2, x15, x22
	.inst 0xfa1601e2
	// sbcs x8, x21, x23
	.inst 0xfa1702a8
	// sbcs x9, x24, x11
	.inst 0xfa0b0309
	// sbcs x10, x24, x12
	.inst 0xfa0c030a
	// sbcs x16, x24, x13
	.inst 0xfa0d0310
	// movz x20, #1, lsl #0
	.inst 0xd2800034
	// subs x3, x3, x20
	.inst 0xeb140063
	// csel x17, x1, x17, hs
	.inst 0x9a912031
	// csel x22, x2, x22, hs
	.inst 0x9a962056
	// csel x23, x8, x23, hs
	.inst 0x9a972117
	// csel x11, x9, x11, hs
	.inst 0x9a8b212b
	// csel x12, x10, x12, hs
	.inst 0x9a8c214c
	// csel x13, x16, x13, hs
	.inst 0x9a8d220d
	// add x28, x0, #528
	.inst 0x9108401c
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	// mov v30.d[0], x4
	.inst 0x4e081c9e
	// mov v30.d[1], x5
	.inst 0x4e181cbe
	bl pd_vg_p384_plain_double
	bl pd_vg_p384_plain_double
	bl pd_vg_p384_plain_double
	bl pd_vg_p384_plain_double
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #480
	.inst 0x9107801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #528
	.inst 0x9108401a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_mul_neg
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_mul_neg
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #192
	.inst 0x9103001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_sqr_add
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_add
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_add
	// add x28, x0, #384
	.inst 0x9106001c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul_wide
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #192
	.inst 0x9103001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_mul_add
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// sub x16, x16, #1
	.inst 0xd1000610
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	cbnz x16, 20b
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	.inst 0xd503405f
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pd_m521_dit
pd_m521_dit:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
	.inst 0xd503415f
1:
	ldr x0, [sp, #96]
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// add x27, x0, #1296
	.inst 0x9114401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1368
	.inst 0x9115601b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// subs x10, x10, x1
	.inst 0xeb01014a
	// sbcs x11, x11, x2
	.inst 0xfa02016b
	// sbcs x12, x12, x3
	.inst 0xfa03018c
	// sbcs x13, x13, x4
	.inst 0xfa0401ad
	// sbcs x14, x14, x5
	.inst 0xfa0501ce
	// sbcs x15, x15, x6
	.inst 0xfa0601ef
	// sbcs x19, x19, x7
	.inst 0xfa070273
	// sbcs x20, x20, x8
	.inst 0xfa080294
	// sbcs x21, x21, x9
	.inst 0xfa0902b5
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// and x16, x1, x17
	.inst 0x8a110030
	// subs x16, x16, x17
	.inst 0xeb110210
	// csel x1, x1, x10, hs
	.inst 0x9a8a2021
	// csel x2, x2, x11, hs
	.inst 0x9a8b2042
	// csel x3, x3, x12, hs
	.inst 0x9a8c2063
	// csel x4, x4, x13, hs
	.inst 0x9a8d2084
	// csel x5, x5, x14, hs
	.inst 0x9a8e20a5
	// csel x6, x6, x15, hs
	.inst 0x9a8f20c6
	// csel x7, x7, x19, hs
	.inst 0x9a9320e7
	// csel x8, x8, x20, hs
	.inst 0x9a942108
	// csel x9, x9, x21, hs
	.inst 0x9a952129
	// extr x9, x9, x8, #9
	.inst 0x93c82529
	// extr x8, x8, x7, #9
	.inst 0x93c72508
	// extr x7, x7, x6, #9
	.inst 0x93c624e7
	// extr x6, x6, x5, #9
	.inst 0x93c524c6
	// extr x5, x5, x4, #9
	.inst 0x93c424a5
	// extr x4, x4, x3, #9
	.inst 0x93c32484
	// extr x3, x3, x2, #9
	.inst 0x93c22463
	// extr x2, x2, x1, #9
	.inst 0x93c12442
	// lsl x1, x1, #55
	.inst 0xd3492021
	// add x27, x0, #1080
	.inst 0x9110e01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #1872
	.inst 0x911d401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #288
	.inst 0x9104801b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #1944
	.inst 0x911e601b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #360
	.inst 0x9105a01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// movz x16, #0, lsl #0
	.inst 0xd2800010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// str x17, [x0, #432]
	.inst 0xf900d811
	// str x16, [x0, #440]
	.inst 0xf900dc10
	// str x16, [x0, #448]
	.inst 0xf900e010
	// str x16, [x0, #456]
	.inst 0xf900e410
	// str x16, [x0, #464]
	.inst 0xf900e810
	// str x16, [x0, #472]
	.inst 0xf900ec10
	// str x16, [x0, #480]
	.inst 0xf900f010
	// str x16, [x0, #488]
	.inst 0xf900f410
	// str x16, [x0, #496]
	.inst 0xf900f810
	// movz x16, #130, lsl #0
	.inst 0xd2801050
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	20:
	// umov x14, v30.d[0]
	.inst 0x4e083fce
	// umov x15, v30.d[1]
	.inst 0x4e183fcf
	// add x27, x0, #1080
	.inst 0x9110e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsr x10, x9, #60
	.inst 0xd37cfd2a
	// extr x9, x9, x8, #60
	.inst 0x93c8f129
	// extr x8, x8, x7, #60
	.inst 0x93c7f108
	// extr x7, x7, x6, #60
	.inst 0x93c6f0e7
	// extr x6, x6, x5, #60
	.inst 0x93c5f0c6
	// extr x5, x5, x4, #60
	.inst 0x93c4f0a5
	// extr x4, x4, x3, #60
	.inst 0x93c3f084
	// extr x3, x3, x2, #60
	.inst 0x93c2f063
	// extr x2, x2, x1, #60
	.inst 0x93c1f042
	// lsl x1, x1, #4
	.inst 0xd37cec21
	// add x27, x0, #1080
	.inst 0x9110e01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// lsr x17, x10, #3
	.inst 0xd343fd51
	// sub x17, x17, #1
	.inst 0xd1000631
	// eor x17, x10, x17
	.inst 0xca110151
	// movz x16, #7, lsl #0
	.inst 0xd28000f0
	// and x17, x17, x16
	.inst 0x8a100231
	// dup v24.2d, x17
	.inst 0x4e080e38
	// add x16, x0, #1872
	.inst 0x911d4010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// dup v20.2d, x17
	.inst 0x4e080e34
	// movi v19.2d, #0
	.inst 0x6f00e413
	// movi v0.2d, #0
	.inst 0x6f00e400
	// movi v1.2d, #0
	.inst 0x6f00e401
	// movi v2.2d, #0
	.inst 0x6f00e402
	// movi v3.2d, #0
	.inst 0x6f00e403
	// movi v4.2d, #0
	.inst 0x6f00e404
	// movi v5.2d, #0
	.inst 0x6f00e405
	// movi v6.2d, #0
	.inst 0x6f00e406
	// movi v7.2d, #0
	.inst 0x6f00e407
	// movi v16.2d, #0
	.inst 0x6f00e410
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// add x16, x0, #936
	.inst 0x910ea010
	// str q0, [x16, #0]
	.inst 0x3d800200
	// str q1, [x16, #16]
	.inst 0x3d800601
	// str q2, [x16, #32]
	.inst 0x3d800a02
	// str q3, [x16, #48]
	.inst 0x3d800e03
	// str q4, [x16, #64]
	.inst 0x3d801204
	// str q5, [x16, #80]
	.inst 0x3d801605
	// str q6, [x16, #96]
	.inst 0x3d801a06
	// str q7, [x16, #112]
	.inst 0x3d801e07
	// str q16, [x16, #128]
	.inst 0x3d802210
	// add x27, x0, #1008
	.inst 0x910fc01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// movz x17, #8, lsl #0
	.inst 0xd2800111
	// subs x16, x10, x17
	.inst 0xeb110150
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// csel x1, x1, x16, hs
	.inst 0x9a902021
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// csel x2, x2, x16, hs
	.inst 0x9a902042
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// csel x3, x3, x16, hs
	.inst 0x9a902063
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// csel x4, x4, x16, hs
	.inst 0x9a902084
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// csel x5, x5, x16, hs
	.inst 0x9a9020a5
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// csel x6, x6, x16, hs
	.inst 0x9a9020c6
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// csel x7, x7, x16, hs
	.inst 0x9a9020e7
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// csel x8, x8, x16, hs
	.inst 0x9a902108
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// csel x9, x9, x16, hs
	.inst 0x9a902129
	// add x27, x0, #1008
	.inst 0x910fc01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// mov v30.d[0], x14
	.inst 0x4e081dde
	// mov v30.d[1], x15
	.inst 0x4e181dfe
	bl pd_vg_p521_dbl58
	bl pd_vg_p521_dbl58
	bl pd_vg_p521_dbl58
	bl pd_vg_p521_dbl58
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #576
	.inst 0x9109001b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #936
	.inst 0x910ea01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #1008
	.inst 0x910fc01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #576
	.inst 0x9109001b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #432
	.inst 0x9106c01b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #648
	.inst 0x910a201b
	bl pd_vg_p521_sqr58
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #648
	.inst 0x910a201b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// lsl x10, x10, #1
	.inst 0xd37ff94a
	// lsl x11, x11, #1
	.inst 0xd37ff96b
	// lsl x12, x12, #1
	.inst 0xd37ff98c
	// lsl x13, x13, #1
	.inst 0xd37ff9ad
	// lsl x14, x14, #1
	.inst 0xd37ff9ce
	// lsl x15, x15, #1
	.inst 0xd37ff9ef
	// lsl x19, x19, #1
	.inst 0xd37ffa73
	// lsl x20, x20, #1
	.inst 0xd37ffa94
	// lsl x21, x21, #1
	.inst 0xd37ffab5
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// sub x16, x16, x10
	.inst 0xcb0a0210
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// sub x16, x16, x11
	.inst 0xcb0b0210
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// sub x16, x16, x12
	.inst 0xcb0c0210
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// sub x16, x16, x13
	.inst 0xcb0d0210
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// sub x16, x16, x14
	.inst 0xcb0e0210
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// sub x16, x16, x15
	.inst 0xcb0f0210
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// sub x16, x16, x19
	.inst 0xcb130210
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// sub x16, x16, x20
	.inst 0xcb140210
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// sub x16, x16, x21
	.inst 0xcb150210
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #360]
	.inst 0xf940b410
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #368]
	.inst 0xf940b810
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #376]
	.inst 0xf940bc10
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #384]
	.inst 0xf940c010
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #392]
	.inst 0xf940c410
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #400]
	.inst 0xf940c810
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #408]
	.inst 0xf940cc10
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #416]
	.inst 0xf940d010
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #424]
	.inst 0xf940d410
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p521_sqr58_add
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #360]
	.inst 0xf940b410
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #368]
	.inst 0xf940b810
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #376]
	.inst 0xf940bc10
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #384]
	.inst 0xf940c010
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #392]
	.inst 0xf940c410
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #400]
	.inst 0xf940c810
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #408]
	.inst 0xf940cc10
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #416]
	.inst 0xf940d010
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #424]
	.inst 0xf940d410
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #360
	.inst 0x9105a01b
	bl pd_vg_p521_mul58_add
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// sub x16, x16, #1
	.inst 0xd1000610
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	cbnz x16, 20b
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1152
	.inst 0x9112001b
	// lsl x16, x1, #55
	.inst 0xd3492030
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x16, x1, #9
	.inst 0xd349fc30
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsl x16, x3, #43
	.inst 0xd3555070
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x16, x3, #21
	.inst 0xd355fc70
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsl x16, x5, #31
	.inst 0xd36180b0
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x16, x5, #33
	.inst 0xd361fcb0
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsl x16, x7, #19
	.inst 0xd36db0f0
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x16, x7, #45
	.inst 0xd36dfcf0
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsl x16, x9, #62
	.inst 0xd3420530
	// lsr x16, x16, #55
	.inst 0xd377fe10
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x16, x9, #2
	.inst 0xd342fd30
	// str x16, [x27, #72]
	.inst 0xf9002770
	// lsl x16, x2, #49
	.inst 0xd34f3850
	// str x16, [x27, #80]
	.inst 0xf9002b70
	// lsr x16, x2, #15
	.inst 0xd34ffc50
	// str x16, [x27, #88]
	.inst 0xf9002f70
	// lsl x16, x4, #37
	.inst 0xd35b6890
	// str x16, [x27, #96]
	.inst 0xf9003370
	// lsr x16, x4, #27
	.inst 0xd35bfc90
	// str x16, [x27, #104]
	.inst 0xf9003770
	// lsl x16, x6, #25
	.inst 0xd36798d0
	// str x16, [x27, #112]
	.inst 0xf9003b70
	// lsr x16, x6, #39
	.inst 0xd367fcd0
	// str x16, [x27, #120]
	.inst 0xf9003f70
	// lsl x16, x8, #13
	.inst 0xd373c910
	// str x16, [x27, #128]
	.inst 0xf9004370
	// lsr x16, x8, #51
	.inst 0xd373fd10
	// str x16, [x27, #136]
	.inst 0xf9004770
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1296
	.inst 0x9114401b
	// lsl x16, x1, #55
	.inst 0xd3492030
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x16, x1, #9
	.inst 0xd349fc30
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsl x16, x3, #43
	.inst 0xd3555070
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x16, x3, #21
	.inst 0xd355fc70
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsl x16, x5, #31
	.inst 0xd36180b0
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x16, x5, #33
	.inst 0xd361fcb0
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsl x16, x7, #19
	.inst 0xd36db0f0
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x16, x7, #45
	.inst 0xd36dfcf0
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsl x16, x9, #62
	.inst 0xd3420530
	// lsr x16, x16, #55
	.inst 0xd377fe10
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x16, x9, #2
	.inst 0xd342fd30
	// str x16, [x27, #72]
	.inst 0xf9002770
	// lsl x16, x2, #49
	.inst 0xd34f3850
	// str x16, [x27, #80]
	.inst 0xf9002b70
	// lsr x16, x2, #15
	.inst 0xd34ffc50
	// str x16, [x27, #88]
	.inst 0xf9002f70
	// lsl x16, x4, #37
	.inst 0xd35b6890
	// str x16, [x27, #96]
	.inst 0xf9003370
	// lsr x16, x4, #27
	.inst 0xd35bfc90
	// str x16, [x27, #104]
	.inst 0xf9003770
	// lsl x16, x6, #25
	.inst 0xd36798d0
	// str x16, [x27, #112]
	.inst 0xf9003b70
	// lsr x16, x6, #39
	.inst 0xd367fcd0
	// str x16, [x27, #120]
	.inst 0xf9003f70
	// lsl x16, x8, #13
	.inst 0xd373c910
	// str x16, [x27, #128]
	.inst 0xf9004370
	// lsr x16, x8, #51
	.inst 0xd373fd10
	// str x16, [x27, #136]
	.inst 0xf9004770
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	.inst 0xd503405f
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pd_m384_old
pd_m384_old:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// add x26, x0, #480
	.inst 0x9107801a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// add x26, x0, #528
	.inst 0x9108401a
	// ldp x1, x2, [x26, #0]
	.inst 0xa9400b41
	// ldp x8, x9, [x26, #16]
	.inst 0xa9412748
	// ldp x10, x16, [x26, #32]
	.inst 0xa942434a
	// subs x14, x1, x17
	.inst 0xeb11002e
	// sbcs x15, x2, x22
	.inst 0xfa16004f
	// sbcs x21, x8, x23
	.inst 0xfa170115
	// sbcs x4, x9, x11
	.inst 0xfa0b0124
	// sbcs x5, x10, x12
	.inst 0xfa0c0145
	// sbcs x6, x16, x13
	.inst 0xfa0d0206
	// movz x3, #1, lsl #0
	.inst 0xd2800023
	// and x3, x17, x3
	.inst 0x8a030223
	// movz x20, #1, lsl #0
	.inst 0xd2800034
	// subs x3, x3, x20
	.inst 0xeb140063
	// csel x17, x14, x17, hs
	.inst 0x9a9121d1
	// csel x22, x15, x22, hs
	.inst 0x9a9621f6
	// csel x23, x21, x23, hs
	.inst 0x9a9722b7
	// csel x11, x4, x11, hs
	.inst 0x9a8b208b
	// csel x12, x5, x12, hs
	.inst 0x9a8c20ac
	// csel x13, x6, x13, hs
	.inst 0x9a8d20cd
	// adds x17, x17, x1
	.inst 0xab010231
	// adcs x22, x22, x2
	.inst 0xba0202d6
	// adcs x23, x23, x8
	.inst 0xba0802f7
	// adcs x11, x11, x9
	.inst 0xba09016b
	// adcs x12, x12, x10
	.inst 0xba0a018c
	// adcs x13, x13, x16
	.inst 0xba1001ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// extr x24, x6, x13, #1
	.inst 0x93cd04d8
	// extr x16, x13, x12, #1
	.inst 0x93cc05b0
	// extr x10, x12, x11, #1
	.inst 0x93cb058a
	// extr x9, x11, x23, #1
	.inst 0x93d70569
	// extr x8, x23, x22, #1
	.inst 0x93d606e8
	// extr x2, x22, x17, #1
	.inst 0x93d106c2
	// lsl x1, x17, #63
	.inst 0xd3410221
	// add x28, x0, #576
	.inst 0x9109001c
	// stp x2, x8, [x28, #0]
	.inst 0xa9002382
	// stp x9, x10, [x28, #16]
	.inst 0xa9012b89
	// stp x16, x24, [x28, #32]
	.inst 0xa9026390
	// add x26, x0, #624
	.inst 0x9109c01a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// add x28, x0, #96
	.inst 0x9101801c
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #672
	.inst 0x910a801a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #720
	.inst 0x910b401a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// movz x16, #96, lsl #0
	.inst 0xd2800c10
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	20:
	// umov x4, v30.d[0]
	.inst 0x4e083fc4
	// umov x5, v30.d[1]
	.inst 0x4e183fc5
	// add x26, x0, #576
	.inst 0x9109001a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// lsr x24, x13, #60
	.inst 0xd37cfdb8
	// extr x16, x13, x12, #60
	.inst 0x93ccf1b0
	// extr x10, x12, x11, #60
	.inst 0x93cbf18a
	// extr x9, x11, x23, #60
	.inst 0x93d7f169
	// extr x8, x23, x22, #60
	.inst 0x93d6f2e8
	// extr x2, x22, x17, #60
	.inst 0x93d1f2c2
	// lsl x1, x17, #4
	.inst 0xd37cee21
	// add x28, x0, #576
	.inst 0x9109001c
	// stp x1, x2, [x28, #0]
	.inst 0xa9000b81
	// stp x8, x9, [x28, #16]
	.inst 0xa9012788
	// stp x10, x16, [x28, #32]
	.inst 0xa902438a
	// lsr x3, x24, #3
	.inst 0xd343ff03
	// sub x3, x3, #1
	.inst 0xd1000463
	// eor x1, x24, x3
	.inst 0xca030301
	// movz x2, #7, lsl #0
	.inst 0xd28000e2
	// and x1, x1, x2
	.inst 0x8a020021
	// lsr x3, x3, #63
	.inst 0xd37ffc63
	// dup v24.2d, x1
	.inst 0x4e080c38
	// add x16, x0, #1536
	.inst 0x91180010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// dup v20.2d, x17
	.inst 0x4e080e34
	// movi v19.2d, #0
	.inst 0x6f00e413
	// movi v0.2d, #0
	.inst 0x6f00e400
	// movi v1.2d, #0
	.inst 0x6f00e401
	// movi v2.2d, #0
	.inst 0x6f00e402
	// movi v3.2d, #0
	.inst 0x6f00e403
	// movi v4.2d, #0
	.inst 0x6f00e404
	// movi v5.2d, #0
	.inst 0x6f00e405
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// add x16, x0, #480
	.inst 0x91078010
	// str q0, [x16, #0]
	.inst 0x3d800200
	// str q1, [x16, #16]
	.inst 0x3d800601
	// str q2, [x16, #32]
	.inst 0x3d800a02
	// str q3, [x16, #48]
	.inst 0x3d800e03
	// str q4, [x16, #64]
	.inst 0x3d801204
	// str q5, [x16, #80]
	.inst 0x3d801605
	// add x26, x0, #528
	.inst 0x9108401a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// movn x24, #0, lsl #0
	.inst 0x92800018
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// subs x1, x14, x17
	.inst 0xeb1101c1
	// sbcs x2, x15, x22
	.inst 0xfa1601e2
	// sbcs x8, x21, x23
	.inst 0xfa1702a8
	// sbcs x9, x24, x11
	.inst 0xfa0b0309
	// sbcs x10, x24, x12
	.inst 0xfa0c030a
	// sbcs x16, x24, x13
	.inst 0xfa0d0310
	// movz x20, #1, lsl #0
	.inst 0xd2800034
	// subs x3, x3, x20
	.inst 0xeb140063
	// csel x17, x1, x17, hs
	.inst 0x9a912031
	// csel x22, x2, x22, hs
	.inst 0x9a962056
	// csel x23, x8, x23, hs
	.inst 0x9a972117
	// csel x11, x9, x11, hs
	.inst 0x9a8b212b
	// csel x12, x10, x12, hs
	.inst 0x9a8c214c
	// csel x13, x16, x13, hs
	.inst 0x9a8d220d
	// add x28, x0, #528
	.inst 0x9108401c
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	// mov v30.d[0], x4
	.inst 0x4e081c9e
	// mov v30.d[1], x5
	.inst 0x4e181cbe
	bl pd_vg_p384_plain_double
	bl pd_vg_p384_plain_double
	bl pd_vg_p384_plain_double
	bl pd_vg_p384_plain_double
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #480
	.inst 0x9107801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #528
	.inst 0x9108401a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_mul_neg
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_mul_neg
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #192
	.inst 0x9103001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_sqr_add
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_add
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_add
	// add x28, x0, #384
	.inst 0x9106001c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul_wide
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #192
	.inst 0x9103001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_mul_add
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// sub x16, x16, #1
	.inst 0xd1000610
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	cbnz x16, 20b
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pd_m384_new
pd_m384_new:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// add x26, x0, #480
	.inst 0x9107801a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// add x26, x0, #528
	.inst 0x9108401a
	// ldp x1, x2, [x26, #0]
	.inst 0xa9400b41
	// ldp x8, x9, [x26, #16]
	.inst 0xa9412748
	// ldp x10, x16, [x26, #32]
	.inst 0xa942434a
	// subs x14, x1, x17
	.inst 0xeb11002e
	// sbcs x15, x2, x22
	.inst 0xfa16004f
	// sbcs x21, x8, x23
	.inst 0xfa170115
	// sbcs x4, x9, x11
	.inst 0xfa0b0124
	// sbcs x5, x10, x12
	.inst 0xfa0c0145
	// sbcs x6, x16, x13
	.inst 0xfa0d0206
	// movz x3, #1, lsl #0
	.inst 0xd2800023
	// and x3, x17, x3
	.inst 0x8a030223
	// movz x20, #1, lsl #0
	.inst 0xd2800034
	// subs x3, x3, x20
	.inst 0xeb140063
	// csel x17, x14, x17, hs
	.inst 0x9a9121d1
	// csel x22, x15, x22, hs
	.inst 0x9a9621f6
	// csel x23, x21, x23, hs
	.inst 0x9a9722b7
	// csel x11, x4, x11, hs
	.inst 0x9a8b208b
	// csel x12, x5, x12, hs
	.inst 0x9a8c20ac
	// csel x13, x6, x13, hs
	.inst 0x9a8d20cd
	// adds x17, x17, x1
	.inst 0xab010231
	// adcs x22, x22, x2
	.inst 0xba0202d6
	// adcs x23, x23, x8
	.inst 0xba0802f7
	// adcs x11, x11, x9
	.inst 0xba09016b
	// adcs x12, x12, x10
	.inst 0xba0a018c
	// adcs x13, x13, x16
	.inst 0xba1001ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// extr x24, x6, x13, #1
	.inst 0x93cd04d8
	// extr x16, x13, x12, #1
	.inst 0x93cc05b0
	// extr x10, x12, x11, #1
	.inst 0x93cb058a
	// extr x9, x11, x23, #1
	.inst 0x93d70569
	// extr x8, x23, x22, #1
	.inst 0x93d606e8
	// extr x2, x22, x17, #1
	.inst 0x93d106c2
	// lsl x1, x17, #63
	.inst 0xd3410221
	// add x28, x0, #576
	.inst 0x9109001c
	// stp x2, x8, [x28, #0]
	.inst 0xa9002382
	// stp x9, x10, [x28, #16]
	.inst 0xa9012b89
	// stp x16, x24, [x28, #32]
	.inst 0xa9026390
	// add x26, x0, #624
	.inst 0x9109c01a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// add x28, x0, #96
	.inst 0x9101801c
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #672
	.inst 0x910a801a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #720
	.inst 0x910b401a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// movz x16, #77, lsl #0
	.inst 0xd28009b0
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	20:
	// umov x4, v30.d[0]
	.inst 0x4e083fc4
	// umov x5, v30.d[1]
	.inst 0x4e183fc5
	// add x26, x0, #576
	.inst 0x9109001a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// lsr x24, x13, #59
	.inst 0xd37bfdb8
	// extr x16, x13, x12, #59
	.inst 0x93ccedb0
	// extr x10, x12, x11, #59
	.inst 0x93cbed8a
	// extr x9, x11, x23, #59
	.inst 0x93d7ed69
	// extr x8, x23, x22, #59
	.inst 0x93d6eee8
	// extr x2, x22, x17, #59
	.inst 0x93d1eec2
	// lsl x1, x17, #5
	.inst 0xd37bea21
	// add x28, x0, #576
	.inst 0x9109001c
	// stp x1, x2, [x28, #0]
	.inst 0xa9000b81
	// stp x8, x9, [x28, #16]
	.inst 0xa9012788
	// stp x10, x16, [x28, #32]
	.inst 0xa902438a
	// lsr x3, x24, #4
	.inst 0xd344ff03
	// sub x3, x3, #1
	.inst 0xd1000463
	// eor x1, x24, x3
	.inst 0xca030301
	// movz x2, #15, lsl #0
	.inst 0xd28001e2
	// and x1, x1, x2
	.inst 0x8a020021
	// lsr x3, x3, #63
	.inst 0xd37ffc63
	// dup v24.2d, x1
	.inst 0x4e080c38
	// add x16, x0, #1536
	.inst 0x91180010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// dup v20.2d, x17
	.inst 0x4e080e34
	// movi v19.2d, #0
	.inst 0x6f00e413
	// movi v0.2d, #0
	.inst 0x6f00e400
	// movi v1.2d, #0
	.inst 0x6f00e401
	// movi v2.2d, #0
	.inst 0x6f00e402
	// movi v3.2d, #0
	.inst 0x6f00e403
	// movi v4.2d, #0
	.inst 0x6f00e404
	// movi v5.2d, #0
	.inst 0x6f00e405
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// add x16, x16, #96
	.inst 0x91018210
	// add x16, x0, #480
	.inst 0x91078010
	// str q0, [x16, #0]
	.inst 0x3d800200
	// str q1, [x16, #16]
	.inst 0x3d800601
	// str q2, [x16, #32]
	.inst 0x3d800a02
	// str q3, [x16, #48]
	.inst 0x3d800e03
	// str q4, [x16, #64]
	.inst 0x3d801204
	// str q5, [x16, #80]
	.inst 0x3d801605
	// add x26, x0, #528
	.inst 0x9108401a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// movn x24, #0, lsl #0
	.inst 0x92800018
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// subs x1, x14, x17
	.inst 0xeb1101c1
	// sbcs x2, x15, x22
	.inst 0xfa1601e2
	// sbcs x8, x21, x23
	.inst 0xfa1702a8
	// sbcs x9, x24, x11
	.inst 0xfa0b0309
	// sbcs x10, x24, x12
	.inst 0xfa0c030a
	// sbcs x16, x24, x13
	.inst 0xfa0d0310
	// movz x20, #1, lsl #0
	.inst 0xd2800034
	// subs x3, x3, x20
	.inst 0xeb140063
	// csel x17, x1, x17, hs
	.inst 0x9a912031
	// csel x22, x2, x22, hs
	.inst 0x9a962056
	// csel x23, x8, x23, hs
	.inst 0x9a972117
	// csel x11, x9, x11, hs
	.inst 0x9a8b212b
	// csel x12, x10, x12, hs
	.inst 0x9a8c214c
	// csel x13, x16, x13, hs
	.inst 0x9a8d220d
	// add x28, x0, #528
	.inst 0x9108401c
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	// mov v30.d[0], x4
	.inst 0x4e081c9e
	// mov v30.d[1], x5
	.inst 0x4e181cbe
	bl pd_vg_p384_plain_double
	bl pd_vg_p384_plain_double
	bl pd_vg_p384_plain_double
	bl pd_vg_p384_plain_double
	bl pd_vg_p384_plain_double
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #480
	.inst 0x9107801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #528
	.inst 0x9108401a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_mul_neg
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_mul_neg
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #192
	.inst 0x9103001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_sqr_add
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_add
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_add
	// add x28, x0, #384
	.inst 0x9106001c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul_wide
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #192
	.inst 0x9103001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_mul_add
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// sub x16, x16, #1
	.inst 0xd1000610
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	cbnz x16, 20b
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pd_t384_old
pd_t384_old:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// add x26, x0, #624
	.inst 0x9109c01a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// add x28, x0, #96
	.inst 0x9101801c
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #672
	.inst 0x910a801a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #720
	.inst 0x910b401a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1536
	.inst 0x9118001c
	// add x26, x0, #672
	.inst 0x910a801a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	bl pd_vg_p384_plain_double
	// add x28, x0, #1536
	.inst 0x9118001c
	// add x26, x0, #1536
	.inst 0x9118001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1584
	.inst 0x9118c01c
	// add x26, x0, #192
	.inst 0x9103001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_mul_neg
	// add x28, x0, #816
	.inst 0x910cc01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1536
	.inst 0x9118001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #816
	.inst 0x910cc01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #1536
	.inst 0x9118001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #1584
	.inst 0x9118c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1632
	.inst 0x9119801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1632
	.inst 0x9119801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1680
	.inst 0x911a401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #816
	.inst 0x910cc01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #864
	.inst 0x910d801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1632
	.inst 0x9119801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #864
	.inst 0x910d801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #1632
	.inst 0x9119801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #1680
	.inst 0x911a401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1728
	.inst 0x911b001c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1728
	.inst 0x911b001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1776
	.inst 0x911bc01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #864
	.inst 0x910d801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #912
	.inst 0x910e401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1728
	.inst 0x911b001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #912
	.inst 0x910e401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #1728
	.inst 0x911b001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #1776
	.inst 0x911bc01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1824
	.inst 0x911c801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1824
	.inst 0x911c801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1872
	.inst 0x911d401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #912
	.inst 0x910e401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #960
	.inst 0x910f001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1824
	.inst 0x911c801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #960
	.inst 0x910f001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #1824
	.inst 0x911c801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #1872
	.inst 0x911d401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1920
	.inst 0x911e001c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1920
	.inst 0x911e001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1968
	.inst 0x911ec01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #960
	.inst 0x910f001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1008
	.inst 0x910fc01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1920
	.inst 0x911e001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1008
	.inst 0x910fc01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #1920
	.inst 0x911e001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #1968
	.inst 0x911ec01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2016
	.inst 0x911f801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2016
	.inst 0x911f801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2064
	.inst 0x9120401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1008
	.inst 0x910fc01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1056
	.inst 0x9110801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2016
	.inst 0x911f801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1056
	.inst 0x9110801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2016
	.inst 0x911f801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2064
	.inst 0x9120401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2112
	.inst 0x9121001c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2112
	.inst 0x9121001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2160
	.inst 0x9121c01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1056
	.inst 0x9110801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1104
	.inst 0x9111401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2112
	.inst 0x9121001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1104
	.inst 0x9111401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2112
	.inst 0x9121001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2160
	.inst 0x9121c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2208
	.inst 0x9122801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2208
	.inst 0x9122801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2256
	.inst 0x9123401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1104
	.inst 0x9111401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2208
	.inst 0x9122801c
	// add x26, x0, #2208
	.inst 0x9122801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2256
	.inst 0x9123401c
	// add x26, x0, #2256
	.inst 0x9123401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1104
	.inst 0x9111401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2112
	.inst 0x9121001c
	// add x26, x0, #2112
	.inst 0x9121001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2160
	.inst 0x9121c01c
	// add x26, x0, #2160
	.inst 0x9121c01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1056
	.inst 0x9110801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2016
	.inst 0x911f801c
	// add x26, x0, #2016
	.inst 0x911f801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2064
	.inst 0x9120401c
	// add x26, x0, #2064
	.inst 0x9120401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1008
	.inst 0x910fc01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1920
	.inst 0x911e001c
	// add x26, x0, #1920
	.inst 0x911e001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1968
	.inst 0x911ec01c
	// add x26, x0, #1968
	.inst 0x911ec01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #960
	.inst 0x910f001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1824
	.inst 0x911c801c
	// add x26, x0, #1824
	.inst 0x911c801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1872
	.inst 0x911d401c
	// add x26, x0, #1872
	.inst 0x911d401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #912
	.inst 0x910e401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1728
	.inst 0x911b001c
	// add x26, x0, #1728
	.inst 0x911b001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1776
	.inst 0x911bc01c
	// add x26, x0, #1776
	.inst 0x911bc01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #864
	.inst 0x910d801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1632
	.inst 0x9119801c
	// add x26, x0, #1632
	.inst 0x9119801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1680
	.inst 0x911a401c
	// add x26, x0, #1680
	.inst 0x911a401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #816
	.inst 0x910cc01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1536
	.inst 0x9118001c
	// add x26, x0, #1536
	.inst 0x9118001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1584
	.inst 0x9118c01c
	// add x26, x0, #1584
	.inst 0x9118c01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pd_t384_new
pd_t384_new:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// add x26, x0, #624
	.inst 0x9109c01a
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// add x28, x0, #96
	.inst 0x9101801c
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #672
	.inst 0x910a801a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #720
	.inst 0x910b401a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1536
	.inst 0x9118001c
	// add x26, x0, #672
	.inst 0x910a801a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	bl pd_vg_p384_plain_double
	// add x28, x0, #1536
	.inst 0x9118001c
	// add x26, x0, #1536
	.inst 0x9118001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1584
	.inst 0x9118c01c
	// add x26, x0, #192
	.inst 0x9103001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_mul_neg
	// add x28, x0, #816
	.inst 0x910cc01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1536
	.inst 0x9118001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #816
	.inst 0x910cc01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #1536
	.inst 0x9118001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #1584
	.inst 0x9118c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1632
	.inst 0x9119801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1632
	.inst 0x9119801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1680
	.inst 0x911a401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #816
	.inst 0x910cc01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #864
	.inst 0x910d801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1632
	.inst 0x9119801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #864
	.inst 0x910d801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #1632
	.inst 0x9119801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #1680
	.inst 0x911a401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1728
	.inst 0x911b001c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1728
	.inst 0x911b001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1776
	.inst 0x911bc01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #864
	.inst 0x910d801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #912
	.inst 0x910e401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1728
	.inst 0x911b001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #912
	.inst 0x910e401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #1728
	.inst 0x911b001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #1776
	.inst 0x911bc01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1824
	.inst 0x911c801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1824
	.inst 0x911c801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1872
	.inst 0x911d401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #912
	.inst 0x910e401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #960
	.inst 0x910f001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1824
	.inst 0x911c801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #960
	.inst 0x910f001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #1824
	.inst 0x911c801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #1872
	.inst 0x911d401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1920
	.inst 0x911e001c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1920
	.inst 0x911e001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1968
	.inst 0x911ec01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #960
	.inst 0x910f001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1008
	.inst 0x910fc01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #1920
	.inst 0x911e001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1008
	.inst 0x910fc01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #1920
	.inst 0x911e001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #1968
	.inst 0x911ec01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2016
	.inst 0x911f801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2016
	.inst 0x911f801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2064
	.inst 0x9120401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1008
	.inst 0x910fc01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1056
	.inst 0x9110801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2016
	.inst 0x911f801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1056
	.inst 0x9110801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2016
	.inst 0x911f801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2064
	.inst 0x9120401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2112
	.inst 0x9121001c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2112
	.inst 0x9121001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2160
	.inst 0x9121c01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1056
	.inst 0x9110801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1104
	.inst 0x9111401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2112
	.inst 0x9121001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1104
	.inst 0x9111401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2112
	.inst 0x9121001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2160
	.inst 0x9121c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2208
	.inst 0x9122801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2208
	.inst 0x9122801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2256
	.inst 0x9123401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1104
	.inst 0x9111401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1152
	.inst 0x9112001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2208
	.inst 0x9122801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1152
	.inst 0x9112001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2208
	.inst 0x9122801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2256
	.inst 0x9123401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2304
	.inst 0x9124001c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2304
	.inst 0x9124001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2352
	.inst 0x9124c01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1152
	.inst 0x9112001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1200
	.inst 0x9112c01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2304
	.inst 0x9124001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1200
	.inst 0x9112c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2304
	.inst 0x9124001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2352
	.inst 0x9124c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2400
	.inst 0x9125801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2400
	.inst 0x9125801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2448
	.inst 0x9126401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1200
	.inst 0x9112c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1248
	.inst 0x9113801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2400
	.inst 0x9125801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1248
	.inst 0x9113801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2400
	.inst 0x9125801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2448
	.inst 0x9126401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2496
	.inst 0x9127001c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2496
	.inst 0x9127001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2544
	.inst 0x9127c01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1248
	.inst 0x9113801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1296
	.inst 0x9114401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2496
	.inst 0x9127001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1296
	.inst 0x9114401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2496
	.inst 0x9127001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2544
	.inst 0x9127c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2592
	.inst 0x9128801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2592
	.inst 0x9128801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2640
	.inst 0x9129401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1296
	.inst 0x9114401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1344
	.inst 0x9115001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2592
	.inst 0x9128801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1344
	.inst 0x9115001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2592
	.inst 0x9128801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2640
	.inst 0x9129401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2688
	.inst 0x912a001c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2688
	.inst 0x912a001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2736
	.inst 0x912ac01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1344
	.inst 0x9115001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1392
	.inst 0x9115c01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2688
	.inst 0x912a001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1392
	.inst 0x9115c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2688
	.inst 0x912a001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2736
	.inst 0x912ac01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2784
	.inst 0x912b801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2784
	.inst 0x912b801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2832
	.inst 0x912c401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1392
	.inst 0x9115c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1440
	.inst 0x9116801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2784
	.inst 0x912b801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1440
	.inst 0x9116801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2784
	.inst 0x912b801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2832
	.inst 0x912c401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2880
	.inst 0x912d001c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2880
	.inst 0x912d001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2928
	.inst 0x912dc01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1440
	.inst 0x9116801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1488
	.inst 0x9117401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2880
	.inst 0x912d001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #1488
	.inst 0x9117401a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #2880
	.inst 0x912d001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #2928
	.inst 0x912dc01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_add
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2976
	.inst 0x912e801c
	// add x26, x0, #144
	.inst 0x9102401a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #2976
	.inst 0x912e801b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #240
	.inst 0x9103c01a
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #3024
	.inst 0x912f401c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #48
	.inst 0x9100c01b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #1488
	.inst 0x9117401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #624
	.inst 0x9109c01b
	bl pd_vg_p384_plain_mul
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2976
	.inst 0x912e801c
	// add x26, x0, #2976
	.inst 0x912e801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #3024
	.inst 0x912f401c
	// add x26, x0, #3024
	.inst 0x912f401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1488
	.inst 0x9117401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2880
	.inst 0x912d001c
	// add x26, x0, #2880
	.inst 0x912d001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2928
	.inst 0x912dc01c
	// add x26, x0, #2928
	.inst 0x912dc01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1440
	.inst 0x9116801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2784
	.inst 0x912b801c
	// add x26, x0, #2784
	.inst 0x912b801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2832
	.inst 0x912c401c
	// add x26, x0, #2832
	.inst 0x912c401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1392
	.inst 0x9115c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2688
	.inst 0x912a001c
	// add x26, x0, #2688
	.inst 0x912a001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2736
	.inst 0x912ac01c
	// add x26, x0, #2736
	.inst 0x912ac01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1344
	.inst 0x9115001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2592
	.inst 0x9128801c
	// add x26, x0, #2592
	.inst 0x9128801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2640
	.inst 0x9129401c
	// add x26, x0, #2640
	.inst 0x9129401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1296
	.inst 0x9114401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2496
	.inst 0x9127001c
	// add x26, x0, #2496
	.inst 0x9127001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2544
	.inst 0x9127c01c
	// add x26, x0, #2544
	.inst 0x9127c01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1248
	.inst 0x9113801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2400
	.inst 0x9125801c
	// add x26, x0, #2400
	.inst 0x9125801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2448
	.inst 0x9126401c
	// add x26, x0, #2448
	.inst 0x9126401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1200
	.inst 0x9112c01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2304
	.inst 0x9124001c
	// add x26, x0, #2304
	.inst 0x9124001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2352
	.inst 0x9124c01c
	// add x26, x0, #2352
	.inst 0x9124c01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1152
	.inst 0x9112001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2208
	.inst 0x9122801c
	// add x26, x0, #2208
	.inst 0x9122801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2256
	.inst 0x9123401c
	// add x26, x0, #2256
	.inst 0x9123401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1104
	.inst 0x9111401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2112
	.inst 0x9121001c
	// add x26, x0, #2112
	.inst 0x9121001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2160
	.inst 0x9121c01c
	// add x26, x0, #2160
	.inst 0x9121c01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1056
	.inst 0x9110801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #2016
	.inst 0x911f801c
	// add x26, x0, #2016
	.inst 0x911f801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #2064
	.inst 0x9120401c
	// add x26, x0, #2064
	.inst 0x9120401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #1008
	.inst 0x910fc01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1920
	.inst 0x911e001c
	// add x26, x0, #1920
	.inst 0x911e001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1968
	.inst 0x911ec01c
	// add x26, x0, #1968
	.inst 0x911ec01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #960
	.inst 0x910f001b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1824
	.inst 0x911c801c
	// add x26, x0, #1824
	.inst 0x911c801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1872
	.inst 0x911d401c
	// add x26, x0, #1872
	.inst 0x911d401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #912
	.inst 0x910e401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1728
	.inst 0x911b001c
	// add x26, x0, #1728
	.inst 0x911b001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1776
	.inst 0x911bc01c
	// add x26, x0, #1776
	.inst 0x911bc01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #864
	.inst 0x910d801b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1632
	.inst 0x9119801c
	// add x26, x0, #1632
	.inst 0x9119801a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1680
	.inst 0x911a401c
	// add x26, x0, #1680
	.inst 0x911a401a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #576
	.inst 0x9109001c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #816
	.inst 0x910cc01b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #1536
	.inst 0x9118001c
	// add x26, x0, #1536
	.inst 0x9118001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #576
	.inst 0x9109001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// add x28, x0, #1584
	.inst 0x9118c01c
	// add x26, x0, #1584
	.inst 0x9118c01a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_mul
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pd_m521_old
pd_m521_old:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// add x27, x0, #1296
	.inst 0x9114401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1368
	.inst 0x9115601b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// subs x10, x10, x1
	.inst 0xeb01014a
	// sbcs x11, x11, x2
	.inst 0xfa02016b
	// sbcs x12, x12, x3
	.inst 0xfa03018c
	// sbcs x13, x13, x4
	.inst 0xfa0401ad
	// sbcs x14, x14, x5
	.inst 0xfa0501ce
	// sbcs x15, x15, x6
	.inst 0xfa0601ef
	// sbcs x19, x19, x7
	.inst 0xfa070273
	// sbcs x20, x20, x8
	.inst 0xfa080294
	// sbcs x21, x21, x9
	.inst 0xfa0902b5
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// and x16, x1, x17
	.inst 0x8a110030
	// subs x16, x16, x17
	.inst 0xeb110210
	// csel x1, x1, x10, hs
	.inst 0x9a8a2021
	// csel x2, x2, x11, hs
	.inst 0x9a8b2042
	// csel x3, x3, x12, hs
	.inst 0x9a8c2063
	// csel x4, x4, x13, hs
	.inst 0x9a8d2084
	// csel x5, x5, x14, hs
	.inst 0x9a8e20a5
	// csel x6, x6, x15, hs
	.inst 0x9a8f20c6
	// csel x7, x7, x19, hs
	.inst 0x9a9320e7
	// csel x8, x8, x20, hs
	.inst 0x9a942108
	// csel x9, x9, x21, hs
	.inst 0x9a952129
	// extr x9, x9, x8, #9
	.inst 0x93c82529
	// extr x8, x8, x7, #9
	.inst 0x93c72508
	// extr x7, x7, x6, #9
	.inst 0x93c624e7
	// extr x6, x6, x5, #9
	.inst 0x93c524c6
	// extr x5, x5, x4, #9
	.inst 0x93c424a5
	// extr x4, x4, x3, #9
	.inst 0x93c32484
	// extr x3, x3, x2, #9
	.inst 0x93c22463
	// extr x2, x2, x1, #9
	.inst 0x93c12442
	// lsl x1, x1, #55
	.inst 0xd3492021
	// add x27, x0, #1080
	.inst 0x9110e01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #1872
	.inst 0x911d401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #288
	.inst 0x9104801b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #1944
	.inst 0x911e601b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #360
	.inst 0x9105a01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// movz x16, #0, lsl #0
	.inst 0xd2800010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// str x17, [x0, #432]
	.inst 0xf900d811
	// str x16, [x0, #440]
	.inst 0xf900dc10
	// str x16, [x0, #448]
	.inst 0xf900e010
	// str x16, [x0, #456]
	.inst 0xf900e410
	// str x16, [x0, #464]
	.inst 0xf900e810
	// str x16, [x0, #472]
	.inst 0xf900ec10
	// str x16, [x0, #480]
	.inst 0xf900f010
	// str x16, [x0, #488]
	.inst 0xf900f410
	// str x16, [x0, #496]
	.inst 0xf900f810
	// movz x16, #130, lsl #0
	.inst 0xd2801050
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	20:
	// umov x14, v30.d[0]
	.inst 0x4e083fce
	// umov x15, v30.d[1]
	.inst 0x4e183fcf
	// add x27, x0, #1080
	.inst 0x9110e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsr x10, x9, #60
	.inst 0xd37cfd2a
	// extr x9, x9, x8, #60
	.inst 0x93c8f129
	// extr x8, x8, x7, #60
	.inst 0x93c7f108
	// extr x7, x7, x6, #60
	.inst 0x93c6f0e7
	// extr x6, x6, x5, #60
	.inst 0x93c5f0c6
	// extr x5, x5, x4, #60
	.inst 0x93c4f0a5
	// extr x4, x4, x3, #60
	.inst 0x93c3f084
	// extr x3, x3, x2, #60
	.inst 0x93c2f063
	// extr x2, x2, x1, #60
	.inst 0x93c1f042
	// lsl x1, x1, #4
	.inst 0xd37cec21
	// add x27, x0, #1080
	.inst 0x9110e01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// lsr x17, x10, #3
	.inst 0xd343fd51
	// sub x17, x17, #1
	.inst 0xd1000631
	// eor x17, x10, x17
	.inst 0xca110151
	// movz x16, #7, lsl #0
	.inst 0xd28000f0
	// and x17, x17, x16
	.inst 0x8a100231
	// dup v24.2d, x17
	.inst 0x4e080e38
	// add x16, x0, #1872
	.inst 0x911d4010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// dup v20.2d, x17
	.inst 0x4e080e34
	// movi v19.2d, #0
	.inst 0x6f00e413
	// movi v0.2d, #0
	.inst 0x6f00e400
	// movi v1.2d, #0
	.inst 0x6f00e401
	// movi v2.2d, #0
	.inst 0x6f00e402
	// movi v3.2d, #0
	.inst 0x6f00e403
	// movi v4.2d, #0
	.inst 0x6f00e404
	// movi v5.2d, #0
	.inst 0x6f00e405
	// movi v6.2d, #0
	.inst 0x6f00e406
	// movi v7.2d, #0
	.inst 0x6f00e407
	// movi v16.2d, #0
	.inst 0x6f00e410
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// add x16, x0, #936
	.inst 0x910ea010
	// str q0, [x16, #0]
	.inst 0x3d800200
	// str q1, [x16, #16]
	.inst 0x3d800601
	// str q2, [x16, #32]
	.inst 0x3d800a02
	// str q3, [x16, #48]
	.inst 0x3d800e03
	// str q4, [x16, #64]
	.inst 0x3d801204
	// str q5, [x16, #80]
	.inst 0x3d801605
	// str q6, [x16, #96]
	.inst 0x3d801a06
	// str q7, [x16, #112]
	.inst 0x3d801e07
	// str q16, [x16, #128]
	.inst 0x3d802210
	// add x27, x0, #1008
	.inst 0x910fc01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// movz x17, #8, lsl #0
	.inst 0xd2800111
	// subs x16, x10, x17
	.inst 0xeb110150
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// csel x1, x1, x16, hs
	.inst 0x9a902021
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// csel x2, x2, x16, hs
	.inst 0x9a902042
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// csel x3, x3, x16, hs
	.inst 0x9a902063
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// csel x4, x4, x16, hs
	.inst 0x9a902084
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// csel x5, x5, x16, hs
	.inst 0x9a9020a5
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// csel x6, x6, x16, hs
	.inst 0x9a9020c6
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// csel x7, x7, x16, hs
	.inst 0x9a9020e7
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// csel x8, x8, x16, hs
	.inst 0x9a902108
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// csel x9, x9, x16, hs
	.inst 0x9a902129
	// add x27, x0, #1008
	.inst 0x910fc01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// mov v30.d[0], x14
	.inst 0x4e081dde
	// mov v30.d[1], x15
	.inst 0x4e181dfe
	bl pd_vg_p521_dbl58
	bl pd_vg_p521_dbl58
	bl pd_vg_p521_dbl58
	bl pd_vg_p521_dbl58
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #576
	.inst 0x9109001b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #936
	.inst 0x910ea01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #1008
	.inst 0x910fc01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #576
	.inst 0x9109001b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #432
	.inst 0x9106c01b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #648
	.inst 0x910a201b
	bl pd_vg_p521_sqr58
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #648
	.inst 0x910a201b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// lsl x10, x10, #1
	.inst 0xd37ff94a
	// lsl x11, x11, #1
	.inst 0xd37ff96b
	// lsl x12, x12, #1
	.inst 0xd37ff98c
	// lsl x13, x13, #1
	.inst 0xd37ff9ad
	// lsl x14, x14, #1
	.inst 0xd37ff9ce
	// lsl x15, x15, #1
	.inst 0xd37ff9ef
	// lsl x19, x19, #1
	.inst 0xd37ffa73
	// lsl x20, x20, #1
	.inst 0xd37ffa94
	// lsl x21, x21, #1
	.inst 0xd37ffab5
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// sub x16, x16, x10
	.inst 0xcb0a0210
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// sub x16, x16, x11
	.inst 0xcb0b0210
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// sub x16, x16, x12
	.inst 0xcb0c0210
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// sub x16, x16, x13
	.inst 0xcb0d0210
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// sub x16, x16, x14
	.inst 0xcb0e0210
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// sub x16, x16, x15
	.inst 0xcb0f0210
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// sub x16, x16, x19
	.inst 0xcb130210
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// sub x16, x16, x20
	.inst 0xcb140210
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// sub x16, x16, x21
	.inst 0xcb150210
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #360]
	.inst 0xf940b410
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #368]
	.inst 0xf940b810
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #376]
	.inst 0xf940bc10
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #384]
	.inst 0xf940c010
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #392]
	.inst 0xf940c410
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #400]
	.inst 0xf940c810
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #408]
	.inst 0xf940cc10
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #416]
	.inst 0xf940d010
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #424]
	.inst 0xf940d410
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p521_sqr58_add
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #360]
	.inst 0xf940b410
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #368]
	.inst 0xf940b810
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #376]
	.inst 0xf940bc10
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #384]
	.inst 0xf940c010
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #392]
	.inst 0xf940c410
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #400]
	.inst 0xf940c810
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #408]
	.inst 0xf940cc10
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #416]
	.inst 0xf940d010
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #424]
	.inst 0xf940d410
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #360
	.inst 0x9105a01b
	bl pd_vg_p521_mul58_add
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// sub x16, x16, #1
	.inst 0xd1000610
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	cbnz x16, 20b
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1152
	.inst 0x9112001b
	// lsl x16, x1, #55
	.inst 0xd3492030
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x16, x1, #9
	.inst 0xd349fc30
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsl x16, x3, #43
	.inst 0xd3555070
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x16, x3, #21
	.inst 0xd355fc70
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsl x16, x5, #31
	.inst 0xd36180b0
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x16, x5, #33
	.inst 0xd361fcb0
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsl x16, x7, #19
	.inst 0xd36db0f0
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x16, x7, #45
	.inst 0xd36dfcf0
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsl x16, x9, #62
	.inst 0xd3420530
	// lsr x16, x16, #55
	.inst 0xd377fe10
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x16, x9, #2
	.inst 0xd342fd30
	// str x16, [x27, #72]
	.inst 0xf9002770
	// lsl x16, x2, #49
	.inst 0xd34f3850
	// str x16, [x27, #80]
	.inst 0xf9002b70
	// lsr x16, x2, #15
	.inst 0xd34ffc50
	// str x16, [x27, #88]
	.inst 0xf9002f70
	// lsl x16, x4, #37
	.inst 0xd35b6890
	// str x16, [x27, #96]
	.inst 0xf9003370
	// lsr x16, x4, #27
	.inst 0xd35bfc90
	// str x16, [x27, #104]
	.inst 0xf9003770
	// lsl x16, x6, #25
	.inst 0xd36798d0
	// str x16, [x27, #112]
	.inst 0xf9003b70
	// lsr x16, x6, #39
	.inst 0xd367fcd0
	// str x16, [x27, #120]
	.inst 0xf9003f70
	// lsl x16, x8, #13
	.inst 0xd373c910
	// str x16, [x27, #128]
	.inst 0xf9004370
	// lsr x16, x8, #51
	.inst 0xd373fd10
	// str x16, [x27, #136]
	.inst 0xf9004770
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1296
	.inst 0x9114401b
	// lsl x16, x1, #55
	.inst 0xd3492030
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x16, x1, #9
	.inst 0xd349fc30
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsl x16, x3, #43
	.inst 0xd3555070
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x16, x3, #21
	.inst 0xd355fc70
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsl x16, x5, #31
	.inst 0xd36180b0
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x16, x5, #33
	.inst 0xd361fcb0
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsl x16, x7, #19
	.inst 0xd36db0f0
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x16, x7, #45
	.inst 0xd36dfcf0
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsl x16, x9, #62
	.inst 0xd3420530
	// lsr x16, x16, #55
	.inst 0xd377fe10
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x16, x9, #2
	.inst 0xd342fd30
	// str x16, [x27, #72]
	.inst 0xf9002770
	// lsl x16, x2, #49
	.inst 0xd34f3850
	// str x16, [x27, #80]
	.inst 0xf9002b70
	// lsr x16, x2, #15
	.inst 0xd34ffc50
	// str x16, [x27, #88]
	.inst 0xf9002f70
	// lsl x16, x4, #37
	.inst 0xd35b6890
	// str x16, [x27, #96]
	.inst 0xf9003370
	// lsr x16, x4, #27
	.inst 0xd35bfc90
	// str x16, [x27, #104]
	.inst 0xf9003770
	// lsl x16, x6, #25
	.inst 0xd36798d0
	// str x16, [x27, #112]
	.inst 0xf9003b70
	// lsr x16, x6, #39
	.inst 0xd367fcd0
	// str x16, [x27, #120]
	.inst 0xf9003f70
	// lsl x16, x8, #13
	.inst 0xd373c910
	// str x16, [x27, #128]
	.inst 0xf9004370
	// lsr x16, x8, #51
	.inst 0xd373fd10
	// str x16, [x27, #136]
	.inst 0xf9004770
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pd_m521_new
pd_m521_new:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// add x27, x0, #1296
	.inst 0x9114401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1368
	.inst 0x9115601b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// subs x10, x10, x1
	.inst 0xeb01014a
	// sbcs x11, x11, x2
	.inst 0xfa02016b
	// sbcs x12, x12, x3
	.inst 0xfa03018c
	// sbcs x13, x13, x4
	.inst 0xfa0401ad
	// sbcs x14, x14, x5
	.inst 0xfa0501ce
	// sbcs x15, x15, x6
	.inst 0xfa0601ef
	// sbcs x19, x19, x7
	.inst 0xfa070273
	// sbcs x20, x20, x8
	.inst 0xfa080294
	// sbcs x21, x21, x9
	.inst 0xfa0902b5
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// and x16, x1, x17
	.inst 0x8a110030
	// subs x16, x16, x17
	.inst 0xeb110210
	// csel x1, x1, x10, hs
	.inst 0x9a8a2021
	// csel x2, x2, x11, hs
	.inst 0x9a8b2042
	// csel x3, x3, x12, hs
	.inst 0x9a8c2063
	// csel x4, x4, x13, hs
	.inst 0x9a8d2084
	// csel x5, x5, x14, hs
	.inst 0x9a8e20a5
	// csel x6, x6, x15, hs
	.inst 0x9a8f20c6
	// csel x7, x7, x19, hs
	.inst 0x9a9320e7
	// csel x8, x8, x20, hs
	.inst 0x9a942108
	// csel x9, x9, x21, hs
	.inst 0x9a952129
	// extr x9, x9, x8, #9
	.inst 0x93c82529
	// extr x8, x8, x7, #9
	.inst 0x93c72508
	// extr x7, x7, x6, #9
	.inst 0x93c624e7
	// extr x6, x6, x5, #9
	.inst 0x93c524c6
	// extr x5, x5, x4, #9
	.inst 0x93c424a5
	// extr x4, x4, x3, #9
	.inst 0x93c32484
	// extr x3, x3, x2, #9
	.inst 0x93c22463
	// extr x2, x2, x1, #9
	.inst 0x93c12442
	// lsl x1, x1, #55
	.inst 0xd3492021
	// add x27, x0, #1080
	.inst 0x9110e01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #1872
	.inst 0x911d401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #288
	.inst 0x9104801b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #1944
	.inst 0x911e601b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #360
	.inst 0x9105a01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// movz x16, #0, lsl #0
	.inst 0xd2800010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// str x17, [x0, #432]
	.inst 0xf900d811
	// str x16, [x0, #440]
	.inst 0xf900dc10
	// str x16, [x0, #448]
	.inst 0xf900e010
	// str x16, [x0, #456]
	.inst 0xf900e410
	// str x16, [x0, #464]
	.inst 0xf900e810
	// str x16, [x0, #472]
	.inst 0xf900ec10
	// str x16, [x0, #480]
	.inst 0xf900f010
	// str x16, [x0, #488]
	.inst 0xf900f410
	// str x16, [x0, #496]
	.inst 0xf900f810
	// movz x16, #104, lsl #0
	.inst 0xd2800d10
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	20:
	// umov x14, v30.d[0]
	.inst 0x4e083fce
	// umov x15, v30.d[1]
	.inst 0x4e183fcf
	// add x27, x0, #1080
	.inst 0x9110e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsr x10, x9, #59
	.inst 0xd37bfd2a
	// extr x9, x9, x8, #59
	.inst 0x93c8ed29
	// extr x8, x8, x7, #59
	.inst 0x93c7ed08
	// extr x7, x7, x6, #59
	.inst 0x93c6ece7
	// extr x6, x6, x5, #59
	.inst 0x93c5ecc6
	// extr x5, x5, x4, #59
	.inst 0x93c4eca5
	// extr x4, x4, x3, #59
	.inst 0x93c3ec84
	// extr x3, x3, x2, #59
	.inst 0x93c2ec63
	// extr x2, x2, x1, #59
	.inst 0x93c1ec42
	// lsl x1, x1, #5
	.inst 0xd37be821
	// add x27, x0, #1080
	.inst 0x9110e01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// lsr x17, x10, #4
	.inst 0xd344fd51
	// sub x17, x17, #1
	.inst 0xd1000631
	// eor x17, x10, x17
	.inst 0xca110151
	// movz x16, #15, lsl #0
	.inst 0xd28001f0
	// and x17, x17, x16
	.inst 0x8a100231
	// dup v24.2d, x17
	.inst 0x4e080e38
	// add x16, x0, #1872
	.inst 0x911d4010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// dup v20.2d, x17
	.inst 0x4e080e34
	// movi v19.2d, #0
	.inst 0x6f00e413
	// movi v0.2d, #0
	.inst 0x6f00e400
	// movi v1.2d, #0
	.inst 0x6f00e401
	// movi v2.2d, #0
	.inst 0x6f00e402
	// movi v3.2d, #0
	.inst 0x6f00e403
	// movi v4.2d, #0
	.inst 0x6f00e404
	// movi v5.2d, #0
	.inst 0x6f00e405
	// movi v6.2d, #0
	.inst 0x6f00e406
	// movi v7.2d, #0
	.inst 0x6f00e407
	// movi v16.2d, #0
	.inst 0x6f00e410
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// cmeq v18.2d, v19.2d, v24.2d
	.inst 0x6ef88e72
	// add v19.2d, v19.2d, v20.2d
	.inst 0x4ef48673
	// ldr q17, [x16, #0]
	.inst 0x3dc00211
	// bit v0.16b, v17.16b, v18.16b
	.inst 0x6eb21e20
	// ldr q17, [x16, #16]
	.inst 0x3dc00611
	// bit v1.16b, v17.16b, v18.16b
	.inst 0x6eb21e21
	// ldr q17, [x16, #32]
	.inst 0x3dc00a11
	// bit v2.16b, v17.16b, v18.16b
	.inst 0x6eb21e22
	// ldr q17, [x16, #48]
	.inst 0x3dc00e11
	// bit v3.16b, v17.16b, v18.16b
	.inst 0x6eb21e23
	// ldr q17, [x16, #64]
	.inst 0x3dc01211
	// bit v4.16b, v17.16b, v18.16b
	.inst 0x6eb21e24
	// ldr q17, [x16, #80]
	.inst 0x3dc01611
	// bit v5.16b, v17.16b, v18.16b
	.inst 0x6eb21e25
	// ldr q17, [x16, #96]
	.inst 0x3dc01a11
	// bit v6.16b, v17.16b, v18.16b
	.inst 0x6eb21e26
	// ldr q17, [x16, #112]
	.inst 0x3dc01e11
	// bit v7.16b, v17.16b, v18.16b
	.inst 0x6eb21e27
	// ldr q17, [x16, #128]
	.inst 0x3dc02211
	// bit v16.16b, v17.16b, v18.16b
	.inst 0x6eb21e30
	// add x16, x16, #216
	.inst 0x91036210
	// add x16, x0, #936
	.inst 0x910ea010
	// str q0, [x16, #0]
	.inst 0x3d800200
	// str q1, [x16, #16]
	.inst 0x3d800601
	// str q2, [x16, #32]
	.inst 0x3d800a02
	// str q3, [x16, #48]
	.inst 0x3d800e03
	// str q4, [x16, #64]
	.inst 0x3d801204
	// str q5, [x16, #80]
	.inst 0x3d801605
	// str q6, [x16, #96]
	.inst 0x3d801a06
	// str q7, [x16, #112]
	.inst 0x3d801e07
	// str q16, [x16, #128]
	.inst 0x3d802210
	// add x27, x0, #1008
	.inst 0x910fc01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// movz x17, #16, lsl #0
	.inst 0xd2800211
	// subs x16, x10, x17
	.inst 0xeb110150
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// csel x1, x1, x16, hs
	.inst 0x9a902021
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// csel x2, x2, x16, hs
	.inst 0x9a902042
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// csel x3, x3, x16, hs
	.inst 0x9a902063
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// csel x4, x4, x16, hs
	.inst 0x9a902084
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// csel x5, x5, x16, hs
	.inst 0x9a9020a5
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// csel x6, x6, x16, hs
	.inst 0x9a9020c6
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// csel x7, x7, x16, hs
	.inst 0x9a9020e7
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// csel x8, x8, x16, hs
	.inst 0x9a902108
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// csel x9, x9, x16, hs
	.inst 0x9a902129
	// add x27, x0, #1008
	.inst 0x910fc01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// mov v30.d[0], x14
	.inst 0x4e081dde
	// mov v30.d[1], x15
	.inst 0x4e181dfe
	bl pd_vg_p521_dbl58
	bl pd_vg_p521_dbl58
	bl pd_vg_p521_dbl58
	bl pd_vg_p521_dbl58
	bl pd_vg_p521_dbl58
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #576
	.inst 0x9109001b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #936
	.inst 0x910ea01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #1008
	.inst 0x910fc01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #576
	.inst 0x9109001b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #432
	.inst 0x9106c01b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #648
	.inst 0x910a201b
	bl pd_vg_p521_sqr58
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #648
	.inst 0x910a201b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// lsl x10, x10, #1
	.inst 0xd37ff94a
	// lsl x11, x11, #1
	.inst 0xd37ff96b
	// lsl x12, x12, #1
	.inst 0xd37ff98c
	// lsl x13, x13, #1
	.inst 0xd37ff9ad
	// lsl x14, x14, #1
	.inst 0xd37ff9ce
	// lsl x15, x15, #1
	.inst 0xd37ff9ef
	// lsl x19, x19, #1
	.inst 0xd37ffa73
	// lsl x20, x20, #1
	.inst 0xd37ffa94
	// lsl x21, x21, #1
	.inst 0xd37ffab5
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// sub x16, x16, x10
	.inst 0xcb0a0210
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// sub x16, x16, x11
	.inst 0xcb0b0210
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// sub x16, x16, x12
	.inst 0xcb0c0210
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// sub x16, x16, x13
	.inst 0xcb0d0210
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// sub x16, x16, x14
	.inst 0xcb0e0210
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// sub x16, x16, x15
	.inst 0xcb0f0210
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// sub x16, x16, x19
	.inst 0xcb130210
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// sub x16, x16, x20
	.inst 0xcb140210
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// sub x16, x16, x21
	.inst 0xcb150210
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #360]
	.inst 0xf940b410
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #368]
	.inst 0xf940b810
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #376]
	.inst 0xf940bc10
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #384]
	.inst 0xf940c010
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #392]
	.inst 0xf940c410
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #400]
	.inst 0xf940c810
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #408]
	.inst 0xf940cc10
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #416]
	.inst 0xf940d010
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #424]
	.inst 0xf940d410
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p521_sqr58_add
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #360]
	.inst 0xf940b410
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #368]
	.inst 0xf940b810
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #376]
	.inst 0xf940bc10
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #384]
	.inst 0xf940c010
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #392]
	.inst 0xf940c410
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #400]
	.inst 0xf940c810
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #408]
	.inst 0xf940cc10
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #416]
	.inst 0xf940d010
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #424]
	.inst 0xf940d410
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #360
	.inst 0x9105a01b
	bl pd_vg_p521_mul58_add
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// sub x16, x16, #1
	.inst 0xd1000610
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	cbnz x16, 20b
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1152
	.inst 0x9112001b
	// lsl x16, x1, #55
	.inst 0xd3492030
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x16, x1, #9
	.inst 0xd349fc30
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsl x16, x3, #43
	.inst 0xd3555070
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x16, x3, #21
	.inst 0xd355fc70
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsl x16, x5, #31
	.inst 0xd36180b0
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x16, x5, #33
	.inst 0xd361fcb0
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsl x16, x7, #19
	.inst 0xd36db0f0
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x16, x7, #45
	.inst 0xd36dfcf0
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsl x16, x9, #62
	.inst 0xd3420530
	// lsr x16, x16, #55
	.inst 0xd377fe10
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x16, x9, #2
	.inst 0xd342fd30
	// str x16, [x27, #72]
	.inst 0xf9002770
	// lsl x16, x2, #49
	.inst 0xd34f3850
	// str x16, [x27, #80]
	.inst 0xf9002b70
	// lsr x16, x2, #15
	.inst 0xd34ffc50
	// str x16, [x27, #88]
	.inst 0xf9002f70
	// lsl x16, x4, #37
	.inst 0xd35b6890
	// str x16, [x27, #96]
	.inst 0xf9003370
	// lsr x16, x4, #27
	.inst 0xd35bfc90
	// str x16, [x27, #104]
	.inst 0xf9003770
	// lsl x16, x6, #25
	.inst 0xd36798d0
	// str x16, [x27, #112]
	.inst 0xf9003b70
	// lsr x16, x6, #39
	.inst 0xd367fcd0
	// str x16, [x27, #120]
	.inst 0xf9003f70
	// lsl x16, x8, #13
	.inst 0xd373c910
	// str x16, [x27, #128]
	.inst 0xf9004370
	// lsr x16, x8, #51
	.inst 0xd373fd10
	// str x16, [x27, #136]
	.inst 0xf9004770
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1296
	.inst 0x9114401b
	// lsl x16, x1, #55
	.inst 0xd3492030
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x16, x1, #9
	.inst 0xd349fc30
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsl x16, x3, #43
	.inst 0xd3555070
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x16, x3, #21
	.inst 0xd355fc70
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsl x16, x5, #31
	.inst 0xd36180b0
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x16, x5, #33
	.inst 0xd361fcb0
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsl x16, x7, #19
	.inst 0xd36db0f0
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x16, x7, #45
	.inst 0xd36dfcf0
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsl x16, x9, #62
	.inst 0xd3420530
	// lsr x16, x16, #55
	.inst 0xd377fe10
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x16, x9, #2
	.inst 0xd342fd30
	// str x16, [x27, #72]
	.inst 0xf9002770
	// lsl x16, x2, #49
	.inst 0xd34f3850
	// str x16, [x27, #80]
	.inst 0xf9002b70
	// lsr x16, x2, #15
	.inst 0xd34ffc50
	// str x16, [x27, #88]
	.inst 0xf9002f70
	// lsl x16, x4, #37
	.inst 0xd35b6890
	// str x16, [x27, #96]
	.inst 0xf9003370
	// lsr x16, x4, #27
	.inst 0xd35bfc90
	// str x16, [x27, #104]
	.inst 0xf9003770
	// lsl x16, x6, #25
	.inst 0xd36798d0
	// str x16, [x27, #112]
	.inst 0xf9003b70
	// lsr x16, x6, #39
	.inst 0xd367fcd0
	// str x16, [x27, #120]
	.inst 0xf9003f70
	// lsl x16, x8, #13
	.inst 0xd373c910
	// str x16, [x27, #128]
	.inst 0xf9004370
	// lsr x16, x8, #51
	.inst 0xd373fd10
	// str x16, [x27, #136]
	.inst 0xf9004770
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pd_t521_old
pd_t521_old:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// movn x28, #0, lsl #0
	.inst 0x9280001c
	// lsr x28, x28, #6
	.inst 0xd346ff9c
	// add x27, x0, #1152
	.inst 0x9112001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x16, x1, #9
	.inst 0xd377d830
	// lsr x16, x16, #7
	.inst 0xd347fe10
	// extr x1, x2, x1, #55
	.inst 0x93c1dc41
	// and x1, x1, x28
	.inst 0x8a1c0021
	// extr x2, x3, x2, #49
	.inst 0x93c2c462
	// and x2, x2, x28
	.inst 0x8a1c0042
	// extr x3, x4, x3, #43
	.inst 0x93c3ac83
	// and x3, x3, x28
	.inst 0x8a1c0063
	// extr x4, x5, x4, #37
	.inst 0x93c494a4
	// and x4, x4, x28
	.inst 0x8a1c0084
	// extr x5, x6, x5, #31
	.inst 0x93c57cc5
	// and x5, x5, x28
	.inst 0x8a1c00a5
	// extr x6, x7, x6, #25
	.inst 0x93c664e6
	// and x6, x6, x28
	.inst 0x8a1c00c6
	// extr x7, x8, x7, #19
	.inst 0x93c74d07
	// and x7, x7, x28
	.inst 0x8a1c00e7
	// extr x8, x9, x8, #13
	.inst 0x93c83528
	// and x8, x8, x28
	.inst 0x8a1c0108
	// lsr x9, x9, #7
	.inst 0xd347fd29
	// add x9, x9, x16
	.inst 0x8b100129
	// add x27, x0, #288
	.inst 0x9104801b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #1224
	.inst 0x9113201b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x16, x1, #9
	.inst 0xd377d830
	// lsr x16, x16, #7
	.inst 0xd347fe10
	// extr x1, x2, x1, #55
	.inst 0x93c1dc41
	// and x1, x1, x28
	.inst 0x8a1c0021
	// extr x2, x3, x2, #49
	.inst 0x93c2c462
	// and x2, x2, x28
	.inst 0x8a1c0042
	// extr x3, x4, x3, #43
	.inst 0x93c3ac83
	// and x3, x3, x28
	.inst 0x8a1c0063
	// extr x4, x5, x4, #37
	.inst 0x93c494a4
	// and x4, x4, x28
	.inst 0x8a1c0084
	// extr x5, x6, x5, #31
	.inst 0x93c57cc5
	// and x5, x5, x28
	.inst 0x8a1c00a5
	// extr x6, x7, x6, #25
	.inst 0x93c664e6
	// and x6, x6, x28
	.inst 0x8a1c00c6
	// extr x7, x8, x7, #19
	.inst 0x93c74d07
	// and x7, x7, x28
	.inst 0x8a1c00e7
	// extr x8, x9, x8, #13
	.inst 0x93c83528
	// and x8, x8, x28
	.inst 0x8a1c0108
	// lsr x9, x9, #7
	.inst 0xd347fd29
	// add x9, x9, x16
	.inst 0x8b100129
	// add x27, x0, #360
	.inst 0x9105a01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1872
	.inst 0x911d401b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1944
	.inst 0x911e601b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// movz x16, #0, lsl #0
	.inst 0xd2800010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// str x17, [x0, #432]
	.inst 0xf900d811
	// str x16, [x0, #440]
	.inst 0xf900dc10
	// str x16, [x0, #448]
	.inst 0xf900e010
	// str x16, [x0, #456]
	.inst 0xf900e410
	// str x16, [x0, #464]
	.inst 0xf900e810
	// str x16, [x0, #472]
	.inst 0xf900ec10
	// str x16, [x0, #480]
	.inst 0xf900f010
	// str x16, [x0, #488]
	.inst 0xf900f410
	// str x16, [x0, #496]
	.inst 0xf900f810
	bl pd_vg_p521_dbl58
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// lsl x10, x10, #2
	.inst 0xd37ef54a
	// lsl x11, x11, #2
	.inst 0xd37ef56b
	// lsl x12, x12, #2
	.inst 0xd37ef58c
	// lsl x13, x13, #2
	.inst 0xd37ef5ad
	// lsl x14, x14, #2
	.inst 0xd37ef5ce
	// lsl x15, x15, #2
	.inst 0xd37ef5ef
	// lsl x19, x19, #2
	.inst 0xd37ef673
	// lsl x20, x20, #2
	.inst 0xd37ef694
	// lsl x21, x21, #2
	.inst 0xd37ef6b5
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x1, x1, #1
	.inst 0xd37ff821
	// lsl x2, x2, #1
	.inst 0xd37ff842
	// lsl x3, x3, #1
	.inst 0xd37ff863
	// lsl x4, x4, #1
	.inst 0xd37ff884
	// lsl x5, x5, #1
	.inst 0xd37ff8a5
	// lsl x6, x6, #1
	.inst 0xd37ff8c6
	// lsl x7, x7, #1
	.inst 0xd37ff8e7
	// lsl x8, x8, #1
	.inst 0xd37ff908
	// lsl x9, x9, #1
	.inst 0xd37ff929
	// add x27, x0, #792
	.inst 0x910c601b
	bl pd_vg_p521_mul58
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #720]
	.inst 0xf9416810
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #728]
	.inst 0xf9416c10
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #736]
	.inst 0xf9417010
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #744]
	.inst 0xf9417410
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #752]
	.inst 0xf9417810
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #760]
	.inst 0xf9417c10
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #768]
	.inst 0xf9418010
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #776]
	.inst 0xf9418410
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #784]
	.inst 0xf9418810
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #432
	.inst 0x9106c01b
	bl pd_vg_p521_mul58
	// movz x16, #7, lsl #0
	.inst 0xd28000f0
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	20:
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #720]
	.inst 0xf9416810
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #728]
	.inst 0xf9416c10
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #736]
	.inst 0xf9417010
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #744]
	.inst 0xf9417410
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #752]
	.inst 0xf9417810
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #760]
	.inst 0xf9417c10
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #768]
	.inst 0xf9418010
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #776]
	.inst 0xf9418410
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #784]
	.inst 0xf9418810
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #720
	.inst 0x910b401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// sub x16, x16, x10
	.inst 0xcb0a0210
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// sub x16, x16, x11
	.inst 0xcb0b0210
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// sub x16, x16, x12
	.inst 0xcb0c0210
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// sub x16, x16, x13
	.inst 0xcb0d0210
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// sub x16, x16, x14
	.inst 0xcb0e0210
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// sub x16, x16, x15
	.inst 0xcb0f0210
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// sub x16, x16, x19
	.inst 0xcb130210
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// sub x16, x16, x20
	.inst 0xcb140210
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// sub x16, x16, x21
	.inst 0xcb150210
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #792]
	.inst 0xf9418c10
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #800]
	.inst 0xf9419010
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #808]
	.inst 0xf9419410
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #816]
	.inst 0xf9419810
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #824]
	.inst 0xf9419c10
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #832]
	.inst 0xf941a010
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #840]
	.inst 0xf941a410
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #848]
	.inst 0xf941a810
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #856]
	.inst 0xf941ac10
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #720
	.inst 0x910b401b
	bl pd_vg_p521_sqr58_add
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #504]
	.inst 0xf940fc10
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #512]
	.inst 0xf9410010
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #520]
	.inst 0xf9410410
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #528]
	.inst 0xf9410810
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #536]
	.inst 0xf9410c10
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #544]
	.inst 0xf9411010
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #552]
	.inst 0xf9411410
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #560]
	.inst 0xf9411810
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #568]
	.inst 0xf9411c10
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #576
	.inst 0x9109001b
	bl pd_vg_p521_mul58
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #720]
	.inst 0xf9416810
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #728]
	.inst 0xf9416c10
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #736]
	.inst 0xf9417010
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #744]
	.inst 0xf9417410
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #752]
	.inst 0xf9417810
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #760]
	.inst 0xf9417c10
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #768]
	.inst 0xf9418010
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #776]
	.inst 0xf9418410
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #784]
	.inst 0xf9418810
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #792]
	.inst 0xf9418c10
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #800]
	.inst 0xf9419010
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #808]
	.inst 0xf9419410
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #816]
	.inst 0xf9419810
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #824]
	.inst 0xf9419c10
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #832]
	.inst 0xf941a010
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #840]
	.inst 0xf941a410
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #848]
	.inst 0xf941a810
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #856]
	.inst 0xf941ac10
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #792
	.inst 0x910c601b
	bl pd_vg_p521_mul58_add
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #720]
	.inst 0xf9416810
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #728]
	.inst 0xf9416c10
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #736]
	.inst 0xf9417010
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #744]
	.inst 0xf9417410
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #752]
	.inst 0xf9417810
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #760]
	.inst 0xf9417c10
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #768]
	.inst 0xf9418010
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #776]
	.inst 0xf9418410
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #784]
	.inst 0xf9418810
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #432
	.inst 0x9106c01b
	bl pd_vg_p521_mul58
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// movz x17, #216, lsl #0
	.inst 0xd2801b11
	// mul x16, x16, x17
	.inst 0x9b117e10
	// add x17, x0, #3600
	.inst 0x91384011
	// sub x17, x17, x16
	.inst 0xcb100231
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #360
	.inst 0x9105a01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #720
	.inst 0x910b401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// stp x1, x2, [x17, #0]
	.inst 0xa9000a21
	// stp x3, x4, [x17, #16]
	.inst 0xa9011223
	// stp x5, x6, [x17, #32]
	.inst 0xa9021a25
	// stp x7, x8, [x17, #48]
	.inst 0xa9032227
	// str x9, [x17, #64]
	.inst 0xf9002229
	// add x27, x0, #792
	.inst 0x910c601b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// stp x1, x2, [x17, #72]
	.inst 0xa9048a21
	// stp x3, x4, [x17, #88]
	.inst 0xa9059223
	// stp x5, x6, [x17, #104]
	.inst 0xa9069a25
	// stp x7, x8, [x17, #120]
	.inst 0xa907a227
	// str x9, [x17, #136]
	.inst 0xf9004629
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// stp x1, x2, [x17, #144]
	.inst 0xa9090a21
	// stp x3, x4, [x17, #160]
	.inst 0xa90a1223
	// stp x5, x6, [x17, #176]
	.inst 0xa90b1a25
	// stp x7, x8, [x17, #192]
	.inst 0xa90c2227
	// str x9, [x17, #208]
	.inst 0xf9006a29
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// sub x16, x16, #1
	.inst 0xd1000610
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	cbnz x16, 20b
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1152
	.inst 0x9112001b
	// lsl x16, x1, #55
	.inst 0xd3492030
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x16, x1, #9
	.inst 0xd349fc30
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsl x16, x3, #43
	.inst 0xd3555070
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x16, x3, #21
	.inst 0xd355fc70
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsl x16, x5, #31
	.inst 0xd36180b0
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x16, x5, #33
	.inst 0xd361fcb0
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsl x16, x7, #19
	.inst 0xd36db0f0
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x16, x7, #45
	.inst 0xd36dfcf0
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsl x16, x9, #62
	.inst 0xd3420530
	// lsr x16, x16, #55
	.inst 0xd377fe10
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x16, x9, #2
	.inst 0xd342fd30
	// str x16, [x27, #72]
	.inst 0xf9002770
	// lsl x16, x2, #49
	.inst 0xd34f3850
	// str x16, [x27, #80]
	.inst 0xf9002b70
	// lsr x16, x2, #15
	.inst 0xd34ffc50
	// str x16, [x27, #88]
	.inst 0xf9002f70
	// lsl x16, x4, #37
	.inst 0xd35b6890
	// str x16, [x27, #96]
	.inst 0xf9003370
	// lsr x16, x4, #27
	.inst 0xd35bfc90
	// str x16, [x27, #104]
	.inst 0xf9003770
	// lsl x16, x6, #25
	.inst 0xd36798d0
	// str x16, [x27, #112]
	.inst 0xf9003b70
	// lsr x16, x6, #39
	.inst 0xd367fcd0
	// str x16, [x27, #120]
	.inst 0xf9003f70
	// lsl x16, x8, #13
	.inst 0xd373c910
	// str x16, [x27, #128]
	.inst 0xf9004370
	// lsr x16, x8, #51
	.inst 0xd373fd10
	// str x16, [x27, #136]
	.inst 0xf9004770
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// movn x28, #0, lsl #0
	.inst 0x9280001c
	// lsr x28, x28, #6
	.inst 0xd346ff9c
	// add x27, x0, #1152
	.inst 0x9112001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x16, x1, #9
	.inst 0xd377d830
	// lsr x16, x16, #7
	.inst 0xd347fe10
	// extr x1, x2, x1, #55
	.inst 0x93c1dc41
	// and x1, x1, x28
	.inst 0x8a1c0021
	// extr x2, x3, x2, #49
	.inst 0x93c2c462
	// and x2, x2, x28
	.inst 0x8a1c0042
	// extr x3, x4, x3, #43
	.inst 0x93c3ac83
	// and x3, x3, x28
	.inst 0x8a1c0063
	// extr x4, x5, x4, #37
	.inst 0x93c494a4
	// and x4, x4, x28
	.inst 0x8a1c0084
	// extr x5, x6, x5, #31
	.inst 0x93c57cc5
	// and x5, x5, x28
	.inst 0x8a1c00a5
	// extr x6, x7, x6, #25
	.inst 0x93c664e6
	// and x6, x6, x28
	.inst 0x8a1c00c6
	// extr x7, x8, x7, #19
	.inst 0x93c74d07
	// and x7, x7, x28
	.inst 0x8a1c00e7
	// extr x8, x9, x8, #13
	.inst 0x93c83528
	// and x8, x8, x28
	.inst 0x8a1c0108
	// lsr x9, x9, #7
	.inst 0xd347fd29
	// add x9, x9, x16
	.inst 0x8b100129
	// add x27, x0, #432
	.inst 0x9106c01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// movz x16, #7, lsl #0
	.inst 0xd28000f0
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	21:
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// movz x17, #216, lsl #0
	.inst 0xd2801b11
	// mul x16, x16, x17
	.inst 0x9b117e10
	// add x17, x0, #1872
	.inst 0x911d4011
	// add x17, x17, x16
	.inst 0x8b100231
	// ldp x1, x2, [x17, #0]
	.inst 0xa9400a21
	// ldp x3, x4, [x17, #16]
	.inst 0xa9411223
	// ldp x5, x6, [x17, #32]
	.inst 0xa9421a25
	// ldp x7, x8, [x17, #48]
	.inst 0xa9432227
	// ldr x9, [x17, #64]
	.inst 0xf9402229
	// add x27, x0, #720
	.inst 0x910b401b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// ldp x1, x2, [x17, #72]
	.inst 0xa9448a21
	// ldp x3, x4, [x17, #88]
	.inst 0xa9459223
	// ldp x5, x6, [x17, #104]
	.inst 0xa9469a25
	// ldp x7, x8, [x17, #120]
	.inst 0xa947a227
	// ldr x9, [x17, #136]
	.inst 0xf9404629
	// add x27, x0, #792
	.inst 0x910c601b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// ldp x1, x2, [x17, #144]
	.inst 0xa9490a21
	// ldp x3, x4, [x17, #160]
	.inst 0xa94a1223
	// ldp x5, x6, [x17, #176]
	.inst 0xa94b1a25
	// ldp x7, x8, [x17, #192]
	.inst 0xa94c2227
	// ldr x9, [x17, #208]
	.inst 0xf9406a29
	// add x27, x0, #288
	.inst 0x9104801b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #720]
	.inst 0xf9416810
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #728]
	.inst 0xf9416c10
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #736]
	.inst 0xf9417010
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #744]
	.inst 0xf9417410
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #752]
	.inst 0xf9417810
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #760]
	.inst 0xf9417c10
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #768]
	.inst 0xf9418010
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #776]
	.inst 0xf9418410
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #784]
	.inst 0xf9418810
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #432
	.inst 0x9106c01b
	bl pd_vg_p521_mul58
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #720
	.inst 0x910b401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #720
	.inst 0x910b401b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #792
	.inst 0x910c601b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #792
	.inst 0x910c601b
	bl pd_vg_p521_mul58
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// movz x17, #216, lsl #0
	.inst 0xd2801b11
	// mul x16, x16, x17
	.inst 0x9b117e10
	// add x17, x0, #1872
	.inst 0x911d4011
	// add x17, x17, x16
	.inst 0x8b100231
	// add x27, x0, #720
	.inst 0x910b401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// stp x1, x2, [x17, #0]
	.inst 0xa9000a21
	// stp x3, x4, [x17, #16]
	.inst 0xa9011223
	// stp x5, x6, [x17, #32]
	.inst 0xa9021a25
	// stp x7, x8, [x17, #48]
	.inst 0xa9032227
	// str x9, [x17, #64]
	.inst 0xf9002229
	// add x27, x0, #792
	.inst 0x910c601b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// stp x1, x2, [x17, #72]
	.inst 0xa9048a21
	// stp x3, x4, [x17, #88]
	.inst 0xa9059223
	// stp x5, x6, [x17, #104]
	.inst 0xa9069a25
	// stp x7, x8, [x17, #120]
	.inst 0xa907a227
	// str x9, [x17, #136]
	.inst 0xf9004629
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// sub x16, x16, #1
	.inst 0xd1000610
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	cbnz x16, 21b
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pd_t521_new
pd_t521_new:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// movn x28, #0, lsl #0
	.inst 0x9280001c
	// lsr x28, x28, #6
	.inst 0xd346ff9c
	// add x27, x0, #1152
	.inst 0x9112001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x16, x1, #9
	.inst 0xd377d830
	// lsr x16, x16, #7
	.inst 0xd347fe10
	// extr x1, x2, x1, #55
	.inst 0x93c1dc41
	// and x1, x1, x28
	.inst 0x8a1c0021
	// extr x2, x3, x2, #49
	.inst 0x93c2c462
	// and x2, x2, x28
	.inst 0x8a1c0042
	// extr x3, x4, x3, #43
	.inst 0x93c3ac83
	// and x3, x3, x28
	.inst 0x8a1c0063
	// extr x4, x5, x4, #37
	.inst 0x93c494a4
	// and x4, x4, x28
	.inst 0x8a1c0084
	// extr x5, x6, x5, #31
	.inst 0x93c57cc5
	// and x5, x5, x28
	.inst 0x8a1c00a5
	// extr x6, x7, x6, #25
	.inst 0x93c664e6
	// and x6, x6, x28
	.inst 0x8a1c00c6
	// extr x7, x8, x7, #19
	.inst 0x93c74d07
	// and x7, x7, x28
	.inst 0x8a1c00e7
	// extr x8, x9, x8, #13
	.inst 0x93c83528
	// and x8, x8, x28
	.inst 0x8a1c0108
	// lsr x9, x9, #7
	.inst 0xd347fd29
	// add x9, x9, x16
	.inst 0x8b100129
	// add x27, x0, #288
	.inst 0x9104801b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #1224
	.inst 0x9113201b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x16, x1, #9
	.inst 0xd377d830
	// lsr x16, x16, #7
	.inst 0xd347fe10
	// extr x1, x2, x1, #55
	.inst 0x93c1dc41
	// and x1, x1, x28
	.inst 0x8a1c0021
	// extr x2, x3, x2, #49
	.inst 0x93c2c462
	// and x2, x2, x28
	.inst 0x8a1c0042
	// extr x3, x4, x3, #43
	.inst 0x93c3ac83
	// and x3, x3, x28
	.inst 0x8a1c0063
	// extr x4, x5, x4, #37
	.inst 0x93c494a4
	// and x4, x4, x28
	.inst 0x8a1c0084
	// extr x5, x6, x5, #31
	.inst 0x93c57cc5
	// and x5, x5, x28
	.inst 0x8a1c00a5
	// extr x6, x7, x6, #25
	.inst 0x93c664e6
	// and x6, x6, x28
	.inst 0x8a1c00c6
	// extr x7, x8, x7, #19
	.inst 0x93c74d07
	// and x7, x7, x28
	.inst 0x8a1c00e7
	// extr x8, x9, x8, #13
	.inst 0x93c83528
	// and x8, x8, x28
	.inst 0x8a1c0108
	// lsr x9, x9, #7
	.inst 0xd347fd29
	// add x9, x9, x16
	.inst 0x8b100129
	// add x27, x0, #360
	.inst 0x9105a01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1872
	.inst 0x911d401b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1944
	.inst 0x911e601b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// movz x16, #0, lsl #0
	.inst 0xd2800010
	// movz x17, #1, lsl #0
	.inst 0xd2800031
	// str x17, [x0, #432]
	.inst 0xf900d811
	// str x16, [x0, #440]
	.inst 0xf900dc10
	// str x16, [x0, #448]
	.inst 0xf900e010
	// str x16, [x0, #456]
	.inst 0xf900e410
	// str x16, [x0, #464]
	.inst 0xf900e810
	// str x16, [x0, #472]
	.inst 0xf900ec10
	// str x16, [x0, #480]
	.inst 0xf900f010
	// str x16, [x0, #488]
	.inst 0xf900f410
	// str x16, [x0, #496]
	.inst 0xf900f810
	bl pd_vg_p521_dbl58
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// lsl x10, x10, #2
	.inst 0xd37ef54a
	// lsl x11, x11, #2
	.inst 0xd37ef56b
	// lsl x12, x12, #2
	.inst 0xd37ef58c
	// lsl x13, x13, #2
	.inst 0xd37ef5ad
	// lsl x14, x14, #2
	.inst 0xd37ef5ce
	// lsl x15, x15, #2
	.inst 0xd37ef5ef
	// lsl x19, x19, #2
	.inst 0xd37ef673
	// lsl x20, x20, #2
	.inst 0xd37ef694
	// lsl x21, x21, #2
	.inst 0xd37ef6b5
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x1, x1, #1
	.inst 0xd37ff821
	// lsl x2, x2, #1
	.inst 0xd37ff842
	// lsl x3, x3, #1
	.inst 0xd37ff863
	// lsl x4, x4, #1
	.inst 0xd37ff884
	// lsl x5, x5, #1
	.inst 0xd37ff8a5
	// lsl x6, x6, #1
	.inst 0xd37ff8c6
	// lsl x7, x7, #1
	.inst 0xd37ff8e7
	// lsl x8, x8, #1
	.inst 0xd37ff908
	// lsl x9, x9, #1
	.inst 0xd37ff929
	// add x27, x0, #792
	.inst 0x910c601b
	bl pd_vg_p521_mul58
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #720]
	.inst 0xf9416810
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #728]
	.inst 0xf9416c10
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #736]
	.inst 0xf9417010
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #744]
	.inst 0xf9417410
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #752]
	.inst 0xf9417810
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #760]
	.inst 0xf9417c10
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #768]
	.inst 0xf9418010
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #776]
	.inst 0xf9418410
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #784]
	.inst 0xf9418810
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #432
	.inst 0x9106c01b
	bl pd_vg_p521_mul58
	// movz x16, #15, lsl #0
	.inst 0xd28001f0
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	20:
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #720]
	.inst 0xf9416810
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #728]
	.inst 0xf9416c10
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #736]
	.inst 0xf9417010
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #744]
	.inst 0xf9417410
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #752]
	.inst 0xf9417810
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #760]
	.inst 0xf9417c10
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #768]
	.inst 0xf9418010
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #776]
	.inst 0xf9418410
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #784]
	.inst 0xf9418810
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #720
	.inst 0x910b401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// sub x16, x16, x10
	.inst 0xcb0a0210
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// sub x16, x16, x11
	.inst 0xcb0b0210
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// sub x16, x16, x12
	.inst 0xcb0c0210
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// sub x16, x16, x13
	.inst 0xcb0d0210
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// sub x16, x16, x14
	.inst 0xcb0e0210
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// sub x16, x16, x15
	.inst 0xcb0f0210
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// sub x16, x16, x19
	.inst 0xcb130210
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// sub x16, x16, x20
	.inst 0xcb140210
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// sub x16, x16, x21
	.inst 0xcb150210
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #792]
	.inst 0xf9418c10
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #800]
	.inst 0xf9419010
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #808]
	.inst 0xf9419410
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #816]
	.inst 0xf9419810
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #824]
	.inst 0xf9419c10
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #832]
	.inst 0xf941a010
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #840]
	.inst 0xf941a410
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #848]
	.inst 0xf941a810
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #856]
	.inst 0xf941ac10
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #720
	.inst 0x910b401b
	bl pd_vg_p521_sqr58_add
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #504]
	.inst 0xf940fc10
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #512]
	.inst 0xf9410010
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #520]
	.inst 0xf9410410
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #528]
	.inst 0xf9410810
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #536]
	.inst 0xf9410c10
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #544]
	.inst 0xf9411010
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #552]
	.inst 0xf9411410
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #560]
	.inst 0xf9411810
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #568]
	.inst 0xf9411c10
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #576
	.inst 0x9109001b
	bl pd_vg_p521_mul58
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #720]
	.inst 0xf9416810
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #728]
	.inst 0xf9416c10
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #736]
	.inst 0xf9417010
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #744]
	.inst 0xf9417410
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #752]
	.inst 0xf9417810
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #760]
	.inst 0xf9417c10
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #768]
	.inst 0xf9418010
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #776]
	.inst 0xf9418410
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #784]
	.inst 0xf9418810
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #792]
	.inst 0xf9418c10
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #800]
	.inst 0xf9419010
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #808]
	.inst 0xf9419410
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #816]
	.inst 0xf9419810
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #824]
	.inst 0xf9419c10
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #832]
	.inst 0xf941a010
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #840]
	.inst 0xf941a410
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #848]
	.inst 0xf941a810
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #856]
	.inst 0xf941ac10
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #792
	.inst 0x910c601b
	bl pd_vg_p521_mul58_add
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #720]
	.inst 0xf9416810
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #728]
	.inst 0xf9416c10
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #736]
	.inst 0xf9417010
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #744]
	.inst 0xf9417410
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #752]
	.inst 0xf9417810
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #760]
	.inst 0xf9417c10
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #768]
	.inst 0xf9418010
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #776]
	.inst 0xf9418410
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #784]
	.inst 0xf9418810
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #432
	.inst 0x9106c01b
	bl pd_vg_p521_mul58
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// movz x17, #216, lsl #0
	.inst 0xd2801b11
	// mul x16, x16, x17
	.inst 0x9b117e10
	// add x17, x0, #1872
	.inst 0x911d4011
	// add x17, x17, #3456
	.inst 0x91360231
	// sub x17, x17, x16
	.inst 0xcb100231
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #360
	.inst 0x9105a01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #720
	.inst 0x910b401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// stp x1, x2, [x17, #0]
	.inst 0xa9000a21
	// stp x3, x4, [x17, #16]
	.inst 0xa9011223
	// stp x5, x6, [x17, #32]
	.inst 0xa9021a25
	// stp x7, x8, [x17, #48]
	.inst 0xa9032227
	// str x9, [x17, #64]
	.inst 0xf9002229
	// add x27, x0, #792
	.inst 0x910c601b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// stp x1, x2, [x17, #72]
	.inst 0xa9048a21
	// stp x3, x4, [x17, #88]
	.inst 0xa9059223
	// stp x5, x6, [x17, #104]
	.inst 0xa9069a25
	// stp x7, x8, [x17, #120]
	.inst 0xa907a227
	// str x9, [x17, #136]
	.inst 0xf9004629
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// stp x1, x2, [x17, #144]
	.inst 0xa9090a21
	// stp x3, x4, [x17, #160]
	.inst 0xa90a1223
	// stp x5, x6, [x17, #176]
	.inst 0xa90b1a25
	// stp x7, x8, [x17, #192]
	.inst 0xa90c2227
	// str x9, [x17, #208]
	.inst 0xf9006a29
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// sub x16, x16, #1
	.inst 0xd1000610
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	cbnz x16, 20b
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #1152
	.inst 0x9112001b
	// lsl x16, x1, #55
	.inst 0xd3492030
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x16, x1, #9
	.inst 0xd349fc30
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsl x16, x3, #43
	.inst 0xd3555070
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x16, x3, #21
	.inst 0xd355fc70
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsl x16, x5, #31
	.inst 0xd36180b0
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x16, x5, #33
	.inst 0xd361fcb0
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsl x16, x7, #19
	.inst 0xd36db0f0
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x16, x7, #45
	.inst 0xd36dfcf0
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsl x16, x9, #62
	.inst 0xd3420530
	// lsr x16, x16, #55
	.inst 0xd377fe10
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x16, x9, #2
	.inst 0xd342fd30
	// str x16, [x27, #72]
	.inst 0xf9002770
	// lsl x16, x2, #49
	.inst 0xd34f3850
	// str x16, [x27, #80]
	.inst 0xf9002b70
	// lsr x16, x2, #15
	.inst 0xd34ffc50
	// str x16, [x27, #88]
	.inst 0xf9002f70
	// lsl x16, x4, #37
	.inst 0xd35b6890
	// str x16, [x27, #96]
	.inst 0xf9003370
	// lsr x16, x4, #27
	.inst 0xd35bfc90
	// str x16, [x27, #104]
	.inst 0xf9003770
	// lsl x16, x6, #25
	.inst 0xd36798d0
	// str x16, [x27, #112]
	.inst 0xf9003b70
	// lsr x16, x6, #39
	.inst 0xd367fcd0
	// str x16, [x27, #120]
	.inst 0xf9003f70
	// lsl x16, x8, #13
	.inst 0xd373c910
	// str x16, [x27, #128]
	.inst 0xf9004370
	// lsr x16, x8, #51
	.inst 0xd373fd10
	// str x16, [x27, #136]
	.inst 0xf9004770
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	// add x0, x0, #2048
	.inst 0x91200000
	// add x0, x0, #2048
	.inst 0x91200000
	// str x26, [x0, #3960]
	.inst 0xf907bc1a
	// str x27, [x0, #3968]
	.inst 0xf907c01b
	// str x28, [x0, #3976]
	.inst 0xf907c41c
	// mov v30.d[1], x20
	.inst 0x4e181e9e
	// movn x28, #0, lsl #0
	.inst 0x9280001c
	// lsr x28, x28, #6
	.inst 0xd346ff9c
	// add x27, x0, #1152
	.inst 0x9112001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x16, x1, #9
	.inst 0xd377d830
	// lsr x16, x16, #7
	.inst 0xd347fe10
	// extr x1, x2, x1, #55
	.inst 0x93c1dc41
	// and x1, x1, x28
	.inst 0x8a1c0021
	// extr x2, x3, x2, #49
	.inst 0x93c2c462
	// and x2, x2, x28
	.inst 0x8a1c0042
	// extr x3, x4, x3, #43
	.inst 0x93c3ac83
	// and x3, x3, x28
	.inst 0x8a1c0063
	// extr x4, x5, x4, #37
	.inst 0x93c494a4
	// and x4, x4, x28
	.inst 0x8a1c0084
	// extr x5, x6, x5, #31
	.inst 0x93c57cc5
	// and x5, x5, x28
	.inst 0x8a1c00a5
	// extr x6, x7, x6, #25
	.inst 0x93c664e6
	// and x6, x6, x28
	.inst 0x8a1c00c6
	// extr x7, x8, x7, #19
	.inst 0x93c74d07
	// and x7, x7, x28
	.inst 0x8a1c00e7
	// extr x8, x9, x8, #13
	.inst 0x93c83528
	// and x8, x8, x28
	.inst 0x8a1c0108
	// lsr x9, x9, #7
	.inst 0xd347fd29
	// add x9, x9, x16
	.inst 0x8b100129
	// add x27, x0, #432
	.inst 0x9106c01b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// movz x16, #15, lsl #0
	.inst 0xd28001f0
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	21:
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// movz x17, #216, lsl #0
	.inst 0xd2801b11
	// mul x16, x16, x17
	.inst 0x9b117e10
	// add x17, x0, #1872
	.inst 0x911d4011
	// add x17, x17, x16
	.inst 0x8b100231
	// ldp x1, x2, [x17, #0]
	.inst 0xa9400a21
	// ldp x3, x4, [x17, #16]
	.inst 0xa9411223
	// ldp x5, x6, [x17, #32]
	.inst 0xa9421a25
	// ldp x7, x8, [x17, #48]
	.inst 0xa9432227
	// ldr x9, [x17, #64]
	.inst 0xf9402229
	// add x27, x0, #720
	.inst 0x910b401b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// ldp x1, x2, [x17, #72]
	.inst 0xa9448a21
	// ldp x3, x4, [x17, #88]
	.inst 0xa9459223
	// ldp x5, x6, [x17, #104]
	.inst 0xa9469a25
	// ldp x7, x8, [x17, #120]
	.inst 0xa947a227
	// ldr x9, [x17, #136]
	.inst 0xf9404629
	// add x27, x0, #792
	.inst 0x910c601b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// ldp x1, x2, [x17, #144]
	.inst 0xa9490a21
	// ldp x3, x4, [x17, #160]
	.inst 0xa94a1223
	// ldp x5, x6, [x17, #176]
	.inst 0xa94b1a25
	// ldp x7, x8, [x17, #192]
	.inst 0xa94c2227
	// ldr x9, [x17, #208]
	.inst 0xf9406a29
	// add x27, x0, #288
	.inst 0x9104801b
	// stp x1, x2, [x27, #0]
	.inst 0xa9000b61
	// stp x3, x4, [x27, #16]
	.inst 0xa9011363
	// stp x5, x6, [x27, #32]
	.inst 0xa9021b65
	// stp x7, x8, [x27, #48]
	.inst 0xa9032367
	// str x9, [x27, #64]
	.inst 0xf9002369
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #720]
	.inst 0xf9416810
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #728]
	.inst 0xf9416c10
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #736]
	.inst 0xf9417010
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #744]
	.inst 0xf9417410
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #752]
	.inst 0xf9417810
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #760]
	.inst 0xf9417c10
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #768]
	.inst 0xf9418010
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #776]
	.inst 0xf9418410
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #784]
	.inst 0xf9418810
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #432
	.inst 0x9106c01b
	bl pd_vg_p521_mul58
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #720
	.inst 0x910b401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #720
	.inst 0x910b401b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_mul58
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// add x27, x0, #792
	.inst 0x910c601b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #792
	.inst 0x910c601b
	bl pd_vg_p521_mul58
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// movz x17, #216, lsl #0
	.inst 0xd2801b11
	// mul x16, x16, x17
	.inst 0x9b117e10
	// add x17, x0, #1872
	.inst 0x911d4011
	// add x17, x17, x16
	.inst 0x8b100231
	// add x27, x0, #720
	.inst 0x910b401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// stp x1, x2, [x17, #0]
	.inst 0xa9000a21
	// stp x3, x4, [x17, #16]
	.inst 0xa9011223
	// stp x5, x6, [x17, #32]
	.inst 0xa9021a25
	// stp x7, x8, [x17, #48]
	.inst 0xa9032227
	// str x9, [x17, #64]
	.inst 0xf9002229
	// add x27, x0, #792
	.inst 0x910c601b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// stp x1, x2, [x17, #72]
	.inst 0xa9048a21
	// stp x3, x4, [x17, #88]
	.inst 0xa9059223
	// stp x5, x6, [x17, #104]
	.inst 0xa9069a25
	// stp x7, x8, [x17, #120]
	.inst 0xa907a227
	// str x9, [x17, #136]
	.inst 0xf9004629
	// umov x16, v30.d[0]
	.inst 0x4e083fd0
	// sub x16, x16, #1
	.inst 0xd1000610
	// mov v30.d[0], x16
	.inst 0x4e081e1e
	cbnz x16, 21b
	// umov x20, v30.d[1]
	.inst 0x4e183fd4
	// ldr x26, [x0, #3960]
	.inst 0xf947bc1a
	// ldr x27, [x0, #3968]
	.inst 0xf947c01b
	// ldr x28, [x0, #3976]
	.inst 0xf947c41c
	// sub x0, x0, #2048
	.inst 0xd1200000
	// sub x0, x0, #2048
	.inst 0xd1200000
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
pd_vg_p384_plain_mul:
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// ldp x8, x9, [x27, #0]
	.inst 0xa9402768
	// ldp x10, x16, [x27, #16]
	.inst 0xa941436a
	// ldp x24, x25, [x27, #32]
	.inst 0xa9426778
	// ldr x1, [x26, #0]
	.inst 0xf9400341
	// mul x17, x1, x8
	.inst 0x9b087c31
	// mul x22, x1, x9
	.inst 0x9b097c36
	// mul x23, x1, x10
	.inst 0x9b0a7c37
	// mul x11, x1, x16
	.inst 0x9b107c2b
	// mul x12, x1, x24
	.inst 0x9b187c2c
	// mul x13, x1, x25
	.inst 0x9b197c2d
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x22, x22, x2
	.inst 0xab0202d6
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x14, x2, x7
	.inst 0x9a07004e
	// ldr x1, [x26, #8]
	.inst 0xf9400741
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x22, x22, x2
	.inst 0xab0202d6
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// adc x15, x7, x7
	.inst 0x9a0700ef
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x23, x23, x2
	.inst 0xab0202f7
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x15, x15, x2
	.inst 0x9a0201ef
	// ldr x1, [x26, #16]
	.inst 0xf9400b41
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x23, x23, x2
	.inst 0xab0202f7
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// adc x21, x7, x7
	.inst 0x9a0700f5
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x11, x11, x2
	.inst 0xab02016b
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x21, x21, x2
	.inst 0x9a0202b5
	// ldr x1, [x26, #24]
	.inst 0xf9400f41
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x11, x11, x2
	.inst 0xab02016b
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// adc x4, x7, x7
	.inst 0x9a0700e4
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x12, x12, x2
	.inst 0xab02018c
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x4, x4, x2
	.inst 0x9a020084
	// ldr x1, [x26, #32]
	.inst 0xf9401341
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x12, x12, x2
	.inst 0xab02018c
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// adc x5, x7, x7
	.inst 0x9a0700e5
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x13, x13, x2
	.inst 0xab0201ad
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x5, x5, x2
	.inst 0x9a0200a5
	// ldr x1, [x26, #40]
	.inst 0xf9401741
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x13, x13, x2
	.inst 0xab0201ad
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x14, x14, x2
	.inst 0xab0201ce
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x6, x6, x2
	.inst 0x9a0200c6
	// extr x24, x7, x6, #32
	.inst 0x93c680f8
	// extr x16, x6, x5, #32
	.inst 0x93c580d0
	// extr x10, x5, x4, #32
	.inst 0x93c480aa
	// extr x9, x4, x21, #32
	.inst 0x93d58089
	// extr x8, x21, x15, #32
	.inst 0x93cf82a8
	// extr x2, x15, x14, #32
	.inst 0x93ce81e2
	// lsl x1, x14, #32
	.inst 0xd3607dc1
	// adds x17, x17, x14
	.inst 0xab0e0231
	// adcs x22, x22, x15
	.inst 0xba0f02d6
	// adcs x23, x23, x21
	.inst 0xba1502f7
	// adcs x11, x11, x4
	.inst 0xba04016b
	// adcs x12, x12, x5
	.inst 0xba05018c
	// adcs x13, x13, x6
	.inst 0xba0601ad
	// adc x25, x7, x7
	.inst 0x9a0700f9
	// adds x14, x2, x14
	.inst 0xab0e004e
	// adcs x15, x8, x15
	.inst 0xba0f010f
	// adcs x21, x9, x21
	.inst 0xba150135
	// adcs x4, x10, x4
	.inst 0xba040144
	// adcs x5, x16, x5
	.inst 0xba050205
	// adcs x6, x24, x6
	.inst 0xba060306
	// adc x3, x7, x7
	.inst 0x9a0700e3
	// adds x22, x22, x1
	.inst 0xab0102d6
	// adcs x23, x23, x14
	.inst 0xba0e02f7
	// adcs x11, x11, x15
	.inst 0xba0f016b
	// adcs x12, x12, x21
	.inst 0xba15018c
	// adcs x13, x13, x4
	.inst 0xba0401ad
	// adcs x25, x25, x5
	.inst 0xba050339
	// adcs x6, x6, x7
	.inst 0xba0700c6
	// adcs x3, x3, x7
	.inst 0xba070063
	// subs x17, x17, x1
	.inst 0xeb010231
	// sbcs x22, x22, x2
	.inst 0xfa0202d6
	// sbcs x23, x23, x8
	.inst 0xfa0802f7
	// sbcs x11, x11, x9
	.inst 0xfa09016b
	// sbcs x12, x12, x10
	.inst 0xfa0a018c
	// sbcs x13, x13, x16
	.inst 0xfa1001ad
	// sbcs x25, x25, x24
	.inst 0xfa180339
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// sbcs x3, x3, x7
	.inst 0xfa070063
	// extr x8, x3, x6, #32
	.inst 0x93c68068
	// extr x2, x6, x25, #32
	.inst 0x93d980c2
	// lsl x1, x25, #32
	.inst 0xd3607f21
	// adds x9, x6, x1
	.inst 0xab0100c9
	// adcs x10, x25, x2
	.inst 0xba02032a
	// adcs x16, x6, x8
	.inst 0xba0800d0
	// adcs x24, x3, x7
	.inst 0xba070078
	// sub x8, x8, x3
	.inst 0xcb030108
	// subs x25, x25, x1
	.inst 0xeb010339
	// sbcs x9, x9, x2
	.inst 0xfa020129
	// sbcs x10, x10, x8
	.inst 0xfa08014a
	// sbcs x16, x16, x7
	.inst 0xfa070210
	// sbcs x24, x24, x7
	.inst 0xfa070318
	// adds x17, x17, x25
	.inst 0xab190231
	// adcs x22, x22, x9
	.inst 0xba0902d6
	// adcs x23, x23, x10
	.inst 0xba0a02f7
	// adcs x11, x11, x16
	.inst 0xba10016b
	// adcs x12, x12, x24
	.inst 0xba18018c
	// adcs x13, x13, x7
	.inst 0xba0701ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// movn x24, #0, lsl #0
	.inst 0x92800018
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// subs x1, x17, x14
	.inst 0xeb0e0221
	// sbcs x2, x22, x15
	.inst 0xfa0f02c2
	// sbcs x8, x23, x21
	.inst 0xfa1502e8
	// sbcs x9, x11, x24
	.inst 0xfa180169
	// sbcs x10, x12, x24
	.inst 0xfa18018a
	// sbcs x16, x13, x24
	.inst 0xfa1801b0
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// csel x17, x1, x17, hs
	.inst 0x9a912031
	// csel x22, x2, x22, hs
	.inst 0x9a962056
	// csel x23, x8, x23, hs
	.inst 0x9a972117
	// csel x11, x9, x11, hs
	.inst 0x9a8b212b
	// csel x12, x10, x12, hs
	.inst 0x9a8c214c
	// csel x13, x16, x13, hs
	.inst 0x9a8d220d
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	ret
.p2align 6
pd_vg_p384_plain_double:
	// mov v31.d[0], x30
	.inst 0x4e081fdf
	// add x28, x0, #144
	.inst 0x9102401c
	// add x26, x0, #96
	.inst 0x9101801a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #192
	.inst 0x9103001c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr
	// add x28, x0, #240
	.inst 0x9103c01c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #192
	.inst 0x9103001b
	bl pd_vg_p384_plain_mul_neg
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_sub
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #144
	.inst 0x9102401b
	bl pd_vg_p384_plain_add
	// add x28, x0, #288
	.inst 0x9104801c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_mul_3_2
	// add x28, x0, #96
	.inst 0x9101801c
	// add x26, x0, #48
	.inst 0x9100c01a
	// add x27, x0, #96
	.inst 0x9101801b
	bl pd_vg_p384_plain_mul_neg
	// add x28, x0, #0
	.inst 0x9100001c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_sqr_add
	// add x28, x0, #336
	.inst 0x9105401c
	// add x26, x0, #0
	.inst 0x9100001a
	// add x27, x0, #240
	.inst 0x9103c01b
	bl pd_vg_p384_plain_add
	// add x28, x0, #384
	.inst 0x9106001c
	// add x26, x0, #192
	.inst 0x9103001a
	// add x27, x0, #0
	.inst 0x9100001b
	bl pd_vg_p384_plain_sqr_wide
	// add x28, x0, #48
	.inst 0x9100c01c
	// add x26, x0, #288
	.inst 0x9104801a
	// add x27, x0, #336
	.inst 0x9105401b
	bl pd_vg_p384_plain_mul_add
	// umov x30, v31.d[0]
	.inst 0x4e083ffe
	ret
.p2align 6
pd_vg_p384_plain_sqr:
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// ldp x8, x9, [x26, #0]
	.inst 0xa9402748
	// ldp x10, x16, [x26, #16]
	.inst 0xa941434a
	// ldp x24, x25, [x26, #32]
	.inst 0xa9426758
	// mul x22, x8, x9
	.inst 0x9b097d16
	// mul x23, x8, x10
	.inst 0x9b0a7d17
	// mul x11, x8, x16
	.inst 0x9b107d0b
	// mul x12, x8, x24
	.inst 0x9b187d0c
	// mul x13, x8, x25
	.inst 0x9b197d0d
	// umulh x2, x8, x9
	.inst 0x9bc97d02
	// adds x23, x23, x2
	.inst 0xab0202f7
	// umulh x2, x8, x10
	.inst 0x9bca7d02
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x8, x16
	.inst 0x9bd07d02
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x8, x24
	.inst 0x9bd87d02
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x8, x25
	.inst 0x9bd97d02
	// adc x14, x2, x7
	.inst 0x9a07004e
	// mul x2, x9, x10
	.inst 0x9b0a7d22
	// adds x11, x11, x2
	.inst 0xab02016b
	// mul x2, x9, x16
	.inst 0x9b107d22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x9, x24
	.inst 0x9b187d22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x9, x25
	.inst 0x9b197d22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// adc x15, x7, x7
	.inst 0x9a0700ef
	// umulh x2, x9, x10
	.inst 0x9bca7d22
	// adds x12, x12, x2
	.inst 0xab02018c
	// umulh x2, x9, x16
	.inst 0x9bd07d22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x9, x24
	.inst 0x9bd87d22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x9, x25
	.inst 0x9bd97d22
	// adc x15, x15, x2
	.inst 0x9a0201ef
	// mul x2, x10, x16
	.inst 0x9b107d42
	// adds x13, x13, x2
	.inst 0xab0201ad
	// mul x2, x10, x24
	.inst 0x9b187d42
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x10, x25
	.inst 0x9b197d42
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// adc x21, x7, x7
	.inst 0x9a0700f5
	// umulh x2, x10, x16
	.inst 0x9bd07d42
	// adds x14, x14, x2
	.inst 0xab0201ce
	// umulh x2, x10, x24
	.inst 0x9bd87d42
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x10, x25
	.inst 0x9bd97d42
	// adc x21, x21, x2
	.inst 0x9a0202b5
	// mul x2, x16, x24
	.inst 0x9b187e02
	// adds x15, x15, x2
	.inst 0xab0201ef
	// mul x2, x16, x25
	.inst 0x9b197e02
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// adc x4, x7, x7
	.inst 0x9a0700e4
	// umulh x2, x16, x24
	.inst 0x9bd87e02
	// adds x21, x21, x2
	.inst 0xab0202b5
	// umulh x2, x16, x25
	.inst 0x9bd97e02
	// adc x4, x4, x2
	.inst 0x9a020084
	// mul x2, x24, x25
	.inst 0x9b197f02
	// adds x4, x4, x2
	.inst 0xab020084
	// umulh x2, x24, x25
	.inst 0x9bd97f02
	// adc x5, x2, x7
	.inst 0x9a070045
	// adds x22, x22, x22
	.inst 0xab1602d6
	// adcs x23, x23, x23
	.inst 0xba1702f7
	// adcs x11, x11, x11
	.inst 0xba0b016b
	// adcs x12, x12, x12
	.inst 0xba0c018c
	// adcs x13, x13, x13
	.inst 0xba0d01ad
	// adcs x14, x14, x14
	.inst 0xba0e01ce
	// adcs x15, x15, x15
	.inst 0xba0f01ef
	// adcs x21, x21, x21
	.inst 0xba1502b5
	// adcs x4, x4, x4
	.inst 0xba040084
	// adcs x5, x5, x5
	.inst 0xba0500a5
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// mul x17, x8, x8
	.inst 0x9b087d11
	// umulh x2, x8, x8
	.inst 0x9bc87d02
	// adds x22, x22, x2
	.inst 0xab0202d6
	// mul x2, x9, x9
	.inst 0x9b097d22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// umulh x2, x9, x9
	.inst 0x9bc97d22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x10, x10
	.inst 0x9b0a7d42
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x10, x10
	.inst 0x9bca7d42
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x16, x16
	.inst 0x9b107e02
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x16, x16
	.inst 0x9bd07e02
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x24, x24
	.inst 0x9b187f02
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x24, x24
	.inst 0x9bd87f02
	// adcs x4, x4, x2
	.inst 0xba020084
	// mul x2, x25, x25
	.inst 0x9b197f22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// umulh x2, x25, x25
	.inst 0x9bd97f22
	// adc x6, x6, x2
	.inst 0x9a0200c6
	// extr x24, x7, x6, #32
	.inst 0x93c680f8
	// extr x16, x6, x5, #32
	.inst 0x93c580d0
	// extr x10, x5, x4, #32
	.inst 0x93c480aa
	// extr x9, x4, x21, #32
	.inst 0x93d58089
	// extr x8, x21, x15, #32
	.inst 0x93cf82a8
	// extr x2, x15, x14, #32
	.inst 0x93ce81e2
	// lsl x1, x14, #32
	.inst 0xd3607dc1
	// adds x17, x17, x14
	.inst 0xab0e0231
	// adcs x22, x22, x15
	.inst 0xba0f02d6
	// adcs x23, x23, x21
	.inst 0xba1502f7
	// adcs x11, x11, x4
	.inst 0xba04016b
	// adcs x12, x12, x5
	.inst 0xba05018c
	// adcs x13, x13, x6
	.inst 0xba0601ad
	// adc x25, x7, x7
	.inst 0x9a0700f9
	// adds x14, x2, x14
	.inst 0xab0e004e
	// adcs x15, x8, x15
	.inst 0xba0f010f
	// adcs x21, x9, x21
	.inst 0xba150135
	// adcs x4, x10, x4
	.inst 0xba040144
	// adcs x5, x16, x5
	.inst 0xba050205
	// adcs x6, x24, x6
	.inst 0xba060306
	// adc x3, x7, x7
	.inst 0x9a0700e3
	// adds x22, x22, x1
	.inst 0xab0102d6
	// adcs x23, x23, x14
	.inst 0xba0e02f7
	// adcs x11, x11, x15
	.inst 0xba0f016b
	// adcs x12, x12, x21
	.inst 0xba15018c
	// adcs x13, x13, x4
	.inst 0xba0401ad
	// adcs x25, x25, x5
	.inst 0xba050339
	// adcs x6, x6, x7
	.inst 0xba0700c6
	// adcs x3, x3, x7
	.inst 0xba070063
	// subs x17, x17, x1
	.inst 0xeb010231
	// sbcs x22, x22, x2
	.inst 0xfa0202d6
	// sbcs x23, x23, x8
	.inst 0xfa0802f7
	// sbcs x11, x11, x9
	.inst 0xfa09016b
	// sbcs x12, x12, x10
	.inst 0xfa0a018c
	// sbcs x13, x13, x16
	.inst 0xfa1001ad
	// sbcs x25, x25, x24
	.inst 0xfa180339
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// sbcs x3, x3, x7
	.inst 0xfa070063
	// extr x8, x3, x6, #32
	.inst 0x93c68068
	// extr x2, x6, x25, #32
	.inst 0x93d980c2
	// lsl x1, x25, #32
	.inst 0xd3607f21
	// adds x9, x6, x1
	.inst 0xab0100c9
	// adcs x10, x25, x2
	.inst 0xba02032a
	// adcs x16, x6, x8
	.inst 0xba0800d0
	// adcs x24, x3, x7
	.inst 0xba070078
	// sub x8, x8, x3
	.inst 0xcb030108
	// subs x25, x25, x1
	.inst 0xeb010339
	// sbcs x9, x9, x2
	.inst 0xfa020129
	// sbcs x10, x10, x8
	.inst 0xfa08014a
	// sbcs x16, x16, x7
	.inst 0xfa070210
	// sbcs x24, x24, x7
	.inst 0xfa070318
	// adds x17, x17, x25
	.inst 0xab190231
	// adcs x22, x22, x9
	.inst 0xba0902d6
	// adcs x23, x23, x10
	.inst 0xba0a02f7
	// adcs x11, x11, x16
	.inst 0xba10016b
	// adcs x12, x12, x24
	.inst 0xba18018c
	// adcs x13, x13, x7
	.inst 0xba0701ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// movn x24, #0, lsl #0
	.inst 0x92800018
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// subs x1, x17, x14
	.inst 0xeb0e0221
	// sbcs x2, x22, x15
	.inst 0xfa0f02c2
	// sbcs x8, x23, x21
	.inst 0xfa1502e8
	// sbcs x9, x11, x24
	.inst 0xfa180169
	// sbcs x10, x12, x24
	.inst 0xfa18018a
	// sbcs x16, x13, x24
	.inst 0xfa1801b0
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// csel x17, x1, x17, hs
	.inst 0x9a912031
	// csel x22, x2, x22, hs
	.inst 0x9a962056
	// csel x23, x8, x23, hs
	.inst 0x9a972117
	// csel x11, x9, x11, hs
	.inst 0x9a8b212b
	// csel x12, x10, x12, hs
	.inst 0x9a8c214c
	// csel x13, x16, x13, hs
	.inst 0x9a8d220d
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	ret
.p2align 6
pd_vg_p384_plain_mul_neg:
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// ldp x8, x9, [x27, #0]
	.inst 0xa9402768
	// ldp x10, x16, [x27, #16]
	.inst 0xa941436a
	// ldp x24, x25, [x27, #32]
	.inst 0xa9426778
	// ldr x1, [x26, #0]
	.inst 0xf9400341
	// mul x17, x1, x8
	.inst 0x9b087c31
	// mul x22, x1, x9
	.inst 0x9b097c36
	// mul x23, x1, x10
	.inst 0x9b0a7c37
	// mul x11, x1, x16
	.inst 0x9b107c2b
	// mul x12, x1, x24
	.inst 0x9b187c2c
	// mul x13, x1, x25
	.inst 0x9b197c2d
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x22, x22, x2
	.inst 0xab0202d6
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x14, x2, x7
	.inst 0x9a07004e
	// ldr x1, [x26, #8]
	.inst 0xf9400741
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x22, x22, x2
	.inst 0xab0202d6
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// adc x15, x7, x7
	.inst 0x9a0700ef
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x23, x23, x2
	.inst 0xab0202f7
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x15, x15, x2
	.inst 0x9a0201ef
	// ldr x1, [x26, #16]
	.inst 0xf9400b41
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x23, x23, x2
	.inst 0xab0202f7
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// adc x21, x7, x7
	.inst 0x9a0700f5
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x11, x11, x2
	.inst 0xab02016b
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x21, x21, x2
	.inst 0x9a0202b5
	// ldr x1, [x26, #24]
	.inst 0xf9400f41
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x11, x11, x2
	.inst 0xab02016b
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// adc x4, x7, x7
	.inst 0x9a0700e4
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x12, x12, x2
	.inst 0xab02018c
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x4, x4, x2
	.inst 0x9a020084
	// ldr x1, [x26, #32]
	.inst 0xf9401341
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x12, x12, x2
	.inst 0xab02018c
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// adc x5, x7, x7
	.inst 0x9a0700e5
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x13, x13, x2
	.inst 0xab0201ad
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x5, x5, x2
	.inst 0x9a0200a5
	// ldr x1, [x26, #40]
	.inst 0xf9401741
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x13, x13, x2
	.inst 0xab0201ad
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x14, x14, x2
	.inst 0xab0201ce
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x6, x6, x2
	.inst 0x9a0200c6
	// extr x24, x7, x6, #32
	.inst 0x93c680f8
	// extr x16, x6, x5, #32
	.inst 0x93c580d0
	// extr x10, x5, x4, #32
	.inst 0x93c480aa
	// extr x9, x4, x21, #32
	.inst 0x93d58089
	// extr x8, x21, x15, #32
	.inst 0x93cf82a8
	// extr x2, x15, x14, #32
	.inst 0x93ce81e2
	// lsl x1, x14, #32
	.inst 0xd3607dc1
	// adds x17, x17, x14
	.inst 0xab0e0231
	// adcs x22, x22, x15
	.inst 0xba0f02d6
	// adcs x23, x23, x21
	.inst 0xba1502f7
	// adcs x11, x11, x4
	.inst 0xba04016b
	// adcs x12, x12, x5
	.inst 0xba05018c
	// adcs x13, x13, x6
	.inst 0xba0601ad
	// adc x25, x7, x7
	.inst 0x9a0700f9
	// adds x14, x2, x14
	.inst 0xab0e004e
	// adcs x15, x8, x15
	.inst 0xba0f010f
	// adcs x21, x9, x21
	.inst 0xba150135
	// adcs x4, x10, x4
	.inst 0xba040144
	// adcs x5, x16, x5
	.inst 0xba050205
	// adcs x6, x24, x6
	.inst 0xba060306
	// adc x3, x7, x7
	.inst 0x9a0700e3
	// adds x22, x22, x1
	.inst 0xab0102d6
	// adcs x23, x23, x14
	.inst 0xba0e02f7
	// adcs x11, x11, x15
	.inst 0xba0f016b
	// adcs x12, x12, x21
	.inst 0xba15018c
	// adcs x13, x13, x4
	.inst 0xba0401ad
	// adcs x25, x25, x5
	.inst 0xba050339
	// adcs x6, x6, x7
	.inst 0xba0700c6
	// adcs x3, x3, x7
	.inst 0xba070063
	// subs x17, x17, x1
	.inst 0xeb010231
	// sbcs x22, x22, x2
	.inst 0xfa0202d6
	// sbcs x23, x23, x8
	.inst 0xfa0802f7
	// sbcs x11, x11, x9
	.inst 0xfa09016b
	// sbcs x12, x12, x10
	.inst 0xfa0a018c
	// sbcs x13, x13, x16
	.inst 0xfa1001ad
	// sbcs x25, x25, x24
	.inst 0xfa180339
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// sbcs x3, x3, x7
	.inst 0xfa070063
	// extr x8, x3, x6, #32
	.inst 0x93c68068
	// extr x2, x6, x25, #32
	.inst 0x93d980c2
	// lsl x1, x25, #32
	.inst 0xd3607f21
	// adds x9, x6, x1
	.inst 0xab0100c9
	// adcs x10, x25, x2
	.inst 0xba02032a
	// adcs x16, x6, x8
	.inst 0xba0800d0
	// adcs x24, x3, x7
	.inst 0xba070078
	// sub x8, x8, x3
	.inst 0xcb030108
	// subs x25, x25, x1
	.inst 0xeb010339
	// sbcs x9, x9, x2
	.inst 0xfa020129
	// sbcs x10, x10, x8
	.inst 0xfa08014a
	// sbcs x16, x16, x7
	.inst 0xfa070210
	// sbcs x24, x24, x7
	.inst 0xfa070318
	// adds x17, x17, x25
	.inst 0xab190231
	// adcs x22, x22, x9
	.inst 0xba0902d6
	// adcs x23, x23, x10
	.inst 0xba0a02f7
	// adcs x11, x11, x16
	.inst 0xba10016b
	// adcs x12, x12, x24
	.inst 0xba18018c
	// adcs x13, x13, x7
	.inst 0xba0701ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// movn x24, #0, lsl #0
	.inst 0x92800018
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// subs x17, x14, x17
	.inst 0xeb1101d1
	// sbcs x22, x15, x22
	.inst 0xfa1601f6
	// sbcs x23, x21, x23
	.inst 0xfa1702b7
	// sbcs x11, x24, x11
	.inst 0xfa0b030b
	// sbcs x12, x24, x12
	.inst 0xfa0c030c
	// sbcs x13, x24, x13
	.inst 0xfa0d030d
	// sbc x24, x7, x6
	.inst 0xda0600f8
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// adds x17, x17, x14
	.inst 0xab0e0231
	// adcs x22, x22, x15
	.inst 0xba0f02d6
	// adcs x23, x23, x21
	.inst 0xba1502f7
	// adcs x11, x11, x24
	.inst 0xba18016b
	// adcs x12, x12, x24
	.inst 0xba18018c
	// adcs x13, x13, x24
	.inst 0xba1801ad
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	ret
.p2align 6
pd_vg_p384_plain_sub:
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x8, x9, [x27, #16]
	.inst 0xa9412768
	// ldp x10, x16, [x27, #32]
	.inst 0xa942436a
	// subs x17, x17, x1
	.inst 0xeb010231
	// sbcs x22, x22, x2
	.inst 0xfa0202d6
	// sbcs x23, x23, x8
	.inst 0xfa0802f7
	// sbcs x11, x11, x9
	.inst 0xfa09016b
	// sbcs x12, x12, x10
	.inst 0xfa0a018c
	// sbcs x13, x13, x16
	.inst 0xfa1001ad
	// sbc x24, x7, x7
	.inst 0xda0700f8
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// adds x17, x17, x14
	.inst 0xab0e0231
	// adcs x22, x22, x15
	.inst 0xba0f02d6
	// adcs x23, x23, x21
	.inst 0xba1502f7
	// adcs x11, x11, x24
	.inst 0xba18016b
	// adcs x12, x12, x24
	.inst 0xba18018c
	// adcs x13, x13, x24
	.inst 0xba1801ad
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	ret
.p2align 6
pd_vg_p384_plain_add:
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// ldp x17, x22, [x26, #0]
	.inst 0xa9405b51
	// ldp x23, x11, [x26, #16]
	.inst 0xa9412f57
	// ldp x12, x13, [x26, #32]
	.inst 0xa942374c
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x8, x9, [x27, #16]
	.inst 0xa9412768
	// ldp x10, x16, [x27, #32]
	.inst 0xa942436a
	// adds x17, x17, x1
	.inst 0xab010231
	// adcs x22, x22, x2
	.inst 0xba0202d6
	// adcs x23, x23, x8
	.inst 0xba0802f7
	// adcs x11, x11, x9
	.inst 0xba09016b
	// adcs x12, x12, x10
	.inst 0xba0a018c
	// adcs x13, x13, x16
	.inst 0xba1001ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// movn x24, #0, lsl #0
	.inst 0x92800018
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// subs x1, x17, x14
	.inst 0xeb0e0221
	// sbcs x2, x22, x15
	.inst 0xfa0f02c2
	// sbcs x8, x23, x21
	.inst 0xfa1502e8
	// sbcs x9, x11, x24
	.inst 0xfa180169
	// sbcs x10, x12, x24
	.inst 0xfa18018a
	// sbcs x16, x13, x24
	.inst 0xfa1801b0
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// csel x17, x1, x17, hs
	.inst 0x9a912031
	// csel x22, x2, x22, hs
	.inst 0x9a962056
	// csel x23, x8, x23, hs
	.inst 0x9a972117
	// csel x11, x9, x11, hs
	.inst 0x9a8b212b
	// csel x12, x10, x12, hs
	.inst 0x9a8c214c
	// csel x13, x16, x13, hs
	.inst 0x9a8d220d
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	ret
.p2align 6
pd_vg_p384_plain_mul_3_2:
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// ldp x8, x9, [x27, #0]
	.inst 0xa9402768
	// ldp x10, x16, [x27, #16]
	.inst 0xa941436a
	// ldp x24, x25, [x27, #32]
	.inst 0xa9426778
	// ldr x1, [x26, #0]
	.inst 0xf9400341
	// mul x17, x1, x8
	.inst 0x9b087c31
	// mul x22, x1, x9
	.inst 0x9b097c36
	// mul x23, x1, x10
	.inst 0x9b0a7c37
	// mul x11, x1, x16
	.inst 0x9b107c2b
	// mul x12, x1, x24
	.inst 0x9b187c2c
	// mul x13, x1, x25
	.inst 0x9b197c2d
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x22, x22, x2
	.inst 0xab0202d6
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x14, x2, x7
	.inst 0x9a07004e
	// ldr x1, [x26, #8]
	.inst 0xf9400741
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x22, x22, x2
	.inst 0xab0202d6
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// adc x15, x7, x7
	.inst 0x9a0700ef
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x23, x23, x2
	.inst 0xab0202f7
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x15, x15, x2
	.inst 0x9a0201ef
	// ldr x1, [x26, #16]
	.inst 0xf9400b41
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x23, x23, x2
	.inst 0xab0202f7
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// adc x21, x7, x7
	.inst 0x9a0700f5
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x11, x11, x2
	.inst 0xab02016b
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x21, x21, x2
	.inst 0x9a0202b5
	// ldr x1, [x26, #24]
	.inst 0xf9400f41
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x11, x11, x2
	.inst 0xab02016b
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// adc x4, x7, x7
	.inst 0x9a0700e4
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x12, x12, x2
	.inst 0xab02018c
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x4, x4, x2
	.inst 0x9a020084
	// ldr x1, [x26, #32]
	.inst 0xf9401341
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x12, x12, x2
	.inst 0xab02018c
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// adc x5, x7, x7
	.inst 0x9a0700e5
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x13, x13, x2
	.inst 0xab0201ad
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x5, x5, x2
	.inst 0x9a0200a5
	// ldr x1, [x26, #40]
	.inst 0xf9401741
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x13, x13, x2
	.inst 0xab0201ad
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x14, x14, x2
	.inst 0xab0201ce
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x6, x6, x2
	.inst 0x9a0200c6
	// extr x24, x7, x6, #32
	.inst 0x93c680f8
	// extr x16, x6, x5, #32
	.inst 0x93c580d0
	// extr x10, x5, x4, #32
	.inst 0x93c480aa
	// extr x9, x4, x21, #32
	.inst 0x93d58089
	// extr x8, x21, x15, #32
	.inst 0x93cf82a8
	// extr x2, x15, x14, #32
	.inst 0x93ce81e2
	// lsl x1, x14, #32
	.inst 0xd3607dc1
	// adds x17, x17, x14
	.inst 0xab0e0231
	// adcs x22, x22, x15
	.inst 0xba0f02d6
	// adcs x23, x23, x21
	.inst 0xba1502f7
	// adcs x11, x11, x4
	.inst 0xba04016b
	// adcs x12, x12, x5
	.inst 0xba05018c
	// adcs x13, x13, x6
	.inst 0xba0601ad
	// adc x25, x7, x7
	.inst 0x9a0700f9
	// adds x14, x2, x14
	.inst 0xab0e004e
	// adcs x15, x8, x15
	.inst 0xba0f010f
	// adcs x21, x9, x21
	.inst 0xba150135
	// adcs x4, x10, x4
	.inst 0xba040144
	// adcs x5, x16, x5
	.inst 0xba050205
	// adcs x6, x24, x6
	.inst 0xba060306
	// adc x3, x7, x7
	.inst 0x9a0700e3
	// adds x22, x22, x1
	.inst 0xab0102d6
	// adcs x23, x23, x14
	.inst 0xba0e02f7
	// adcs x11, x11, x15
	.inst 0xba0f016b
	// adcs x12, x12, x21
	.inst 0xba15018c
	// adcs x13, x13, x4
	.inst 0xba0401ad
	// adcs x25, x25, x5
	.inst 0xba050339
	// adcs x6, x6, x7
	.inst 0xba0700c6
	// adcs x3, x3, x7
	.inst 0xba070063
	// subs x17, x17, x1
	.inst 0xeb010231
	// sbcs x22, x22, x2
	.inst 0xfa0202d6
	// sbcs x23, x23, x8
	.inst 0xfa0802f7
	// sbcs x11, x11, x9
	.inst 0xfa09016b
	// sbcs x12, x12, x10
	.inst 0xfa0a018c
	// sbcs x13, x13, x16
	.inst 0xfa1001ad
	// sbcs x25, x25, x24
	.inst 0xfa180339
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// sbcs x3, x3, x7
	.inst 0xfa070063
	// extr x8, x3, x6, #32
	.inst 0x93c68068
	// extr x2, x6, x25, #32
	.inst 0x93d980c2
	// lsl x1, x25, #32
	.inst 0xd3607f21
	// adds x9, x6, x1
	.inst 0xab0100c9
	// adcs x10, x25, x2
	.inst 0xba02032a
	// adcs x16, x6, x8
	.inst 0xba0800d0
	// adcs x24, x3, x7
	.inst 0xba070078
	// sub x8, x8, x3
	.inst 0xcb030108
	// subs x25, x25, x1
	.inst 0xeb010339
	// sbcs x9, x9, x2
	.inst 0xfa020129
	// sbcs x10, x10, x8
	.inst 0xfa08014a
	// sbcs x16, x16, x7
	.inst 0xfa070210
	// sbcs x24, x24, x7
	.inst 0xfa070318
	// adds x17, x17, x25
	.inst 0xab190231
	// adcs x22, x22, x9
	.inst 0xba0902d6
	// adcs x23, x23, x10
	.inst 0xba0a02f7
	// adcs x11, x11, x16
	.inst 0xba10016b
	// adcs x12, x12, x24
	.inst 0xba18018c
	// adcs x13, x13, x7
	.inst 0xba0701ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// movz x5, #1, lsl #0
	.inst 0xd2800025
	// and x24, x17, x5
	.inst 0x8a050238
	// sub x24, x7, x24
	.inst 0xcb1800f8
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// adds x1, x17, x14
	.inst 0xab0e0221
	// adcs x2, x22, x15
	.inst 0xba0f02c2
	// adcs x8, x23, x21
	.inst 0xba1502e8
	// adcs x9, x11, x24
	.inst 0xba180169
	// adcs x10, x12, x24
	.inst 0xba18018a
	// adcs x16, x13, x24
	.inst 0xba1801b0
	// adc x3, x6, x7
	.inst 0x9a0700c3
	// extr x1, x2, x1, #1
	.inst 0x93c10441
	// extr x2, x8, x2, #1
	.inst 0x93c20502
	// extr x8, x9, x8, #1
	.inst 0x93c80528
	// extr x9, x10, x9, #1
	.inst 0x93c90549
	// extr x10, x16, x10, #1
	.inst 0x93ca060a
	// extr x16, x3, x16, #1
	.inst 0x93d00470
	// lsr x3, x3, #1
	.inst 0xd341fc63
	// adds x17, x17, x1
	.inst 0xab010231
	// adcs x22, x22, x2
	.inst 0xba0202d6
	// adcs x23, x23, x8
	.inst 0xba0802f7
	// adcs x11, x11, x9
	.inst 0xba09016b
	// adcs x12, x12, x10
	.inst 0xba0a018c
	// adcs x13, x13, x16
	.inst 0xba1001ad
	// adc x6, x6, x3
	.inst 0x9a0300c6
	// lsl x1, x6, #32
	.inst 0xd3607cc1
	// sub x2, x1, x6
	.inst 0xcb060022
	// subs x8, x7, x2
	.inst 0xeb0200e8
	// sbc x9, x1, x7
	.inst 0xda070029
	// adds x17, x17, x8
	.inst 0xab080231
	// adcs x22, x22, x9
	.inst 0xba0902d6
	// adcs x23, x23, x6
	.inst 0xba0602f7
	// adcs x11, x11, x7
	.inst 0xba07016b
	// adcs x12, x12, x7
	.inst 0xba07018c
	// adcs x13, x13, x7
	.inst 0xba0701ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// movn x24, #0, lsl #0
	.inst 0x92800018
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// subs x1, x17, x14
	.inst 0xeb0e0221
	// sbcs x2, x22, x15
	.inst 0xfa0f02c2
	// sbcs x8, x23, x21
	.inst 0xfa1502e8
	// sbcs x9, x11, x24
	.inst 0xfa180169
	// sbcs x10, x12, x24
	.inst 0xfa18018a
	// sbcs x16, x13, x24
	.inst 0xfa1801b0
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// csel x17, x1, x17, hs
	.inst 0x9a912031
	// csel x22, x2, x22, hs
	.inst 0x9a962056
	// csel x23, x8, x23, hs
	.inst 0x9a972117
	// csel x11, x9, x11, hs
	.inst 0x9a8b212b
	// csel x12, x10, x12, hs
	.inst 0x9a8c214c
	// csel x13, x16, x13, hs
	.inst 0x9a8d220d
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	ret
.p2align 6
pd_vg_p384_plain_sqr_add:
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// ldp x8, x9, [x26, #0]
	.inst 0xa9402748
	// ldp x10, x16, [x26, #16]
	.inst 0xa941434a
	// ldp x24, x25, [x26, #32]
	.inst 0xa9426758
	// mul x22, x8, x9
	.inst 0x9b097d16
	// mul x23, x8, x10
	.inst 0x9b0a7d17
	// mul x11, x8, x16
	.inst 0x9b107d0b
	// mul x12, x8, x24
	.inst 0x9b187d0c
	// mul x13, x8, x25
	.inst 0x9b197d0d
	// umulh x2, x8, x9
	.inst 0x9bc97d02
	// adds x23, x23, x2
	.inst 0xab0202f7
	// umulh x2, x8, x10
	.inst 0x9bca7d02
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x8, x16
	.inst 0x9bd07d02
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x8, x24
	.inst 0x9bd87d02
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x8, x25
	.inst 0x9bd97d02
	// adc x14, x2, x7
	.inst 0x9a07004e
	// mul x2, x9, x10
	.inst 0x9b0a7d22
	// adds x11, x11, x2
	.inst 0xab02016b
	// mul x2, x9, x16
	.inst 0x9b107d22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x9, x24
	.inst 0x9b187d22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x9, x25
	.inst 0x9b197d22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// adc x15, x7, x7
	.inst 0x9a0700ef
	// umulh x2, x9, x10
	.inst 0x9bca7d22
	// adds x12, x12, x2
	.inst 0xab02018c
	// umulh x2, x9, x16
	.inst 0x9bd07d22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x9, x24
	.inst 0x9bd87d22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x9, x25
	.inst 0x9bd97d22
	// adc x15, x15, x2
	.inst 0x9a0201ef
	// mul x2, x10, x16
	.inst 0x9b107d42
	// adds x13, x13, x2
	.inst 0xab0201ad
	// mul x2, x10, x24
	.inst 0x9b187d42
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x10, x25
	.inst 0x9b197d42
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// adc x21, x7, x7
	.inst 0x9a0700f5
	// umulh x2, x10, x16
	.inst 0x9bd07d42
	// adds x14, x14, x2
	.inst 0xab0201ce
	// umulh x2, x10, x24
	.inst 0x9bd87d42
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x10, x25
	.inst 0x9bd97d42
	// adc x21, x21, x2
	.inst 0x9a0202b5
	// mul x2, x16, x24
	.inst 0x9b187e02
	// adds x15, x15, x2
	.inst 0xab0201ef
	// mul x2, x16, x25
	.inst 0x9b197e02
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// adc x4, x7, x7
	.inst 0x9a0700e4
	// umulh x2, x16, x24
	.inst 0x9bd87e02
	// adds x21, x21, x2
	.inst 0xab0202b5
	// umulh x2, x16, x25
	.inst 0x9bd97e02
	// adc x4, x4, x2
	.inst 0x9a020084
	// mul x2, x24, x25
	.inst 0x9b197f02
	// adds x4, x4, x2
	.inst 0xab020084
	// umulh x2, x24, x25
	.inst 0x9bd97f02
	// adc x5, x2, x7
	.inst 0x9a070045
	// adds x22, x22, x22
	.inst 0xab1602d6
	// adcs x23, x23, x23
	.inst 0xba1702f7
	// adcs x11, x11, x11
	.inst 0xba0b016b
	// adcs x12, x12, x12
	.inst 0xba0c018c
	// adcs x13, x13, x13
	.inst 0xba0d01ad
	// adcs x14, x14, x14
	.inst 0xba0e01ce
	// adcs x15, x15, x15
	.inst 0xba0f01ef
	// adcs x21, x21, x21
	.inst 0xba1502b5
	// adcs x4, x4, x4
	.inst 0xba040084
	// adcs x5, x5, x5
	.inst 0xba0500a5
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// mul x17, x8, x8
	.inst 0x9b087d11
	// umulh x2, x8, x8
	.inst 0x9bc87d02
	// adds x22, x22, x2
	.inst 0xab0202d6
	// mul x2, x9, x9
	.inst 0x9b097d22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// umulh x2, x9, x9
	.inst 0x9bc97d22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x10, x10
	.inst 0x9b0a7d42
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x10, x10
	.inst 0x9bca7d42
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x16, x16
	.inst 0x9b107e02
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x16, x16
	.inst 0x9bd07e02
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x24, x24
	.inst 0x9b187f02
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x24, x24
	.inst 0x9bd87f02
	// adcs x4, x4, x2
	.inst 0xba020084
	// mul x2, x25, x25
	.inst 0x9b197f22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// umulh x2, x25, x25
	.inst 0x9bd97f22
	// adc x6, x6, x2
	.inst 0x9a0200c6
	// extr x24, x7, x6, #32
	.inst 0x93c680f8
	// extr x16, x6, x5, #32
	.inst 0x93c580d0
	// extr x10, x5, x4, #32
	.inst 0x93c480aa
	// extr x9, x4, x21, #32
	.inst 0x93d58089
	// extr x8, x21, x15, #32
	.inst 0x93cf82a8
	// extr x2, x15, x14, #32
	.inst 0x93ce81e2
	// lsl x1, x14, #32
	.inst 0xd3607dc1
	// adds x17, x17, x14
	.inst 0xab0e0231
	// adcs x22, x22, x15
	.inst 0xba0f02d6
	// adcs x23, x23, x21
	.inst 0xba1502f7
	// adcs x11, x11, x4
	.inst 0xba04016b
	// adcs x12, x12, x5
	.inst 0xba05018c
	// adcs x13, x13, x6
	.inst 0xba0601ad
	// adc x25, x7, x7
	.inst 0x9a0700f9
	// adds x14, x2, x14
	.inst 0xab0e004e
	// adcs x15, x8, x15
	.inst 0xba0f010f
	// adcs x21, x9, x21
	.inst 0xba150135
	// adcs x4, x10, x4
	.inst 0xba040144
	// adcs x5, x16, x5
	.inst 0xba050205
	// adcs x6, x24, x6
	.inst 0xba060306
	// adc x3, x7, x7
	.inst 0x9a0700e3
	// adds x22, x22, x1
	.inst 0xab0102d6
	// adcs x23, x23, x14
	.inst 0xba0e02f7
	// adcs x11, x11, x15
	.inst 0xba0f016b
	// adcs x12, x12, x21
	.inst 0xba15018c
	// adcs x13, x13, x4
	.inst 0xba0401ad
	// adcs x25, x25, x5
	.inst 0xba050339
	// adcs x6, x6, x7
	.inst 0xba0700c6
	// adcs x3, x3, x7
	.inst 0xba070063
	// subs x17, x17, x1
	.inst 0xeb010231
	// sbcs x22, x22, x2
	.inst 0xfa0202d6
	// sbcs x23, x23, x8
	.inst 0xfa0802f7
	// sbcs x11, x11, x9
	.inst 0xfa09016b
	// sbcs x12, x12, x10
	.inst 0xfa0a018c
	// sbcs x13, x13, x16
	.inst 0xfa1001ad
	// sbcs x25, x25, x24
	.inst 0xfa180339
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// sbcs x3, x3, x7
	.inst 0xfa070063
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x8, x9, [x27, #16]
	.inst 0xa9412768
	// ldp x10, x16, [x27, #32]
	.inst 0xa942436a
	// adds x1, x1, x1
	.inst 0xab010021
	// adcs x2, x2, x2
	.inst 0xba020042
	// adcs x8, x8, x8
	.inst 0xba080108
	// adcs x9, x9, x9
	.inst 0xba090129
	// adcs x10, x10, x10
	.inst 0xba0a014a
	// adcs x16, x16, x16
	.inst 0xba100210
	// adc x24, x7, x7
	.inst 0x9a0700f8
	// adds x17, x17, x1
	.inst 0xab010231
	// adcs x22, x22, x2
	.inst 0xba0202d6
	// adcs x23, x23, x8
	.inst 0xba0802f7
	// adcs x11, x11, x9
	.inst 0xba09016b
	// adcs x12, x12, x10
	.inst 0xba0a018c
	// adcs x13, x13, x16
	.inst 0xba1001ad
	// adcs x25, x25, x24
	.inst 0xba180339
	// adcs x6, x6, x7
	.inst 0xba0700c6
	// adcs x3, x3, x7
	.inst 0xba070063
	// extr x8, x3, x6, #32
	.inst 0x93c68068
	// extr x2, x6, x25, #32
	.inst 0x93d980c2
	// lsl x1, x25, #32
	.inst 0xd3607f21
	// adds x9, x6, x1
	.inst 0xab0100c9
	// adcs x10, x25, x2
	.inst 0xba02032a
	// adcs x16, x6, x8
	.inst 0xba0800d0
	// adcs x24, x3, x7
	.inst 0xba070078
	// sub x8, x8, x3
	.inst 0xcb030108
	// subs x25, x25, x1
	.inst 0xeb010339
	// sbcs x9, x9, x2
	.inst 0xfa020129
	// sbcs x10, x10, x8
	.inst 0xfa08014a
	// sbcs x16, x16, x7
	.inst 0xfa070210
	// sbcs x24, x24, x7
	.inst 0xfa070318
	// adds x17, x17, x25
	.inst 0xab190231
	// adcs x22, x22, x9
	.inst 0xba0902d6
	// adcs x23, x23, x10
	.inst 0xba0a02f7
	// adcs x11, x11, x16
	.inst 0xba10016b
	// adcs x12, x12, x24
	.inst 0xba18018c
	// adcs x13, x13, x7
	.inst 0xba0701ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// movn x24, #0, lsl #0
	.inst 0x92800018
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// subs x1, x17, x14
	.inst 0xeb0e0221
	// sbcs x2, x22, x15
	.inst 0xfa0f02c2
	// sbcs x8, x23, x21
	.inst 0xfa1502e8
	// sbcs x9, x11, x24
	.inst 0xfa180169
	// sbcs x10, x12, x24
	.inst 0xfa18018a
	// sbcs x16, x13, x24
	.inst 0xfa1801b0
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// csel x17, x1, x17, hs
	.inst 0x9a912031
	// csel x22, x2, x22, hs
	.inst 0x9a962056
	// csel x23, x8, x23, hs
	.inst 0x9a972117
	// csel x11, x9, x11, hs
	.inst 0x9a8b212b
	// csel x12, x10, x12, hs
	.inst 0x9a8c214c
	// csel x13, x16, x13, hs
	.inst 0x9a8d220d
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	ret
.p2align 6
pd_vg_p384_plain_sqr_wide:
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// ldp x8, x9, [x26, #0]
	.inst 0xa9402748
	// ldp x10, x16, [x26, #16]
	.inst 0xa941434a
	// ldp x24, x25, [x26, #32]
	.inst 0xa9426758
	// mul x22, x8, x9
	.inst 0x9b097d16
	// mul x23, x8, x10
	.inst 0x9b0a7d17
	// mul x11, x8, x16
	.inst 0x9b107d0b
	// mul x12, x8, x24
	.inst 0x9b187d0c
	// mul x13, x8, x25
	.inst 0x9b197d0d
	// umulh x2, x8, x9
	.inst 0x9bc97d02
	// adds x23, x23, x2
	.inst 0xab0202f7
	// umulh x2, x8, x10
	.inst 0x9bca7d02
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x8, x16
	.inst 0x9bd07d02
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x8, x24
	.inst 0x9bd87d02
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x8, x25
	.inst 0x9bd97d02
	// adc x14, x2, x7
	.inst 0x9a07004e
	// mul x2, x9, x10
	.inst 0x9b0a7d22
	// adds x11, x11, x2
	.inst 0xab02016b
	// mul x2, x9, x16
	.inst 0x9b107d22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x9, x24
	.inst 0x9b187d22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x9, x25
	.inst 0x9b197d22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// adc x15, x7, x7
	.inst 0x9a0700ef
	// umulh x2, x9, x10
	.inst 0x9bca7d22
	// adds x12, x12, x2
	.inst 0xab02018c
	// umulh x2, x9, x16
	.inst 0x9bd07d22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x9, x24
	.inst 0x9bd87d22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x9, x25
	.inst 0x9bd97d22
	// adc x15, x15, x2
	.inst 0x9a0201ef
	// mul x2, x10, x16
	.inst 0x9b107d42
	// adds x13, x13, x2
	.inst 0xab0201ad
	// mul x2, x10, x24
	.inst 0x9b187d42
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x10, x25
	.inst 0x9b197d42
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// adc x21, x7, x7
	.inst 0x9a0700f5
	// umulh x2, x10, x16
	.inst 0x9bd07d42
	// adds x14, x14, x2
	.inst 0xab0201ce
	// umulh x2, x10, x24
	.inst 0x9bd87d42
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x10, x25
	.inst 0x9bd97d42
	// adc x21, x21, x2
	.inst 0x9a0202b5
	// mul x2, x16, x24
	.inst 0x9b187e02
	// adds x15, x15, x2
	.inst 0xab0201ef
	// mul x2, x16, x25
	.inst 0x9b197e02
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// adc x4, x7, x7
	.inst 0x9a0700e4
	// umulh x2, x16, x24
	.inst 0x9bd87e02
	// adds x21, x21, x2
	.inst 0xab0202b5
	// umulh x2, x16, x25
	.inst 0x9bd97e02
	// adc x4, x4, x2
	.inst 0x9a020084
	// mul x2, x24, x25
	.inst 0x9b197f02
	// adds x4, x4, x2
	.inst 0xab020084
	// umulh x2, x24, x25
	.inst 0x9bd97f02
	// adc x5, x2, x7
	.inst 0x9a070045
	// adds x22, x22, x22
	.inst 0xab1602d6
	// adcs x23, x23, x23
	.inst 0xba1702f7
	// adcs x11, x11, x11
	.inst 0xba0b016b
	// adcs x12, x12, x12
	.inst 0xba0c018c
	// adcs x13, x13, x13
	.inst 0xba0d01ad
	// adcs x14, x14, x14
	.inst 0xba0e01ce
	// adcs x15, x15, x15
	.inst 0xba0f01ef
	// adcs x21, x21, x21
	.inst 0xba1502b5
	// adcs x4, x4, x4
	.inst 0xba040084
	// adcs x5, x5, x5
	.inst 0xba0500a5
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// mul x17, x8, x8
	.inst 0x9b087d11
	// umulh x2, x8, x8
	.inst 0x9bc87d02
	// adds x22, x22, x2
	.inst 0xab0202d6
	// mul x2, x9, x9
	.inst 0x9b097d22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// umulh x2, x9, x9
	.inst 0x9bc97d22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x10, x10
	.inst 0x9b0a7d42
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x10, x10
	.inst 0x9bca7d42
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x16, x16
	.inst 0x9b107e02
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x16, x16
	.inst 0x9bd07e02
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x24, x24
	.inst 0x9b187f02
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x24, x24
	.inst 0x9bd87f02
	// adcs x4, x4, x2
	.inst 0xba020084
	// mul x2, x25, x25
	.inst 0x9b197f22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// umulh x2, x25, x25
	.inst 0x9bd97f22
	// adc x6, x6, x2
	.inst 0x9a0200c6
	// stp x17, x22, [x0, #384]
	.inst 0xa9185811
	// stp x23, x11, [x0, #400]
	.inst 0xa9192c17
	// stp x12, x13, [x0, #416]
	.inst 0xa91a340c
	// stp x14, x15, [x0, #432]
	.inst 0xa91b3c0e
	// stp x21, x4, [x0, #448]
	.inst 0xa91c1015
	// stp x5, x6, [x0, #464]
	.inst 0xa91d1805
	ret
.p2align 6
pd_vg_p384_plain_mul_add:
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// ldp x8, x9, [x27, #0]
	.inst 0xa9402768
	// ldp x10, x16, [x27, #16]
	.inst 0xa941436a
	// ldp x24, x25, [x27, #32]
	.inst 0xa9426778
	// ldr x1, [x26, #0]
	.inst 0xf9400341
	// mul x17, x1, x8
	.inst 0x9b087c31
	// mul x22, x1, x9
	.inst 0x9b097c36
	// mul x23, x1, x10
	.inst 0x9b0a7c37
	// mul x11, x1, x16
	.inst 0x9b107c2b
	// mul x12, x1, x24
	.inst 0x9b187c2c
	// mul x13, x1, x25
	.inst 0x9b197c2d
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x22, x22, x2
	.inst 0xab0202d6
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x14, x2, x7
	.inst 0x9a07004e
	// ldr x1, [x26, #8]
	.inst 0xf9400741
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x22, x22, x2
	.inst 0xab0202d6
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// adc x15, x7, x7
	.inst 0x9a0700ef
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x23, x23, x2
	.inst 0xab0202f7
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x15, x15, x2
	.inst 0x9a0201ef
	// ldr x1, [x26, #16]
	.inst 0xf9400b41
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x23, x23, x2
	.inst 0xab0202f7
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// adc x21, x7, x7
	.inst 0x9a0700f5
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x11, x11, x2
	.inst 0xab02016b
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x21, x21, x2
	.inst 0x9a0202b5
	// ldr x1, [x26, #24]
	.inst 0xf9400f41
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x11, x11, x2
	.inst 0xab02016b
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// adc x4, x7, x7
	.inst 0x9a0700e4
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x12, x12, x2
	.inst 0xab02018c
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x4, x4, x2
	.inst 0x9a020084
	// ldr x1, [x26, #32]
	.inst 0xf9401341
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x12, x12, x2
	.inst 0xab02018c
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// adc x5, x7, x7
	.inst 0x9a0700e5
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x13, x13, x2
	.inst 0xab0201ad
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x5, x5, x2
	.inst 0x9a0200a5
	// ldr x1, [x26, #40]
	.inst 0xf9401741
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x13, x13, x2
	.inst 0xab0201ad
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x14, x14, x2
	.inst 0xab0201ce
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x6, x6, x2
	.inst 0x9a0200c6
	// ldp x1, x2, [x0, #384]
	.inst 0xa9580801
	// ldp x8, x9, [x0, #400]
	.inst 0xa9592408
	// ldp x10, x16, [x0, #416]
	.inst 0xa95a400a
	// adds x17, x17, x1
	.inst 0xab010231
	// adcs x22, x22, x2
	.inst 0xba0202d6
	// adcs x23, x23, x8
	.inst 0xba0802f7
	// adcs x11, x11, x9
	.inst 0xba09016b
	// adcs x12, x12, x10
	.inst 0xba0a018c
	// adcs x13, x13, x16
	.inst 0xba1001ad
	// ldp x1, x2, [x0, #432]
	.inst 0xa95b0801
	// ldp x8, x9, [x0, #448]
	.inst 0xa95c2408
	// ldp x10, x16, [x0, #464]
	.inst 0xa95d400a
	// adcs x14, x14, x1
	.inst 0xba0101ce
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// adcs x21, x21, x8
	.inst 0xba0802b5
	// adcs x4, x4, x9
	.inst 0xba090084
	// adcs x5, x5, x10
	.inst 0xba0a00a5
	// adcs x6, x6, x16
	.inst 0xba1000c6
	// adc x20, x7, x7
	.inst 0x9a0700f4
	// extr x24, x20, x6, #32
	.inst 0x93c68298
	// extr x16, x6, x5, #32
	.inst 0x93c580d0
	// extr x10, x5, x4, #32
	.inst 0x93c480aa
	// extr x9, x4, x21, #32
	.inst 0x93d58089
	// extr x8, x21, x15, #32
	.inst 0x93cf82a8
	// extr x2, x15, x14, #32
	.inst 0x93ce81e2
	// lsl x1, x14, #32
	.inst 0xd3607dc1
	// adds x17, x17, x14
	.inst 0xab0e0231
	// adcs x22, x22, x15
	.inst 0xba0f02d6
	// adcs x23, x23, x21
	.inst 0xba1502f7
	// adcs x11, x11, x4
	.inst 0xba04016b
	// adcs x12, x12, x5
	.inst 0xba05018c
	// adcs x13, x13, x6
	.inst 0xba0601ad
	// adc x25, x20, x7
	.inst 0x9a070299
	// adds x14, x2, x14
	.inst 0xab0e004e
	// adcs x15, x8, x15
	.inst 0xba0f010f
	// adcs x21, x9, x21
	.inst 0xba150135
	// adcs x4, x10, x4
	.inst 0xba040144
	// adcs x5, x16, x5
	.inst 0xba050205
	// adcs x6, x24, x6
	.inst 0xba060306
	// adc x3, x20, x7
	.inst 0x9a070283
	// adds x22, x22, x1
	.inst 0xab0102d6
	// adcs x23, x23, x14
	.inst 0xba0e02f7
	// adcs x11, x11, x15
	.inst 0xba0f016b
	// adcs x12, x12, x21
	.inst 0xba15018c
	// adcs x13, x13, x4
	.inst 0xba0401ad
	// adcs x25, x25, x5
	.inst 0xba050339
	// adcs x6, x6, x7
	.inst 0xba0700c6
	// adcs x3, x3, x7
	.inst 0xba070063
	// subs x17, x17, x1
	.inst 0xeb010231
	// sbcs x22, x22, x2
	.inst 0xfa0202d6
	// sbcs x23, x23, x8
	.inst 0xfa0802f7
	// sbcs x11, x11, x9
	.inst 0xfa09016b
	// sbcs x12, x12, x10
	.inst 0xfa0a018c
	// sbcs x13, x13, x16
	.inst 0xfa1001ad
	// sbcs x25, x25, x24
	.inst 0xfa180339
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// sbcs x3, x3, x7
	.inst 0xfa070063
	// extr x8, x3, x6, #32
	.inst 0x93c68068
	// extr x2, x6, x25, #32
	.inst 0x93d980c2
	// lsl x1, x25, #32
	.inst 0xd3607f21
	// adds x9, x6, x1
	.inst 0xab0100c9
	// adcs x10, x25, x2
	.inst 0xba02032a
	// adcs x16, x6, x8
	.inst 0xba0800d0
	// adcs x24, x3, x7
	.inst 0xba070078
	// sub x8, x8, x3
	.inst 0xcb030108
	// subs x25, x25, x1
	.inst 0xeb010339
	// sbcs x9, x9, x2
	.inst 0xfa020129
	// sbcs x10, x10, x8
	.inst 0xfa08014a
	// sbcs x16, x16, x7
	.inst 0xfa070210
	// sbcs x24, x24, x7
	.inst 0xfa070318
	// adds x17, x17, x25
	.inst 0xab190231
	// adcs x22, x22, x9
	.inst 0xba0902d6
	// adcs x23, x23, x10
	.inst 0xba0a02f7
	// adcs x11, x11, x16
	.inst 0xba10016b
	// adcs x12, x12, x24
	.inst 0xba18018c
	// adcs x13, x13, x7
	.inst 0xba0701ad
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// movn x24, #0, lsl #0
	.inst 0x92800018
	// lsr x14, x24, #32
	.inst 0xd360ff0e
	// lsl x15, x24, #32
	.inst 0xd3607f0f
	// add x21, x24, x24
	.inst 0x8b180315
	// subs x1, x17, x14
	.inst 0xeb0e0221
	// sbcs x2, x22, x15
	.inst 0xfa0f02c2
	// sbcs x8, x23, x21
	.inst 0xfa1502e8
	// sbcs x9, x11, x24
	.inst 0xfa180169
	// sbcs x10, x12, x24
	.inst 0xfa18018a
	// sbcs x16, x13, x24
	.inst 0xfa1801b0
	// sbcs x6, x6, x7
	.inst 0xfa0700c6
	// csel x17, x1, x17, hs
	.inst 0x9a912031
	// csel x22, x2, x22, hs
	.inst 0x9a962056
	// csel x23, x8, x23, hs
	.inst 0x9a972117
	// csel x11, x9, x11, hs
	.inst 0x9a8b212b
	// csel x12, x10, x12, hs
	.inst 0x9a8c214c
	// csel x13, x16, x13, hs
	.inst 0x9a8d220d
	// stp x17, x22, [x28, #0]
	.inst 0xa9005b91
	// stp x23, x11, [x28, #16]
	.inst 0xa9012f97
	// stp x12, x13, [x28, #32]
	.inst 0xa902378c
	ret
.p2align 6
pd_vg_p384_plain_mul_wide:
	// movz x7, #0, lsl #0
	.inst 0xd2800007
	// ldp x8, x9, [x27, #0]
	.inst 0xa9402768
	// ldp x10, x16, [x27, #16]
	.inst 0xa941436a
	// ldp x24, x25, [x27, #32]
	.inst 0xa9426778
	// ldr x1, [x26, #0]
	.inst 0xf9400341
	// mul x17, x1, x8
	.inst 0x9b087c31
	// mul x22, x1, x9
	.inst 0x9b097c36
	// mul x23, x1, x10
	.inst 0x9b0a7c37
	// mul x11, x1, x16
	.inst 0x9b107c2b
	// mul x12, x1, x24
	.inst 0x9b187c2c
	// mul x13, x1, x25
	.inst 0x9b197c2d
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x22, x22, x2
	.inst 0xab0202d6
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x14, x2, x7
	.inst 0x9a07004e
	// ldr x1, [x26, #8]
	.inst 0xf9400741
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x22, x22, x2
	.inst 0xab0202d6
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x23, x23, x2
	.inst 0xba0202f7
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// adc x15, x7, x7
	.inst 0x9a0700ef
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x23, x23, x2
	.inst 0xab0202f7
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x15, x15, x2
	.inst 0x9a0201ef
	// ldr x1, [x26, #16]
	.inst 0xf9400b41
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x23, x23, x2
	.inst 0xab0202f7
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x11, x11, x2
	.inst 0xba02016b
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// adc x21, x7, x7
	.inst 0x9a0700f5
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x11, x11, x2
	.inst 0xab02016b
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x21, x21, x2
	.inst 0x9a0202b5
	// ldr x1, [x26, #24]
	.inst 0xf9400f41
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x11, x11, x2
	.inst 0xab02016b
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x12, x12, x2
	.inst 0xba02018c
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// adc x4, x7, x7
	.inst 0x9a0700e4
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x12, x12, x2
	.inst 0xab02018c
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x4, x4, x2
	.inst 0x9a020084
	// ldr x1, [x26, #32]
	.inst 0xf9401341
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x12, x12, x2
	.inst 0xab02018c
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x13, x13, x2
	.inst 0xba0201ad
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// adc x5, x7, x7
	.inst 0x9a0700e5
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x13, x13, x2
	.inst 0xab0201ad
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x5, x5, x2
	.inst 0x9a0200a5
	// ldr x1, [x26, #40]
	.inst 0xf9401741
	// mul x2, x1, x8
	.inst 0x9b087c22
	// adds x13, x13, x2
	.inst 0xab0201ad
	// mul x2, x1, x9
	.inst 0x9b097c22
	// adcs x14, x14, x2
	.inst 0xba0201ce
	// mul x2, x1, x10
	.inst 0x9b0a7c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// mul x2, x1, x16
	.inst 0x9b107c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// mul x2, x1, x24
	.inst 0x9b187c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// mul x2, x1, x25
	.inst 0x9b197c22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// adc x6, x7, x7
	.inst 0x9a0700e6
	// umulh x2, x1, x8
	.inst 0x9bc87c22
	// adds x14, x14, x2
	.inst 0xab0201ce
	// umulh x2, x1, x9
	.inst 0x9bc97c22
	// adcs x15, x15, x2
	.inst 0xba0201ef
	// umulh x2, x1, x10
	.inst 0x9bca7c22
	// adcs x21, x21, x2
	.inst 0xba0202b5
	// umulh x2, x1, x16
	.inst 0x9bd07c22
	// adcs x4, x4, x2
	.inst 0xba020084
	// umulh x2, x1, x24
	.inst 0x9bd87c22
	// adcs x5, x5, x2
	.inst 0xba0200a5
	// umulh x2, x1, x25
	.inst 0x9bd97c22
	// adc x6, x6, x2
	.inst 0x9a0200c6
	// stp x17, x22, [x0, #384]
	.inst 0xa9185811
	// stp x23, x11, [x0, #400]
	.inst 0xa9192c17
	// stp x12, x13, [x0, #416]
	.inst 0xa91a340c
	// stp x14, x15, [x0, #432]
	.inst 0xa91b3c0e
	// stp x21, x4, [x0, #448]
	.inst 0xa91c1015
	// stp x5, x6, [x0, #464]
	.inst 0xa91d1805
	ret
.p2align 6
pd_vg_p521_dbl58:
	// mov v31.d[0], x30
	.inst 0x4e081fdf
	// add x27, x0, #432
	.inst 0x9106c01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	bl pd_vg_p521_sqr58
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #576
	.inst 0x9109001b
	bl pd_vg_p521_sqr58
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #504
	.inst 0x9107e01b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// sub x16, x16, x10
	.inst 0xcb0a0210
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// sub x16, x16, x11
	.inst 0xcb0b0210
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// sub x16, x16, x12
	.inst 0xcb0c0210
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// sub x16, x16, x13
	.inst 0xcb0d0210
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// sub x16, x16, x14
	.inst 0xcb0e0210
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// sub x16, x16, x15
	.inst 0xcb0f0210
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// sub x16, x16, x19
	.inst 0xcb130210
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// sub x16, x16, x20
	.inst 0xcb140210
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// sub x16, x16, x21
	.inst 0xcb150210
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #360
	.inst 0x9105a01b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// ldr x16, [x0, #432]
	.inst 0xf940d810
	// add x1, x1, x16
	.inst 0x8b100021
	// ldr x16, [x0, #440]
	.inst 0xf940dc10
	// add x2, x2, x16
	.inst 0x8b100042
	// ldr x16, [x0, #448]
	.inst 0xf940e010
	// add x3, x3, x16
	.inst 0x8b100063
	// ldr x16, [x0, #456]
	.inst 0xf940e410
	// add x4, x4, x16
	.inst 0x8b100084
	// ldr x16, [x0, #464]
	.inst 0xf940e810
	// add x5, x5, x16
	.inst 0x8b1000a5
	// ldr x16, [x0, #472]
	.inst 0xf940ec10
	// add x6, x6, x16
	.inst 0x8b1000c6
	// ldr x16, [x0, #480]
	.inst 0xf940f010
	// add x7, x7, x16
	.inst 0x8b1000e7
	// ldr x16, [x0, #488]
	.inst 0xf940f410
	// add x8, x8, x16
	.inst 0x8b100108
	// ldr x16, [x0, #496]
	.inst 0xf940f810
	// add x9, x9, x16
	.inst 0x8b100129
	// add x27, x0, #432
	.inst 0x9106c01b
	bl pd_vg_p521_sqr58_add
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// ldr x16, [x0, #504]
	.inst 0xf940fc10
	// add x10, x10, x16
	.inst 0x8b10014a
	// ldr x16, [x0, #512]
	.inst 0xf9410010
	// add x11, x11, x16
	.inst 0x8b10016b
	// ldr x16, [x0, #520]
	.inst 0xf9410410
	// add x12, x12, x16
	.inst 0x8b10018c
	// ldr x16, [x0, #528]
	.inst 0xf9410810
	// add x13, x13, x16
	.inst 0x8b1001ad
	// ldr x16, [x0, #536]
	.inst 0xf9410c10
	// add x14, x14, x16
	.inst 0x8b1001ce
	// ldr x16, [x0, #544]
	.inst 0xf9411010
	// add x15, x15, x16
	.inst 0x8b1001ef
	// ldr x16, [x0, #552]
	.inst 0xf9411410
	// add x19, x19, x16
	.inst 0x8b100273
	// ldr x16, [x0, #560]
	.inst 0xf9411810
	// add x20, x20, x16
	.inst 0x8b100294
	// ldr x16, [x0, #568]
	.inst 0xf9411c10
	// add x21, x21, x16
	.inst 0x8b1002b5
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #504]
	.inst 0xf940fc10
	// add x1, x1, x22
	.inst 0x8b160021
	// sub x1, x1, x16
	.inst 0xcb100021
	// ldr x16, [x0, #512]
	.inst 0xf9410010
	// add x2, x2, x23
	.inst 0x8b170042
	// sub x2, x2, x16
	.inst 0xcb100042
	// ldr x16, [x0, #520]
	.inst 0xf9410410
	// add x3, x3, x23
	.inst 0x8b170063
	// sub x3, x3, x16
	.inst 0xcb100063
	// ldr x16, [x0, #528]
	.inst 0xf9410810
	// add x4, x4, x23
	.inst 0x8b170084
	// sub x4, x4, x16
	.inst 0xcb100084
	// ldr x16, [x0, #536]
	.inst 0xf9410c10
	// add x5, x5, x23
	.inst 0x8b1700a5
	// sub x5, x5, x16
	.inst 0xcb1000a5
	// ldr x16, [x0, #544]
	.inst 0xf9411010
	// add x6, x6, x23
	.inst 0x8b1700c6
	// sub x6, x6, x16
	.inst 0xcb1000c6
	// ldr x16, [x0, #552]
	.inst 0xf9411410
	// add x7, x7, x23
	.inst 0x8b1700e7
	// sub x7, x7, x16
	.inst 0xcb1000e7
	// ldr x16, [x0, #560]
	.inst 0xf9411810
	// add x8, x8, x23
	.inst 0x8b170108
	// sub x8, x8, x16
	.inst 0xcb100108
	// ldr x16, [x0, #568]
	.inst 0xf9411c10
	// add x9, x9, x23
	.inst 0x8b170129
	// sub x9, x9, x16
	.inst 0xcb100129
	// add x27, x0, #648
	.inst 0x910a201b
	bl pd_vg_p521_mul58
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// lsl x10, x10, #2
	.inst 0xd37ef54a
	// lsl x11, x11, #2
	.inst 0xd37ef56b
	// lsl x12, x12, #2
	.inst 0xd37ef58c
	// lsl x13, x13, #2
	.inst 0xd37ef5ad
	// lsl x14, x14, #2
	.inst 0xd37ef5ce
	// lsl x15, x15, #2
	.inst 0xd37ef5ef
	// lsl x19, x19, #2
	.inst 0xd37ef673
	// lsl x20, x20, #2
	.inst 0xd37ef694
	// lsl x21, x21, #2
	.inst 0xd37ef6b5
	// add x27, x0, #288
	.inst 0x9104801b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// add x27, x0, #720
	.inst 0x910b401b
	bl pd_vg_p521_mul58
	// add x27, x0, #576
	.inst 0x9109001b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x1, x1, #1
	.inst 0xd37ff821
	// lsl x2, x2, #1
	.inst 0xd37ff842
	// lsl x3, x3, #1
	.inst 0xd37ff863
	// lsl x4, x4, #1
	.inst 0xd37ff884
	// lsl x5, x5, #1
	.inst 0xd37ff8a5
	// lsl x6, x6, #1
	.inst 0xd37ff8c6
	// lsl x7, x7, #1
	.inst 0xd37ff8e7
	// lsl x8, x8, #1
	.inst 0xd37ff908
	// lsl x9, x9, #1
	.inst 0xd37ff929
	// add x27, x0, #792
	.inst 0x910c601b
	bl pd_vg_p521_sqr58
	// add x27, x0, #720
	.inst 0x910b401b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x1, x1, #1
	.inst 0xd37ff821
	// lsl x2, x2, #1
	.inst 0xd37ff842
	// lsl x3, x3, #1
	.inst 0xd37ff863
	// lsl x4, x4, #1
	.inst 0xd37ff884
	// lsl x5, x5, #1
	.inst 0xd37ff8a5
	// lsl x6, x6, #1
	.inst 0xd37ff8c6
	// lsl x7, x7, #1
	.inst 0xd37ff8e7
	// lsl x8, x8, #1
	.inst 0xd37ff908
	// lsl x9, x9, #1
	.inst 0xd37ff929
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x16, x1, #1
	.inst 0xd37ff830
	// add x1, x1, x16
	.inst 0x8b100021
	// lsl x16, x2, #1
	.inst 0xd37ff850
	// add x2, x2, x16
	.inst 0x8b100042
	// lsl x16, x3, #1
	.inst 0xd37ff870
	// add x3, x3, x16
	.inst 0x8b100063
	// lsl x16, x4, #1
	.inst 0xd37ff890
	// add x4, x4, x16
	.inst 0x8b100084
	// lsl x16, x5, #1
	.inst 0xd37ff8b0
	// add x5, x5, x16
	.inst 0x8b1000a5
	// lsl x16, x6, #1
	.inst 0xd37ff8d0
	// add x6, x6, x16
	.inst 0x8b1000c6
	// lsl x16, x7, #1
	.inst 0xd37ff8f0
	// add x7, x7, x16
	.inst 0x8b1000e7
	// lsl x16, x8, #1
	.inst 0xd37ff910
	// add x8, x8, x16
	.inst 0x8b100108
	// lsl x16, x9, #1
	.inst 0xd37ff930
	// add x9, x9, x16
	.inst 0x8b100129
	// add x27, x0, #288
	.inst 0x9104801b
	bl pd_vg_p521_sqr58_add
	// add x27, x0, #792
	.inst 0x910c601b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x1, x1, #1
	.inst 0xd37ff821
	// lsl x2, x2, #1
	.inst 0xd37ff842
	// lsl x3, x3, #1
	.inst 0xd37ff863
	// lsl x4, x4, #1
	.inst 0xd37ff884
	// lsl x5, x5, #1
	.inst 0xd37ff8a5
	// lsl x6, x6, #1
	.inst 0xd37ff8c6
	// lsl x7, x7, #1
	.inst 0xd37ff8e7
	// lsl x8, x8, #1
	.inst 0xd37ff908
	// lsl x9, x9, #1
	.inst 0xd37ff929
	// movn x22, #15, lsl #0
	.inst 0x928001f6
	// movk x22, #8191, lsl #48
	.inst 0xf2e3fff6
	// movn x23, #7, lsl #0
	.inst 0x928000f7
	// movk x23, #8191, lsl #48
	.inst 0xf2e3fff7
	// sub x16, x22, x1
	.inst 0xcb0102d0
	// str x16, [x0, #864]
	.inst 0xf901b010
	// sub x16, x23, x2
	.inst 0xcb0202f0
	// str x16, [x0, #872]
	.inst 0xf901b410
	// sub x16, x23, x3
	.inst 0xcb0302f0
	// str x16, [x0, #880]
	.inst 0xf901b810
	// sub x16, x23, x4
	.inst 0xcb0402f0
	// str x16, [x0, #888]
	.inst 0xf901bc10
	// sub x16, x23, x5
	.inst 0xcb0502f0
	// str x16, [x0, #896]
	.inst 0xf901c010
	// sub x16, x23, x6
	.inst 0xcb0602f0
	// str x16, [x0, #904]
	.inst 0xf901c410
	// sub x16, x23, x7
	.inst 0xcb0702f0
	// str x16, [x0, #912]
	.inst 0xf901c810
	// sub x16, x23, x8
	.inst 0xcb0802f0
	// str x16, [x0, #920]
	.inst 0xf901cc10
	// sub x16, x23, x9
	.inst 0xcb0902f0
	// str x16, [x0, #928]
	.inst 0xf901d010
	// add x27, x0, #720
	.inst 0x910b401b
	// ldp x10, x11, [x27, #0]
	.inst 0xa9402f6a
	// ldp x12, x13, [x27, #16]
	.inst 0xa941376c
	// ldp x14, x15, [x27, #32]
	.inst 0xa9423f6e
	// ldp x19, x20, [x27, #48]
	.inst 0xa9435373
	// ldr x21, [x27, #64]
	.inst 0xf9402375
	// movn x22, #7, lsl #0
	.inst 0x928000f6
	// movk x22, #4095, lsl #48
	.inst 0xf2e1fff6
	// movn x23, #3, lsl #0
	.inst 0x92800077
	// movk x23, #4095, lsl #48
	.inst 0xf2e1fff7
	// ldr x16, [x0, #288]
	.inst 0xf9409010
	// add x10, x10, x22
	.inst 0x8b16014a
	// sub x10, x10, x16
	.inst 0xcb10014a
	// ldr x16, [x0, #296]
	.inst 0xf9409410
	// add x11, x11, x23
	.inst 0x8b17016b
	// sub x11, x11, x16
	.inst 0xcb10016b
	// ldr x16, [x0, #304]
	.inst 0xf9409810
	// add x12, x12, x23
	.inst 0x8b17018c
	// sub x12, x12, x16
	.inst 0xcb10018c
	// ldr x16, [x0, #312]
	.inst 0xf9409c10
	// add x13, x13, x23
	.inst 0x8b1701ad
	// sub x13, x13, x16
	.inst 0xcb1001ad
	// ldr x16, [x0, #320]
	.inst 0xf940a010
	// add x14, x14, x23
	.inst 0x8b1701ce
	// sub x14, x14, x16
	.inst 0xcb1001ce
	// ldr x16, [x0, #328]
	.inst 0xf940a410
	// add x15, x15, x23
	.inst 0x8b1701ef
	// sub x15, x15, x16
	.inst 0xcb1001ef
	// ldr x16, [x0, #336]
	.inst 0xf940a810
	// add x19, x19, x23
	.inst 0x8b170273
	// sub x19, x19, x16
	.inst 0xcb100273
	// ldr x16, [x0, #344]
	.inst 0xf940ac10
	// add x20, x20, x23
	.inst 0x8b170294
	// sub x20, x20, x16
	.inst 0xcb100294
	// ldr x16, [x0, #352]
	.inst 0xf940b010
	// add x21, x21, x23
	.inst 0x8b1702b5
	// sub x21, x21, x16
	.inst 0xcb1002b5
	// add x27, x0, #648
	.inst 0x910a201b
	// ldp x1, x2, [x27, #0]
	.inst 0xa9400b61
	// ldp x3, x4, [x27, #16]
	.inst 0xa9411363
	// ldp x5, x6, [x27, #32]
	.inst 0xa9421b65
	// ldp x7, x8, [x27, #48]
	.inst 0xa9432367
	// ldr x9, [x27, #64]
	.inst 0xf9402369
	// lsl x16, x1, #1
	.inst 0xd37ff830
	// add x1, x1, x16
	.inst 0x8b100021
	// lsl x16, x2, #1
	.inst 0xd37ff850
	// add x2, x2, x16
	.inst 0x8b100042
	// lsl x16, x3, #1
	.inst 0xd37ff870
	// add x3, x3, x16
	.inst 0x8b100063
	// lsl x16, x4, #1
	.inst 0xd37ff890
	// add x4, x4, x16
	.inst 0x8b100084
	// lsl x16, x5, #1
	.inst 0xd37ff8b0
	// add x5, x5, x16
	.inst 0x8b1000a5
	// lsl x16, x6, #1
	.inst 0xd37ff8d0
	// add x6, x6, x16
	.inst 0x8b1000c6
	// lsl x16, x7, #1
	.inst 0xd37ff8f0
	// add x7, x7, x16
	.inst 0x8b1000e7
	// lsl x16, x8, #1
	.inst 0xd37ff910
	// add x8, x8, x16
	.inst 0x8b100108
	// lsl x16, x9, #1
	.inst 0xd37ff930
	// add x9, x9, x16
	.inst 0x8b100129
	// add x27, x0, #360
	.inst 0x9105a01b
	bl pd_vg_p521_mul58_add
	// umov x30, v31.d[0]
	.inst 0x4e083ffe
	ret
.p2align 6
pd_vg_p521_sqr58:
	// add x10, x1, x1
	.inst 0x8b01002a
	// add x11, x2, x2
	.inst 0x8b02004b
	// add x12, x3, x3
	.inst 0x8b03006c
	// add x13, x4, x4
	.inst 0x8b04008d
	// add x14, x5, x5
	.inst 0x8b0500ae
	// add x15, x6, x6
	.inst 0x8b0600cf
	// add x19, x7, x7
	.inst 0x8b0700f3
	// add x20, x8, x8
	.inst 0x8b080114
	// add x21, x9, x9
	.inst 0x8b090135
	// mul x22, x11, x21
	.inst 0x9b157d76
	// umulh x23, x11, x21
	.inst 0x9bd57d77
	// mul x24, x12, x20
	.inst 0x9b147d98
	// umulh x17, x12, x20
	.inst 0x9bd47d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x13, x19
	.inst 0x9b137db8
	// umulh x17, x13, x19
	.inst 0x9bd37db1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x14, x15
	.inst 0x9b0f7dd8
	// umulh x17, x14, x15
	.inst 0x9bcf7dd1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x1, x1
	.inst 0x9b017c38
	// umulh x17, x1, x1
	.inst 0x9bc17c31
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x2
	.inst 0x9b027d56
	// umulh x23, x10, x2
	.inst 0x9bc27d57
	// mul x24, x12, x21
	.inst 0x9b157d98
	// umulh x17, x12, x21
	.inst 0x9bd57d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x13, x20
	.inst 0x9b147db8
	// umulh x17, x13, x20
	.inst 0x9bd47db1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x14, x19
	.inst 0x9b137dd8
	// umulh x17, x14, x19
	.inst 0x9bd37dd1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x15, x6
	.inst 0x9b067df8
	// umulh x17, x15, x6
	.inst 0x9bc67df1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x3
	.inst 0x9b037d56
	// umulh x23, x10, x3
	.inst 0x9bc37d57
	// mul x24, x13, x21
	.inst 0x9b157db8
	// umulh x17, x13, x21
	.inst 0x9bd57db1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x14, x20
	.inst 0x9b147dd8
	// umulh x17, x14, x20
	.inst 0x9bd47dd1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x15, x19
	.inst 0x9b137df8
	// umulh x17, x15, x19
	.inst 0x9bd37df1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x2, x2
	.inst 0x9b027c58
	// umulh x17, x2, x2
	.inst 0x9bc27c51
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x4
	.inst 0x9b047d56
	// umulh x23, x10, x4
	.inst 0x9bc47d57
	// mul x24, x11, x3
	.inst 0x9b037d78
	// umulh x17, x11, x3
	.inst 0x9bc37d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x14, x21
	.inst 0x9b157dd8
	// umulh x17, x14, x21
	.inst 0x9bd57dd1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x15, x20
	.inst 0x9b147df8
	// umulh x17, x15, x20
	.inst 0x9bd47df1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x19, x7
	.inst 0x9b077e78
	// umulh x17, x19, x7
	.inst 0x9bc77e71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x5
	.inst 0x9b057d56
	// umulh x23, x10, x5
	.inst 0x9bc57d57
	// mul x24, x11, x4
	.inst 0x9b047d78
	// umulh x17, x11, x4
	.inst 0x9bc47d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x15, x21
	.inst 0x9b157df8
	// umulh x17, x15, x21
	.inst 0x9bd57df1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x19, x20
	.inst 0x9b147e78
	// umulh x17, x19, x20
	.inst 0x9bd47e71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x3, x3
	.inst 0x9b037c78
	// umulh x17, x3, x3
	.inst 0x9bc37c71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x6
	.inst 0x9b067d56
	// umulh x23, x10, x6
	.inst 0x9bc67d57
	// mul x24, x11, x5
	.inst 0x9b057d78
	// umulh x17, x11, x5
	.inst 0x9bc57d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x12, x4
	.inst 0x9b047d98
	// umulh x17, x12, x4
	.inst 0x9bc47d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x19, x21
	.inst 0x9b157e78
	// umulh x17, x19, x21
	.inst 0x9bd57e71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x20, x8
	.inst 0x9b087e98
	// umulh x17, x20, x8
	.inst 0x9bc87e91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x7
	.inst 0x9b077d56
	// umulh x23, x10, x7
	.inst 0x9bc77d57
	// mul x24, x11, x6
	.inst 0x9b067d78
	// umulh x17, x11, x6
	.inst 0x9bc67d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x12, x5
	.inst 0x9b057d98
	// umulh x17, x12, x5
	.inst 0x9bc57d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x20, x21
	.inst 0x9b157e98
	// umulh x17, x20, x21
	.inst 0x9bd57e91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x4, x4
	.inst 0x9b047c98
	// umulh x17, x4, x4
	.inst 0x9bc47c91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x8
	.inst 0x9b087d56
	// umulh x23, x10, x8
	.inst 0x9bc87d57
	// mul x24, x11, x7
	.inst 0x9b077d78
	// umulh x17, x11, x7
	.inst 0x9bc77d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x12, x6
	.inst 0x9b067d98
	// umulh x17, x12, x6
	.inst 0x9bc67d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x13, x5
	.inst 0x9b057db8
	// umulh x17, x13, x5
	.inst 0x9bc57db1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x21, x9
	.inst 0x9b097eb8
	// umulh x17, x21, x9
	.inst 0x9bc97eb1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x9
	.inst 0x9b097d56
	// umulh x23, x10, x9
	.inst 0x9bc97d57
	// mul x24, x11, x8
	.inst 0x9b087d78
	// umulh x17, x11, x8
	.inst 0x9bc87d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x12, x7
	.inst 0x9b077d98
	// umulh x17, x12, x7
	.inst 0x9bc77d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x13, x6
	.inst 0x9b067db8
	// umulh x17, x13, x6
	.inst 0x9bc67db1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x5, x5
	.inst 0x9b057cb8
	// umulh x17, x5, x5
	.inst 0x9bc57cb1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x16, x17, [x27, #0]
	.inst 0xa9404770
	// extr x26, x26, x25, #57
	.inst 0x93d9e75a
	// lsl x25, x25, #1
	.inst 0xd37ffb39
	// and x25, x25, x28
	.inst 0x8a1c0339
	// add x16, x16, x25
	.inst 0x8b190210
	// add x17, x17, x26
	.inst 0x8b1a0231
	// stp x16, x17, [x27, #0]
	.inst 0xa9004770
	ret
.p2align 6
pd_vg_p521_sqr58_add:
	// add x10, x1, x1
	.inst 0x8b01002a
	// add x11, x2, x2
	.inst 0x8b02004b
	// add x12, x3, x3
	.inst 0x8b03006c
	// add x13, x4, x4
	.inst 0x8b04008d
	// add x14, x5, x5
	.inst 0x8b0500ae
	// add x15, x6, x6
	.inst 0x8b0600cf
	// add x19, x7, x7
	.inst 0x8b0700f3
	// add x20, x8, x8
	.inst 0x8b080114
	// add x21, x9, x9
	.inst 0x8b090135
	// mul x22, x11, x21
	.inst 0x9b157d76
	// umulh x23, x11, x21
	.inst 0x9bd57d77
	// mul x24, x12, x20
	.inst 0x9b147d98
	// umulh x17, x12, x20
	.inst 0x9bd47d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x13, x19
	.inst 0x9b137db8
	// umulh x17, x13, x19
	.inst 0x9bd37db1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x14, x15
	.inst 0x9b0f7dd8
	// umulh x17, x14, x15
	.inst 0x9bcf7dd1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x1, x1
	.inst 0x9b017c38
	// umulh x17, x1, x1
	.inst 0x9bc17c31
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldr x16, [x0, #864]
	.inst 0xf941b010
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x2
	.inst 0x9b027d56
	// umulh x23, x10, x2
	.inst 0x9bc27d57
	// mul x24, x12, x21
	.inst 0x9b157d98
	// umulh x17, x12, x21
	.inst 0x9bd57d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x13, x20
	.inst 0x9b147db8
	// umulh x17, x13, x20
	.inst 0x9bd47db1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x14, x19
	.inst 0x9b137dd8
	// umulh x17, x14, x19
	.inst 0x9bd37dd1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x15, x6
	.inst 0x9b067df8
	// umulh x17, x15, x6
	.inst 0x9bc67df1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldr x16, [x0, #872]
	.inst 0xf941b410
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x3
	.inst 0x9b037d56
	// umulh x23, x10, x3
	.inst 0x9bc37d57
	// mul x24, x13, x21
	.inst 0x9b157db8
	// umulh x17, x13, x21
	.inst 0x9bd57db1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x14, x20
	.inst 0x9b147dd8
	// umulh x17, x14, x20
	.inst 0x9bd47dd1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x15, x19
	.inst 0x9b137df8
	// umulh x17, x15, x19
	.inst 0x9bd37df1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x2, x2
	.inst 0x9b027c58
	// umulh x17, x2, x2
	.inst 0x9bc27c51
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldr x16, [x0, #880]
	.inst 0xf941b810
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x4
	.inst 0x9b047d56
	// umulh x23, x10, x4
	.inst 0x9bc47d57
	// mul x24, x11, x3
	.inst 0x9b037d78
	// umulh x17, x11, x3
	.inst 0x9bc37d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x14, x21
	.inst 0x9b157dd8
	// umulh x17, x14, x21
	.inst 0x9bd57dd1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x15, x20
	.inst 0x9b147df8
	// umulh x17, x15, x20
	.inst 0x9bd47df1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x19, x7
	.inst 0x9b077e78
	// umulh x17, x19, x7
	.inst 0x9bc77e71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldr x16, [x0, #888]
	.inst 0xf941bc10
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x5
	.inst 0x9b057d56
	// umulh x23, x10, x5
	.inst 0x9bc57d57
	// mul x24, x11, x4
	.inst 0x9b047d78
	// umulh x17, x11, x4
	.inst 0x9bc47d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x15, x21
	.inst 0x9b157df8
	// umulh x17, x15, x21
	.inst 0x9bd57df1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x19, x20
	.inst 0x9b147e78
	// umulh x17, x19, x20
	.inst 0x9bd47e71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x3, x3
	.inst 0x9b037c78
	// umulh x17, x3, x3
	.inst 0x9bc37c71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldr x16, [x0, #896]
	.inst 0xf941c010
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x6
	.inst 0x9b067d56
	// umulh x23, x10, x6
	.inst 0x9bc67d57
	// mul x24, x11, x5
	.inst 0x9b057d78
	// umulh x17, x11, x5
	.inst 0x9bc57d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x12, x4
	.inst 0x9b047d98
	// umulh x17, x12, x4
	.inst 0x9bc47d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x19, x21
	.inst 0x9b157e78
	// umulh x17, x19, x21
	.inst 0x9bd57e71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x20, x8
	.inst 0x9b087e98
	// umulh x17, x20, x8
	.inst 0x9bc87e91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldr x16, [x0, #904]
	.inst 0xf941c410
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x7
	.inst 0x9b077d56
	// umulh x23, x10, x7
	.inst 0x9bc77d57
	// mul x24, x11, x6
	.inst 0x9b067d78
	// umulh x17, x11, x6
	.inst 0x9bc67d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x12, x5
	.inst 0x9b057d98
	// umulh x17, x12, x5
	.inst 0x9bc57d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x20, x21
	.inst 0x9b157e98
	// umulh x17, x20, x21
	.inst 0x9bd57e91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x4, x4
	.inst 0x9b047c98
	// umulh x17, x4, x4
	.inst 0x9bc47c91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldr x16, [x0, #912]
	.inst 0xf941c810
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x8
	.inst 0x9b087d56
	// umulh x23, x10, x8
	.inst 0x9bc87d57
	// mul x24, x11, x7
	.inst 0x9b077d78
	// umulh x17, x11, x7
	.inst 0x9bc77d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x12, x6
	.inst 0x9b067d98
	// umulh x17, x12, x6
	.inst 0x9bc67d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x13, x5
	.inst 0x9b057db8
	// umulh x17, x13, x5
	.inst 0x9bc57db1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x21, x9
	.inst 0x9b097eb8
	// umulh x17, x21, x9
	.inst 0x9bc97eb1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldr x16, [x0, #920]
	.inst 0xf941cc10
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// mul x22, x10, x9
	.inst 0x9b097d56
	// umulh x23, x10, x9
	.inst 0x9bc97d57
	// mul x24, x11, x8
	.inst 0x9b087d78
	// umulh x17, x11, x8
	.inst 0x9bc87d71
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x12, x7
	.inst 0x9b077d98
	// umulh x17, x12, x7
	.inst 0x9bc77d91
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x13, x6
	.inst 0x9b067db8
	// umulh x17, x13, x6
	.inst 0x9bc67db1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// mul x24, x5, x5
	.inst 0x9b057cb8
	// umulh x17, x5, x5
	.inst 0x9bc57cb1
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldr x16, [x0, #928]
	.inst 0xf941d010
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x16, x17, [x27, #0]
	.inst 0xa9404770
	// extr x26, x26, x25, #57
	.inst 0x93d9e75a
	// lsl x25, x25, #1
	.inst 0xd37ffb39
	// and x25, x25, x28
	.inst 0x8a1c0339
	// add x16, x16, x25
	.inst 0x8b190210
	// add x17, x17, x26
	.inst 0x8b1a0231
	// stp x16, x17, [x27, #0]
	.inst 0xa9004770
	ret
.p2align 6
pd_vg_p521_mul58:
	// mul x25, x1, x10
	.inst 0x9b0a7c39
	// umulh x26, x1, x10
	.inst 0x9bca7c3a
	// stp x25, x26, [x0, #0]
	.inst 0xa9006819
	// mul x16, x2, x11
	.inst 0x9b0b7c50
	// umulh x17, x2, x11
	.inst 0x9bcb7c51
	// stp x16, x17, [x0, #16]
	.inst 0xa9014410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x3, x12
	.inst 0x9b0c7c70
	// umulh x17, x3, x12
	.inst 0x9bcc7c71
	// stp x16, x17, [x0, #32]
	.inst 0xa9024410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x4, x13
	.inst 0x9b0d7c90
	// umulh x17, x4, x13
	.inst 0x9bcd7c91
	// stp x16, x17, [x0, #48]
	.inst 0xa9034410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x5, x14
	.inst 0x9b0e7cb0
	// umulh x17, x5, x14
	.inst 0x9bce7cb1
	// stp x16, x17, [x0, #64]
	.inst 0xa9044410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x6, x15
	.inst 0x9b0f7cd0
	// umulh x17, x6, x15
	.inst 0x9bcf7cd1
	// stp x16, x17, [x0, #80]
	.inst 0xa9054410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x7, x19
	.inst 0x9b137cf0
	// umulh x17, x7, x19
	.inst 0x9bd37cf1
	// stp x16, x17, [x0, #96]
	.inst 0xa9064410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x8, x20
	.inst 0x9b147d10
	// umulh x17, x8, x20
	.inst 0x9bd47d11
	// stp x16, x17, [x0, #112]
	.inst 0xa9074410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x9, x21
	.inst 0x9b157d30
	// umulh x17, x9, x21
	.inst 0x9bd57d31
	// stp x16, x17, [x0, #128]
	.inst 0xa9084410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// adds x25, x25, x25
	.inst 0xab190339
	// adc x26, x26, x26
	.inst 0x9a1a035a
	// ldp x16, x17, [x0, #0]
	.inst 0xa9404410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #144]
	.inst 0xa9096819
	// ldp x16, x17, [x0, #16]
	.inst 0xa9414410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #160]
	.inst 0xa90a6819
	// ldp x16, x17, [x0, #32]
	.inst 0xa9424410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #176]
	.inst 0xa90b6819
	// ldp x16, x17, [x0, #48]
	.inst 0xa9434410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #192]
	.inst 0xa90c6819
	// ldp x16, x17, [x0, #64]
	.inst 0xa9444410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #208]
	.inst 0xa90d6819
	// ldp x16, x17, [x0, #80]
	.inst 0xa9454410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #224]
	.inst 0xa90e6819
	// ldp x16, x17, [x0, #96]
	.inst 0xa9464410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #240]
	.inst 0xa90f6819
	// ldp x16, x17, [x0, #112]
	.inst 0xa9474410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #256]
	.inst 0xa9106819
	// ldp x16, x17, [x0, #128]
	.inst 0xa9484410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #272]
	.inst 0xa9116819
	// ldp x22, x23, [x0, #0]
	.inst 0xa9405c16
	// add x16, x2, x9
	.inst 0x8b090050
	// add x17, x11, x21
	.inst 0x8b150171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x3, x8
	.inst 0x8b080070
	// add x17, x12, x20
	.inst 0x8b140191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x4, x7
	.inst 0x8b070090
	// add x17, x13, x19
	.inst 0x8b1301b1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x5, x6
	.inst 0x8b0600b0
	// add x17, x14, x15
	.inst 0x8b0f01d1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// ldp x16, x17, [x0, #144]
	.inst 0xa9494410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #80]
	.inst 0xa9455c16
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x3, x9
	.inst 0x8b090070
	// add x17, x12, x21
	.inst 0x8b150191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x4, x8
	.inst 0x8b080090
	// add x17, x13, x20
	.inst 0x8b1401b1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x5, x7
	.inst 0x8b0700b0
	// add x17, x14, x19
	.inst 0x8b1301d1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x2
	.inst 0x8b020030
	// add x17, x10, x11
	.inst 0x8b0b0151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #160]
	.inst 0xa94a4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #16]
	.inst 0xa9415c16
	// add x16, x4, x9
	.inst 0x8b090090
	// add x17, x13, x21
	.inst 0x8b1501b1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x5, x8
	.inst 0x8b0800b0
	// add x17, x14, x20
	.inst 0x8b1401d1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x6, x7
	.inst 0x8b0700d0
	// add x17, x15, x19
	.inst 0x8b1301f1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x3
	.inst 0x8b030030
	// add x17, x10, x12
	.inst 0x8b0c0151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #176]
	.inst 0xa94b4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #96]
	.inst 0xa9465c16
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x5, x9
	.inst 0x8b0900b0
	// add x17, x14, x21
	.inst 0x8b1501d1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x6, x8
	.inst 0x8b0800d0
	// add x17, x15, x20
	.inst 0x8b1401f1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x4
	.inst 0x8b040030
	// add x17, x10, x13
	.inst 0x8b0d0151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x3
	.inst 0x8b030050
	// add x17, x11, x12
	.inst 0x8b0c0171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #192]
	.inst 0xa94c4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #32]
	.inst 0xa9425c16
	// add x16, x6, x9
	.inst 0x8b0900d0
	// add x17, x15, x21
	.inst 0x8b1501f1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x7, x8
	.inst 0x8b0800f0
	// add x17, x19, x20
	.inst 0x8b140271
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x5
	.inst 0x8b050030
	// add x17, x10, x14
	.inst 0x8b0e0151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x4
	.inst 0x8b040050
	// add x17, x11, x13
	.inst 0x8b0d0171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #208]
	.inst 0xa94d4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #112]
	.inst 0xa9475c16
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x7, x9
	.inst 0x8b0900f0
	// add x17, x19, x21
	.inst 0x8b150271
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x6
	.inst 0x8b060030
	// add x17, x10, x15
	.inst 0x8b0f0151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x5
	.inst 0x8b050050
	// add x17, x11, x14
	.inst 0x8b0e0171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x3, x4
	.inst 0x8b040070
	// add x17, x12, x13
	.inst 0x8b0d0191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #224]
	.inst 0xa94e4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #48]
	.inst 0xa9435c16
	// add x16, x8, x9
	.inst 0x8b090110
	// add x17, x20, x21
	.inst 0x8b150291
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x7
	.inst 0x8b070030
	// add x17, x10, x19
	.inst 0x8b130151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x6
	.inst 0x8b060050
	// add x17, x11, x15
	.inst 0x8b0f0171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x3, x5
	.inst 0x8b050070
	// add x17, x12, x14
	.inst 0x8b0e0191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #240]
	.inst 0xa94f4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #128]
	.inst 0xa9485c16
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x8
	.inst 0x8b080030
	// add x17, x10, x20
	.inst 0x8b140151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x7
	.inst 0x8b070050
	// add x17, x11, x19
	.inst 0x8b130171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x3, x6
	.inst 0x8b060070
	// add x17, x12, x15
	.inst 0x8b0f0191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x4, x5
	.inst 0x8b050090
	// add x17, x13, x14
	.inst 0x8b0e01b1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #256]
	.inst 0xa9504410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #64]
	.inst 0xa9445c16
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x9
	.inst 0x8b090030
	// add x17, x10, x21
	.inst 0x8b150151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x8
	.inst 0x8b080050
	// add x17, x11, x20
	.inst 0x8b140171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x3, x7
	.inst 0x8b070070
	// add x17, x12, x19
	.inst 0x8b130191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x4, x6
	.inst 0x8b060090
	// add x17, x13, x15
	.inst 0x8b0f01b1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #272]
	.inst 0xa9514410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x16, x17, [x27, #0]
	.inst 0xa9404770
	// extr x26, x26, x25, #57
	.inst 0x93d9e75a
	// lsl x25, x25, #1
	.inst 0xd37ffb39
	// and x25, x25, x28
	.inst 0x8a1c0339
	// add x16, x16, x25
	.inst 0x8b190210
	// add x17, x17, x26
	.inst 0x8b1a0231
	// stp x16, x17, [x27, #0]
	.inst 0xa9004770
	ret
.p2align 6
pd_vg_p521_mul58_add:
	// mul x25, x1, x10
	.inst 0x9b0a7c39
	// umulh x26, x1, x10
	.inst 0x9bca7c3a
	// stp x25, x26, [x0, #0]
	.inst 0xa9006819
	// mul x16, x2, x11
	.inst 0x9b0b7c50
	// umulh x17, x2, x11
	.inst 0x9bcb7c51
	// stp x16, x17, [x0, #16]
	.inst 0xa9014410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x3, x12
	.inst 0x9b0c7c70
	// umulh x17, x3, x12
	.inst 0x9bcc7c71
	// stp x16, x17, [x0, #32]
	.inst 0xa9024410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x4, x13
	.inst 0x9b0d7c90
	// umulh x17, x4, x13
	.inst 0x9bcd7c91
	// stp x16, x17, [x0, #48]
	.inst 0xa9034410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x5, x14
	.inst 0x9b0e7cb0
	// umulh x17, x5, x14
	.inst 0x9bce7cb1
	// stp x16, x17, [x0, #64]
	.inst 0xa9044410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x6, x15
	.inst 0x9b0f7cd0
	// umulh x17, x6, x15
	.inst 0x9bcf7cd1
	// stp x16, x17, [x0, #80]
	.inst 0xa9054410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x7, x19
	.inst 0x9b137cf0
	// umulh x17, x7, x19
	.inst 0x9bd37cf1
	// stp x16, x17, [x0, #96]
	.inst 0xa9064410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x8, x20
	.inst 0x9b147d10
	// umulh x17, x8, x20
	.inst 0x9bd47d11
	// stp x16, x17, [x0, #112]
	.inst 0xa9074410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// mul x16, x9, x21
	.inst 0x9b157d30
	// umulh x17, x9, x21
	.inst 0x9bd57d31
	// stp x16, x17, [x0, #128]
	.inst 0xa9084410
	// adds x25, x25, x16
	.inst 0xab100339
	// adc x26, x26, x17
	.inst 0x9a11035a
	// adds x25, x25, x25
	.inst 0xab190339
	// adc x26, x26, x26
	.inst 0x9a1a035a
	// ldp x16, x17, [x0, #0]
	.inst 0xa9404410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #144]
	.inst 0xa9096819
	// ldp x16, x17, [x0, #16]
	.inst 0xa9414410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #160]
	.inst 0xa90a6819
	// ldp x16, x17, [x0, #32]
	.inst 0xa9424410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #176]
	.inst 0xa90b6819
	// ldp x16, x17, [x0, #48]
	.inst 0xa9434410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #192]
	.inst 0xa90c6819
	// ldp x16, x17, [x0, #64]
	.inst 0xa9444410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #208]
	.inst 0xa90d6819
	// ldp x16, x17, [x0, #80]
	.inst 0xa9454410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #224]
	.inst 0xa90e6819
	// ldp x16, x17, [x0, #96]
	.inst 0xa9464410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #240]
	.inst 0xa90f6819
	// ldp x16, x17, [x0, #112]
	.inst 0xa9474410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #256]
	.inst 0xa9106819
	// ldp x16, x17, [x0, #128]
	.inst 0xa9484410
	// subs x25, x25, x16
	.inst 0xeb100339
	// sbc x26, x26, x17
	.inst 0xda11035a
	// stp x25, x26, [x0, #272]
	.inst 0xa9116819
	// ldp x22, x23, [x0, #0]
	.inst 0xa9405c16
	// add x16, x2, x9
	.inst 0x8b090050
	// add x17, x11, x21
	.inst 0x8b150171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x3, x8
	.inst 0x8b080070
	// add x17, x12, x20
	.inst 0x8b140191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x4, x7
	.inst 0x8b070090
	// add x17, x13, x19
	.inst 0x8b1301b1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x5, x6
	.inst 0x8b0600b0
	// add x17, x14, x15
	.inst 0x8b0f01d1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// ldp x16, x17, [x0, #144]
	.inst 0xa9494410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// ldr x16, [x0, #864]
	.inst 0xf941b010
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #0]
	.inst 0xf9000370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #80]
	.inst 0xa9455c16
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x3, x9
	.inst 0x8b090070
	// add x17, x12, x21
	.inst 0x8b150191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x4, x8
	.inst 0x8b080090
	// add x17, x13, x20
	.inst 0x8b1401b1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x5, x7
	.inst 0x8b0700b0
	// add x17, x14, x19
	.inst 0x8b1301d1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x2
	.inst 0x8b020030
	// add x17, x10, x11
	.inst 0x8b0b0151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #160]
	.inst 0xa94a4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// ldr x16, [x0, #872]
	.inst 0xf941b410
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #8]
	.inst 0xf9000770
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #16]
	.inst 0xa9415c16
	// add x16, x4, x9
	.inst 0x8b090090
	// add x17, x13, x21
	.inst 0x8b1501b1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x5, x8
	.inst 0x8b0800b0
	// add x17, x14, x20
	.inst 0x8b1401d1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x6, x7
	.inst 0x8b0700d0
	// add x17, x15, x19
	.inst 0x8b1301f1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x3
	.inst 0x8b030030
	// add x17, x10, x12
	.inst 0x8b0c0151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #176]
	.inst 0xa94b4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// ldr x16, [x0, #880]
	.inst 0xf941b810
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #16]
	.inst 0xf9000b70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #96]
	.inst 0xa9465c16
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x5, x9
	.inst 0x8b0900b0
	// add x17, x14, x21
	.inst 0x8b1501d1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x6, x8
	.inst 0x8b0800d0
	// add x17, x15, x20
	.inst 0x8b1401f1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x4
	.inst 0x8b040030
	// add x17, x10, x13
	.inst 0x8b0d0151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x3
	.inst 0x8b030050
	// add x17, x11, x12
	.inst 0x8b0c0171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #192]
	.inst 0xa94c4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// ldr x16, [x0, #888]
	.inst 0xf941bc10
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #24]
	.inst 0xf9000f70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #32]
	.inst 0xa9425c16
	// add x16, x6, x9
	.inst 0x8b0900d0
	// add x17, x15, x21
	.inst 0x8b1501f1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x7, x8
	.inst 0x8b0800f0
	// add x17, x19, x20
	.inst 0x8b140271
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x5
	.inst 0x8b050030
	// add x17, x10, x14
	.inst 0x8b0e0151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x4
	.inst 0x8b040050
	// add x17, x11, x13
	.inst 0x8b0d0171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #208]
	.inst 0xa94d4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// ldr x16, [x0, #896]
	.inst 0xf941c010
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #32]
	.inst 0xf9001370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #112]
	.inst 0xa9475c16
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x7, x9
	.inst 0x8b0900f0
	// add x17, x19, x21
	.inst 0x8b150271
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x6
	.inst 0x8b060030
	// add x17, x10, x15
	.inst 0x8b0f0151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x5
	.inst 0x8b050050
	// add x17, x11, x14
	.inst 0x8b0e0171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x3, x4
	.inst 0x8b040070
	// add x17, x12, x13
	.inst 0x8b0d0191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #224]
	.inst 0xa94e4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// ldr x16, [x0, #904]
	.inst 0xf941c410
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #40]
	.inst 0xf9001770
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #48]
	.inst 0xa9435c16
	// add x16, x8, x9
	.inst 0x8b090110
	// add x17, x20, x21
	.inst 0x8b150291
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x7
	.inst 0x8b070030
	// add x17, x10, x19
	.inst 0x8b130151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x6
	.inst 0x8b060050
	// add x17, x11, x15
	.inst 0x8b0f0171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x3, x5
	.inst 0x8b050070
	// add x17, x12, x14
	.inst 0x8b0e0191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #240]
	.inst 0xa94f4410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// ldr x16, [x0, #912]
	.inst 0xf941c810
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #48]
	.inst 0xf9001b70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #128]
	.inst 0xa9485c16
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x8
	.inst 0x8b080030
	// add x17, x10, x20
	.inst 0x8b140151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x7
	.inst 0x8b070050
	// add x17, x11, x19
	.inst 0x8b130171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x3, x6
	.inst 0x8b060070
	// add x17, x12, x15
	.inst 0x8b0f0191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x4, x5
	.inst 0x8b050090
	// add x17, x13, x14
	.inst 0x8b0e01b1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #256]
	.inst 0xa9504410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// ldr x16, [x0, #920]
	.inst 0xf941cc10
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #56]
	.inst 0xf9001f70
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x22, x23, [x0, #64]
	.inst 0xa9445c16
	// extr x23, x23, x22, #63
	.inst 0x93d6fef7
	// lsl x22, x22, #1
	.inst 0xd37ffad6
	// add x16, x1, x9
	.inst 0x8b090030
	// add x17, x10, x21
	.inst 0x8b150151
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x2, x8
	.inst 0x8b080050
	// add x17, x11, x20
	.inst 0x8b140171
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x3, x7
	.inst 0x8b070070
	// add x17, x12, x19
	.inst 0x8b130191
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// add x16, x4, x6
	.inst 0x8b060090
	// add x17, x13, x15
	.inst 0x8b0f01b1
	// mul x24, x16, x17
	.inst 0x9b117e18
	// umulh x17, x16, x17
	.inst 0x9bd17e11
	// adds x22, x22, x24
	.inst 0xab1802d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// ldp x16, x17, [x0, #272]
	.inst 0xa9514410
	// subs x22, x22, x16
	.inst 0xeb1002d6
	// sbc x23, x23, x17
	.inst 0xda1102f7
	// ldr x16, [x0, #928]
	.inst 0xf941d010
	// movz x17, #0, lsl #0
	.inst 0xd2800011
	// adds x22, x22, x16
	.inst 0xab1002d6
	// adc x23, x23, x17
	.inst 0x9a1102f7
	// adds x22, x22, x25
	.inst 0xab1902d6
	// adc x23, x23, x26
	.inst 0x9a1a02f7
	// and x16, x22, x28
	.inst 0x8a1c02d0
	// extr x25, x23, x22, #58
	.inst 0x93d6eaf9
	// str x16, [x27, #64]
	.inst 0xf9002370
	// lsr x26, x23, #58
	.inst 0xd37afefa
	// ldp x16, x17, [x27, #0]
	.inst 0xa9404770
	// extr x26, x26, x25, #57
	.inst 0x93d9e75a
	// lsl x25, x25, #1
	.inst 0xd37ffb39
	// and x25, x25, x28
	.inst 0x8a1c0339
	// add x16, x16, x25
	.inst 0x8b190210
	// add x17, x17, x26
	.inst 0x8b1a0231
	// stp x16, x17, [x27, #0]
	.inst 0xa9004770
	ret
