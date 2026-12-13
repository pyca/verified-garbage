vpxor  ymm15,ymm15,ymm15
vmovdqu ymm9,YMMWORD PTR [rdi+0x9c0]
vmovdqu ymm10,YMMWORD PTR [rdi+0xac0]
vpermq ymm9,ymm9,0x88
vpermq ymm10,ymm10,0x88
vpblendd ymm9,ymm9,ymm10,0xf0
vpaddq ymm10,ymm9,ymm9
vmovdqa ymm0,ymm9
vpblendd ymm0,ymm0,ymm10,0xcc
vpbroadcastq ymm8,QWORD PTR [rdi+0x1780]
vpblendd ymm8,ymm8,ymm10,0xcc
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0x9e0]
vmovdqu ymm10,YMMWORD PTR [rdi+0xae0]
vpermq ymm9,ymm9,0x88
vpermq ymm10,ymm10,0x88
vpblendd ymm9,ymm9,ymm10,0xf0
vpaddq ymm10,ymm9,ymm9
vmovdqa ymm1,ymm9
vpblendd ymm1,ymm1,ymm10,0xcc
vpbroadcastq ymm8,QWORD PTR [rdi+0x1788]
vpblendd ymm8,ymm8,ymm10,0xcc
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xa00]
vmovdqu ymm10,YMMWORD PTR [rdi+0xb00]
vpermq ymm9,ymm9,0x88
vpermq ymm10,ymm10,0x88
vpblendd ymm9,ymm9,ymm10,0xf0
vpaddq ymm10,ymm9,ymm9
vmovdqa ymm2,ymm9
vpblendd ymm2,ymm2,ymm10,0xcc
vpbroadcastq ymm8,QWORD PTR [rdi+0x1790]
vpblendd ymm8,ymm8,ymm10,0xcc
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xa20]
vmovdqu ymm10,YMMWORD PTR [rdi+0xb20]
vpermq ymm9,ymm9,0x88
vpermq ymm10,ymm10,0x88
vpblendd ymm9,ymm9,ymm10,0xf0
vpaddq ymm10,ymm9,ymm9
vmovdqa ymm3,ymm9
vpblendd ymm3,ymm3,ymm10,0xcc
vpbroadcastq ymm8,QWORD PTR [rdi+0x1798]
vpblendd ymm8,ymm8,ymm10,0xcc
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xa40]
vmovdqu ymm10,YMMWORD PTR [rdi+0xb40]
vpermq ymm9,ymm9,0x88
vpermq ymm10,ymm10,0x88
vpblendd ymm9,ymm9,ymm10,0xf0
vpaddq ymm10,ymm9,ymm9
vmovdqa ymm4,ymm9
vpblendd ymm4,ymm4,ymm10,0xcc
vpbroadcastq ymm8,QWORD PTR [rdi+0x17a0]
vpblendd ymm8,ymm8,ymm10,0xcc
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xa60]
vmovdqu ymm10,YMMWORD PTR [rdi+0xb60]
vpermq ymm9,ymm9,0x88
vpermq ymm10,ymm10,0x88
vpblendd ymm9,ymm9,ymm10,0xf0
vpaddq ymm10,ymm9,ymm9
vmovdqa ymm5,ymm9
vpblendd ymm5,ymm5,ymm10,0xcc
vpbroadcastq ymm8,QWORD PTR [rdi+0x17a8]
vpblendd ymm8,ymm8,ymm10,0xcc
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xa80]
vmovdqu ymm10,YMMWORD PTR [rdi+0xb80]
vpermq ymm9,ymm9,0x88
vpermq ymm10,ymm10,0x88
vpblendd ymm9,ymm9,ymm10,0xf0
vpaddq ymm10,ymm9,ymm9
vmovdqa ymm6,ymm9
vpblendd ymm6,ymm6,ymm10,0xcc
vpbroadcastq ymm8,QWORD PTR [rdi+0x17b0]
vpblendd ymm8,ymm8,ymm10,0xcc
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xaa0]
vmovdqu ymm10,YMMWORD PTR [rdi+0xba0]
vpermq ymm9,ymm9,0x88
vpermq ymm10,ymm10,0x88
vpblendd ymm9,ymm9,ymm10,0xf0
vpaddq ymm10,ymm9,ymm9
vmovdqa ymm7,ymm9
vpblendd ymm7,ymm7,ymm10,0xcc
vpbroadcastq ymm8,QWORD PTR [rdi+0x17b8]
vpblendd ymm8,ymm8,ymm10,0xcc
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vmovdqu YMMWORD PTR [rdi+0x1000],ymm0
vmovdqu ymm9,YMMWORD PTR [rdi+0x9c0]
vpermq ymm10,ymm0,0x0
vpermq ymm8,ymm0,0x55
vpermq ymm0,ymm9,0xff
vpsubq ymm11,ymm0,ymm10
vpaddq ymm10,ymm10,ymm0
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm0,ymm0,ymm11,0x3
vpblendd ymm0,ymm0,ymm12,0x30
vpblendd ymm0,ymm0,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu YMMWORD PTR [rdi+0x1020],ymm1
vmovdqu ymm9,YMMWORD PTR [rdi+0x9e0]
vpermq ymm10,ymm1,0x0
vpermq ymm8,ymm1,0x55
vpermq ymm1,ymm9,0xff
vpsubq ymm11,ymm1,ymm10
vpaddq ymm10,ymm10,ymm1
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm1,ymm1,ymm11,0x3
vpblendd ymm1,ymm1,ymm12,0x30
vpblendd ymm1,ymm1,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu YMMWORD PTR [rdi+0x1040],ymm2
vmovdqu ymm9,YMMWORD PTR [rdi+0xa00]
vpermq ymm10,ymm2,0x0
vpermq ymm8,ymm2,0x55
vpermq ymm2,ymm9,0xff
vpsubq ymm11,ymm2,ymm10
vpaddq ymm10,ymm10,ymm2
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm2,ymm2,ymm11,0x3
vpblendd ymm2,ymm2,ymm12,0x30
vpblendd ymm2,ymm2,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu YMMWORD PTR [rdi+0x1060],ymm3
vmovdqu ymm9,YMMWORD PTR [rdi+0xa20]
vpermq ymm10,ymm3,0x0
vpermq ymm8,ymm3,0x55
vpermq ymm3,ymm9,0xff
vpsubq ymm11,ymm3,ymm10
vpaddq ymm10,ymm10,ymm3
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm3,ymm3,ymm11,0x3
vpblendd ymm3,ymm3,ymm12,0x30
vpblendd ymm3,ymm3,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu YMMWORD PTR [rdi+0x1080],ymm4
vmovdqu ymm9,YMMWORD PTR [rdi+0xa40]
vpermq ymm10,ymm4,0x0
vpermq ymm8,ymm4,0x55
vpermq ymm4,ymm9,0xff
vpsubq ymm11,ymm4,ymm10
vpaddq ymm10,ymm10,ymm4
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm4,ymm4,ymm11,0x3
vpblendd ymm4,ymm4,ymm12,0x30
vpblendd ymm4,ymm4,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu YMMWORD PTR [rdi+0x10a0],ymm5
vmovdqu ymm9,YMMWORD PTR [rdi+0xa60]
vpermq ymm10,ymm5,0x0
vpermq ymm8,ymm5,0x55
vpermq ymm5,ymm9,0xff
vpsubq ymm11,ymm5,ymm10
vpaddq ymm10,ymm10,ymm5
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm5,ymm5,ymm11,0x3
vpblendd ymm5,ymm5,ymm12,0x30
vpblendd ymm5,ymm5,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu YMMWORD PTR [rdi+0x10c0],ymm6
vmovdqu ymm9,YMMWORD PTR [rdi+0xa80]
vpermq ymm10,ymm6,0x0
vpermq ymm8,ymm6,0x55
vpermq ymm6,ymm9,0xff
vpsubq ymm11,ymm6,ymm10
vpaddq ymm10,ymm10,ymm6
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm6,ymm6,ymm11,0x3
vpblendd ymm6,ymm6,ymm12,0x30
vpblendd ymm6,ymm6,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu YMMWORD PTR [rdi+0x10e0],ymm7
vmovdqu ymm9,YMMWORD PTR [rdi+0xaa0]
vpermq ymm10,ymm7,0x0
vpermq ymm8,ymm7,0x55
vpermq ymm7,ymm9,0xff
vpsubq ymm11,ymm7,ymm10
vpaddq ymm10,ymm10,ymm7
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm7,ymm7,ymm11,0x3
vpblendd ymm7,ymm7,ymm12,0x30
vpblendd ymm7,ymm7,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vmovdqu YMMWORD PTR [rdi+0x1100],ymm0
vmovdqu ymm14,YMMWORD PTR [rdi+0x1000]
vpermq ymm14,ymm14,0xee
vmovdqu ymm9,YMMWORD PTR [rdi+0xac0]
vpermq ymm10,ymm14,0x0
vpermq ymm8,ymm14,0x55
vpermq ymm0,ymm9,0xff
vpsubq ymm11,ymm0,ymm10
vpaddq ymm10,ymm10,ymm0
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm0,ymm0,ymm11,0x3
vpblendd ymm0,ymm0,ymm12,0x30
vpblendd ymm0,ymm0,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu YMMWORD PTR [rdi+0x1120],ymm1
vmovdqu ymm14,YMMWORD PTR [rdi+0x1020]
vpermq ymm14,ymm14,0xee
vmovdqu ymm9,YMMWORD PTR [rdi+0xae0]
vpermq ymm10,ymm14,0x0
vpermq ymm8,ymm14,0x55
vpermq ymm1,ymm9,0xff
vpsubq ymm11,ymm1,ymm10
vpaddq ymm10,ymm10,ymm1
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm1,ymm1,ymm11,0x3
vpblendd ymm1,ymm1,ymm12,0x30
vpblendd ymm1,ymm1,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu YMMWORD PTR [rdi+0x1140],ymm2
vmovdqu ymm14,YMMWORD PTR [rdi+0x1040]
vpermq ymm14,ymm14,0xee
vmovdqu ymm9,YMMWORD PTR [rdi+0xb00]
vpermq ymm10,ymm14,0x0
vpermq ymm8,ymm14,0x55
vpermq ymm2,ymm9,0xff
vpsubq ymm11,ymm2,ymm10
vpaddq ymm10,ymm10,ymm2
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm2,ymm2,ymm11,0x3
vpblendd ymm2,ymm2,ymm12,0x30
vpblendd ymm2,ymm2,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu YMMWORD PTR [rdi+0x1160],ymm3
vmovdqu ymm14,YMMWORD PTR [rdi+0x1060]
vpermq ymm14,ymm14,0xee
vmovdqu ymm9,YMMWORD PTR [rdi+0xb20]
vpermq ymm10,ymm14,0x0
vpermq ymm8,ymm14,0x55
vpermq ymm3,ymm9,0xff
vpsubq ymm11,ymm3,ymm10
vpaddq ymm10,ymm10,ymm3
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm3,ymm3,ymm11,0x3
vpblendd ymm3,ymm3,ymm12,0x30
vpblendd ymm3,ymm3,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu YMMWORD PTR [rdi+0x1180],ymm4
vmovdqu ymm14,YMMWORD PTR [rdi+0x1080]
vpermq ymm14,ymm14,0xee
vmovdqu ymm9,YMMWORD PTR [rdi+0xb40]
vpermq ymm10,ymm14,0x0
vpermq ymm8,ymm14,0x55
vpermq ymm4,ymm9,0xff
vpsubq ymm11,ymm4,ymm10
vpaddq ymm10,ymm10,ymm4
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm4,ymm4,ymm11,0x3
vpblendd ymm4,ymm4,ymm12,0x30
vpblendd ymm4,ymm4,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu YMMWORD PTR [rdi+0x11a0],ymm5
vmovdqu ymm14,YMMWORD PTR [rdi+0x10a0]
vpermq ymm14,ymm14,0xee
vmovdqu ymm9,YMMWORD PTR [rdi+0xb60]
vpermq ymm10,ymm14,0x0
vpermq ymm8,ymm14,0x55
vpermq ymm5,ymm9,0xff
vpsubq ymm11,ymm5,ymm10
vpaddq ymm10,ymm10,ymm5
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm5,ymm5,ymm11,0x3
vpblendd ymm5,ymm5,ymm12,0x30
vpblendd ymm5,ymm5,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu YMMWORD PTR [rdi+0x11c0],ymm6
vmovdqu ymm14,YMMWORD PTR [rdi+0x10c0]
vpermq ymm14,ymm14,0xee
vmovdqu ymm9,YMMWORD PTR [rdi+0xb80]
vpermq ymm10,ymm14,0x0
vpermq ymm8,ymm14,0x55
vpermq ymm6,ymm9,0xff
vpsubq ymm11,ymm6,ymm10
vpaddq ymm10,ymm10,ymm6
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm6,ymm6,ymm11,0x3
vpblendd ymm6,ymm6,ymm12,0x30
vpblendd ymm6,ymm6,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu YMMWORD PTR [rdi+0x11e0],ymm7
vmovdqu ymm14,YMMWORD PTR [rdi+0x10e0]
vpermq ymm14,ymm14,0xee
vmovdqu ymm9,YMMWORD PTR [rdi+0xba0]
vpermq ymm10,ymm14,0x0
vpermq ymm8,ymm14,0x55
vpermq ymm7,ymm9,0xff
vpsubq ymm11,ymm7,ymm10
vpaddq ymm10,ymm10,ymm7
vpaddq ymm12,ymm9,ymm9
vpermq ymm13,ymm9,0x0
vpblendd ymm7,ymm7,ymm11,0x3
vpblendd ymm7,ymm7,ymm12,0x30
vpblendd ymm7,ymm7,ymm8,0xc0
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm8,ymm8,ymm13,0xc0
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vmovdqu YMMWORD PTR [rdi+0x1200],ymm0
vmovdqu ymm9,YMMWORD PTR [rdi+0x1100]
vpaddq ymm10,ymm9,ymm9
vpaddq ymm10,ymm10,ymm9
vpaddq ymm11,ymm0,ymm0
vpaddq ymm11,ymm11,ymm0
vpermq ymm10,ymm10,0x0
vpermq ymm11,ymm11,0x0
vpblendd ymm10,ymm10,ymm11,0xcc
vmovdqu YMMWORD PTR [rdi+0x8c0],ymm10
vpermq ymm12,ymm9,0xaa
vpermq ymm13,ymm0,0xaa
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm0,ymm10
vpblendd ymm0,ymm0,ymm12,0xf0
vmovdqu ymm12,YMMWORD PTR [rdi+0x9c0]
vpermq ymm12,ymm12,0x55
vmovdqu ymm13,YMMWORD PTR [rdi+0xac0]
vpermq ymm13,ymm13,0x55
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm8,ymm10
vpblendd ymm8,ymm8,ymm12,0xf0
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu YMMWORD PTR [rdi+0x1220],ymm1
vmovdqu ymm9,YMMWORD PTR [rdi+0x1120]
vpaddq ymm10,ymm9,ymm9
vpaddq ymm10,ymm10,ymm9
vpaddq ymm11,ymm1,ymm1
vpaddq ymm11,ymm11,ymm1
vpermq ymm10,ymm10,0x0
vpermq ymm11,ymm11,0x0
vpblendd ymm10,ymm10,ymm11,0xcc
vmovdqu YMMWORD PTR [rdi+0x8e0],ymm10
vpermq ymm12,ymm9,0xaa
vpermq ymm13,ymm1,0xaa
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm1,ymm10
vpblendd ymm1,ymm1,ymm12,0xf0
vmovdqu ymm12,YMMWORD PTR [rdi+0x9e0]
vpermq ymm12,ymm12,0x55
vmovdqu ymm13,YMMWORD PTR [rdi+0xae0]
vpermq ymm13,ymm13,0x55
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm8,ymm10
vpblendd ymm8,ymm8,ymm12,0xf0
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu YMMWORD PTR [rdi+0x1240],ymm2
vmovdqu ymm9,YMMWORD PTR [rdi+0x1140]
vpaddq ymm10,ymm9,ymm9
vpaddq ymm10,ymm10,ymm9
vpaddq ymm11,ymm2,ymm2
vpaddq ymm11,ymm11,ymm2
vpermq ymm10,ymm10,0x0
vpermq ymm11,ymm11,0x0
vpblendd ymm10,ymm10,ymm11,0xcc
vmovdqu YMMWORD PTR [rdi+0x900],ymm10
vpermq ymm12,ymm9,0xaa
vpermq ymm13,ymm2,0xaa
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm2,ymm10
vpblendd ymm2,ymm2,ymm12,0xf0
vmovdqu ymm12,YMMWORD PTR [rdi+0xa00]
vpermq ymm12,ymm12,0x55
vmovdqu ymm13,YMMWORD PTR [rdi+0xb00]
vpermq ymm13,ymm13,0x55
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm8,ymm10
vpblendd ymm8,ymm8,ymm12,0xf0
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu YMMWORD PTR [rdi+0x1260],ymm3
vmovdqu ymm9,YMMWORD PTR [rdi+0x1160]
vpaddq ymm10,ymm9,ymm9
vpaddq ymm10,ymm10,ymm9
vpaddq ymm11,ymm3,ymm3
vpaddq ymm11,ymm11,ymm3
vpermq ymm10,ymm10,0x0
vpermq ymm11,ymm11,0x0
vpblendd ymm10,ymm10,ymm11,0xcc
vmovdqu YMMWORD PTR [rdi+0x920],ymm10
vpermq ymm12,ymm9,0xaa
vpermq ymm13,ymm3,0xaa
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm3,ymm10
vpblendd ymm3,ymm3,ymm12,0xf0
vmovdqu ymm12,YMMWORD PTR [rdi+0xa20]
vpermq ymm12,ymm12,0x55
vmovdqu ymm13,YMMWORD PTR [rdi+0xb20]
vpermq ymm13,ymm13,0x55
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm8,ymm10
vpblendd ymm8,ymm8,ymm12,0xf0
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu YMMWORD PTR [rdi+0x1280],ymm4
vmovdqu ymm9,YMMWORD PTR [rdi+0x1180]
vpaddq ymm10,ymm9,ymm9
vpaddq ymm10,ymm10,ymm9
vpaddq ymm11,ymm4,ymm4
vpaddq ymm11,ymm11,ymm4
vpermq ymm10,ymm10,0x0
vpermq ymm11,ymm11,0x0
vpblendd ymm10,ymm10,ymm11,0xcc
vmovdqu YMMWORD PTR [rdi+0x940],ymm10
vpermq ymm12,ymm9,0xaa
vpermq ymm13,ymm4,0xaa
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm4,ymm10
vpblendd ymm4,ymm4,ymm12,0xf0
vmovdqu ymm12,YMMWORD PTR [rdi+0xa40]
vpermq ymm12,ymm12,0x55
vmovdqu ymm13,YMMWORD PTR [rdi+0xb40]
vpermq ymm13,ymm13,0x55
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm8,ymm10
vpblendd ymm8,ymm8,ymm12,0xf0
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu YMMWORD PTR [rdi+0x12a0],ymm5
vmovdqu ymm9,YMMWORD PTR [rdi+0x11a0]
vpaddq ymm10,ymm9,ymm9
vpaddq ymm10,ymm10,ymm9
vpaddq ymm11,ymm5,ymm5
vpaddq ymm11,ymm11,ymm5
vpermq ymm10,ymm10,0x0
vpermq ymm11,ymm11,0x0
vpblendd ymm10,ymm10,ymm11,0xcc
vmovdqu YMMWORD PTR [rdi+0x960],ymm10
vpermq ymm12,ymm9,0xaa
vpermq ymm13,ymm5,0xaa
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm5,ymm10
vpblendd ymm5,ymm5,ymm12,0xf0
vmovdqu ymm12,YMMWORD PTR [rdi+0xa60]
vpermq ymm12,ymm12,0x55
vmovdqu ymm13,YMMWORD PTR [rdi+0xb60]
vpermq ymm13,ymm13,0x55
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm8,ymm10
vpblendd ymm8,ymm8,ymm12,0xf0
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu YMMWORD PTR [rdi+0x12c0],ymm6
vmovdqu ymm9,YMMWORD PTR [rdi+0x11c0]
vpaddq ymm10,ymm9,ymm9
vpaddq ymm10,ymm10,ymm9
vpaddq ymm11,ymm6,ymm6
vpaddq ymm11,ymm11,ymm6
vpermq ymm10,ymm10,0x0
vpermq ymm11,ymm11,0x0
vpblendd ymm10,ymm10,ymm11,0xcc
vmovdqu YMMWORD PTR [rdi+0x980],ymm10
vpermq ymm12,ymm9,0xaa
vpermq ymm13,ymm6,0xaa
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm6,ymm10
vpblendd ymm6,ymm6,ymm12,0xf0
vmovdqu ymm12,YMMWORD PTR [rdi+0xa80]
vpermq ymm12,ymm12,0x55
vmovdqu ymm13,YMMWORD PTR [rdi+0xb80]
vpermq ymm13,ymm13,0x55
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm8,ymm10
vpblendd ymm8,ymm8,ymm12,0xf0
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu YMMWORD PTR [rdi+0x12e0],ymm7
vmovdqu ymm9,YMMWORD PTR [rdi+0x11e0]
vpaddq ymm10,ymm9,ymm9
vpaddq ymm10,ymm10,ymm9
vpaddq ymm11,ymm7,ymm7
vpaddq ymm11,ymm11,ymm7
vpermq ymm10,ymm10,0x0
vpermq ymm11,ymm11,0x0
vpblendd ymm10,ymm10,ymm11,0xcc
vmovdqu YMMWORD PTR [rdi+0x9a0],ymm10
vpermq ymm12,ymm9,0xaa
vpermq ymm13,ymm7,0xaa
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm7,ymm10
vpblendd ymm7,ymm7,ymm12,0xf0
vmovdqu ymm12,YMMWORD PTR [rdi+0xaa0]
vpermq ymm12,ymm12,0x55
vmovdqu ymm13,YMMWORD PTR [rdi+0xba0]
vpermq ymm13,ymm13,0x55
vpblendd ymm12,ymm12,ymm13,0xcc
vmovdqa ymm8,ymm10
vpblendd ymm8,ymm8,ymm12,0xf0
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vmovdqu ymm9,YMMWORD PTR [rdi+0x1100]
vmovdqu ymm10,YMMWORD PTR [rdi+0x1200]
vpermq ymm11,ymm9,0x55
vpermq ymm12,ymm10,0x55
vpblendd ymm11,ymm11,ymm12,0xcc
vpermq ymm12,ymm0,0x44
vpsubq ymm12,ymm12,ymm11
vpsubq ymm12,ymm12,ymm11
vpsubq ymm11,ymm11,ymm12
vmovdqu ymm13,YMMWORD PTR [rdi+0x9c0]
vpermq ymm14,ymm9,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm0,0xaa
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x0
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0x9c0],ymm13
vpermq ymm8,ymm13,0xaa
vmovdqu ymm13,YMMWORD PTR [rdi+0xac0]
vpermq ymm14,ymm10,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm0,0xff
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x55
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xac0],ymm13
vpermq ymm14,ymm13,0xaa
vpblendd ymm8,ymm8,ymm14,0xcc
vpblendd ymm8,ymm8,ymm11,0xf0
vpermq ymm13,ymm9,0xaa
vpermq ymm14,ymm10,0xaa
vpblendd ymm13,ymm13,ymm14,0xcc
vmovdqu ymm14,YMMWORD PTR [rdi+0x8c0]
vpblendd ymm13,ymm13,ymm14,0xf0
vmovdqa ymm0,ymm13
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0x1120]
vmovdqu ymm10,YMMWORD PTR [rdi+0x1220]
vpermq ymm11,ymm9,0x55
vpermq ymm12,ymm10,0x55
vpblendd ymm11,ymm11,ymm12,0xcc
vpermq ymm12,ymm1,0x44
vpsubq ymm12,ymm12,ymm11
vpsubq ymm12,ymm12,ymm11
vpsubq ymm11,ymm11,ymm12
vmovdqu ymm13,YMMWORD PTR [rdi+0x9e0]
vpermq ymm14,ymm9,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm1,0xaa
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x0
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0x9e0],ymm13
vpermq ymm8,ymm13,0xaa
vmovdqu ymm13,YMMWORD PTR [rdi+0xae0]
vpermq ymm14,ymm10,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm1,0xff
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x55
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xae0],ymm13
vpermq ymm14,ymm13,0xaa
vpblendd ymm8,ymm8,ymm14,0xcc
vpblendd ymm8,ymm8,ymm11,0xf0
vpermq ymm13,ymm9,0xaa
vpermq ymm14,ymm10,0xaa
vpblendd ymm13,ymm13,ymm14,0xcc
vmovdqu ymm14,YMMWORD PTR [rdi+0x8e0]
vpblendd ymm13,ymm13,ymm14,0xf0
vmovdqa ymm1,ymm13
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0x1140]
vmovdqu ymm10,YMMWORD PTR [rdi+0x1240]
vpermq ymm11,ymm9,0x55
vpermq ymm12,ymm10,0x55
vpblendd ymm11,ymm11,ymm12,0xcc
vpermq ymm12,ymm2,0x44
vpsubq ymm12,ymm12,ymm11
vpsubq ymm12,ymm12,ymm11
vpsubq ymm11,ymm11,ymm12
vmovdqu ymm13,YMMWORD PTR [rdi+0xa00]
vpermq ymm14,ymm9,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm2,0xaa
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x0
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xa00],ymm13
vpermq ymm8,ymm13,0xaa
vmovdqu ymm13,YMMWORD PTR [rdi+0xb00]
vpermq ymm14,ymm10,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm2,0xff
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x55
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xb00],ymm13
vpermq ymm14,ymm13,0xaa
vpblendd ymm8,ymm8,ymm14,0xcc
vpblendd ymm8,ymm8,ymm11,0xf0
vpermq ymm13,ymm9,0xaa
vpermq ymm14,ymm10,0xaa
vpblendd ymm13,ymm13,ymm14,0xcc
vmovdqu ymm14,YMMWORD PTR [rdi+0x900]
vpblendd ymm13,ymm13,ymm14,0xf0
vmovdqa ymm2,ymm13
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0x1160]
vmovdqu ymm10,YMMWORD PTR [rdi+0x1260]
vpermq ymm11,ymm9,0x55
vpermq ymm12,ymm10,0x55
vpblendd ymm11,ymm11,ymm12,0xcc
vpermq ymm12,ymm3,0x44
vpsubq ymm12,ymm12,ymm11
vpsubq ymm12,ymm12,ymm11
vpsubq ymm11,ymm11,ymm12
vmovdqu ymm13,YMMWORD PTR [rdi+0xa20]
vpermq ymm14,ymm9,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm3,0xaa
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x0
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xa20],ymm13
vpermq ymm8,ymm13,0xaa
vmovdqu ymm13,YMMWORD PTR [rdi+0xb20]
vpermq ymm14,ymm10,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm3,0xff
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x55
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xb20],ymm13
vpermq ymm14,ymm13,0xaa
vpblendd ymm8,ymm8,ymm14,0xcc
vpblendd ymm8,ymm8,ymm11,0xf0
vpermq ymm13,ymm9,0xaa
vpermq ymm14,ymm10,0xaa
vpblendd ymm13,ymm13,ymm14,0xcc
vmovdqu ymm14,YMMWORD PTR [rdi+0x920]
vpblendd ymm13,ymm13,ymm14,0xf0
vmovdqa ymm3,ymm13
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0x1180]
vmovdqu ymm10,YMMWORD PTR [rdi+0x1280]
vpermq ymm11,ymm9,0x55
vpermq ymm12,ymm10,0x55
vpblendd ymm11,ymm11,ymm12,0xcc
vpermq ymm12,ymm4,0x44
vpsubq ymm12,ymm12,ymm11
vpsubq ymm12,ymm12,ymm11
vpsubq ymm11,ymm11,ymm12
vmovdqu ymm13,YMMWORD PTR [rdi+0xa40]
vpermq ymm14,ymm9,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm4,0xaa
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x0
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xa40],ymm13
vpermq ymm8,ymm13,0xaa
vmovdqu ymm13,YMMWORD PTR [rdi+0xb40]
vpermq ymm14,ymm10,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm4,0xff
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x55
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xb40],ymm13
vpermq ymm14,ymm13,0xaa
vpblendd ymm8,ymm8,ymm14,0xcc
vpblendd ymm8,ymm8,ymm11,0xf0
vpermq ymm13,ymm9,0xaa
vpermq ymm14,ymm10,0xaa
vpblendd ymm13,ymm13,ymm14,0xcc
vmovdqu ymm14,YMMWORD PTR [rdi+0x940]
vpblendd ymm13,ymm13,ymm14,0xf0
vmovdqa ymm4,ymm13
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0x11a0]
vmovdqu ymm10,YMMWORD PTR [rdi+0x12a0]
vpermq ymm11,ymm9,0x55
vpermq ymm12,ymm10,0x55
vpblendd ymm11,ymm11,ymm12,0xcc
vpermq ymm12,ymm5,0x44
vpsubq ymm12,ymm12,ymm11
vpsubq ymm12,ymm12,ymm11
vpsubq ymm11,ymm11,ymm12
vmovdqu ymm13,YMMWORD PTR [rdi+0xa60]
vpermq ymm14,ymm9,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm5,0xaa
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x0
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xa60],ymm13
vpermq ymm8,ymm13,0xaa
vmovdqu ymm13,YMMWORD PTR [rdi+0xb60]
vpermq ymm14,ymm10,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm5,0xff
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x55
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xb60],ymm13
vpermq ymm14,ymm13,0xaa
vpblendd ymm8,ymm8,ymm14,0xcc
vpblendd ymm8,ymm8,ymm11,0xf0
vpermq ymm13,ymm9,0xaa
vpermq ymm14,ymm10,0xaa
vpblendd ymm13,ymm13,ymm14,0xcc
vmovdqu ymm14,YMMWORD PTR [rdi+0x960]
vpblendd ymm13,ymm13,ymm14,0xf0
vmovdqa ymm5,ymm13
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0x11c0]
vmovdqu ymm10,YMMWORD PTR [rdi+0x12c0]
vpermq ymm11,ymm9,0x55
vpermq ymm12,ymm10,0x55
vpblendd ymm11,ymm11,ymm12,0xcc
vpermq ymm12,ymm6,0x44
vpsubq ymm12,ymm12,ymm11
vpsubq ymm12,ymm12,ymm11
vpsubq ymm11,ymm11,ymm12
vmovdqu ymm13,YMMWORD PTR [rdi+0xa80]
vpermq ymm14,ymm9,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm6,0xaa
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x0
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xa80],ymm13
vpermq ymm8,ymm13,0xaa
vmovdqu ymm13,YMMWORD PTR [rdi+0xb80]
vpermq ymm14,ymm10,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm6,0xff
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x55
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xb80],ymm13
vpermq ymm14,ymm13,0xaa
vpblendd ymm8,ymm8,ymm14,0xcc
vpblendd ymm8,ymm8,ymm11,0xf0
vpermq ymm13,ymm9,0xaa
vpermq ymm14,ymm10,0xaa
vpblendd ymm13,ymm13,ymm14,0xcc
vmovdqu ymm14,YMMWORD PTR [rdi+0x980]
vpblendd ymm13,ymm13,ymm14,0xf0
vmovdqa ymm6,ymm13
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0x11e0]
vmovdqu ymm10,YMMWORD PTR [rdi+0x12e0]
vpermq ymm11,ymm9,0x55
vpermq ymm12,ymm10,0x55
vpblendd ymm11,ymm11,ymm12,0xcc
vpermq ymm12,ymm7,0x44
vpsubq ymm12,ymm12,ymm11
vpsubq ymm12,ymm12,ymm11
vpsubq ymm11,ymm11,ymm12
vmovdqu ymm13,YMMWORD PTR [rdi+0xaa0]
vpermq ymm14,ymm9,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm7,0xaa
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x0
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xaa0],ymm13
vpermq ymm8,ymm13,0xaa
vmovdqu ymm13,YMMWORD PTR [rdi+0xba0]
vpermq ymm14,ymm10,0xff
vpblendd ymm13,ymm13,ymm14,0x3
vpermq ymm14,ymm7,0xff
vpblendd ymm13,ymm13,ymm14,0xc
vpermq ymm14,ymm12,0x55
vpblendd ymm13,ymm13,ymm14,0xc0
vmovdqu YMMWORD PTR [rdi+0xba0],ymm13
vpermq ymm14,ymm13,0xaa
vpblendd ymm8,ymm8,ymm14,0xcc
vpblendd ymm8,ymm8,ymm11,0xf0
vpermq ymm13,ymm9,0xaa
vpermq ymm14,ymm10,0xaa
vpblendd ymm13,ymm13,ymm14,0xcc
vmovdqu ymm14,YMMWORD PTR [rdi+0x9a0]
vpblendd ymm13,ymm13,ymm14,0xf0
vmovdqa ymm7,ymm13
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vpermq ymm9,ymm0,0xee
vpsubq ymm9,ymm9,ymm0
vmovdqu ymm10,YMMWORD PTR [rdi+0x9c0]
vpermq ymm11,ymm9,0x0
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0x9c0],ymm10
vmovdqu ymm10,YMMWORD PTR [rdi+0xac0]
vpermq ymm11,ymm9,0x55
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xac0],ymm10
vpermq ymm9,ymm1,0xee
vpsubq ymm9,ymm9,ymm1
vmovdqu ymm10,YMMWORD PTR [rdi+0x9e0]
vpermq ymm11,ymm9,0x0
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0x9e0],ymm10
vmovdqu ymm10,YMMWORD PTR [rdi+0xae0]
vpermq ymm11,ymm9,0x55
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xae0],ymm10
vpermq ymm9,ymm2,0xee
vpsubq ymm9,ymm9,ymm2
vmovdqu ymm10,YMMWORD PTR [rdi+0xa00]
vpermq ymm11,ymm9,0x0
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xa00],ymm10
vmovdqu ymm10,YMMWORD PTR [rdi+0xb00]
vpermq ymm11,ymm9,0x55
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xb00],ymm10
vpermq ymm9,ymm3,0xee
vpsubq ymm9,ymm9,ymm3
vmovdqu ymm10,YMMWORD PTR [rdi+0xa20]
vpermq ymm11,ymm9,0x0
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xa20],ymm10
vmovdqu ymm10,YMMWORD PTR [rdi+0xb20]
vpermq ymm11,ymm9,0x55
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xb20],ymm10
vpermq ymm9,ymm4,0xee
vpsubq ymm9,ymm9,ymm4
vmovdqu ymm10,YMMWORD PTR [rdi+0xa40]
vpermq ymm11,ymm9,0x0
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xa40],ymm10
vmovdqu ymm10,YMMWORD PTR [rdi+0xb40]
vpermq ymm11,ymm9,0x55
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xb40],ymm10
vpermq ymm9,ymm5,0xee
vpsubq ymm9,ymm9,ymm5
vmovdqu ymm10,YMMWORD PTR [rdi+0xa60]
vpermq ymm11,ymm9,0x0
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xa60],ymm10
vmovdqu ymm10,YMMWORD PTR [rdi+0xb60]
vpermq ymm11,ymm9,0x55
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xb60],ymm10
vpermq ymm9,ymm6,0xee
vpsubq ymm9,ymm9,ymm6
vmovdqu ymm10,YMMWORD PTR [rdi+0xa80]
vpermq ymm11,ymm9,0x0
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xa80],ymm10
vmovdqu ymm10,YMMWORD PTR [rdi+0xb80]
vpermq ymm11,ymm9,0x55
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xb80],ymm10
vpermq ymm9,ymm7,0xee
vpsubq ymm9,ymm9,ymm7
vmovdqu ymm10,YMMWORD PTR [rdi+0xaa0]
vpermq ymm11,ymm9,0x0
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xaa0],ymm10
vmovdqu ymm10,YMMWORD PTR [rdi+0xba0]
vpermq ymm11,ymm9,0x55
vpblendd ymm10,ymm10,ymm11,0x30
vmovdqu YMMWORD PTR [rdi+0xba0],ymm10
ret
.p2align 6"#,
