vmovdqu ymm8, YMMWORD PTR [rdi+0x9c0]
vperm2i128 ymm8, ymm8, YMMWORD PTR [rdi+0xac0], 0x31
vpshufd ymm8, ymm8, 0x4e
vpsubq ymm0, ymm0, ymm8
vmovdqu YMMWORD PTR [rdi+0xbc0], ymm0
vmovdqu ymm8, YMMWORD PTR [rdi+0x9e0]
vperm2i128 ymm8, ymm8, YMMWORD PTR [rdi+0xae0], 0x31
vpshufd ymm8, ymm8, 0x4e
vpsubq ymm1, ymm1, ymm8
vmovdqu YMMWORD PTR [rdi+0xbe0], ymm1
vmovdqu ymm8, YMMWORD PTR [rdi+0xa00]
vperm2i128 ymm8, ymm8, YMMWORD PTR [rdi+0xb00], 0x31
vpshufd ymm8, ymm8, 0x4e
vpsubq ymm2, ymm2, ymm8
vmovdqu YMMWORD PTR [rdi+0xc00], ymm2
vmovdqu ymm8, YMMWORD PTR [rdi+0xa20]
vperm2i128 ymm8, ymm8, YMMWORD PTR [rdi+0xb20], 0x31
vpshufd ymm8, ymm8, 0x4e
vpsubq ymm3, ymm3, ymm8
vmovdqu YMMWORD PTR [rdi+0xc20], ymm3
vmovdqu ymm8, YMMWORD PTR [rdi+0xa40]
vperm2i128 ymm8, ymm8, YMMWORD PTR [rdi+0xb40], 0x31
vpshufd ymm8, ymm8, 0x4e
vpsubq ymm4, ymm4, ymm8
vmovdqu YMMWORD PTR [rdi+0xc40], ymm4
vmovdqu ymm8, YMMWORD PTR [rdi+0xa60]
vperm2i128 ymm8, ymm8, YMMWORD PTR [rdi+0xb60], 0x31
vpshufd ymm8, ymm8, 0x4e
vpsubq ymm5, ymm5, ymm8
vmovdqu YMMWORD PTR [rdi+0xc60], ymm5
vmovdqu ymm8, YMMWORD PTR [rdi+0xa80]
vperm2i128 ymm8, ymm8, YMMWORD PTR [rdi+0xb80], 0x31
vpshufd ymm8, ymm8, 0x4e
vpsubq ymm6, ymm6, ymm8
vmovdqu YMMWORD PTR [rdi+0xc80], ymm6
vmovdqu ymm8, YMMWORD PTR [rdi+0xaa0]
vperm2i128 ymm8, ymm8, YMMWORD PTR [rdi+0xba0], 0x31
vpshufd ymm8, ymm8, 0x4e
vpsubq ymm7, ymm7, ymm8
vmovdqu YMMWORD PTR [rdi+0xca0], ymm7
call {vg_p384_sqr4n_avx2}
vmovdqu YMMWORD PTR [rdi+0x1000], ymm0
vpermq ymm8, ymm0, 0x80
vmovdqu YMMWORD PTR [rdi+0x3e0], ymm8
vpermq ymm9, YMMWORD PTR [rdi+0x9c0], 0xc
vpermq ymm10, YMMWORD PTR [rdi+0xbc0], 0x80
vpblendd ymm0, ymm10, ymm9, 0x3c
vmovdqu YMMWORD PTR [rdi+0x1020], ymm1
vpermq ymm8, ymm1, 0x80
vmovdqu YMMWORD PTR [rdi+0x400], ymm8
vpermq ymm9, YMMWORD PTR [rdi+0x9e0], 0xc
vpermq ymm10, YMMWORD PTR [rdi+0xbe0], 0x80
vpblendd ymm1, ymm10, ymm9, 0x3c
vmovdqu YMMWORD PTR [rdi+0x1040], ymm2
vpermq ymm8, ymm2, 0x80
vmovdqu YMMWORD PTR [rdi+0x420], ymm8
vpermq ymm9, YMMWORD PTR [rdi+0xa00], 0xc
vpermq ymm10, YMMWORD PTR [rdi+0xc00], 0x80
vpblendd ymm2, ymm10, ymm9, 0x3c
vmovdqu YMMWORD PTR [rdi+0x1060], ymm3
vpermq ymm8, ymm3, 0x80
vmovdqu YMMWORD PTR [rdi+0x440], ymm8
vpermq ymm9, YMMWORD PTR [rdi+0xa20], 0xc
vpermq ymm10, YMMWORD PTR [rdi+0xc20], 0x80
vpblendd ymm3, ymm10, ymm9, 0x3c
vmovdqu YMMWORD PTR [rdi+0x1080], ymm4
vpermq ymm8, ymm4, 0x80
vmovdqu YMMWORD PTR [rdi+0x460], ymm8
vpermq ymm9, YMMWORD PTR [rdi+0xa40], 0xc
vpermq ymm10, YMMWORD PTR [rdi+0xc40], 0x80
vpblendd ymm4, ymm10, ymm9, 0x3c
vmovdqu YMMWORD PTR [rdi+0x10a0], ymm5
vpermq ymm8, ymm5, 0x80
vmovdqu YMMWORD PTR [rdi+0x480], ymm8
vpermq ymm9, YMMWORD PTR [rdi+0xa60], 0xc
vpermq ymm10, YMMWORD PTR [rdi+0xc60], 0x80
vpblendd ymm5, ymm10, ymm9, 0x3c
vmovdqu YMMWORD PTR [rdi+0x10c0], ymm6
vpermq ymm8, ymm6, 0x80
vmovdqu YMMWORD PTR [rdi+0x4a0], ymm8
vpermq ymm9, YMMWORD PTR [rdi+0xa80], 0xc
vpermq ymm10, YMMWORD PTR [rdi+0xc80], 0x80
vpblendd ymm6, ymm10, ymm9, 0x3c
vmovdqu YMMWORD PTR [rdi+0x10e0], ymm7
vpermq ymm8, ymm7, 0x80
vmovdqu YMMWORD PTR [rdi+0x4c0], ymm8
vpermq ymm9, YMMWORD PTR [rdi+0xaa0], 0xc
vpermq ymm10, YMMWORD PTR [rdi+0xca0], 0x80
vpblendd ymm7, ymm10, ymm9, 0x3c
call {vg_p384_mul4n_avx2}
vmovdqu YMMWORD PTR [rdi+0x1100], ymm0
vpermq ymm8, ymm0, 0x55
vpermq ymm9, ymm0, 0x0
vpbroadcastq ymm10, QWORD PTR [rdi+0x1008]
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpbroadcastq ymm12, QWORD PTR [rdi+0x1010]
vpblendd ymm12, ymm12, ymm9, 0xf0
vmovdqu YMMWORD PTR [rdi+0x3e0], ymm12
vpermq ymm13, YMMWORD PTR [rdi+0xac0], 0x3
vpermq ymm14, YMMWORD PTR [rdi+0x9c0], 0x90
vpermq ymm9, ymm0, 0xaa
vpblendd ymm9, ymm9, ymm11, 0xc
vpblendd ymm9, ymm9, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0x9c0], ymm9
vpblendd ymm0, ymm13, ymm14, 0xf0
vmovdqu YMMWORD PTR [rdi+0x1120], ymm1
vpermq ymm8, ymm1, 0x55
vpermq ymm9, ymm1, 0x0
vpbroadcastq ymm10, QWORD PTR [rdi+0x1028]
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpbroadcastq ymm12, QWORD PTR [rdi+0x1030]
vpblendd ymm12, ymm12, ymm9, 0xf0
vmovdqu YMMWORD PTR [rdi+0x400], ymm12
vpermq ymm13, YMMWORD PTR [rdi+0xae0], 0x3
vpermq ymm14, YMMWORD PTR [rdi+0x9e0], 0x90
vpermq ymm9, ymm1, 0xaa
vpblendd ymm9, ymm9, ymm11, 0xc
vpblendd ymm9, ymm9, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0x9e0], ymm9
vpblendd ymm1, ymm13, ymm14, 0xf0
vmovdqu YMMWORD PTR [rdi+0x1140], ymm2
vpermq ymm8, ymm2, 0x55
vpermq ymm9, ymm2, 0x0
vpbroadcastq ymm10, QWORD PTR [rdi+0x1048]
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpbroadcastq ymm12, QWORD PTR [rdi+0x1050]
vpblendd ymm12, ymm12, ymm9, 0xf0
vmovdqu YMMWORD PTR [rdi+0x420], ymm12
vpermq ymm13, YMMWORD PTR [rdi+0xb00], 0x3
vpermq ymm14, YMMWORD PTR [rdi+0xa00], 0x90
vpermq ymm9, ymm2, 0xaa
vpblendd ymm9, ymm9, ymm11, 0xc
vpblendd ymm9, ymm9, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xa00], ymm9
vpblendd ymm2, ymm13, ymm14, 0xf0
vmovdqu YMMWORD PTR [rdi+0x1160], ymm3
vpermq ymm8, ymm3, 0x55
vpermq ymm9, ymm3, 0x0
vpbroadcastq ymm10, QWORD PTR [rdi+0x1068]
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpbroadcastq ymm12, QWORD PTR [rdi+0x1070]
vpblendd ymm12, ymm12, ymm9, 0xf0
vmovdqu YMMWORD PTR [rdi+0x440], ymm12
vpermq ymm13, YMMWORD PTR [rdi+0xb20], 0x3
vpermq ymm14, YMMWORD PTR [rdi+0xa20], 0x90
vpermq ymm9, ymm3, 0xaa
vpblendd ymm9, ymm9, ymm11, 0xc
vpblendd ymm9, ymm9, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xa20], ymm9
vpblendd ymm3, ymm13, ymm14, 0xf0
vmovdqu YMMWORD PTR [rdi+0x1180], ymm4
vpermq ymm8, ymm4, 0x55
vpermq ymm9, ymm4, 0x0
vpbroadcastq ymm10, QWORD PTR [rdi+0x1088]
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpbroadcastq ymm12, QWORD PTR [rdi+0x1090]
vpblendd ymm12, ymm12, ymm9, 0xf0
vmovdqu YMMWORD PTR [rdi+0x460], ymm12
vpermq ymm13, YMMWORD PTR [rdi+0xb40], 0x3
vpermq ymm14, YMMWORD PTR [rdi+0xa40], 0x90
vpermq ymm9, ymm4, 0xaa
vpblendd ymm9, ymm9, ymm11, 0xc
vpblendd ymm9, ymm9, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xa40], ymm9
vpblendd ymm4, ymm13, ymm14, 0xf0
vmovdqu YMMWORD PTR [rdi+0x11a0], ymm5
vpermq ymm8, ymm5, 0x55
vpermq ymm9, ymm5, 0x0
vpbroadcastq ymm10, QWORD PTR [rdi+0x10a8]
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpbroadcastq ymm12, QWORD PTR [rdi+0x10b0]
vpblendd ymm12, ymm12, ymm9, 0xf0
vmovdqu YMMWORD PTR [rdi+0x480], ymm12
vpermq ymm13, YMMWORD PTR [rdi+0xb60], 0x3
vpermq ymm14, YMMWORD PTR [rdi+0xa60], 0x90
vpermq ymm9, ymm5, 0xaa
vpblendd ymm9, ymm9, ymm11, 0xc
vpblendd ymm9, ymm9, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xa60], ymm9
vpblendd ymm5, ymm13, ymm14, 0xf0
vmovdqu YMMWORD PTR [rdi+0x11c0], ymm6
vpermq ymm8, ymm6, 0x55
vpermq ymm9, ymm6, 0x0
vpbroadcastq ymm10, QWORD PTR [rdi+0x10c8]
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpbroadcastq ymm12, QWORD PTR [rdi+0x10d0]
vpblendd ymm12, ymm12, ymm9, 0xf0
vmovdqu YMMWORD PTR [rdi+0x4a0], ymm12
vpermq ymm13, YMMWORD PTR [rdi+0xb80], 0x3
vpermq ymm14, YMMWORD PTR [rdi+0xa80], 0x90
vpermq ymm9, ymm6, 0xaa
vpblendd ymm9, ymm9, ymm11, 0xc
vpblendd ymm9, ymm9, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xa80], ymm9
vpblendd ymm6, ymm13, ymm14, 0xf0
vmovdqu YMMWORD PTR [rdi+0x11e0], ymm7
vpermq ymm8, ymm7, 0x55
vpermq ymm9, ymm7, 0x0
vpbroadcastq ymm10, QWORD PTR [rdi+0x10e8]
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpbroadcastq ymm12, QWORD PTR [rdi+0x10f0]
vpblendd ymm12, ymm12, ymm9, 0xf0
vmovdqu YMMWORD PTR [rdi+0x4c0], ymm12
vpermq ymm13, YMMWORD PTR [rdi+0xba0], 0x3
vpermq ymm14, YMMWORD PTR [rdi+0xaa0], 0x90
vpermq ymm9, ymm7, 0xaa
vpblendd ymm9, ymm9, ymm11, 0xc
vpblendd ymm9, ymm9, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xaa0], ymm9
vpblendd ymm7, ymm13, ymm14, 0xf0
call {vg_p384_mul4n_avx2}
vpbroadcastq ymm10, QWORD PTR [rdi+0x1018]
vpbroadcastq ymm9, QWORD PTR [rdi+0x1118]
vpermq ymm8, ymm0, 0x0
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpermq ymm12, YMMWORD PTR [rdi+0xbc0], 0xc1
vpblendd ymm12, ymm12, YMMWORD PTR [rdi+0xac0], 0x3c
vpbroadcastq ymm13, QWORD PTR [rdi+0x9c8]
vpblendd ymm13, ymm9, ymm13, 0x3
vpblendd ymm13, ymm13, ymm11, 0xc0
vmovdqu YMMWORD PTR [rdi+0x3e0], ymm13
vpermq ymm14, ymm0, 0x55
vpblendd ymm14, ymm14, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xac0], ymm14
vpermq ymm8, ymm0, 0x38
vpblendd ymm8, ymm8, YMMWORD PTR [rdi+0x9c0], 0xc3
vmovdqu YMMWORD PTR [rdi+0x9c0], ymm8
vmovdqa ymm0, ymm12
vpbroadcastq ymm10, QWORD PTR [rdi+0x1038]
vpbroadcastq ymm9, QWORD PTR [rdi+0x1138]
vpermq ymm8, ymm1, 0x0
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpermq ymm12, YMMWORD PTR [rdi+0xbe0], 0xc1
vpblendd ymm12, ymm12, YMMWORD PTR [rdi+0xae0], 0x3c
vpbroadcastq ymm13, QWORD PTR [rdi+0x9e8]
vpblendd ymm13, ymm9, ymm13, 0x3
vpblendd ymm13, ymm13, ymm11, 0xc0
vmovdqu YMMWORD PTR [rdi+0x400], ymm13
vpermq ymm14, ymm1, 0x55
vpblendd ymm14, ymm14, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xae0], ymm14
vpermq ymm8, ymm1, 0x38
vpblendd ymm8, ymm8, YMMWORD PTR [rdi+0x9e0], 0xc3
vmovdqu YMMWORD PTR [rdi+0x9e0], ymm8
vmovdqa ymm1, ymm12
vpbroadcastq ymm10, QWORD PTR [rdi+0x1058]
vpbroadcastq ymm9, QWORD PTR [rdi+0x1158]
vpermq ymm8, ymm2, 0x0
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpermq ymm12, YMMWORD PTR [rdi+0xc00], 0xc1
vpblendd ymm12, ymm12, YMMWORD PTR [rdi+0xb00], 0x3c
vpbroadcastq ymm13, QWORD PTR [rdi+0xa08]
vpblendd ymm13, ymm9, ymm13, 0x3
vpblendd ymm13, ymm13, ymm11, 0xc0
vmovdqu YMMWORD PTR [rdi+0x420], ymm13
vpermq ymm14, ymm2, 0x55
vpblendd ymm14, ymm14, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xb00], ymm14
vpermq ymm8, ymm2, 0x38
vpblendd ymm8, ymm8, YMMWORD PTR [rdi+0xa00], 0xc3
vmovdqu YMMWORD PTR [rdi+0xa00], ymm8
vmovdqa ymm2, ymm12
vpbroadcastq ymm10, QWORD PTR [rdi+0x1078]
vpbroadcastq ymm9, QWORD PTR [rdi+0x1178]
vpermq ymm8, ymm3, 0x0
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpermq ymm12, YMMWORD PTR [rdi+0xc20], 0xc1
vpblendd ymm12, ymm12, YMMWORD PTR [rdi+0xb20], 0x3c
vpbroadcastq ymm13, QWORD PTR [rdi+0xa28]
vpblendd ymm13, ymm9, ymm13, 0x3
vpblendd ymm13, ymm13, ymm11, 0xc0
vmovdqu YMMWORD PTR [rdi+0x440], ymm13
vpermq ymm14, ymm3, 0x55
vpblendd ymm14, ymm14, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xb20], ymm14
vpermq ymm8, ymm3, 0x38
vpblendd ymm8, ymm8, YMMWORD PTR [rdi+0xa20], 0xc3
vmovdqu YMMWORD PTR [rdi+0xa20], ymm8
vmovdqa ymm3, ymm12
vpbroadcastq ymm10, QWORD PTR [rdi+0x1098]
vpbroadcastq ymm9, QWORD PTR [rdi+0x1198]
vpermq ymm8, ymm4, 0x0
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpermq ymm12, YMMWORD PTR [rdi+0xc40], 0xc1
vpblendd ymm12, ymm12, YMMWORD PTR [rdi+0xb40], 0x3c
vpbroadcastq ymm13, QWORD PTR [rdi+0xa48]
vpblendd ymm13, ymm9, ymm13, 0x3
vpblendd ymm13, ymm13, ymm11, 0xc0
vmovdqu YMMWORD PTR [rdi+0x460], ymm13
vpermq ymm14, ymm4, 0x55
vpblendd ymm14, ymm14, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xb40], ymm14
vpermq ymm8, ymm4, 0x38
vpblendd ymm8, ymm8, YMMWORD PTR [rdi+0xa40], 0xc3
vmovdqu YMMWORD PTR [rdi+0xa40], ymm8
vmovdqa ymm4, ymm12
vpbroadcastq ymm10, QWORD PTR [rdi+0x10b8]
vpbroadcastq ymm9, QWORD PTR [rdi+0x11b8]
vpermq ymm8, ymm5, 0x0
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpermq ymm12, YMMWORD PTR [rdi+0xc60], 0xc1
vpblendd ymm12, ymm12, YMMWORD PTR [rdi+0xb60], 0x3c
vpbroadcastq ymm13, QWORD PTR [rdi+0xa68]
vpblendd ymm13, ymm9, ymm13, 0x3
vpblendd ymm13, ymm13, ymm11, 0xc0
vmovdqu YMMWORD PTR [rdi+0x480], ymm13
vpermq ymm14, ymm5, 0x55
vpblendd ymm14, ymm14, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xb60], ymm14
vpermq ymm8, ymm5, 0x38
vpblendd ymm8, ymm8, YMMWORD PTR [rdi+0xa60], 0xc3
vmovdqu YMMWORD PTR [rdi+0xa60], ymm8
vmovdqa ymm5, ymm12
vpbroadcastq ymm10, QWORD PTR [rdi+0x10d8]
vpbroadcastq ymm9, QWORD PTR [rdi+0x11d8]
vpermq ymm8, ymm6, 0x0
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpermq ymm12, YMMWORD PTR [rdi+0xc80], 0xc1
vpblendd ymm12, ymm12, YMMWORD PTR [rdi+0xb80], 0x3c
vpbroadcastq ymm13, QWORD PTR [rdi+0xa88]
vpblendd ymm13, ymm9, ymm13, 0x3
vpblendd ymm13, ymm13, ymm11, 0xc0
vmovdqu YMMWORD PTR [rdi+0x4a0], ymm13
vpermq ymm14, ymm6, 0x55
vpblendd ymm14, ymm14, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xb80], ymm14
vpermq ymm8, ymm6, 0x38
vpblendd ymm8, ymm8, YMMWORD PTR [rdi+0xa80], 0xc3
vmovdqu YMMWORD PTR [rdi+0xa80], ymm8
vmovdqa ymm6, ymm12
vpbroadcastq ymm10, QWORD PTR [rdi+0x10f8]
vpbroadcastq ymm9, QWORD PTR [rdi+0x11f8]
vpermq ymm8, ymm7, 0x0
vpsubq ymm10, ymm10, ymm9
vpsubq ymm10, ymm10, ymm8
vpsubq ymm10, ymm10, ymm8
vpsubq ymm11, ymm8, ymm10
vpermq ymm12, YMMWORD PTR [rdi+0xca0], 0xc1
vpblendd ymm12, ymm12, YMMWORD PTR [rdi+0xba0], 0x3c
vpbroadcastq ymm13, QWORD PTR [rdi+0xaa8]
vpblendd ymm13, ymm9, ymm13, 0x3
vpblendd ymm13, ymm13, ymm11, 0xc0
vmovdqu YMMWORD PTR [rdi+0x4c0], ymm13
vpermq ymm14, ymm7, 0x55
vpblendd ymm14, ymm14, ymm10, 0xc0
vmovdqu YMMWORD PTR [rdi+0xba0], ymm14
vpermq ymm8, ymm7, 0x38
vpblendd ymm8, ymm8, YMMWORD PTR [rdi+0xaa0], 0xc3
vmovdqu YMMWORD PTR [rdi+0xaa0], ymm8
vmovdqa ymm7, ymm12
call {vg_p384_mul4n_avx2}
vmovdqu ymm8, YMMWORD PTR [rdi+0x9c0]
vpermq ymm9, ymm0, 0x0
vpsubq ymm9, ymm9, ymm8
vpblendd ymm8, ymm8, ymm9, 0x30
vmovdqu YMMWORD PTR [rdi+0x9c0], ymm8
vpermq ymm10, ymm0, 0xff
vpsubq ymm10, ymm10, ymm0
vpblendd ymm10, ymm0, ymm10, 0x30
vpblendd ymm10, ymm10, YMMWORD PTR [rdi+0xac0], 0xc3
vmovdqu YMMWORD PTR [rdi+0xac0], ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+0x9e0]
vpermq ymm9, ymm1, 0x0
vpsubq ymm9, ymm9, ymm8
vpblendd ymm8, ymm8, ymm9, 0x30
vmovdqu YMMWORD PTR [rdi+0x9e0], ymm8
vpermq ymm10, ymm1, 0xff
vpsubq ymm10, ymm10, ymm1
vpblendd ymm10, ymm1, ymm10, 0x30
vpblendd ymm10, ymm10, YMMWORD PTR [rdi+0xae0], 0xc3
vmovdqu YMMWORD PTR [rdi+0xae0], ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+0xa00]
vpermq ymm9, ymm2, 0x0
vpsubq ymm9, ymm9, ymm8
vpblendd ymm8, ymm8, ymm9, 0x30
vmovdqu YMMWORD PTR [rdi+0xa00], ymm8
vpermq ymm10, ymm2, 0xff
vpsubq ymm10, ymm10, ymm2
vpblendd ymm10, ymm2, ymm10, 0x30
vpblendd ymm10, ymm10, YMMWORD PTR [rdi+0xb00], 0xc3
vmovdqu YMMWORD PTR [rdi+0xb00], ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+0xa20]
vpermq ymm9, ymm3, 0x0
vpsubq ymm9, ymm9, ymm8
vpblendd ymm8, ymm8, ymm9, 0x30
vmovdqu YMMWORD PTR [rdi+0xa20], ymm8
vpermq ymm10, ymm3, 0xff
vpsubq ymm10, ymm10, ymm3
vpblendd ymm10, ymm3, ymm10, 0x30
vpblendd ymm10, ymm10, YMMWORD PTR [rdi+0xb20], 0xc3
vmovdqu YMMWORD PTR [rdi+0xb20], ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+0xa40]
vpermq ymm9, ymm4, 0x0
vpsubq ymm9, ymm9, ymm8
vpblendd ymm8, ymm8, ymm9, 0x30
vmovdqu YMMWORD PTR [rdi+0xa40], ymm8
vpermq ymm10, ymm4, 0xff
vpsubq ymm10, ymm10, ymm4
vpblendd ymm10, ymm4, ymm10, 0x30
vpblendd ymm10, ymm10, YMMWORD PTR [rdi+0xb40], 0xc3
vmovdqu YMMWORD PTR [rdi+0xb40], ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+0xa60]
vpermq ymm9, ymm5, 0x0
vpsubq ymm9, ymm9, ymm8
vpblendd ymm8, ymm8, ymm9, 0x30
vmovdqu YMMWORD PTR [rdi+0xa60], ymm8
vpermq ymm10, ymm5, 0xff
vpsubq ymm10, ymm10, ymm5
vpblendd ymm10, ymm5, ymm10, 0x30
vpblendd ymm10, ymm10, YMMWORD PTR [rdi+0xb60], 0xc3
vmovdqu YMMWORD PTR [rdi+0xb60], ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+0xa80]
vpermq ymm9, ymm6, 0x0
vpsubq ymm9, ymm9, ymm8
vpblendd ymm8, ymm8, ymm9, 0x30
vmovdqu YMMWORD PTR [rdi+0xa80], ymm8
vpermq ymm10, ymm6, 0xff
vpsubq ymm10, ymm10, ymm6
vpblendd ymm10, ymm6, ymm10, 0x30
vpblendd ymm10, ymm10, YMMWORD PTR [rdi+0xb80], 0xc3
vmovdqu YMMWORD PTR [rdi+0xb80], ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+0xaa0]
vpermq ymm9, ymm7, 0x0
vpsubq ymm9, ymm9, ymm8
vpblendd ymm8, ymm8, ymm9, 0x30
vmovdqu YMMWORD PTR [rdi+0xaa0], ymm8
vpermq ymm10, ymm7, 0xff
vpsubq ymm10, ymm10, ymm7
vpblendd ymm10, ymm7, ymm10, 0x30
vpblendd ymm10, ymm10, YMMWORD PTR [rdi+0xba0], 0xc3
vmovdqu YMMWORD PTR [rdi+0xba0], ymm10
sub rbx, 0x1
ret
