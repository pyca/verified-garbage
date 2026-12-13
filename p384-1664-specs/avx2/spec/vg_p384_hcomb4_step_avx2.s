sub rbx, 0x10
call {vg_p384_hcomb_point_avx2}
add rbx, 0x10
vmovdqu ymm8, YMMWORD PTR [rdi+0x8c0]
vmovdqu YMMWORD PTR [rdi+0x1300], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+0x8e0]
vmovdqu YMMWORD PTR [rdi+0x1320], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+0x900]
vmovdqu YMMWORD PTR [rdi+0x1340], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+0x920]
vmovdqu YMMWORD PTR [rdi+0x1360], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+0x940]
vmovdqu YMMWORD PTR [rdi+0x1380], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+0x960]
vmovdqu YMMWORD PTR [rdi+0x13a0], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+0x980]
vmovdqu YMMWORD PTR [rdi+0x13c0], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+0x9a0]
vmovdqu YMMWORD PTR [rdi+0x13e0], ymm8
call {vg_p384_hcomb_point_avx2}
vmovdqu ymm8, YMMWORD PTR [rdi+0x8c0]
vperm2i128 ymm9, ymm8, YMMWORD PTR [rdi+0x1300], 0x20
vmovdqu YMMWORD PTR [rdi+0x3e0], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+0x9c0]
vperm2i128 ymm0, ymm10, YMMWORD PTR [rdi+0xac0], 0x20
vmovdqu ymm8, YMMWORD PTR [rdi+0x8e0]
vperm2i128 ymm9, ymm8, YMMWORD PTR [rdi+0x1320], 0x20
vmovdqu YMMWORD PTR [rdi+0x400], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+0x9e0]
vperm2i128 ymm1, ymm10, YMMWORD PTR [rdi+0xae0], 0x20
vmovdqu ymm8, YMMWORD PTR [rdi+0x900]
vperm2i128 ymm9, ymm8, YMMWORD PTR [rdi+0x1340], 0x20
vmovdqu YMMWORD PTR [rdi+0x420], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+0xa00]
vperm2i128 ymm2, ymm10, YMMWORD PTR [rdi+0xb00], 0x20
vmovdqu ymm8, YMMWORD PTR [rdi+0x920]
vperm2i128 ymm9, ymm8, YMMWORD PTR [rdi+0x1360], 0x20
vmovdqu YMMWORD PTR [rdi+0x440], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+0xa20]
vperm2i128 ymm3, ymm10, YMMWORD PTR [rdi+0xb20], 0x20
vmovdqu ymm8, YMMWORD PTR [rdi+0x940]
vperm2i128 ymm9, ymm8, YMMWORD PTR [rdi+0x1380], 0x20
vmovdqu YMMWORD PTR [rdi+0x460], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+0xa40]
vperm2i128 ymm4, ymm10, YMMWORD PTR [rdi+0xb40], 0x20
vmovdqu ymm8, YMMWORD PTR [rdi+0x960]
vperm2i128 ymm9, ymm8, YMMWORD PTR [rdi+0x13a0], 0x20
vmovdqu YMMWORD PTR [rdi+0x480], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+0xa60]
vperm2i128 ymm5, ymm10, YMMWORD PTR [rdi+0xb60], 0x20
vmovdqu ymm8, YMMWORD PTR [rdi+0x980]
vperm2i128 ymm9, ymm8, YMMWORD PTR [rdi+0x13c0], 0x20
vmovdqu YMMWORD PTR [rdi+0x4a0], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+0xa80]
vperm2i128 ymm6, ymm10, YMMWORD PTR [rdi+0xb80], 0x20
vmovdqu ymm8, YMMWORD PTR [rdi+0x9a0]
vperm2i128 ymm9, ymm8, YMMWORD PTR [rdi+0x13e0], 0x20
vmovdqu YMMWORD PTR [rdi+0x4c0], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+0xaa0]
vperm2i128 ymm7, ymm10, YMMWORD PTR [rdi+0xba0], 0x20
call {vg_p384_mul4n_avx2}
call {vg_p384_hcomb4_steptail_avx2}
ret
