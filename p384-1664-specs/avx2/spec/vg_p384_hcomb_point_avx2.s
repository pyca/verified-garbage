xor    rbx,0x3f
mov    rax,rbx
mov    ecx,0x18
mul    rcx
mov    rcx,rax
movzx  eax,BYTE PTR [rdi+rcx*1+0x1894]
sub    rax,0x1
mov    rcx,rax
mov    r9,rcx
mov    rax,rbx
mov    ecx,0x18
mul    rcx
mov    rcx,rax
xor    eax,eax
add    rax,rax
movzx  edx,BYTE PTR [rdi+rcx*1+0x1890]
add    rax,rdx
add    rax,rax
movzx  edx,BYTE PTR [rdi+rcx*1+0x188c]
add    rax,rdx
add    rax,rax
movzx  edx,BYTE PTR [rdi+rcx*1+0x1888]
add    rax,rdx
add    rax,rax
movzx  edx,BYTE PTR [rdi+rcx*1+0x1884]
add    rax,rdx
add    rax,rax
movzx  edx,BYTE PTR [rdi+rcx*1+0x1880]
add    rax,rdx
movzx  edx,BYTE PTR [rdi+rcx*1+0x1894]
sub    rdx,0x1
and    rdx,0x1f
xor    rax,rdx
add    rax,0x1
mov    r8,rax
mov    r8,rax
cmp    r8,0x1
sbb    r12,r12
mov    rax,rbx
and    rax,0xf
mov    ecx,0xc00
mul    rcx
lea rdx, [rip + {VG_P384_HCOMB4}]
add    rdx,rax
vmovq  xmm13,r8
vpbroadcastd ymm13,xmm13
mov    ecx,0x1
vmovq  xmm12,rcx
vpbroadcastd ymm12,xmm12
vmovdqa ymm14,ymm12
vpxor  ymm0,ymm0,ymm0
vpxor  ymm1,ymm1,ymm1
vpxor  ymm2,ymm2,ymm2
vpslldq ymm11,ymm14,4
vpaddd ymm14,ymm14,ymm11
vpslldq ymm11,ymm11,4
vpaddd ymm14,ymm14,ymm11
vpslldq ymm11,ymm11,4
vpaddd ymm14,ymm14,ymm11
vpslld ymm12,ymm12,2
vpcmpeqd ymm10,ymm14,ymm13
vpaddd ymm14,ymm14,ymm12
vpshufd ymm15,ymm10,0
vpand ymm11,ymm15,YMMWORD PTR [rdx+0]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+32]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+64]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,85
vpand ymm11,ymm15,YMMWORD PTR [rdx+96]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+128]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+160]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,170
vpand ymm11,ymm15,YMMWORD PTR [rdx+192]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+224]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+256]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,255
vpand ymm11,ymm15,YMMWORD PTR [rdx+288]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+320]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+352]
vpor ymm2,ymm2,ymm11
vpcmpeqd ymm10,ymm14,ymm13
vpaddd ymm14,ymm14,ymm12
vpshufd ymm15,ymm10,0
vpand ymm11,ymm15,YMMWORD PTR [rdx+384]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+416]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+448]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,85
vpand ymm11,ymm15,YMMWORD PTR [rdx+480]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+512]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+544]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,170
vpand ymm11,ymm15,YMMWORD PTR [rdx+576]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+608]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+640]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,255
vpand ymm11,ymm15,YMMWORD PTR [rdx+672]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+704]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+736]
vpor ymm2,ymm2,ymm11
vpcmpeqd ymm10,ymm14,ymm13
vpaddd ymm14,ymm14,ymm12
vpshufd ymm15,ymm10,0
vpand ymm11,ymm15,YMMWORD PTR [rdx+768]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+800]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+832]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,85
vpand ymm11,ymm15,YMMWORD PTR [rdx+864]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+896]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+928]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,170
vpand ymm11,ymm15,YMMWORD PTR [rdx+960]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+992]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1024]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,255
vpand ymm11,ymm15,YMMWORD PTR [rdx+1056]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1088]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1120]
vpor ymm2,ymm2,ymm11
vpcmpeqd ymm10,ymm14,ymm13
vpaddd ymm14,ymm14,ymm12
vpshufd ymm15,ymm10,0
vpand ymm11,ymm15,YMMWORD PTR [rdx+1152]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1184]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1216]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,85
vpand ymm11,ymm15,YMMWORD PTR [rdx+1248]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1280]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1312]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,170
vpand ymm11,ymm15,YMMWORD PTR [rdx+1344]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1376]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1408]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,255
vpand ymm11,ymm15,YMMWORD PTR [rdx+1440]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1472]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1504]
vpor ymm2,ymm2,ymm11
vpcmpeqd ymm10,ymm14,ymm13
vpaddd ymm14,ymm14,ymm12
vpshufd ymm15,ymm10,0
vpand ymm11,ymm15,YMMWORD PTR [rdx+1536]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1568]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1600]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,85
vpand ymm11,ymm15,YMMWORD PTR [rdx+1632]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1664]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1696]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,170
vpand ymm11,ymm15,YMMWORD PTR [rdx+1728]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1760]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1792]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,255
vpand ymm11,ymm15,YMMWORD PTR [rdx+1824]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1856]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1888]
vpor ymm2,ymm2,ymm11
vpcmpeqd ymm10,ymm14,ymm13
vpaddd ymm14,ymm14,ymm12
vpshufd ymm15,ymm10,0
vpand ymm11,ymm15,YMMWORD PTR [rdx+1920]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1952]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+1984]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,85
vpand ymm11,ymm15,YMMWORD PTR [rdx+2016]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2048]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2080]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,170
vpand ymm11,ymm15,YMMWORD PTR [rdx+2112]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2144]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2176]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,255
vpand ymm11,ymm15,YMMWORD PTR [rdx+2208]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2240]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2272]
vpor ymm2,ymm2,ymm11
vpcmpeqd ymm10,ymm14,ymm13
vpaddd ymm14,ymm14,ymm12
vpshufd ymm15,ymm10,0
vpand ymm11,ymm15,YMMWORD PTR [rdx+2304]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2336]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2368]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,85
vpand ymm11,ymm15,YMMWORD PTR [rdx+2400]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2432]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2464]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,170
vpand ymm11,ymm15,YMMWORD PTR [rdx+2496]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2528]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2560]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,255
vpand ymm11,ymm15,YMMWORD PTR [rdx+2592]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2624]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2656]
vpor ymm2,ymm2,ymm11
vpcmpeqd ymm10,ymm14,ymm13
vpaddd ymm14,ymm14,ymm12
vpshufd ymm15,ymm10,0
vpand ymm11,ymm15,YMMWORD PTR [rdx+2688]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2720]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2752]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,85
vpand ymm11,ymm15,YMMWORD PTR [rdx+2784]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2816]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2848]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,170
vpand ymm11,ymm15,YMMWORD PTR [rdx+2880]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2912]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+2944]
vpor ymm2,ymm2,ymm11
vpshufd ymm15,ymm10,255
vpand ymm11,ymm15,YMMWORD PTR [rdx+2976]
vpor ymm0,ymm0,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+3008]
vpor ymm1,ymm1,ymm11
vpand ymm11,ymm15,YMMWORD PTR [rdx+3040]
vpor ymm2,ymm2,ymm11
vperm2i128 ymm11,ymm0,ymm1,0x30
vperm2i128 ymm12,ymm0,ymm2,0x21
vperm2i128 ymm13,ymm1,ymm2,0x30
vmovq xmm10,r9
vpermq ymm10,ymm10,0x51
vpshufb ymm0,ymm11,YMMWORD PTR [rdi+5120]
vpermq ymm0,ymm0,0xd8
vpxor ymm0,ymm0,ymm10
vpsubq ymm0,ymm0,ymm10
vpshufb ymm1,ymm11,YMMWORD PTR [rdi+5216]
vpermq ymm1,ymm1,0xd8
vpxor ymm1,ymm1,ymm10
vpsubq ymm1,ymm1,ymm10
vpalignr ymm2,ymm12,ymm11,12
vpshufb ymm2,ymm2,YMMWORD PTR [rdi+5120]
vpermq ymm2,ymm2,0xd8
vpxor ymm2,ymm2,ymm10
vpsubq ymm2,ymm2,ymm10
vpshufb ymm3,ymm12,YMMWORD PTR [rdi+5152]
vpermq ymm3,ymm3,0xd8
vpxor ymm3,ymm3,ymm10
vpsubq ymm3,ymm3,ymm10
vpshufb ymm4,ymm12,YMMWORD PTR [rdi+5248]
vpermq ymm4,ymm4,0xd8
vpxor ymm4,ymm4,ymm10
vpsubq ymm4,ymm4,ymm10
vpalignr ymm5,ymm13,ymm12,14
vpshufb ymm5,ymm5,YMMWORD PTR [rdi+5120]
vpermq ymm5,ymm5,0xd8
vpxor ymm5,ymm5,ymm10
vpsubq ymm5,ymm5,ymm10
vpshufb ymm6,ymm13,YMMWORD PTR [rdi+5184]
vpermq ymm6,ymm6,0xd8
vpxor ymm6,ymm6,ymm10
vpsubq ymm6,ymm6,ymm10
vpshufb ymm7,ymm13,YMMWORD PTR [rdi+5280]
vpermq ymm7,ymm7,0xd8
vpxor ymm7,ymm7,ymm10
vpsubq ymm7,ymm7,ymm10
vmovdqu YMMWORD PTR [rdi+2240],ymm0
vmovdqu YMMWORD PTR [rdi+2272],ymm1
vmovdqu YMMWORD PTR [rdi+2304],ymm2
vmovdqu YMMWORD PTR [rdi+2336],ymm3
vmovdqu YMMWORD PTR [rdi+2368],ymm4
vmovdqu YMMWORD PTR [rdi+2400],ymm5
vmovdqu YMMWORD PTR [rdi+2432],ymm6
vmovdqu YMMWORD PTR [rdi+2464],ymm7
xor    rbx,0x3f
ret
.p2align 6
