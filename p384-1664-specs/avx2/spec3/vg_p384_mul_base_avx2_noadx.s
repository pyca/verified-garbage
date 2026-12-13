mov    QWORD PTR [rdi+0x17c0],rbx
mov    QWORD PTR [rdi+0x17c8],rbp
mov    QWORD PTR [rdi+0x17d0],r12
mov    QWORD PTR [rdi+0x17d8],r13
mov    QWORD PTR [rdi+0x17e0],r14
mov    QWORD PTR [rdi+0x17e8],r15
movabs rax,0x8989f34a999d6b46
mov    QWORD PTR [rdi+0xec0],rax
movabs rax,0x53f2f926dba7ac42
mov    QWORD PTR [rdi+0xec8],rax
movabs rax,0x1c4e593f05e46910
mov    QWORD PTR [rdi+0xed0],rax
xor    eax,eax
mov    QWORD PTR [rdi+0xed8],rax
mov    QWORD PTR [rdi+0xee0],rax
mov    QWORD PTR [rdi+0xee8],rax
mov    QWORD PTR [rdi+0xef0],rax
mov    r8,QWORD PTR [rdi+0xec0]
add    r8,QWORD PTR [rdi+0x610]
mov    QWORD PTR [rdi+0xec0],r8
mov    r8,QWORD PTR [rdi+0xec8]
adc    r8,QWORD PTR [rdi+0x618]
mov    QWORD PTR [rdi+0xec8],r8
mov    r8,QWORD PTR [rdi+0xed0]
adc    r8,QWORD PTR [rdi+0x620]
mov    QWORD PTR [rdi+0xed0],r8
mov    r8,QWORD PTR [rdi+0xed8]
adc    r8,QWORD PTR [rdi+0x628]
mov    QWORD PTR [rdi+0xed8],r8
mov    r8,QWORD PTR [rdi+0xee0]
adc    r8,QWORD PTR [rdi+0x630]
mov    QWORD PTR [rdi+0xee0],r8
mov    r8,QWORD PTR [rdi+0xee8]
adc    r8,QWORD PTR [rdi+0x638]
mov    QWORD PTR [rdi+0xee8],r8
mov    r8,QWORD PTR [rdi+0xef0]
adc    r8,0x0
mov    QWORD PTR [rdi+0xef0],r8
xor    ebx,ebx
20:
movzx  eax,BYTE PTR [rdi+rbx*1+0xec0]
mov    rdx,rax
and    rdx,0x1
mov    BYTE PTR [rdi+rbx*8+0x1c00],dl
mov    rdx,rax
shr    rdx,1
and    rdx,0x1
mov    BYTE PTR [rdi+rbx*8+0x1c01],dl
mov    rdx,rax
shr    rdx,0x2
and    rdx,0x1
mov    BYTE PTR [rdi+rbx*8+0x1c02],dl
mov    rdx,rax
shr    rdx,0x3
and    rdx,0x1
mov    BYTE PTR [rdi+rbx*8+0x1c03],dl
mov    rdx,rax
shr    rdx,0x4
and    rdx,0x1
mov    BYTE PTR [rdi+rbx*8+0x1c04],dl
mov    rdx,rax
shr    rdx,0x5
and    rdx,0x1
mov    BYTE PTR [rdi+rbx*8+0x1c05],dl
mov    rdx,rax
shr    rdx,0x6
and    rdx,0x1
mov    BYTE PTR [rdi+rbx*8+0x1c06],dl
mov    rdx,rax
shr    rdx,0x7
and    rdx,0x1
mov    BYTE PTR [rdi+rbx*8+0x1c07],dl
add    rbx,0x1
cmp    rbx,0x38
jne 20b
mov    rax,QWORD PTR [rdi+0x1c02]
mov    QWORD PTR [rdi+0x1880],rax
mov    rax,QWORD PTR [rdi+0x1c0a]
mov    QWORD PTR [rdi+0x1888],rax
mov    rax,QWORD PTR [rdi+0x1c12]
mov    QWORD PTR [rdi+0x1890],rax
mov    rax,QWORD PTR [rdi+0x1c1a]
mov    QWORD PTR [rdi+0x1898],rax
mov    rax,QWORD PTR [rdi+0x1c22]
mov    QWORD PTR [rdi+0x18a0],rax
mov    rax,QWORD PTR [rdi+0x1c2a]
mov    QWORD PTR [rdi+0x18a8],rax
mov    rax,QWORD PTR [rdi+0x1c32]
mov    QWORD PTR [rdi+0x18b0],rax
mov    rax,QWORD PTR [rdi+0x1c3a]
mov    QWORD PTR [rdi+0x18b8],rax
mov    rax,QWORD PTR [rdi+0x1c42]
mov    QWORD PTR [rdi+0x18c0],rax
mov    rax,QWORD PTR [rdi+0x1c4a]
mov    QWORD PTR [rdi+0x18c8],rax
mov    rax,QWORD PTR [rdi+0x1c52]
mov    QWORD PTR [rdi+0x18d0],rax
mov    rax,QWORD PTR [rdi+0x1c5a]
mov    QWORD PTR [rdi+0x18d8],rax
mov    rax,QWORD PTR [rdi+0x1c62]
mov    QWORD PTR [rdi+0x18e0],rax
mov    rax,QWORD PTR [rdi+0x1c6a]
mov    QWORD PTR [rdi+0x18e8],rax
mov    rax,QWORD PTR [rdi+0x1c72]
mov    QWORD PTR [rdi+0x18f0],rax
mov    rax,QWORD PTR [rdi+0x1c7a]
mov    QWORD PTR [rdi+0x18f8],rax
mov    rax,QWORD PTR [rdi+0x1c82]
mov    QWORD PTR [rdi+0x1900],rax
mov    rax,QWORD PTR [rdi+0x1c8a]
mov    QWORD PTR [rdi+0x1908],rax
mov    rax,QWORD PTR [rdi+0x1c92]
mov    QWORD PTR [rdi+0x1910],rax
mov    rax,QWORD PTR [rdi+0x1c9a]
mov    QWORD PTR [rdi+0x1918],rax
mov    rax,QWORD PTR [rdi+0x1ca2]
mov    QWORD PTR [rdi+0x1920],rax
mov    rax,QWORD PTR [rdi+0x1caa]
mov    QWORD PTR [rdi+0x1928],rax
mov    rax,QWORD PTR [rdi+0x1cb2]
mov    QWORD PTR [rdi+0x1930],rax
mov    rax,QWORD PTR [rdi+0x1cba]
mov    QWORD PTR [rdi+0x1938],rax
mov    rax,QWORD PTR [rdi+0x1cc2]
mov    QWORD PTR [rdi+0x1940],rax
mov    rax,QWORD PTR [rdi+0x1cca]
mov    QWORD PTR [rdi+0x1948],rax
mov    rax,QWORD PTR [rdi+0x1cd2]
mov    QWORD PTR [rdi+0x1950],rax
mov    rax,QWORD PTR [rdi+0x1cda]
mov    QWORD PTR [rdi+0x1958],rax
mov    rax,QWORD PTR [rdi+0x1ce2]
mov    QWORD PTR [rdi+0x1960],rax
mov    rax,QWORD PTR [rdi+0x1cea]
mov    QWORD PTR [rdi+0x1968],rax
mov    rax,QWORD PTR [rdi+0x1cf2]
mov    QWORD PTR [rdi+0x1970],rax
mov    rax,QWORD PTR [rdi+0x1cfa]
mov    QWORD PTR [rdi+0x1978],rax
mov    rax,QWORD PTR [rdi+0x1d02]
mov    QWORD PTR [rdi+0x1980],rax
mov    rax,QWORD PTR [rdi+0x1d0a]
mov    QWORD PTR [rdi+0x1988],rax
mov    rax,QWORD PTR [rdi+0x1d12]
mov    QWORD PTR [rdi+0x1990],rax
mov    rax,QWORD PTR [rdi+0x1d1a]
mov    QWORD PTR [rdi+0x1998],rax
mov    rax,QWORD PTR [rdi+0x1d22]
mov    QWORD PTR [rdi+0x19a0],rax
mov    rax,QWORD PTR [rdi+0x1d2a]
mov    QWORD PTR [rdi+0x19a8],rax
mov    rax,QWORD PTR [rdi+0x1d32]
mov    QWORD PTR [rdi+0x19b0],rax
mov    rax,QWORD PTR [rdi+0x1d3a]
mov    QWORD PTR [rdi+0x19b8],rax
mov    rax,QWORD PTR [rdi+0x1d42]
mov    QWORD PTR [rdi+0x19c0],rax
mov    rax,QWORD PTR [rdi+0x1d4a]
mov    QWORD PTR [rdi+0x19c8],rax
mov    rax,QWORD PTR [rdi+0x1d52]
mov    QWORD PTR [rdi+0x19d0],rax
mov    rax,QWORD PTR [rdi+0x1d5a]
mov    QWORD PTR [rdi+0x19d8],rax
mov    rax,QWORD PTR [rdi+0x1d62]
mov    QWORD PTR [rdi+0x19e0],rax
mov    rax,QWORD PTR [rdi+0x1d6a]
mov    QWORD PTR [rdi+0x19e8],rax
mov    rax,QWORD PTR [rdi+0x1d72]
mov    QWORD PTR [rdi+0x19f0],rax
mov    rax,QWORD PTR [rdi+0x1d7a]
mov    QWORD PTR [rdi+0x19f8],rax
mov    rax,QWORD PTR [rdi+0x1c03]
mov    QWORD PTR [rdi+0x1a00],rax
mov    rax,QWORD PTR [rdi+0x1c0b]
mov    QWORD PTR [rdi+0x1a08],rax
mov    rax,QWORD PTR [rdi+0x1c13]
mov    QWORD PTR [rdi+0x1a10],rax
mov    rax,QWORD PTR [rdi+0x1c1b]
mov    QWORD PTR [rdi+0x1a18],rax
mov    rax,QWORD PTR [rdi+0x1c23]
mov    QWORD PTR [rdi+0x1a20],rax
mov    rax,QWORD PTR [rdi+0x1c2b]
mov    QWORD PTR [rdi+0x1a28],rax
mov    rax,QWORD PTR [rdi+0x1c33]
mov    QWORD PTR [rdi+0x1a30],rax
mov    rax,QWORD PTR [rdi+0x1c3b]
mov    QWORD PTR [rdi+0x1a38],rax
mov    rax,QWORD PTR [rdi+0x1c43]
mov    QWORD PTR [rdi+0x1a40],rax
mov    rax,QWORD PTR [rdi+0x1c4b]
mov    QWORD PTR [rdi+0x1a48],rax
mov    rax,QWORD PTR [rdi+0x1c53]
mov    QWORD PTR [rdi+0x1a50],rax
mov    rax,QWORD PTR [rdi+0x1c5b]
mov    QWORD PTR [rdi+0x1a58],rax
mov    rax,QWORD PTR [rdi+0x1c63]
mov    QWORD PTR [rdi+0x1a60],rax
mov    rax,QWORD PTR [rdi+0x1c6b]
mov    QWORD PTR [rdi+0x1a68],rax
mov    rax,QWORD PTR [rdi+0x1c73]
mov    QWORD PTR [rdi+0x1a70],rax
mov    rax,QWORD PTR [rdi+0x1c7b]
mov    QWORD PTR [rdi+0x1a78],rax
mov    rax,QWORD PTR [rdi+0x1c83]
mov    QWORD PTR [rdi+0x1a80],rax
mov    rax,QWORD PTR [rdi+0x1c8b]
mov    QWORD PTR [rdi+0x1a88],rax
mov    rax,QWORD PTR [rdi+0x1c93]
mov    QWORD PTR [rdi+0x1a90],rax
mov    rax,QWORD PTR [rdi+0x1c9b]
mov    QWORD PTR [rdi+0x1a98],rax
mov    rax,QWORD PTR [rdi+0x1ca3]
mov    QWORD PTR [rdi+0x1aa0],rax
mov    rax,QWORD PTR [rdi+0x1cab]
mov    QWORD PTR [rdi+0x1aa8],rax
mov    rax,QWORD PTR [rdi+0x1cb3]
mov    QWORD PTR [rdi+0x1ab0],rax
mov    rax,QWORD PTR [rdi+0x1cbb]
mov    QWORD PTR [rdi+0x1ab8],rax
mov    rax,QWORD PTR [rdi+0x1cc3]
mov    QWORD PTR [rdi+0x1ac0],rax
mov    rax,QWORD PTR [rdi+0x1ccb]
mov    QWORD PTR [rdi+0x1ac8],rax
mov    rax,QWORD PTR [rdi+0x1cd3]
mov    QWORD PTR [rdi+0x1ad0],rax
mov    rax,QWORD PTR [rdi+0x1cdb]
mov    QWORD PTR [rdi+0x1ad8],rax
mov    rax,QWORD PTR [rdi+0x1ce3]
mov    QWORD PTR [rdi+0x1ae0],rax
mov    rax,QWORD PTR [rdi+0x1ceb]
mov    QWORD PTR [rdi+0x1ae8],rax
mov    rax,QWORD PTR [rdi+0x1cf3]
mov    QWORD PTR [rdi+0x1af0],rax
mov    rax,QWORD PTR [rdi+0x1cfb]
mov    QWORD PTR [rdi+0x1af8],rax
mov    rax,QWORD PTR [rdi+0x1d03]
mov    QWORD PTR [rdi+0x1b00],rax
mov    rax,QWORD PTR [rdi+0x1d0b]
mov    QWORD PTR [rdi+0x1b08],rax
mov    rax,QWORD PTR [rdi+0x1d13]
mov    QWORD PTR [rdi+0x1b10],rax
mov    rax,QWORD PTR [rdi+0x1d1b]
mov    QWORD PTR [rdi+0x1b18],rax
mov    rax,QWORD PTR [rdi+0x1d23]
mov    QWORD PTR [rdi+0x1b20],rax
mov    rax,QWORD PTR [rdi+0x1d2b]
mov    QWORD PTR [rdi+0x1b28],rax
mov    rax,QWORD PTR [rdi+0x1d33]
mov    QWORD PTR [rdi+0x1b30],rax
mov    rax,QWORD PTR [rdi+0x1d3b]
mov    QWORD PTR [rdi+0x1b38],rax
mov    rax,QWORD PTR [rdi+0x1d43]
mov    QWORD PTR [rdi+0x1b40],rax
mov    rax,QWORD PTR [rdi+0x1d4b]
mov    QWORD PTR [rdi+0x1b48],rax
mov    rax,QWORD PTR [rdi+0x1d53]
mov    QWORD PTR [rdi+0x1b50],rax
mov    rax,QWORD PTR [rdi+0x1d5b]
mov    QWORD PTR [rdi+0x1b58],rax
mov    rax,QWORD PTR [rdi+0x1d63]
mov    QWORD PTR [rdi+0x1b60],rax
mov    rax,QWORD PTR [rdi+0x1d6b]
mov    QWORD PTR [rdi+0x1b68],rax
mov    rax,QWORD PTR [rdi+0x1d73]
mov    QWORD PTR [rdi+0x1b70],rax
mov    rax,QWORD PTR [rdi+0x1d7b]
mov    QWORD PTR [rdi+0x1b78],rax
mov    eax,0x1
mov    QWORD PTR [rdi+0x1e00],rax
xor    eax,eax
mov    QWORD PTR [rdi+0x1e08],rax
mov    QWORD PTR [rdi+0x1e10],rax
mov    QWORD PTR [rdi+0x1e18],rax
mov    QWORD PTR [rdi+0x1e20],rax
mov    QWORD PTR [rdi+0x1e28],rax
mov    QWORD PTR [rdi+0x1e30],rax
mov    QWORD PTR [rdi+0x1e38],rax
movabs rax,0xffe100000006
mov    QWORD PTR [rdi+0x1780],rax
movabs rax,0xffffffd8ffff
mov    QWORD PTR [rdi+0x1788],rax
movabs rax,0xfffdffffffeb
mov    QWORD PTR [rdi+0x1790],rax
movabs rax,0xfffffffbffff
mov    QWORD PTR [rdi+0x1798],rax
movabs rax,0xfffcfffffffa
mov    QWORD PTR [rdi+0x17a0],rax
mov    eax,0x2ffff
mov    QWORD PTR [rdi+0x17a8],rax
movabs rax,0x140000000c
mov    QWORD PTR [rdi+0x17b0],rax
mov    eax,0x140000
mov    QWORD PTR [rdi+0x17b8],rax
movabs rax,0xffffffffffff
mov    QWORD PTR [rdi+0xce0],rax
mov    QWORD PTR [rdi+0xce8],rax
mov    QWORD PTR [rdi+0xcf0],rax
mov    QWORD PTR [rdi+0xcf8],rax
mov    eax,0xffffff
mov    QWORD PTR [rdi+0xd00],rax
mov    QWORD PTR [rdi+0xd08],rax
mov    QWORD PTR [rdi+0xd10],rax
mov    QWORD PTR [rdi+0xd18],rax
movabs rax,0x40003fffffffc000
mov    QWORD PTR [rdi+0xd20],rax
mov    QWORD PTR [rdi+0xd28],rax
mov    QWORD PTR [rdi+0xd30],rax
mov    QWORD PTR [rdi+0xd38],rax
movabs rax,0x3fffffffffffc000
mov    QWORD PTR [rdi+0xd40],rax
mov    QWORD PTR [rdi+0xd48],rax
mov    QWORD PTR [rdi+0xd50],rax
mov    QWORD PTR [rdi+0xd58],rax
movabs rax,0x3fffbfffffff8000
mov    QWORD PTR [rdi+0xd60],rax
mov    QWORD PTR [rdi+0xd68],rax
mov    QWORD PTR [rdi+0xd70],rax
mov    QWORD PTR [rdi+0xd78],rax
movabs rax,0x4000000000000000
mov    QWORD PTR [rdi+0xd80],rax
mov    QWORD PTR [rdi+0xd88],rax
mov    QWORD PTR [rdi+0xd90],rax
mov    QWORD PTR [rdi+0xd98],rax
movabs rax,0x400000000000
mov    QWORD PTR [rdi+0xda0],rax
mov    QWORD PTR [rdi+0xda8],rax
mov    QWORD PTR [rdi+0xdb0],rax
mov    QWORD PTR [rdi+0xdb8],rax
mov    r10,rdi
add    r10,0xce0
xor    ebx,ebx
movabs rax,0x8080050403020100
mov    QWORD PTR [rdi+0x1400],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x1408],rax
movabs rax,0x8080050403020100
mov    QWORD PTR [rdi+0x1410],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x1418],rax
movabs rax,0x8080070605040302
mov    QWORD PTR [rdi+0x1420],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x1428],rax
movabs rax,0x8080070605040302
mov    QWORD PTR [rdi+0x1430],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x1438],rax
movabs rax,0x8080090807060504
mov    QWORD PTR [rdi+0x1440],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x1448],rax
movabs rax,0x8080090807060504
mov    QWORD PTR [rdi+0x1450],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x1458],rax
movabs rax,0x80800b0a09080706
mov    QWORD PTR [rdi+0x1460],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x1468],rax
movabs rax,0x80800b0a09080706
mov    QWORD PTR [rdi+0x1470],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x1478],rax
movabs rax,0x80800d0c0b0a0908
mov    QWORD PTR [rdi+0x1480],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x1488],rax
movabs rax,0x80800d0c0b0a0908
mov    QWORD PTR [rdi+0x1490],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x1498],rax
movabs rax,0x80800f0e0d0c0b0a
mov    QWORD PTR [rdi+0x14a0],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x14a8],rax
movabs rax,0x80800f0e0d0c0b0a
mov    QWORD PTR [rdi+0x14b0],rax
movabs rax,0x8080808080808080
mov    QWORD PTR [rdi+0x14b8],rax
movabs rax,0x10000ffffffff0
mov    QWORD PTR [rdi+0xde0],rax
mov    QWORD PTR [rdi+0xde8],rax
mov    QWORD PTR [rdi+0xdf0],rax
mov    QWORD PTR [rdi+0xdf8],rax
movabs rax,0xffffffffffff0
mov    QWORD PTR [rdi+0xe00],rax
mov    QWORD PTR [rdi+0xe08],rax
mov    QWORD PTR [rdi+0xe10],rax
mov    QWORD PTR [rdi+0xe18],rax
movabs rax,0xfffefffffffe0
mov    QWORD PTR [rdi+0xe20],rax
mov    QWORD PTR [rdi+0xe28],rax
mov    QWORD PTR [rdi+0xe30],rax
mov    QWORD PTR [rdi+0xe38],rax
add rbx, 0x2f
call {vg_p384_hcomb_point_avx2}
vmovdqu ymm15, YMMWORD PTR [rdi+0x8c0]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e00]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xac0], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x8e0]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e08]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xae0], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x900]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e10]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xb00], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x920]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e18]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xb20], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x940]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e20]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xb40], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x960]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e28]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xb60], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x980]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e30]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xb80], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x9a0]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e38]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xba0], ymm8
add rbx, 0x10
call {vg_p384_hcomb_point_avx2}
vmovdqu ymm15, YMMWORD PTR [rdi+0x8c0]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e00]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0x9c0], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x8e0]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e08]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0x9e0], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x900]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e10]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xa00], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x920]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e18]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xa20], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x940]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e20]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xa40], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x960]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e28]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xa60], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x980]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e30]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xa80], ymm8
vmovdqu ymm15, YMMWORD PTR [rdi+0x9a0]
vpermq ymm8, ymm15, 0x10
vpbroadcastq ymm9, QWORD PTR [rdi+0x1e38]
vpblendd ymm8, ymm8, ymm9, 0xf
vmovdqu YMMWORD PTR [rdi+0xaa0], ymm8
sub rbx, 0x1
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
vbroadcasti128 ymm15, XMMWORD PTR [rdi+0x1300]
vpblendd ymm0, ymm8, ymm15, 0xf0
vmovdqu ymm8, YMMWORD PTR [rdi+0x8e0]
vbroadcasti128 ymm15, XMMWORD PTR [rdi+0x1320]
vpblendd ymm1, ymm8, ymm15, 0xf0
vmovdqu ymm8, YMMWORD PTR [rdi+0x900]
vbroadcasti128 ymm15, XMMWORD PTR [rdi+0x1340]
vpblendd ymm2, ymm8, ymm15, 0xf0
vmovdqu ymm8, YMMWORD PTR [rdi+0x920]
vbroadcasti128 ymm15, XMMWORD PTR [rdi+0x1360]
vpblendd ymm3, ymm8, ymm15, 0xf0
vmovdqu ymm8, YMMWORD PTR [rdi+0x940]
vbroadcasti128 ymm15, XMMWORD PTR [rdi+0x1380]
vpblendd ymm4, ymm8, ymm15, 0xf0
vmovdqu ymm8, YMMWORD PTR [rdi+0x960]
vbroadcasti128 ymm15, XMMWORD PTR [rdi+0x13a0]
vpblendd ymm5, ymm8, ymm15, 0xf0
vmovdqu ymm8, YMMWORD PTR [rdi+0x980]
vbroadcasti128 ymm15, XMMWORD PTR [rdi+0x13c0]
vpblendd ymm6, ymm8, ymm15, 0xf0
vmovdqu ymm8, YMMWORD PTR [rdi+0x9a0]
vbroadcasti128 ymm15, XMMWORD PTR [rdi+0x13e0]
vpblendd ymm7, ymm8, ymm15, 0xf0
call {vg_p384_hcomb4_steptail_avx2}
21:
call {vg_p384_hcomb4_step_avx2}
cmp rbx, 0x2f
jne 21b
mov    eax,0x1
mov    QWORD PTR [rdi+0x1780],rax
xor    eax,eax
mov    QWORD PTR [rdi+0x1788],rax
mov    QWORD PTR [rdi+0x1790],rax
mov    QWORD PTR [rdi+0x1798],rax
mov    QWORD PTR [rdi+0x17a0],rax
mov    QWORD PTR [rdi+0x17a8],rax
mov    QWORD PTR [rdi+0x17b0],rax
mov    QWORD PTR [rdi+0x17b8],rax
call {vg_p384_hcomb4_dbl2_avx2}
call {vg_p384_hcomb4_dbl2_avx2}
mov    rax,QWORD PTR [rdi+0x1c00]
mov    QWORD PTR [rdi+0x1880],rax
mov    rax,QWORD PTR [rdi+0x1c08]
mov    QWORD PTR [rdi+0x1888],rax
mov    rax,QWORD PTR [rdi+0x1c10]
mov    QWORD PTR [rdi+0x1890],rax
mov    rax,QWORD PTR [rdi+0x1c18]
mov    QWORD PTR [rdi+0x1898],rax
mov    rax,QWORD PTR [rdi+0x1c20]
mov    QWORD PTR [rdi+0x18a0],rax
mov    rax,QWORD PTR [rdi+0x1c28]
mov    QWORD PTR [rdi+0x18a8],rax
mov    rax,QWORD PTR [rdi+0x1c30]
mov    QWORD PTR [rdi+0x18b0],rax
mov    rax,QWORD PTR [rdi+0x1c38]
mov    QWORD PTR [rdi+0x18b8],rax
mov    rax,QWORD PTR [rdi+0x1c40]
mov    QWORD PTR [rdi+0x18c0],rax
mov    rax,QWORD PTR [rdi+0x1c48]
mov    QWORD PTR [rdi+0x18c8],rax
mov    rax,QWORD PTR [rdi+0x1c50]
mov    QWORD PTR [rdi+0x18d0],rax
mov    rax,QWORD PTR [rdi+0x1c58]
mov    QWORD PTR [rdi+0x18d8],rax
mov    rax,QWORD PTR [rdi+0x1c60]
mov    QWORD PTR [rdi+0x18e0],rax
mov    rax,QWORD PTR [rdi+0x1c68]
mov    QWORD PTR [rdi+0x18e8],rax
mov    rax,QWORD PTR [rdi+0x1c70]
mov    QWORD PTR [rdi+0x18f0],rax
mov    rax,QWORD PTR [rdi+0x1c78]
mov    QWORD PTR [rdi+0x18f8],rax
mov    rax,QWORD PTR [rdi+0x1c80]
mov    QWORD PTR [rdi+0x1900],rax
mov    rax,QWORD PTR [rdi+0x1c88]
mov    QWORD PTR [rdi+0x1908],rax
mov    rax,QWORD PTR [rdi+0x1c90]
mov    QWORD PTR [rdi+0x1910],rax
mov    rax,QWORD PTR [rdi+0x1c98]
mov    QWORD PTR [rdi+0x1918],rax
mov    rax,QWORD PTR [rdi+0x1ca0]
mov    QWORD PTR [rdi+0x1920],rax
mov    rax,QWORD PTR [rdi+0x1ca8]
mov    QWORD PTR [rdi+0x1928],rax
mov    rax,QWORD PTR [rdi+0x1cb0]
mov    QWORD PTR [rdi+0x1930],rax
mov    rax,QWORD PTR [rdi+0x1cb8]
mov    QWORD PTR [rdi+0x1938],rax
mov    rax,QWORD PTR [rdi+0x1cc0]
mov    QWORD PTR [rdi+0x1940],rax
mov    rax,QWORD PTR [rdi+0x1cc8]
mov    QWORD PTR [rdi+0x1948],rax
mov    rax,QWORD PTR [rdi+0x1cd0]
mov    QWORD PTR [rdi+0x1950],rax
mov    rax,QWORD PTR [rdi+0x1cd8]
mov    QWORD PTR [rdi+0x1958],rax
mov    rax,QWORD PTR [rdi+0x1ce0]
mov    QWORD PTR [rdi+0x1960],rax
mov    rax,QWORD PTR [rdi+0x1ce8]
mov    QWORD PTR [rdi+0x1968],rax
mov    rax,QWORD PTR [rdi+0x1cf0]
mov    QWORD PTR [rdi+0x1970],rax
mov    rax,QWORD PTR [rdi+0x1cf8]
mov    QWORD PTR [rdi+0x1978],rax
mov    rax,QWORD PTR [rdi+0x1d00]
mov    QWORD PTR [rdi+0x1980],rax
mov    rax,QWORD PTR [rdi+0x1d08]
mov    QWORD PTR [rdi+0x1988],rax
mov    rax,QWORD PTR [rdi+0x1d10]
mov    QWORD PTR [rdi+0x1990],rax
mov    rax,QWORD PTR [rdi+0x1d18]
mov    QWORD PTR [rdi+0x1998],rax
mov    rax,QWORD PTR [rdi+0x1d20]
mov    QWORD PTR [rdi+0x19a0],rax
mov    rax,QWORD PTR [rdi+0x1d28]
mov    QWORD PTR [rdi+0x19a8],rax
mov    rax,QWORD PTR [rdi+0x1d30]
mov    QWORD PTR [rdi+0x19b0],rax
mov    rax,QWORD PTR [rdi+0x1d38]
mov    QWORD PTR [rdi+0x19b8],rax
mov    rax,QWORD PTR [rdi+0x1d40]
mov    QWORD PTR [rdi+0x19c0],rax
mov    rax,QWORD PTR [rdi+0x1d48]
mov    QWORD PTR [rdi+0x19c8],rax
mov    rax,QWORD PTR [rdi+0x1d50]
mov    QWORD PTR [rdi+0x19d0],rax
mov    rax,QWORD PTR [rdi+0x1d58]
mov    QWORD PTR [rdi+0x19d8],rax
mov    rax,QWORD PTR [rdi+0x1d60]
mov    QWORD PTR [rdi+0x19e0],rax
mov    rax,QWORD PTR [rdi+0x1d68]
mov    QWORD PTR [rdi+0x19e8],rax
mov    rax,QWORD PTR [rdi+0x1d70]
mov    QWORD PTR [rdi+0x19f0],rax
mov    rax,QWORD PTR [rdi+0x1d78]
mov    QWORD PTR [rdi+0x19f8],rax
mov    rax,QWORD PTR [rdi+0x1c01]
mov    QWORD PTR [rdi+0x1a00],rax
mov    rax,QWORD PTR [rdi+0x1c09]
mov    QWORD PTR [rdi+0x1a08],rax
mov    rax,QWORD PTR [rdi+0x1c11]
mov    QWORD PTR [rdi+0x1a10],rax
mov    rax,QWORD PTR [rdi+0x1c19]
mov    QWORD PTR [rdi+0x1a18],rax
mov    rax,QWORD PTR [rdi+0x1c21]
mov    QWORD PTR [rdi+0x1a20],rax
mov    rax,QWORD PTR [rdi+0x1c29]
mov    QWORD PTR [rdi+0x1a28],rax
mov    rax,QWORD PTR [rdi+0x1c31]
mov    QWORD PTR [rdi+0x1a30],rax
mov    rax,QWORD PTR [rdi+0x1c39]
mov    QWORD PTR [rdi+0x1a38],rax
mov    rax,QWORD PTR [rdi+0x1c41]
mov    QWORD PTR [rdi+0x1a40],rax
mov    rax,QWORD PTR [rdi+0x1c49]
mov    QWORD PTR [rdi+0x1a48],rax
mov    rax,QWORD PTR [rdi+0x1c51]
mov    QWORD PTR [rdi+0x1a50],rax
mov    rax,QWORD PTR [rdi+0x1c59]
mov    QWORD PTR [rdi+0x1a58],rax
mov    rax,QWORD PTR [rdi+0x1c61]
mov    QWORD PTR [rdi+0x1a60],rax
mov    rax,QWORD PTR [rdi+0x1c69]
mov    QWORD PTR [rdi+0x1a68],rax
mov    rax,QWORD PTR [rdi+0x1c71]
mov    QWORD PTR [rdi+0x1a70],rax
mov    rax,QWORD PTR [rdi+0x1c79]
mov    QWORD PTR [rdi+0x1a78],rax
mov    rax,QWORD PTR [rdi+0x1c81]
mov    QWORD PTR [rdi+0x1a80],rax
mov    rax,QWORD PTR [rdi+0x1c89]
mov    QWORD PTR [rdi+0x1a88],rax
mov    rax,QWORD PTR [rdi+0x1c91]
mov    QWORD PTR [rdi+0x1a90],rax
mov    rax,QWORD PTR [rdi+0x1c99]
mov    QWORD PTR [rdi+0x1a98],rax
mov    rax,QWORD PTR [rdi+0x1ca1]
mov    QWORD PTR [rdi+0x1aa0],rax
mov    rax,QWORD PTR [rdi+0x1ca9]
mov    QWORD PTR [rdi+0x1aa8],rax
mov    rax,QWORD PTR [rdi+0x1cb1]
mov    QWORD PTR [rdi+0x1ab0],rax
mov    rax,QWORD PTR [rdi+0x1cb9]
mov    QWORD PTR [rdi+0x1ab8],rax
mov    rax,QWORD PTR [rdi+0x1cc1]
mov    QWORD PTR [rdi+0x1ac0],rax
mov    rax,QWORD PTR [rdi+0x1cc9]
mov    QWORD PTR [rdi+0x1ac8],rax
mov    rax,QWORD PTR [rdi+0x1cd1]
mov    QWORD PTR [rdi+0x1ad0],rax
mov    rax,QWORD PTR [rdi+0x1cd9]
mov    QWORD PTR [rdi+0x1ad8],rax
mov    rax,QWORD PTR [rdi+0x1ce1]
mov    QWORD PTR [rdi+0x1ae0],rax
mov    rax,QWORD PTR [rdi+0x1ce9]
mov    QWORD PTR [rdi+0x1ae8],rax
mov    rax,QWORD PTR [rdi+0x1cf1]
mov    QWORD PTR [rdi+0x1af0],rax
mov    rax,QWORD PTR [rdi+0x1cf9]
mov    QWORD PTR [rdi+0x1af8],rax
mov    rax,QWORD PTR [rdi+0x1d01]
mov    QWORD PTR [rdi+0x1b00],rax
mov    rax,QWORD PTR [rdi+0x1d09]
mov    QWORD PTR [rdi+0x1b08],rax
mov    rax,QWORD PTR [rdi+0x1d11]
mov    QWORD PTR [rdi+0x1b10],rax
mov    rax,QWORD PTR [rdi+0x1d19]
mov    QWORD PTR [rdi+0x1b18],rax
mov    rax,QWORD PTR [rdi+0x1d21]
mov    QWORD PTR [rdi+0x1b20],rax
mov    rax,QWORD PTR [rdi+0x1d29]
mov    QWORD PTR [rdi+0x1b28],rax
mov    rax,QWORD PTR [rdi+0x1d31]
mov    QWORD PTR [rdi+0x1b30],rax
mov    rax,QWORD PTR [rdi+0x1d39]
mov    QWORD PTR [rdi+0x1b38],rax
mov    rax,QWORD PTR [rdi+0x1d41]
mov    QWORD PTR [rdi+0x1b40],rax
mov    rax,QWORD PTR [rdi+0x1d49]
mov    QWORD PTR [rdi+0x1b48],rax
mov    rax,QWORD PTR [rdi+0x1d51]
mov    QWORD PTR [rdi+0x1b50],rax
mov    rax,QWORD PTR [rdi+0x1d59]
mov    QWORD PTR [rdi+0x1b58],rax
mov    rax,QWORD PTR [rdi+0x1d61]
mov    QWORD PTR [rdi+0x1b60],rax
mov    rax,QWORD PTR [rdi+0x1d69]
mov    QWORD PTR [rdi+0x1b68],rax
mov    rax,QWORD PTR [rdi+0x1d71]
mov    QWORD PTR [rdi+0x1b70],rax
mov    rax,QWORD PTR [rdi+0x1d79]
mov    QWORD PTR [rdi+0x1b78],rax
mov ebx, 0x3f
22:
call {vg_p384_hcomb4_step_avx2}
cmp rbx, 0x2f
jne 22b
vpxor  ymm15,ymm15,ymm15
vmovdqu ymm9,YMMWORD PTR [rdi+0xac0]
vpermq ymm10,ymm9,0xee
vpermq ymm11,ymm9,0x0
vpaddq ymm12,ymm10,ymm10
vpsubq ymm13,ymm10,ymm11
vpaddq ymm14,ymm10,ymm11
vmovdqa ymm0,ymm12
vpblendd ymm0,ymm0,ymm13,0xc
vmovdqa ymm8,ymm12
vpblendd ymm8,ymm8,ymm14,0xc
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xae0]
vpermq ymm10,ymm9,0xee
vpermq ymm11,ymm9,0x0
vpaddq ymm12,ymm10,ymm10
vpsubq ymm13,ymm10,ymm11
vpaddq ymm14,ymm10,ymm11
vmovdqa ymm1,ymm12
vpblendd ymm1,ymm1,ymm13,0xc
vmovdqa ymm8,ymm12
vpblendd ymm8,ymm8,ymm14,0xc
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xb00]
vpermq ymm10,ymm9,0xee
vpermq ymm11,ymm9,0x0
vpaddq ymm12,ymm10,ymm10
vpsubq ymm13,ymm10,ymm11
vpaddq ymm14,ymm10,ymm11
vmovdqa ymm2,ymm12
vpblendd ymm2,ymm2,ymm13,0xc
vmovdqa ymm8,ymm12
vpblendd ymm8,ymm8,ymm14,0xc
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xb20]
vpermq ymm10,ymm9,0xee
vpermq ymm11,ymm9,0x0
vpaddq ymm12,ymm10,ymm10
vpsubq ymm13,ymm10,ymm11
vpaddq ymm14,ymm10,ymm11
vmovdqa ymm3,ymm12
vpblendd ymm3,ymm3,ymm13,0xc
vmovdqa ymm8,ymm12
vpblendd ymm8,ymm8,ymm14,0xc
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xb40]
vpermq ymm10,ymm9,0xee
vpermq ymm11,ymm9,0x0
vpaddq ymm12,ymm10,ymm10
vpsubq ymm13,ymm10,ymm11
vpaddq ymm14,ymm10,ymm11
vmovdqa ymm4,ymm12
vpblendd ymm4,ymm4,ymm13,0xc
vmovdqa ymm8,ymm12
vpblendd ymm8,ymm8,ymm14,0xc
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xb60]
vpermq ymm10,ymm9,0xee
vpermq ymm11,ymm9,0x0
vpaddq ymm12,ymm10,ymm10
vpsubq ymm13,ymm10,ymm11
vpaddq ymm14,ymm10,ymm11
vmovdqa ymm5,ymm12
vpblendd ymm5,ymm5,ymm13,0xc
vmovdqa ymm8,ymm12
vpblendd ymm8,ymm8,ymm14,0xc
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xb80]
vpermq ymm10,ymm9,0xee
vpermq ymm11,ymm9,0x0
vpaddq ymm12,ymm10,ymm10
vpsubq ymm13,ymm10,ymm11
vpaddq ymm14,ymm10,ymm11
vmovdqa ymm6,ymm12
vpblendd ymm6,ymm6,ymm13,0xc
vmovdqa ymm8,ymm12
vpblendd ymm8,ymm8,ymm14,0xc
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu ymm9,YMMWORD PTR [rdi+0xba0]
vpermq ymm10,ymm9,0xee
vpermq ymm11,ymm9,0x0
vpaddq ymm12,ymm10,ymm10
vpsubq ymm13,ymm10,ymm11
vpaddq ymm14,ymm10,ymm11
vmovdqa ymm7,ymm12
vpblendd ymm7,ymm7,ymm13,0xc
vmovdqa ymm8,ymm12
vpblendd ymm8,ymm8,ymm14,0xc
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vpaddq ymm9,ymm0,ymm0
vpaddq ymm9,ymm9,ymm0
vpermq ymm9,ymm9,0x55
vmovdqu YMMWORD PTR [rdi+0x8c0],ymm9
vmovdqu ymm10,YMMWORD PTR [rdi+0xac0]
vpermq ymm11,ymm10,0xf
vpermq ymm12,ymm10,0xaa
vpaddq ymm12,ymm12,ymm12
vpblendd ymm11,ymm11,ymm12,0xc
vpblendd ymm11,ymm11,ymm9,0xc0
vpermq ymm8,ymm0,0x0
vpblendd ymm8,ymm8,ymm9,0xc0
vmovdqa ymm0,ymm11
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vpaddq ymm9,ymm1,ymm1
vpaddq ymm9,ymm9,ymm1
vpermq ymm9,ymm9,0x55
vmovdqu YMMWORD PTR [rdi+0x8e0],ymm9
vmovdqu ymm10,YMMWORD PTR [rdi+0xae0]
vpermq ymm11,ymm10,0xf
vpermq ymm12,ymm10,0xaa
vpaddq ymm12,ymm12,ymm12
vpblendd ymm11,ymm11,ymm12,0xc
vpblendd ymm11,ymm11,ymm9,0xc0
vpermq ymm8,ymm1,0x0
vpblendd ymm8,ymm8,ymm9,0xc0
vmovdqa ymm1,ymm11
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vpaddq ymm9,ymm2,ymm2
vpaddq ymm9,ymm9,ymm2
vpermq ymm9,ymm9,0x55
vmovdqu YMMWORD PTR [rdi+0x900],ymm9
vmovdqu ymm10,YMMWORD PTR [rdi+0xb00]
vpermq ymm11,ymm10,0xf
vpermq ymm12,ymm10,0xaa
vpaddq ymm12,ymm12,ymm12
vpblendd ymm11,ymm11,ymm12,0xc
vpblendd ymm11,ymm11,ymm9,0xc0
vpermq ymm8,ymm2,0x0
vpblendd ymm8,ymm8,ymm9,0xc0
vmovdqa ymm2,ymm11
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vpaddq ymm9,ymm3,ymm3
vpaddq ymm9,ymm9,ymm3
vpermq ymm9,ymm9,0x55
vmovdqu YMMWORD PTR [rdi+0x920],ymm9
vmovdqu ymm10,YMMWORD PTR [rdi+0xb20]
vpermq ymm11,ymm10,0xf
vpermq ymm12,ymm10,0xaa
vpaddq ymm12,ymm12,ymm12
vpblendd ymm11,ymm11,ymm12,0xc
vpblendd ymm11,ymm11,ymm9,0xc0
vpermq ymm8,ymm3,0x0
vpblendd ymm8,ymm8,ymm9,0xc0
vmovdqa ymm3,ymm11
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vpaddq ymm9,ymm4,ymm4
vpaddq ymm9,ymm9,ymm4
vpermq ymm9,ymm9,0x55
vmovdqu YMMWORD PTR [rdi+0x940],ymm9
vmovdqu ymm10,YMMWORD PTR [rdi+0xb40]
vpermq ymm11,ymm10,0xf
vpermq ymm12,ymm10,0xaa
vpaddq ymm12,ymm12,ymm12
vpblendd ymm11,ymm11,ymm12,0xc
vpblendd ymm11,ymm11,ymm9,0xc0
vpermq ymm8,ymm4,0x0
vpblendd ymm8,ymm8,ymm9,0xc0
vmovdqa ymm4,ymm11
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vpaddq ymm9,ymm5,ymm5
vpaddq ymm9,ymm9,ymm5
vpermq ymm9,ymm9,0x55
vmovdqu YMMWORD PTR [rdi+0x960],ymm9
vmovdqu ymm10,YMMWORD PTR [rdi+0xb60]
vpermq ymm11,ymm10,0xf
vpermq ymm12,ymm10,0xaa
vpaddq ymm12,ymm12,ymm12
vpblendd ymm11,ymm11,ymm12,0xc
vpblendd ymm11,ymm11,ymm9,0xc0
vpermq ymm8,ymm5,0x0
vpblendd ymm8,ymm8,ymm9,0xc0
vmovdqa ymm5,ymm11
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vpaddq ymm9,ymm6,ymm6
vpaddq ymm9,ymm9,ymm6
vpermq ymm9,ymm9,0x55
vmovdqu YMMWORD PTR [rdi+0x980],ymm9
vmovdqu ymm10,YMMWORD PTR [rdi+0xb80]
vpermq ymm11,ymm10,0xf
vpermq ymm12,ymm10,0xaa
vpaddq ymm12,ymm12,ymm12
vpblendd ymm11,ymm11,ymm12,0xc
vpblendd ymm11,ymm11,ymm9,0xc0
vpermq ymm8,ymm6,0x0
vpblendd ymm8,ymm8,ymm9,0xc0
vmovdqa ymm6,ymm11
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vpaddq ymm9,ymm7,ymm7
vpaddq ymm9,ymm9,ymm7
vpermq ymm9,ymm9,0x55
vmovdqu YMMWORD PTR [rdi+0x9a0],ymm9
vmovdqu ymm10,YMMWORD PTR [rdi+0xba0]
vpermq ymm11,ymm10,0xf
vpermq ymm12,ymm10,0xaa
vpaddq ymm12,ymm12,ymm12
vpblendd ymm11,ymm11,ymm12,0xc
vpblendd ymm11,ymm11,ymm9,0xc0
vpermq ymm8,ymm7,0x0
vpblendd ymm8,ymm8,ymm9,0xc0
vmovdqa ymm7,ymm11
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vmovdqu YMMWORD PTR [rdi+0xbc0],ymm0
vpermq ymm9,ymm0,0x0
vpermq ymm10,ymm0,0xff
vpsubq ymm10,ymm10,ymm9
vpsubq ymm10,ymm10,ymm9
vpsubq ymm11,ymm9,ymm10
vmovdqu ymm12,YMMWORD PTR [rdi+0xac0]
vpermq ymm13,ymm0,0xaa
vpblendd ymm12,ymm12,ymm13,0x3
vpblendd ymm12,ymm12,ymm10,0xc0
vmovdqu YMMWORD PTR [rdi+0xac0],ymm12
vpermq ymm13,ymm0,0x55
vmovdqu ymm14,YMMWORD PTR [rdi+0x8c0]
vpblendd ymm13,ymm13,ymm14,0x30
vpermq ymm8,ymm12,0x59
vpblendd ymm8,ymm8,ymm11,0x30
vmovdqa ymm0,ymm13
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu YMMWORD PTR [rdi+0xbe0],ymm1
vpermq ymm9,ymm1,0x0
vpermq ymm10,ymm1,0xff
vpsubq ymm10,ymm10,ymm9
vpsubq ymm10,ymm10,ymm9
vpsubq ymm11,ymm9,ymm10
vmovdqu ymm12,YMMWORD PTR [rdi+0xae0]
vpermq ymm13,ymm1,0xaa
vpblendd ymm12,ymm12,ymm13,0x3
vpblendd ymm12,ymm12,ymm10,0xc0
vmovdqu YMMWORD PTR [rdi+0xae0],ymm12
vpermq ymm13,ymm1,0x55
vmovdqu ymm14,YMMWORD PTR [rdi+0x8e0]
vpblendd ymm13,ymm13,ymm14,0x30
vpermq ymm8,ymm12,0x59
vpblendd ymm8,ymm8,ymm11,0x30
vmovdqa ymm1,ymm13
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu YMMWORD PTR [rdi+0xc00],ymm2
vpermq ymm9,ymm2,0x0
vpermq ymm10,ymm2,0xff
vpsubq ymm10,ymm10,ymm9
vpsubq ymm10,ymm10,ymm9
vpsubq ymm11,ymm9,ymm10
vmovdqu ymm12,YMMWORD PTR [rdi+0xb00]
vpermq ymm13,ymm2,0xaa
vpblendd ymm12,ymm12,ymm13,0x3
vpblendd ymm12,ymm12,ymm10,0xc0
vmovdqu YMMWORD PTR [rdi+0xb00],ymm12
vpermq ymm13,ymm2,0x55
vmovdqu ymm14,YMMWORD PTR [rdi+0x900]
vpblendd ymm13,ymm13,ymm14,0x30
vpermq ymm8,ymm12,0x59
vpblendd ymm8,ymm8,ymm11,0x30
vmovdqa ymm2,ymm13
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu YMMWORD PTR [rdi+0xc20],ymm3
vpermq ymm9,ymm3,0x0
vpermq ymm10,ymm3,0xff
vpsubq ymm10,ymm10,ymm9
vpsubq ymm10,ymm10,ymm9
vpsubq ymm11,ymm9,ymm10
vmovdqu ymm12,YMMWORD PTR [rdi+0xb20]
vpermq ymm13,ymm3,0xaa
vpblendd ymm12,ymm12,ymm13,0x3
vpblendd ymm12,ymm12,ymm10,0xc0
vmovdqu YMMWORD PTR [rdi+0xb20],ymm12
vpermq ymm13,ymm3,0x55
vmovdqu ymm14,YMMWORD PTR [rdi+0x920]
vpblendd ymm13,ymm13,ymm14,0x30
vpermq ymm8,ymm12,0x59
vpblendd ymm8,ymm8,ymm11,0x30
vmovdqa ymm3,ymm13
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu YMMWORD PTR [rdi+0xc40],ymm4
vpermq ymm9,ymm4,0x0
vpermq ymm10,ymm4,0xff
vpsubq ymm10,ymm10,ymm9
vpsubq ymm10,ymm10,ymm9
vpsubq ymm11,ymm9,ymm10
vmovdqu ymm12,YMMWORD PTR [rdi+0xb40]
vpermq ymm13,ymm4,0xaa
vpblendd ymm12,ymm12,ymm13,0x3
vpblendd ymm12,ymm12,ymm10,0xc0
vmovdqu YMMWORD PTR [rdi+0xb40],ymm12
vpermq ymm13,ymm4,0x55
vmovdqu ymm14,YMMWORD PTR [rdi+0x940]
vpblendd ymm13,ymm13,ymm14,0x30
vpermq ymm8,ymm12,0x59
vpblendd ymm8,ymm8,ymm11,0x30
vmovdqa ymm4,ymm13
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu YMMWORD PTR [rdi+0xc60],ymm5
vpermq ymm9,ymm5,0x0
vpermq ymm10,ymm5,0xff
vpsubq ymm10,ymm10,ymm9
vpsubq ymm10,ymm10,ymm9
vpsubq ymm11,ymm9,ymm10
vmovdqu ymm12,YMMWORD PTR [rdi+0xb60]
vpermq ymm13,ymm5,0xaa
vpblendd ymm12,ymm12,ymm13,0x3
vpblendd ymm12,ymm12,ymm10,0xc0
vmovdqu YMMWORD PTR [rdi+0xb60],ymm12
vpermq ymm13,ymm5,0x55
vmovdqu ymm14,YMMWORD PTR [rdi+0x960]
vpblendd ymm13,ymm13,ymm14,0x30
vpermq ymm8,ymm12,0x59
vpblendd ymm8,ymm8,ymm11,0x30
vmovdqa ymm5,ymm13
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu YMMWORD PTR [rdi+0xc80],ymm6
vpermq ymm9,ymm6,0x0
vpermq ymm10,ymm6,0xff
vpsubq ymm10,ymm10,ymm9
vpsubq ymm10,ymm10,ymm9
vpsubq ymm11,ymm9,ymm10
vmovdqu ymm12,YMMWORD PTR [rdi+0xb80]
vpermq ymm13,ymm6,0xaa
vpblendd ymm12,ymm12,ymm13,0x3
vpblendd ymm12,ymm12,ymm10,0xc0
vmovdqu YMMWORD PTR [rdi+0xb80],ymm12
vpermq ymm13,ymm6,0x55
vmovdqu ymm14,YMMWORD PTR [rdi+0x980]
vpblendd ymm13,ymm13,ymm14,0x30
vpermq ymm8,ymm12,0x59
vpblendd ymm8,ymm8,ymm11,0x30
vmovdqa ymm6,ymm13
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu YMMWORD PTR [rdi+0xca0],ymm7
vpermq ymm9,ymm7,0x0
vpermq ymm10,ymm7,0xff
vpsubq ymm10,ymm10,ymm9
vpsubq ymm10,ymm10,ymm9
vpsubq ymm11,ymm9,ymm10
vmovdqu ymm12,YMMWORD PTR [rdi+0xba0]
vpermq ymm13,ymm7,0xaa
vpblendd ymm12,ymm12,ymm13,0x3
vpblendd ymm12,ymm12,ymm10,0xc0
vmovdqu YMMWORD PTR [rdi+0xba0],ymm12
vpermq ymm13,ymm7,0x55
vmovdqu ymm14,YMMWORD PTR [rdi+0x9a0]
vpblendd ymm13,ymm13,ymm14,0x30
vpermq ymm8,ymm12,0x59
vpblendd ymm8,ymm8,ymm11,0x30
vmovdqa ymm7,ymm13
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vpermq ymm9,ymm0,0xaa
vpsubq ymm9,ymm9,ymm0
vpermq ymm9,ymm9,0x55
vmovdqu ymm10,YMMWORD PTR [rdi+0xac0]
vpermq ymm11,ymm0,0x0
vpblendd ymm10,ymm10,ymm11,0xc
vpblendd ymm10,ymm10,ymm9,0x30
vmovdqu YMMWORD PTR [rdi+0xac0],ymm10
vpermq ymm9,ymm1,0xaa
vpsubq ymm9,ymm9,ymm1
vpermq ymm9,ymm9,0x55
vmovdqu ymm10,YMMWORD PTR [rdi+0xae0]
vpermq ymm11,ymm1,0x0
vpblendd ymm10,ymm10,ymm11,0xc
vpblendd ymm10,ymm10,ymm9,0x30
vmovdqu YMMWORD PTR [rdi+0xae0],ymm10
vpermq ymm9,ymm2,0xaa
vpsubq ymm9,ymm9,ymm2
vpermq ymm9,ymm9,0x55
vmovdqu ymm10,YMMWORD PTR [rdi+0xb00]
vpermq ymm11,ymm2,0x0
vpblendd ymm10,ymm10,ymm11,0xc
vpblendd ymm10,ymm10,ymm9,0x30
vmovdqu YMMWORD PTR [rdi+0xb00],ymm10
vpermq ymm9,ymm3,0xaa
vpsubq ymm9,ymm9,ymm3
vpermq ymm9,ymm9,0x55
vmovdqu ymm10,YMMWORD PTR [rdi+0xb20]
vpermq ymm11,ymm3,0x0
vpblendd ymm10,ymm10,ymm11,0xc
vpblendd ymm10,ymm10,ymm9,0x30
vmovdqu YMMWORD PTR [rdi+0xb20],ymm10
vpermq ymm9,ymm4,0xaa
vpsubq ymm9,ymm9,ymm4
vpermq ymm9,ymm9,0x55
vmovdqu ymm10,YMMWORD PTR [rdi+0xb40]
vpermq ymm11,ymm4,0x0
vpblendd ymm10,ymm10,ymm11,0xc
vpblendd ymm10,ymm10,ymm9,0x30
vmovdqu YMMWORD PTR [rdi+0xb40],ymm10
vpermq ymm9,ymm5,0xaa
vpsubq ymm9,ymm9,ymm5
vpermq ymm9,ymm9,0x55
vmovdqu ymm10,YMMWORD PTR [rdi+0xb60]
vpermq ymm11,ymm5,0x0
vpblendd ymm10,ymm10,ymm11,0xc
vpblendd ymm10,ymm10,ymm9,0x30
vmovdqu YMMWORD PTR [rdi+0xb60],ymm10
vpermq ymm9,ymm6,0xaa
vpsubq ymm9,ymm9,ymm6
vpermq ymm9,ymm9,0x55
vmovdqu ymm10,YMMWORD PTR [rdi+0xb80]
vpermq ymm11,ymm6,0x0
vpblendd ymm10,ymm10,ymm11,0xc
vpblendd ymm10,ymm10,ymm9,0x30
vmovdqu YMMWORD PTR [rdi+0xb80],ymm10
vpermq ymm9,ymm7,0xaa
vpsubq ymm9,ymm9,ymm7
vpermq ymm9,ymm9,0x55
vmovdqu ymm10,YMMWORD PTR [rdi+0xba0]
vpermq ymm11,ymm7,0x0
vpblendd ymm10,ymm10,ymm11,0xc
vpblendd ymm10,ymm10,ymm9,0x30
vmovdqu YMMWORD PTR [rdi+0xba0],ymm10
mov    eax,0x1
mov    QWORD PTR [rdi+0x1780],rax
xor    eax,eax
mov    QWORD PTR [rdi+0x1788],rax
mov    QWORD PTR [rdi+0x1790],rax
mov    QWORD PTR [rdi+0x1798],rax
mov    QWORD PTR [rdi+0x17a0],rax
mov    QWORD PTR [rdi+0x17a8],rax
mov    QWORD PTR [rdi+0x17b0],rax
mov    QWORD PTR [rdi+0x17b8],rax
vpxor  ymm15,ymm15,ymm15
vmovdqu ymm0,YMMWORD PTR [rdi+0x9c0]
vmovdqu ymm9,YMMWORD PTR [rdi+0xac0]
vpermq ymm8,ymm9,0x44
vpermq ymm10,ymm0,0x44
vpblendd ymm8,ymm8,ymm10,0xf0
vpermq ymm0,ymm0,0xbb
vpermq ymm9,ymm9,0xbb
vpblendd ymm0,ymm0,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu ymm1,YMMWORD PTR [rdi+0x9e0]
vmovdqu ymm9,YMMWORD PTR [rdi+0xae0]
vpermq ymm8,ymm9,0x44
vpermq ymm10,ymm1,0x44
vpblendd ymm8,ymm8,ymm10,0xf0
vpermq ymm1,ymm1,0xbb
vpermq ymm9,ymm9,0xbb
vpblendd ymm1,ymm1,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu ymm2,YMMWORD PTR [rdi+0xa00]
vmovdqu ymm9,YMMWORD PTR [rdi+0xb00]
vpermq ymm8,ymm9,0x44
vpermq ymm10,ymm2,0x44
vpblendd ymm8,ymm8,ymm10,0xf0
vpermq ymm2,ymm2,0xbb
vpermq ymm9,ymm9,0xbb
vpblendd ymm2,ymm2,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu ymm3,YMMWORD PTR [rdi+0xa20]
vmovdqu ymm9,YMMWORD PTR [rdi+0xb20]
vpermq ymm8,ymm9,0x44
vpermq ymm10,ymm3,0x44
vpblendd ymm8,ymm8,ymm10,0xf0
vpermq ymm3,ymm3,0xbb
vpermq ymm9,ymm9,0xbb
vpblendd ymm3,ymm3,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu ymm4,YMMWORD PTR [rdi+0xa40]
vmovdqu ymm9,YMMWORD PTR [rdi+0xb40]
vpermq ymm8,ymm9,0x44
vpermq ymm10,ymm4,0x44
vpblendd ymm8,ymm8,ymm10,0xf0
vpermq ymm4,ymm4,0xbb
vpermq ymm9,ymm9,0xbb
vpblendd ymm4,ymm4,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu ymm5,YMMWORD PTR [rdi+0xa60]
vmovdqu ymm9,YMMWORD PTR [rdi+0xb60]
vpermq ymm8,ymm9,0x44
vpermq ymm10,ymm5,0x44
vpblendd ymm8,ymm8,ymm10,0xf0
vpermq ymm5,ymm5,0xbb
vpermq ymm9,ymm9,0xbb
vpblendd ymm5,ymm5,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu ymm6,YMMWORD PTR [rdi+0xa80]
vmovdqu ymm9,YMMWORD PTR [rdi+0xb80]
vpermq ymm8,ymm9,0x44
vpermq ymm10,ymm6,0x44
vpblendd ymm8,ymm8,ymm10,0xf0
vpermq ymm6,ymm6,0xbb
vpermq ymm9,ymm9,0xbb
vpblendd ymm6,ymm6,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu ymm7,YMMWORD PTR [rdi+0xaa0]
vmovdqu ymm9,YMMWORD PTR [rdi+0xba0]
vpermq ymm8,ymm9,0x44
vpermq ymm10,ymm7,0x44
vpblendd ymm8,ymm8,ymm10,0xf0
vpermq ymm7,ymm7,0xbb
vpermq ymm9,ymm9,0xbb
vpblendd ymm7,ymm7,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vmovdqu YMMWORD PTR [rdi+0xbc0],ymm0
vpermq ymm9,ymm0,0xee
vpsubq ymm0,ymm9,ymm0
vmovdqu YMMWORD PTR [rdi+0x8c0],ymm0
vmovdqu ymm9,YMMWORD PTR [rdi+0x9c0]
vpermq ymm9,ymm9,0x44
vmovdqu ymm10,YMMWORD PTR [rdi+0xac0]
vpermq ymm10,ymm10,0x44
vmovdqa ymm8,ymm0
vpblendd ymm8,ymm8,ymm10,0xf0
vpblendd ymm0,ymm0,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu YMMWORD PTR [rdi+0xbe0],ymm1
vpermq ymm9,ymm1,0xee
vpsubq ymm1,ymm9,ymm1
vmovdqu YMMWORD PTR [rdi+0x8e0],ymm1
vmovdqu ymm9,YMMWORD PTR [rdi+0x9e0]
vpermq ymm9,ymm9,0x44
vmovdqu ymm10,YMMWORD PTR [rdi+0xae0]
vpermq ymm10,ymm10,0x44
vmovdqa ymm8,ymm1
vpblendd ymm8,ymm8,ymm10,0xf0
vpblendd ymm1,ymm1,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu YMMWORD PTR [rdi+0xc00],ymm2
vpermq ymm9,ymm2,0xee
vpsubq ymm2,ymm9,ymm2
vmovdqu YMMWORD PTR [rdi+0x900],ymm2
vmovdqu ymm9,YMMWORD PTR [rdi+0xa00]
vpermq ymm9,ymm9,0x44
vmovdqu ymm10,YMMWORD PTR [rdi+0xb00]
vpermq ymm10,ymm10,0x44
vmovdqa ymm8,ymm2
vpblendd ymm8,ymm8,ymm10,0xf0
vpblendd ymm2,ymm2,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu YMMWORD PTR [rdi+0xc20],ymm3
vpermq ymm9,ymm3,0xee
vpsubq ymm3,ymm9,ymm3
vmovdqu YMMWORD PTR [rdi+0x920],ymm3
vmovdqu ymm9,YMMWORD PTR [rdi+0xa20]
vpermq ymm9,ymm9,0x44
vmovdqu ymm10,YMMWORD PTR [rdi+0xb20]
vpermq ymm10,ymm10,0x44
vmovdqa ymm8,ymm3
vpblendd ymm8,ymm8,ymm10,0xf0
vpblendd ymm3,ymm3,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu YMMWORD PTR [rdi+0xc40],ymm4
vpermq ymm9,ymm4,0xee
vpsubq ymm4,ymm9,ymm4
vmovdqu YMMWORD PTR [rdi+0x940],ymm4
vmovdqu ymm9,YMMWORD PTR [rdi+0xa40]
vpermq ymm9,ymm9,0x44
vmovdqu ymm10,YMMWORD PTR [rdi+0xb40]
vpermq ymm10,ymm10,0x44
vmovdqa ymm8,ymm4
vpblendd ymm8,ymm8,ymm10,0xf0
vpblendd ymm4,ymm4,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu YMMWORD PTR [rdi+0xc60],ymm5
vpermq ymm9,ymm5,0xee
vpsubq ymm5,ymm9,ymm5
vmovdqu YMMWORD PTR [rdi+0x960],ymm5
vmovdqu ymm9,YMMWORD PTR [rdi+0xa60]
vpermq ymm9,ymm9,0x44
vmovdqu ymm10,YMMWORD PTR [rdi+0xb60]
vpermq ymm10,ymm10,0x44
vmovdqa ymm8,ymm5
vpblendd ymm8,ymm8,ymm10,0xf0
vpblendd ymm5,ymm5,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu YMMWORD PTR [rdi+0xc80],ymm6
vpermq ymm9,ymm6,0xee
vpsubq ymm6,ymm9,ymm6
vmovdqu YMMWORD PTR [rdi+0x980],ymm6
vmovdqu ymm9,YMMWORD PTR [rdi+0xa80]
vpermq ymm9,ymm9,0x44
vmovdqu ymm10,YMMWORD PTR [rdi+0xb80]
vpermq ymm10,ymm10,0x44
vmovdqa ymm8,ymm6
vpblendd ymm8,ymm8,ymm10,0xf0
vpblendd ymm6,ymm6,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu YMMWORD PTR [rdi+0xca0],ymm7
vpermq ymm9,ymm7,0xee
vpsubq ymm7,ymm9,ymm7
vmovdqu YMMWORD PTR [rdi+0x9a0],ymm7
vmovdqu ymm9,YMMWORD PTR [rdi+0xaa0]
vpermq ymm9,ymm9,0x44
vmovdqu ymm10,YMMWORD PTR [rdi+0xba0]
vpermq ymm10,ymm10,0x44
vmovdqa ymm8,ymm7
vpblendd ymm8,ymm8,ymm10,0xf0
vpblendd ymm7,ymm7,ymm9,0xf0
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vmovdqu ymm8,YMMWORD PTR [rdi+0x1780]
vpermq ymm8,ymm8,0x0
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu ymm8,YMMWORD PTR [rdi+0x1780]
vpermq ymm8,ymm8,0x55
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu ymm8,YMMWORD PTR [rdi+0x1780]
vpermq ymm8,ymm8,0xaa
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu ymm8,YMMWORD PTR [rdi+0x1780]
vpermq ymm8,ymm8,0xff
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu ymm8,YMMWORD PTR [rdi+0x17a0]
vpermq ymm8,ymm8,0x0
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu ymm8,YMMWORD PTR [rdi+0x17a0]
vpermq ymm8,ymm8,0x55
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu ymm8,YMMWORD PTR [rdi+0x17a0]
vpermq ymm8,ymm8,0xaa
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu ymm8,YMMWORD PTR [rdi+0x17a0]
vpermq ymm8,ymm8,0xff
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
vpxor  ymm15,ymm15,ymm15
vmovdqu YMMWORD PTR [rdi+0x9c0],ymm0
vpermq ymm9,ymm0,0x0
vmovdqu ymm8,YMMWORD PTR [rdi+0x3e0]
vpblendd ymm9,ymm9,ymm8,0xc
vmovdqa ymm8,ymm9
vpermq ymm0,ymm0,0x95
vmovdqu ymm9,YMMWORD PTR [rdi+0x8c0]
vpblendd ymm0,ymm0,ymm9,0x3
vmovdqu ymm10,YMMWORD PTR [rdi+0xbc0]
vpermq ymm10,ymm10,0x0
vpblendd ymm0,ymm0,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vmovdqu YMMWORD PTR [rdi+0x9e0],ymm1
vpermq ymm9,ymm1,0x0
vmovdqu ymm8,YMMWORD PTR [rdi+0x400]
vpblendd ymm9,ymm9,ymm8,0xc
vmovdqa ymm8,ymm9
vpermq ymm1,ymm1,0x95
vmovdqu ymm9,YMMWORD PTR [rdi+0x8e0]
vpblendd ymm1,ymm1,ymm9,0x3
vmovdqu ymm10,YMMWORD PTR [rdi+0xbe0]
vpermq ymm10,ymm10,0x0
vpblendd ymm1,ymm1,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vmovdqu YMMWORD PTR [rdi+0xa00],ymm2
vpermq ymm9,ymm2,0x0
vmovdqu ymm8,YMMWORD PTR [rdi+0x420]
vpblendd ymm9,ymm9,ymm8,0xc
vmovdqa ymm8,ymm9
vpermq ymm2,ymm2,0x95
vmovdqu ymm9,YMMWORD PTR [rdi+0x900]
vpblendd ymm2,ymm2,ymm9,0x3
vmovdqu ymm10,YMMWORD PTR [rdi+0xc00]
vpermq ymm10,ymm10,0x0
vpblendd ymm2,ymm2,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vmovdqu YMMWORD PTR [rdi+0xa20],ymm3
vpermq ymm9,ymm3,0x0
vmovdqu ymm8,YMMWORD PTR [rdi+0x440]
vpblendd ymm9,ymm9,ymm8,0xc
vmovdqa ymm8,ymm9
vpermq ymm3,ymm3,0x95
vmovdqu ymm9,YMMWORD PTR [rdi+0x920]
vpblendd ymm3,ymm3,ymm9,0x3
vmovdqu ymm10,YMMWORD PTR [rdi+0xc20]
vpermq ymm10,ymm10,0x0
vpblendd ymm3,ymm3,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vmovdqu YMMWORD PTR [rdi+0xa40],ymm4
vpermq ymm9,ymm4,0x0
vmovdqu ymm8,YMMWORD PTR [rdi+0x460]
vpblendd ymm9,ymm9,ymm8,0xc
vmovdqa ymm8,ymm9
vpermq ymm4,ymm4,0x95
vmovdqu ymm9,YMMWORD PTR [rdi+0x940]
vpblendd ymm4,ymm4,ymm9,0x3
vmovdqu ymm10,YMMWORD PTR [rdi+0xc40]
vpermq ymm10,ymm10,0x0
vpblendd ymm4,ymm4,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vmovdqu YMMWORD PTR [rdi+0xa60],ymm5
vpermq ymm9,ymm5,0x0
vmovdqu ymm8,YMMWORD PTR [rdi+0x480]
vpblendd ymm9,ymm9,ymm8,0xc
vmovdqa ymm8,ymm9
vpermq ymm5,ymm5,0x95
vmovdqu ymm9,YMMWORD PTR [rdi+0x960]
vpblendd ymm5,ymm5,ymm9,0x3
vmovdqu ymm10,YMMWORD PTR [rdi+0xc60]
vpermq ymm10,ymm10,0x0
vpblendd ymm5,ymm5,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vmovdqu YMMWORD PTR [rdi+0xa80],ymm6
vpermq ymm9,ymm6,0x0
vmovdqu ymm8,YMMWORD PTR [rdi+0x4a0]
vpblendd ymm9,ymm9,ymm8,0xc
vmovdqa ymm8,ymm9
vpermq ymm6,ymm6,0x95
vmovdqu ymm9,YMMWORD PTR [rdi+0x980]
vpblendd ymm6,ymm6,ymm9,0x3
vmovdqu ymm10,YMMWORD PTR [rdi+0xc80]
vpermq ymm10,ymm10,0x0
vpblendd ymm6,ymm6,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vmovdqu YMMWORD PTR [rdi+0xaa0],ymm7
vpermq ymm9,ymm7,0x0
vmovdqu ymm8,YMMWORD PTR [rdi+0x4c0]
vpblendd ymm9,ymm9,ymm8,0xc
vmovdqa ymm8,ymm9
vpermq ymm7,ymm7,0x95
vmovdqu ymm9,YMMWORD PTR [rdi+0x9a0]
vpblendd ymm7,ymm7,ymm9,0x3
vmovdqu ymm10,YMMWORD PTR [rdi+0xca0]
vpermq ymm10,ymm10,0x0
vpblendd ymm7,ymm7,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vpermq ymm9,ymm0,0x55
vpermq ymm10,ymm0,0xaa
vpermq ymm8,ymm0,0x0
vpsubq ymm9,ymm9,ymm8
vpsubq ymm9,ymm9,ymm10
vpsubq ymm9,ymm9,ymm10
vpsubq ymm10,ymm10,ymm9
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm0,ymm0,ymm9,0x3
vmovdqu YMMWORD PTR [rdi+0xac0],ymm0
vmovdqu ymm0,YMMWORD PTR [rdi+0x8c0]
vpermq ymm0,ymm0,0x55
vmovdqu ymm9,YMMWORD PTR [rdi+0xbc0]
vpblendd ymm0,ymm0,ymm9,0xc
vmovdqu ymm10,YMMWORD PTR [rdi+0x9c0]
vpermq ymm10,ymm10,0xff
vpblendd ymm0,ymm0,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vpermq ymm9,ymm1,0x55
vpermq ymm10,ymm1,0xaa
vpermq ymm8,ymm1,0x0
vpsubq ymm9,ymm9,ymm8
vpsubq ymm9,ymm9,ymm10
vpsubq ymm9,ymm9,ymm10
vpsubq ymm10,ymm10,ymm9
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm1,ymm1,ymm9,0x3
vmovdqu YMMWORD PTR [rdi+0xae0],ymm1
vmovdqu ymm1,YMMWORD PTR [rdi+0x8e0]
vpermq ymm1,ymm1,0x55
vmovdqu ymm9,YMMWORD PTR [rdi+0xbe0]
vpblendd ymm1,ymm1,ymm9,0xc
vmovdqu ymm10,YMMWORD PTR [rdi+0x9e0]
vpermq ymm10,ymm10,0xff
vpblendd ymm1,ymm1,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vpermq ymm9,ymm2,0x55
vpermq ymm10,ymm2,0xaa
vpermq ymm8,ymm2,0x0
vpsubq ymm9,ymm9,ymm8
vpsubq ymm9,ymm9,ymm10
vpsubq ymm9,ymm9,ymm10
vpsubq ymm10,ymm10,ymm9
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm2,ymm2,ymm9,0x3
vmovdqu YMMWORD PTR [rdi+0xb00],ymm2
vmovdqu ymm2,YMMWORD PTR [rdi+0x900]
vpermq ymm2,ymm2,0x55
vmovdqu ymm9,YMMWORD PTR [rdi+0xc00]
vpblendd ymm2,ymm2,ymm9,0xc
vmovdqu ymm10,YMMWORD PTR [rdi+0xa00]
vpermq ymm10,ymm10,0xff
vpblendd ymm2,ymm2,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vpermq ymm9,ymm3,0x55
vpermq ymm10,ymm3,0xaa
vpermq ymm8,ymm3,0x0
vpsubq ymm9,ymm9,ymm8
vpsubq ymm9,ymm9,ymm10
vpsubq ymm9,ymm9,ymm10
vpsubq ymm10,ymm10,ymm9
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm3,ymm3,ymm9,0x3
vmovdqu YMMWORD PTR [rdi+0xb20],ymm3
vmovdqu ymm3,YMMWORD PTR [rdi+0x920]
vpermq ymm3,ymm3,0x55
vmovdqu ymm9,YMMWORD PTR [rdi+0xc20]
vpblendd ymm3,ymm3,ymm9,0xc
vmovdqu ymm10,YMMWORD PTR [rdi+0xa20]
vpermq ymm10,ymm10,0xff
vpblendd ymm3,ymm3,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vpermq ymm9,ymm4,0x55
vpermq ymm10,ymm4,0xaa
vpermq ymm8,ymm4,0x0
vpsubq ymm9,ymm9,ymm8
vpsubq ymm9,ymm9,ymm10
vpsubq ymm9,ymm9,ymm10
vpsubq ymm10,ymm10,ymm9
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm4,ymm4,ymm9,0x3
vmovdqu YMMWORD PTR [rdi+0xb40],ymm4
vmovdqu ymm4,YMMWORD PTR [rdi+0x940]
vpermq ymm4,ymm4,0x55
vmovdqu ymm9,YMMWORD PTR [rdi+0xc40]
vpblendd ymm4,ymm4,ymm9,0xc
vmovdqu ymm10,YMMWORD PTR [rdi+0xa40]
vpermq ymm10,ymm10,0xff
vpblendd ymm4,ymm4,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vpermq ymm9,ymm5,0x55
vpermq ymm10,ymm5,0xaa
vpermq ymm8,ymm5,0x0
vpsubq ymm9,ymm9,ymm8
vpsubq ymm9,ymm9,ymm10
vpsubq ymm9,ymm9,ymm10
vpsubq ymm10,ymm10,ymm9
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm5,ymm5,ymm9,0x3
vmovdqu YMMWORD PTR [rdi+0xb60],ymm5
vmovdqu ymm5,YMMWORD PTR [rdi+0x960]
vpermq ymm5,ymm5,0x55
vmovdqu ymm9,YMMWORD PTR [rdi+0xc60]
vpblendd ymm5,ymm5,ymm9,0xc
vmovdqu ymm10,YMMWORD PTR [rdi+0xa60]
vpermq ymm10,ymm10,0xff
vpblendd ymm5,ymm5,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vpermq ymm9,ymm6,0x55
vpermq ymm10,ymm6,0xaa
vpermq ymm8,ymm6,0x0
vpsubq ymm9,ymm9,ymm8
vpsubq ymm9,ymm9,ymm10
vpsubq ymm9,ymm9,ymm10
vpsubq ymm10,ymm10,ymm9
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm6,ymm6,ymm9,0x3
vmovdqu YMMWORD PTR [rdi+0xb80],ymm6
vmovdqu ymm6,YMMWORD PTR [rdi+0x980]
vpermq ymm6,ymm6,0x55
vmovdqu ymm9,YMMWORD PTR [rdi+0xc80]
vpblendd ymm6,ymm6,ymm9,0xc
vmovdqu ymm10,YMMWORD PTR [rdi+0xa80]
vpermq ymm10,ymm10,0xff
vpblendd ymm6,ymm6,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vpermq ymm9,ymm7,0x55
vpermq ymm10,ymm7,0xaa
vpermq ymm8,ymm7,0x0
vpsubq ymm9,ymm9,ymm8
vpsubq ymm9,ymm9,ymm10
vpsubq ymm9,ymm9,ymm10
vpsubq ymm10,ymm10,ymm9
vpblendd ymm8,ymm8,ymm10,0x3
vpblendd ymm7,ymm7,ymm9,0x3
vmovdqu YMMWORD PTR [rdi+0xba0],ymm7
vmovdqu ymm7,YMMWORD PTR [rdi+0x9a0]
vpermq ymm7,ymm7,0x55
vmovdqu ymm9,YMMWORD PTR [rdi+0xca0]
vpblendd ymm7,ymm7,ymm9,0xc
vmovdqu ymm10,YMMWORD PTR [rdi+0xaa0]
vpermq ymm10,ymm10,0xff
vpblendd ymm7,ymm7,ymm10,0x30
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpxor  ymm15,ymm15,ymm15
vpermq ymm9,ymm0,0x0
vpsubq ymm9,ymm9,ymm0
vpermq ymm8,ymm0,0xaa
vmovdqu ymm10,YMMWORD PTR [rdi+0xac0]
vpermq ymm0,ymm10,0xff
vpblendd ymm8,ymm8,ymm0,0xc
vpblendd ymm0,ymm0,ymm10,0x3
vpblendd ymm0,ymm0,ymm9,0xc
vmovdqu YMMWORD PTR [rdi+0x3e0],ymm8
vpermq ymm9,ymm1,0x0
vpsubq ymm9,ymm9,ymm1
vpermq ymm8,ymm1,0xaa
vmovdqu ymm10,YMMWORD PTR [rdi+0xae0]
vpermq ymm1,ymm10,0xff
vpblendd ymm8,ymm8,ymm1,0xc
vpblendd ymm1,ymm1,ymm10,0x3
vpblendd ymm1,ymm1,ymm9,0xc
vmovdqu YMMWORD PTR [rdi+0x400],ymm8
vpermq ymm9,ymm2,0x0
vpsubq ymm9,ymm9,ymm2
vpermq ymm8,ymm2,0xaa
vmovdqu ymm10,YMMWORD PTR [rdi+0xb00]
vpermq ymm2,ymm10,0xff
vpblendd ymm8,ymm8,ymm2,0xc
vpblendd ymm2,ymm2,ymm10,0x3
vpblendd ymm2,ymm2,ymm9,0xc
vmovdqu YMMWORD PTR [rdi+0x420],ymm8
vpermq ymm9,ymm3,0x0
vpsubq ymm9,ymm9,ymm3
vpermq ymm8,ymm3,0xaa
vmovdqu ymm10,YMMWORD PTR [rdi+0xb20]
vpermq ymm3,ymm10,0xff
vpblendd ymm8,ymm8,ymm3,0xc
vpblendd ymm3,ymm3,ymm10,0x3
vpblendd ymm3,ymm3,ymm9,0xc
vmovdqu YMMWORD PTR [rdi+0x440],ymm8
vpermq ymm9,ymm4,0x0
vpsubq ymm9,ymm9,ymm4
vpermq ymm8,ymm4,0xaa
vmovdqu ymm10,YMMWORD PTR [rdi+0xb40]
vpermq ymm4,ymm10,0xff
vpblendd ymm8,ymm8,ymm4,0xc
vpblendd ymm4,ymm4,ymm10,0x3
vpblendd ymm4,ymm4,ymm9,0xc
vmovdqu YMMWORD PTR [rdi+0x460],ymm8
vpermq ymm9,ymm5,0x0
vpsubq ymm9,ymm9,ymm5
vpermq ymm8,ymm5,0xaa
vmovdqu ymm10,YMMWORD PTR [rdi+0xb60]
vpermq ymm5,ymm10,0xff
vpblendd ymm8,ymm8,ymm5,0xc
vpblendd ymm5,ymm5,ymm10,0x3
vpblendd ymm5,ymm5,ymm9,0xc
vmovdqu YMMWORD PTR [rdi+0x480],ymm8
vpermq ymm9,ymm6,0x0
vpsubq ymm9,ymm9,ymm6
vpermq ymm8,ymm6,0xaa
vmovdqu ymm10,YMMWORD PTR [rdi+0xb80]
vpermq ymm6,ymm10,0xff
vpblendd ymm8,ymm8,ymm6,0xc
vpblendd ymm6,ymm6,ymm10,0x3
vpblendd ymm6,ymm6,ymm9,0xc
vmovdqu YMMWORD PTR [rdi+0x4a0],ymm8
vpermq ymm9,ymm7,0x0
vpsubq ymm9,ymm9,ymm7
vpermq ymm8,ymm7,0xaa
vmovdqu ymm10,YMMWORD PTR [rdi+0xba0]
vpermq ymm7,ymm10,0xff
vpblendd ymm8,ymm8,ymm7,0xc
vpblendd ymm7,ymm7,ymm10,0x3
vpblendd ymm7,ymm7,ymm9,0xc
vmovdqu YMMWORD PTR [rdi+0x4c0],ymm8
call {vg_p384_mul4n_avx2}
vpaddq ymm0,ymm0,YMMWORD PTR [r10+0x40]
vpaddq ymm1,ymm1,YMMWORD PTR [r10+0x60]
vpaddq ymm2,ymm2,YMMWORD PTR [r10+0x80]
vpaddq ymm3,ymm3,YMMWORD PTR [r10+0x60]
vpaddq ymm4,ymm4,YMMWORD PTR [r10+0x60]
vpaddq ymm5,ymm5,YMMWORD PTR [r10+0x60]
vpaddq ymm6,ymm6,YMMWORD PTR [r10+0x60]
vpaddq ymm7,ymm7,YMMWORD PTR [r10+0x60]
vpsrlq ymm8,ymm7,0x30
vpsllq ymm9,ymm8,0x20
vpaddq ymm0,ymm8,ymm0
vpsubq ymm0,ymm0,ymm9
vpaddq ymm2,ymm8,ymm2
vpaddq ymm2,ymm9,ymm2
vmovdqu ymm15,YMMWORD PTR [r10]
vpand  ymm7,ymm15,ymm7
vpsrlq ymm10,ymm6,0x30
vpaddq ymm7,ymm10,ymm7
vpand  ymm6,ymm15,ymm6
vpsrlq ymm10,ymm5,0x30
vpaddq ymm6,ymm10,ymm6
vpand  ymm5,ymm15,ymm5
vpsrlq ymm10,ymm4,0x30
vpaddq ymm5,ymm10,ymm5
vpand  ymm4,ymm15,ymm4
vpsrlq ymm10,ymm3,0x30
vpaddq ymm4,ymm10,ymm4
vpand  ymm3,ymm15,ymm3
vpsrlq ymm10,ymm2,0x30
vpaddq ymm3,ymm10,ymm3
vpand  ymm2,ymm15,ymm2
vpsrlq ymm10,ymm1,0x30
vpaddq ymm2,ymm10,ymm2
vpand  ymm1,ymm15,ymm1
vpsrlq ymm10,ymm0,0x30
vpaddq ymm1,ymm10,ymm1
vpand  ymm0,ymm15,ymm0
vmovdqu YMMWORD PTR [rdi+0xbc0],ymm0
vmovdqu YMMWORD PTR [rdi+0xbe0],ymm1
vmovdqu YMMWORD PTR [rdi+0xc00],ymm2
vmovdqu YMMWORD PTR [rdi+0xc20],ymm3
vmovdqu YMMWORD PTR [rdi+0xc40],ymm4
vmovdqu YMMWORD PTR [rdi+0xc60],ymm5
vmovdqu YMMWORD PTR [rdi+0xc80],ymm6
vmovdqu YMMWORD PTR [rdi+0xca0],ymm7
vzeroupper
mov    rax,QWORD PTR [rdi+0xbe0]
mov    rcx,QWORD PTR [rdi+0xc20]
mov    rdx,QWORD PTR [rdi+0xc60]
mov    r14,QWORD PTR [rdi+0xca0]
mov    r8,rax
shl    r8,0x30
shr    rax,0x10
mov    r9,rcx
shl    r9,0x10
shr    rcx,0x30
mov    r10,rdx
shl    r10,0x30
or     r10,rcx
shr    rdx,0x10
mov    r11,r14
shl    r11,0x10
shr    r14,0x30
mov    QWORD PTR [rdi+0x2e0],r8
mov    QWORD PTR [rdi+0x2e8],rax
mov    QWORD PTR [rdi+0x2f0],r9
mov    QWORD PTR [rdi+0x2f8],r10
mov    QWORD PTR [rdi+0x300],rdx
mov    QWORD PTR [rdi+0x308],r11
mov    r8,QWORD PTR [rdi+0xbc0]
mov    r9,QWORD PTR [rdi+0xc00]
mov    r10,r9
shl    r9,0x20
shr    r10,0x20
mov    r11,QWORD PTR [rdi+0xc40]
mov    r12,QWORD PTR [rdi+0xc80]
mov    r13,r12
shl    r12,0x20
shr    r13,0x20
add    r8,QWORD PTR [rdi+0x2e0]
adc    r9,QWORD PTR [rdi+0x2e8]
adc    r10,QWORD PTR [rdi+0x2f0]
adc    r11,QWORD PTR [rdi+0x2f8]
adc    r12,QWORD PTR [rdi+0x300]
adc    r13,QWORD PTR [rdi+0x308]
adc    r14,0x0
sub    r8,QWORD PTR [rdi+0x40]
sbb    r9,QWORD PTR [rdi+0x48]
sbb    r10,QWORD PTR [rdi+0x50]
sbb    r11,QWORD PTR [rdi+0x58]
sbb    r12,QWORD PTR [rdi+0x60]
sbb    r13,QWORD PTR [rdi+0x68]
sbb    r14,0x0
sbb    rax,rax
mov    ecx,eax
mov    rdx,rax
shl    rdx,0x20
mov    rbp,rax
shl    rbp,1
add    r8,rcx
adc    r9,rdx
adc    r10,rbp
adc    r11,rax
adc    r12,rax
adc    r13,rax
mov    QWORD PTR [rdi+0x2e0],r8
mov    QWORD PTR [rdi+0x2e8],r9
mov    QWORD PTR [rdi+0x2f0],r10
mov    QWORD PTR [rdi+0x2f8],r11
mov    QWORD PTR [rdi+0x300],r12
mov    QWORD PTR [rdi+0x308],r13
mov    rax,QWORD PTR [rdi+0xbe8]
mov    rcx,QWORD PTR [rdi+0xc28]
mov    rdx,QWORD PTR [rdi+0xc68]
mov    r14,QWORD PTR [rdi+0xca8]
mov    r8,rax
shl    r8,0x30
shr    rax,0x10
mov    r9,rcx
shl    r9,0x10
shr    rcx,0x30
mov    r10,rdx
shl    r10,0x30
or     r10,rcx
shr    rdx,0x10
mov    r11,r14
shl    r11,0x10
shr    r14,0x30
mov    QWORD PTR [rdi+0x310],r8
mov    QWORD PTR [rdi+0x318],rax
mov    QWORD PTR [rdi+0x320],r9
mov    QWORD PTR [rdi+0x328],r10
mov    QWORD PTR [rdi+0x330],rdx
mov    QWORD PTR [rdi+0x338],r11
mov    r8,QWORD PTR [rdi+0xbc8]
mov    r9,QWORD PTR [rdi+0xc08]
mov    r10,r9
shl    r9,0x20
shr    r10,0x20
mov    r11,QWORD PTR [rdi+0xc48]
mov    r12,QWORD PTR [rdi+0xc88]
mov    r13,r12
shl    r12,0x20
shr    r13,0x20
add    r8,QWORD PTR [rdi+0x310]
adc    r9,QWORD PTR [rdi+0x318]
adc    r10,QWORD PTR [rdi+0x320]
adc    r11,QWORD PTR [rdi+0x328]
adc    r12,QWORD PTR [rdi+0x330]
adc    r13,QWORD PTR [rdi+0x338]
adc    r14,0x0
sub    r8,QWORD PTR [rdi+0x40]
sbb    r9,QWORD PTR [rdi+0x48]
sbb    r10,QWORD PTR [rdi+0x50]
sbb    r11,QWORD PTR [rdi+0x58]
sbb    r12,QWORD PTR [rdi+0x60]
sbb    r13,QWORD PTR [rdi+0x68]
sbb    r14,0x0
sbb    rax,rax
mov    ecx,eax
mov    rdx,rax
shl    rdx,0x20
mov    rbp,rax
shl    rbp,1
add    r8,rcx
adc    r9,rdx
adc    r10,rbp
adc    r11,rax
adc    r12,rax
adc    r13,rax
mov    QWORD PTR [rdi+0x310],r8
mov    QWORD PTR [rdi+0x318],r9
mov    QWORD PTR [rdi+0x320],r10
mov    QWORD PTR [rdi+0x328],r11
mov    QWORD PTR [rdi+0x330],r12
mov    QWORD PTR [rdi+0x338],r13
mov    rax,QWORD PTR [rdi+0xbf0]
mov    rcx,QWORD PTR [rdi+0xc30]
mov    rdx,QWORD PTR [rdi+0xc70]
mov    r14,QWORD PTR [rdi+0xcb0]
mov    r8,rax
shl    r8,0x30
shr    rax,0x10
mov    r9,rcx
shl    r9,0x10
shr    rcx,0x30
mov    r10,rdx
shl    r10,0x30
or     r10,rcx
shr    rdx,0x10
mov    r11,r14
shl    r11,0x10
shr    r14,0x30
mov    QWORD PTR [rdi+0x340],r8
mov    QWORD PTR [rdi+0x348],rax
mov    QWORD PTR [rdi+0x350],r9
mov    QWORD PTR [rdi+0x358],r10
mov    QWORD PTR [rdi+0x360],rdx
mov    QWORD PTR [rdi+0x368],r11
mov    r8,QWORD PTR [rdi+0xbd0]
mov    r9,QWORD PTR [rdi+0xc10]
mov    r10,r9
shl    r9,0x20
shr    r10,0x20
mov    r11,QWORD PTR [rdi+0xc50]
mov    r12,QWORD PTR [rdi+0xc90]
mov    r13,r12
shl    r12,0x20
shr    r13,0x20
add    r8,QWORD PTR [rdi+0x340]
adc    r9,QWORD PTR [rdi+0x348]
adc    r10,QWORD PTR [rdi+0x350]
adc    r11,QWORD PTR [rdi+0x358]
adc    r12,QWORD PTR [rdi+0x360]
adc    r13,QWORD PTR [rdi+0x368]
adc    r14,0x0
sub    r8,QWORD PTR [rdi+0x40]
sbb    r9,QWORD PTR [rdi+0x48]
sbb    r10,QWORD PTR [rdi+0x50]
sbb    r11,QWORD PTR [rdi+0x58]
sbb    r12,QWORD PTR [rdi+0x60]
sbb    r13,QWORD PTR [rdi+0x68]
sbb    r14,0x0
sbb    rax,rax
mov    ecx,eax
mov    rdx,rax
shl    rdx,0x20
mov    rbp,rax
shl    rbp,1
add    r8,rcx
adc    r9,rdx
adc    r10,rbp
adc    r11,rax
adc    r12,rax
adc    r13,rax
mov    QWORD PTR [rdi+0x340],r8
mov    QWORD PTR [rdi+0x348],r9
mov    QWORD PTR [rdi+0x350],r10
mov    QWORD PTR [rdi+0x358],r11
mov    QWORD PTR [rdi+0x360],r12
mov    QWORD PTR [rdi+0x368],r13
movabs rax,0xffffffff00000001
mov    QWORD PTR [rdi+0x370],rax
mov    eax,0xffffffff
mov    QWORD PTR [rdi+0x378],rax
mov    eax,0x1
mov    QWORD PTR [rdi+0x380],rax
xor    eax,eax
mov    QWORD PTR [rdi+0x388],rax
mov    QWORD PTR [rdi+0x390],rax
mov    QWORD PTR [rdi+0x398],rax
mov    r12,rsi
mov    esi,0x340
mov    edx,0x340
mov    ecx,0x370
call {vg_p384_mul_mod_p}
mov    rsi,r12
movabs rax,0xacad4d2accd52d33
mov    QWORD PTR [rdi+0x370],rax
movabs rax,0x4d4b4cb34cb4b32a
mov    QWORD PTR [rdi+0x378],rax
movabs rax,0xd3334cd4b5332ccb
mov    QWORD PTR [rdi+0x380],rax
movabs rax,0xaaaaaaaaaaaaaaaa
mov    QWORD PTR [rdi+0x388],rax
mov    QWORD PTR [rdi+0x390],rax
mov    QWORD PTR [rdi+0x398],rax
xor    eax,eax
mov    QWORD PTR [rdi+0x3a0],rax
mov    r8,QWORD PTR [rdi+0x370]
add    r8,QWORD PTR [rdi+0x610]
mov    QWORD PTR [rdi+0x370],r8
mov    r8,QWORD PTR [rdi+0x378]
adc    r8,QWORD PTR [rdi+0x618]
mov    QWORD PTR [rdi+0x378],r8
mov    r8,QWORD PTR [rdi+0x380]
adc    r8,QWORD PTR [rdi+0x620]
mov    QWORD PTR [rdi+0x380],r8
mov    r8,QWORD PTR [rdi+0x388]
adc    r8,QWORD PTR [rdi+0x628]
mov    QWORD PTR [rdi+0x388],r8
mov    r8,QWORD PTR [rdi+0x390]
adc    r8,QWORD PTR [rdi+0x630]
mov    QWORD PTR [rdi+0x390],r8
mov    r8,QWORD PTR [rdi+0x398]
adc    r8,QWORD PTR [rdi+0x638]
mov    QWORD PTR [rdi+0x398],r8
mov    r8,QWORD PTR [rdi+0x3a0]
adc    r8,0x0
mov    QWORD PTR [rdi+0x3a0],r8
mov    rax,QWORD PTR [rdi+0x370]
or     rax,QWORD PTR [rdi+0x378]
or     rax,QWORD PTR [rdi+0x380]
or     rax,QWORD PTR [rdi+0x388]
or     rax,QWORD PTR [rdi+0x390]
or     rax,QWORD PTR [rdi+0x398]
xor    ecx,ecx
sub    rcx,rax
sbb    rcx,rcx
movabs rax,0xbe9b8d5ee13cd1af
mov    QWORD PTR [rdi+0x400],rax
movabs rax,0x5b908b3b9c66bd5e
mov    QWORD PTR [rdi+0x408],rax
movabs rax,0xe5237fa10d8cdfef
mov    QWORD PTR [rdi+0x410],rax
movabs rax,0x597af34135deefc0
mov    QWORD PTR [rdi+0x418],rax
movabs rax,0xb4739d13a3e54850
mov    QWORD PTR [rdi+0x420],rax
movabs rax,0xa1bcaff0b5bcb2c8
mov    QWORD PTR [rdi+0x428],rax
movabs rax,0x1067631179f52033
mov    QWORD PTR [rdi+0x430],rax
movabs rax,0xea3d12834b212e7e
mov    QWORD PTR [rdi+0x438],rax
movabs rax,0x49659dfa51004755
mov    QWORD PTR [rdi+0x440],rax
movabs rax,0x7f06d9b1a4a016c1
mov    QWORD PTR [rdi+0x448],rax
movabs rax,0xf20af09d888b54ff
mov    QWORD PTR [rdi+0x450],rax
movabs rax,0x84bef95647615cec
mov    QWORD PTR [rdi+0x458],rax
movabs rax,0xffffffff00000001
mov    QWORD PTR [rdi+0x460],rax
mov    eax,0xffffffff
mov    QWORD PTR [rdi+0x468],rax
mov    eax,0x1
mov    QWORD PTR [rdi+0x470],rax
xor    eax,eax
mov    QWORD PTR [rdi+0x478],rax
mov    QWORD PTR [rdi+0x480],rax
mov    QWORD PTR [rdi+0x488],rax
mov    rax,QWORD PTR [rdi+0x400]
mov    rdx,QWORD PTR [rdi+0x2e0]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x2e0],rax
mov    rax,QWORD PTR [rdi+0x408]
mov    rdx,QWORD PTR [rdi+0x2e8]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x2e8],rax
mov    rax,QWORD PTR [rdi+0x410]
mov    rdx,QWORD PTR [rdi+0x2f0]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x2f0],rax
mov    rax,QWORD PTR [rdi+0x418]
mov    rdx,QWORD PTR [rdi+0x2f8]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x2f8],rax
mov    rax,QWORD PTR [rdi+0x420]
mov    rdx,QWORD PTR [rdi+0x300]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x300],rax
mov    rax,QWORD PTR [rdi+0x428]
mov    rdx,QWORD PTR [rdi+0x308]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x308],rax
mov    rax,QWORD PTR [rdi+0x430]
mov    rdx,QWORD PTR [rdi+0x310]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x310],rax
mov    rax,QWORD PTR [rdi+0x438]
mov    rdx,QWORD PTR [rdi+0x318]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x318],rax
mov    rax,QWORD PTR [rdi+0x440]
mov    rdx,QWORD PTR [rdi+0x320]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x320],rax
mov    rax,QWORD PTR [rdi+0x448]
mov    rdx,QWORD PTR [rdi+0x328]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x328],rax
mov    rax,QWORD PTR [rdi+0x450]
mov    rdx,QWORD PTR [rdi+0x330]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x330],rax
mov    rax,QWORD PTR [rdi+0x458]
mov    rdx,QWORD PTR [rdi+0x338]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x338],rax
mov    rax,QWORD PTR [rdi+0x460]
mov    rdx,QWORD PTR [rdi+0x340]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x340],rax
mov    rax,QWORD PTR [rdi+0x468]
mov    rdx,QWORD PTR [rdi+0x348]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x348],rax
mov    rax,QWORD PTR [rdi+0x470]
mov    rdx,QWORD PTR [rdi+0x350]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x350],rax
mov    rax,QWORD PTR [rdi+0x478]
mov    rdx,QWORD PTR [rdi+0x358]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x358],rax
mov    rax,QWORD PTR [rdi+0x480]
mov    rdx,QWORD PTR [rdi+0x360]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x360],rax
mov    rax,QWORD PTR [rdi+0x488]
mov    rdx,QWORD PTR [rdi+0x368]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x368],rax
movabs rax,0x6666996a6665a95a
mov    QWORD PTR [rdi+0x370],rax
movabs rax,0x5a9aa59a6a9aa55a
mov    QWORD PTR [rdi+0x378],rax
movabs rax,0x656965a95695a555
mov    QWORD PTR [rdi+0x380],rax
movabs rax,0x5555555555555555
mov    QWORD PTR [rdi+0x388],rax
mov    QWORD PTR [rdi+0x390],rax
mov    QWORD PTR [rdi+0x398],rax
xor    eax,eax
mov    QWORD PTR [rdi+0x3a0],rax
mov    r8,QWORD PTR [rdi+0x370]
add    r8,QWORD PTR [rdi+0x610]
mov    QWORD PTR [rdi+0x370],r8
mov    r8,QWORD PTR [rdi+0x378]
adc    r8,QWORD PTR [rdi+0x618]
mov    QWORD PTR [rdi+0x378],r8
mov    r8,QWORD PTR [rdi+0x380]
adc    r8,QWORD PTR [rdi+0x620]
mov    QWORD PTR [rdi+0x380],r8
mov    r8,QWORD PTR [rdi+0x388]
adc    r8,QWORD PTR [rdi+0x628]
mov    QWORD PTR [rdi+0x388],r8
mov    r8,QWORD PTR [rdi+0x390]
adc    r8,QWORD PTR [rdi+0x630]
mov    QWORD PTR [rdi+0x390],r8
mov    r8,QWORD PTR [rdi+0x398]
adc    r8,QWORD PTR [rdi+0x638]
mov    QWORD PTR [rdi+0x398],r8
mov    r8,QWORD PTR [rdi+0x3a0]
adc    r8,0x0
mov    QWORD PTR [rdi+0x3a0],r8
mov    rax,QWORD PTR [rdi+0x370]
or     rax,QWORD PTR [rdi+0x378]
or     rax,QWORD PTR [rdi+0x380]
or     rax,QWORD PTR [rdi+0x388]
or     rax,QWORD PTR [rdi+0x390]
or     rax,QWORD PTR [rdi+0x398]
xor    ecx,ecx
sub    rcx,rax
sbb    rcx,rcx
movabs rax,0xbe9b8d5ee13cd1af
mov    QWORD PTR [rdi+0x400],rax
movabs rax,0x5b908b3b9c66bd5e
mov    QWORD PTR [rdi+0x408],rax
movabs rax,0xe5237fa10d8cdfef
mov    QWORD PTR [rdi+0x410],rax
movabs rax,0x597af34135deefc0
mov    QWORD PTR [rdi+0x418],rax
movabs rax,0xb4739d13a3e54850
mov    QWORD PTR [rdi+0x420],rax
movabs rax,0xa1bcaff0b5bcb2c8
mov    QWORD PTR [rdi+0x428],rax
movabs rax,0xef989cef860adfcc
mov    QWORD PTR [rdi+0x430],rax
movabs rax,0x15c2ed7bb4ded181
mov    QWORD PTR [rdi+0x438],rax
movabs rax,0xb69a6205aeffb8a9
mov    QWORD PTR [rdi+0x440],rax
movabs rax,0x80f9264e5b5fe93e
mov    QWORD PTR [rdi+0x448],rax
movabs rax,0xdf50f627774ab00
mov    QWORD PTR [rdi+0x450],rax
movabs rax,0x7b4106a9b89ea313
mov    QWORD PTR [rdi+0x458],rax
movabs rax,0xffffffff00000001
mov    QWORD PTR [rdi+0x460],rax
mov    eax,0xffffffff
mov    QWORD PTR [rdi+0x468],rax
mov    eax,0x1
mov    QWORD PTR [rdi+0x470],rax
xor    eax,eax
mov    QWORD PTR [rdi+0x478],rax
mov    QWORD PTR [rdi+0x480],rax
mov    QWORD PTR [rdi+0x488],rax
mov    rax,QWORD PTR [rdi+0x400]
mov    rdx,QWORD PTR [rdi+0x2e0]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x2e0],rax
mov    rax,QWORD PTR [rdi+0x408]
mov    rdx,QWORD PTR [rdi+0x2e8]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x2e8],rax
mov    rax,QWORD PTR [rdi+0x410]
mov    rdx,QWORD PTR [rdi+0x2f0]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x2f0],rax
mov    rax,QWORD PTR [rdi+0x418]
mov    rdx,QWORD PTR [rdi+0x2f8]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x2f8],rax
mov    rax,QWORD PTR [rdi+0x420]
mov    rdx,QWORD PTR [rdi+0x300]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x300],rax
mov    rax,QWORD PTR [rdi+0x428]
mov    rdx,QWORD PTR [rdi+0x308]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x308],rax
mov    rax,QWORD PTR [rdi+0x430]
mov    rdx,QWORD PTR [rdi+0x310]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x310],rax
mov    rax,QWORD PTR [rdi+0x438]
mov    rdx,QWORD PTR [rdi+0x318]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x318],rax
mov    rax,QWORD PTR [rdi+0x440]
mov    rdx,QWORD PTR [rdi+0x320]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x320],rax
mov    rax,QWORD PTR [rdi+0x448]
mov    rdx,QWORD PTR [rdi+0x328]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x328],rax
mov    rax,QWORD PTR [rdi+0x450]
mov    rdx,QWORD PTR [rdi+0x330]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x330],rax
mov    rax,QWORD PTR [rdi+0x458]
mov    rdx,QWORD PTR [rdi+0x338]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x338],rax
mov    rax,QWORD PTR [rdi+0x460]
mov    rdx,QWORD PTR [rdi+0x340]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x340],rax
mov    rax,QWORD PTR [rdi+0x468]
mov    rdx,QWORD PTR [rdi+0x348]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x348],rax
mov    rax,QWORD PTR [rdi+0x470]
mov    rdx,QWORD PTR [rdi+0x350]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x350],rax
mov    rax,QWORD PTR [rdi+0x478]
mov    rdx,QWORD PTR [rdi+0x358]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x358],rax
mov    rax,QWORD PTR [rdi+0x480]
mov    rdx,QWORD PTR [rdi+0x360]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x360],rax
mov    rax,QWORD PTR [rdi+0x488]
mov    rdx,QWORD PTR [rdi+0x368]
xor    rdx,rax
and    rdx,rcx
xor    rax,rdx
mov    QWORD PTR [rdi+0x368],rax
mov    rbx,QWORD PTR [rdi+0x17c0]
mov    rbp,QWORD PTR [rdi+0x17c8]
mov    r12,QWORD PTR [rdi+0x17d0]
mov    r13,QWORD PTR [rdi+0x17d8]
mov    r14,QWORD PTR [rdi+0x17e0]
mov    r15,QWORD PTR [rdi+0x17e8]
ret
