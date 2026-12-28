.p2align 6
.globl hx_ecdh_p521
hx_ecdh_p521:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
dup v25.2d, x30
bl hx_p521_ecdh_start
umov x30, v25.d[0]
bl hx_p521_ecdh_table58
ldr x1, [x0, #2296]
str x1, [x0, #5392]
ldr x1, [x0, #2304]
str x1, [x0, #5400]
ldr x1, [x0, #2312]
str x1, [x0, #5408]
ldr x1, [x0, #2320]
str x1, [x0, #5416]
ldr x1, [x0, #2328]
str x1, [x0, #5424]
ldr x1, [x0, #2336]
str x1, [x0, #5432]
ldr x1, [x0, #2344]
str x1, [x0, #5440]
ldr x1, [x0, #2352]
str x1, [x0, #5448]
ldr x1, [x0, #2360]
str x1, [x0, #5456]
ldr x1, [x0, #136]
str x1, [x0, #5464]
ldr x1, [x0, #144]
str x1, [x0, #5472]
ldr x1, [x0, #152]
str x1, [x0, #5480]
ldr x1, [x0, #160]
str x1, [x0, #5488]
ldr x1, [x0, #168]
str x1, [x0, #5496]
ldr x1, [x0, #176]
str x1, [x0, #5504]
ldr x1, [x0, #184]
str x1, [x0, #5512]
ldr x1, [x0, #192]
str x1, [x0, #5520]
ldr x1, [x0, #200]
str x1, [x0, #5528]
add x0, x0, #2048
add x0, x0, #2048
str x26, [x0, #5328]
str x27, [x0, #5336]
mov v30.d[1], x20
movz x16, #16, lsl #0
mov v26.d[0], x16
bl hx_p521_tback58
ldr x1, [x0, #1872]
str x1, [x0, #5400]
ldr x1, [x0, #1880]
str x1, [x0, #5408]
ldr x1, [x0, #1888]
str x1, [x0, #5416]
ldr x1, [x0, #1896]
str x1, [x0, #5424]
ldr x1, [x0, #1904]
str x1, [x0, #5432]
ldr x1, [x0, #1912]
str x1, [x0, #5440]
ldr x1, [x0, #1920]
str x1, [x0, #5448]
ldr x1, [x0, #1928]
str x1, [x0, #5456]
ldr x1, [x0, #1936]
str x1, [x0, #5464]
ldr x1, [x0, #1944]
str x1, [x0, #5472]
ldr x1, [x0, #1952]
str x1, [x0, #5480]
ldr x1, [x0, #1960]
str x1, [x0, #5488]
ldr x1, [x0, #1968]
str x1, [x0, #5496]
ldr x1, [x0, #1976]
str x1, [x0, #5504]
ldr x1, [x0, #1984]
str x1, [x0, #5512]
ldr x1, [x0, #1992]
str x1, [x0, #5520]
ldr x1, [x0, #2000]
str x1, [x0, #5528]
ldr x1, [x0, #2008]
str x1, [x0, #5536]
ldr x1, [x0, #2088]
str x1, [x0, #5544]
ldr x1, [x0, #2096]
str x1, [x0, #5552]
ldr x1, [x0, #2104]
str x1, [x0, #5560]
ldr x1, [x0, #2112]
str x1, [x0, #5568]
ldr x1, [x0, #2120]
str x1, [x0, #5576]
ldr x1, [x0, #2128]
str x1, [x0, #5584]
ldr x1, [x0, #2136]
str x1, [x0, #5592]
ldr x1, [x0, #2144]
str x1, [x0, #5600]
ldr x1, [x0, #2152]
str x1, [x0, #5608]
ldr x1, [x0, #2160]
str x1, [x0, #5616]
ldr x1, [x0, #2168]
str x1, [x0, #5624]
ldr x1, [x0, #2176]
str x1, [x0, #5632]
ldr x1, [x0, #2184]
str x1, [x0, #5640]
ldr x1, [x0, #2192]
str x1, [x0, #5648]
ldr x1, [x0, #2200]
str x1, [x0, #5656]
ldr x1, [x0, #2208]
str x1, [x0, #5664]
ldr x1, [x0, #2216]
str x1, [x0, #5672]
ldr x1, [x0, #2224]
str x1, [x0, #5680]
ldr x1, [x0, #2304]
str x1, [x0, #5688]
ldr x1, [x0, #2312]
str x1, [x0, #5696]
ldr x1, [x0, #2320]
str x1, [x0, #5704]
ldr x1, [x0, #2328]
str x1, [x0, #5712]
ldr x1, [x0, #2336]
str x1, [x0, #5720]
ldr x1, [x0, #2344]
str x1, [x0, #5728]
ldr x1, [x0, #2352]
str x1, [x0, #5736]
ldr x1, [x0, #2360]
str x1, [x0, #5744]
ldr x1, [x0, #2368]
str x1, [x0, #5752]
ldr x1, [x0, #2376]
str x1, [x0, #5760]
ldr x1, [x0, #2384]
str x1, [x0, #5768]
ldr x1, [x0, #2392]
str x1, [x0, #5776]
ldr x1, [x0, #2400]
str x1, [x0, #5784]
ldr x1, [x0, #2408]
str x1, [x0, #5792]
ldr x1, [x0, #2416]
str x1, [x0, #5800]
ldr x1, [x0, #2424]
str x1, [x0, #5808]
ldr x1, [x0, #2432]
str x1, [x0, #5816]
ldr x1, [x0, #2440]
str x1, [x0, #5824]
ldr x1, [x0, #2520]
str x1, [x0, #5832]
ldr x1, [x0, #2528]
str x1, [x0, #5840]
ldr x1, [x0, #2536]
str x1, [x0, #5848]
ldr x1, [x0, #2544]
str x1, [x0, #5856]
ldr x1, [x0, #2552]
str x1, [x0, #5864]
ldr x1, [x0, #2560]
str x1, [x0, #5872]
ldr x1, [x0, #2568]
str x1, [x0, #5880]
ldr x1, [x0, #2576]
str x1, [x0, #5888]
ldr x1, [x0, #2584]
str x1, [x0, #5896]
ldr x1, [x0, #2592]
str x1, [x0, #5904]
ldr x1, [x0, #2600]
str x1, [x0, #5912]
ldr x1, [x0, #2608]
str x1, [x0, #5920]
ldr x1, [x0, #2616]
str x1, [x0, #5928]
ldr x1, [x0, #2624]
str x1, [x0, #5936]
ldr x1, [x0, #2632]
str x1, [x0, #5944]
ldr x1, [x0, #2640]
str x1, [x0, #5952]
ldr x1, [x0, #2648]
str x1, [x0, #5960]
ldr x1, [x0, #2656]
str x1, [x0, #5968]
ldr x1, [x0, #2736]
str x1, [x0, #5976]
ldr x1, [x0, #2744]
str x1, [x0, #5984]
ldr x1, [x0, #2752]
str x1, [x0, #5992]
ldr x1, [x0, #2760]
str x1, [x0, #6000]
ldr x1, [x0, #2768]
str x1, [x0, #6008]
ldr x1, [x0, #2776]
str x1, [x0, #6016]
ldr x1, [x0, #2784]
str x1, [x0, #6024]
ldr x1, [x0, #2792]
str x1, [x0, #6032]
ldr x1, [x0, #2800]
str x1, [x0, #6040]
ldr x1, [x0, #2808]
str x1, [x0, #6048]
ldr x1, [x0, #2816]
str x1, [x0, #6056]
ldr x1, [x0, #2824]
str x1, [x0, #6064]
ldr x1, [x0, #2832]
str x1, [x0, #6072]
ldr x1, [x0, #2840]
str x1, [x0, #6080]
ldr x1, [x0, #2848]
str x1, [x0, #6088]
ldr x1, [x0, #2856]
str x1, [x0, #6096]
ldr x1, [x0, #2864]
str x1, [x0, #6104]
ldr x1, [x0, #2872]
str x1, [x0, #6112]
ldr x1, [x0, #2952]
str x1, [x0, #6120]
ldr x1, [x0, #2960]
str x1, [x0, #6128]
ldr x1, [x0, #2968]
str x1, [x0, #6136]
ldr x1, [x0, #2976]
str x1, [x0, #6144]
ldr x1, [x0, #2984]
str x1, [x0, #6152]
ldr x1, [x0, #2992]
str x1, [x0, #6160]
ldr x1, [x0, #3000]
str x1, [x0, #6168]
ldr x1, [x0, #3008]
str x1, [x0, #6176]
ldr x1, [x0, #3016]
str x1, [x0, #6184]
ldr x1, [x0, #3024]
str x1, [x0, #6192]
ldr x1, [x0, #3032]
str x1, [x0, #6200]
ldr x1, [x0, #3040]
str x1, [x0, #6208]
ldr x1, [x0, #3048]
str x1, [x0, #6216]
ldr x1, [x0, #3056]
str x1, [x0, #6224]
ldr x1, [x0, #3064]
str x1, [x0, #6232]
ldr x1, [x0, #3072]
str x1, [x0, #6240]
ldr x1, [x0, #3080]
str x1, [x0, #6248]
ldr x1, [x0, #3088]
str x1, [x0, #6256]
ldr x1, [x0, #3168]
str x1, [x0, #6264]
ldr x1, [x0, #3176]
str x1, [x0, #6272]
ldr x1, [x0, #3184]
str x1, [x0, #6280]
ldr x1, [x0, #3192]
str x1, [x0, #6288]
ldr x1, [x0, #3200]
str x1, [x0, #6296]
ldr x1, [x0, #3208]
str x1, [x0, #6304]
ldr x1, [x0, #3216]
str x1, [x0, #6312]
ldr x1, [x0, #3224]
str x1, [x0, #6320]
ldr x1, [x0, #3232]
str x1, [x0, #6328]
ldr x1, [x0, #3240]
str x1, [x0, #6336]
ldr x1, [x0, #3248]
str x1, [x0, #6344]
ldr x1, [x0, #3256]
str x1, [x0, #6352]
ldr x1, [x0, #3264]
str x1, [x0, #6360]
ldr x1, [x0, #3272]
str x1, [x0, #6368]
ldr x1, [x0, #3280]
str x1, [x0, #6376]
ldr x1, [x0, #3288]
str x1, [x0, #6384]
ldr x1, [x0, #3296]
str x1, [x0, #6392]
ldr x1, [x0, #3304]
str x1, [x0, #6400]
ldr x1, [x0, #3384]
str x1, [x0, #6408]
ldr x1, [x0, #3392]
str x1, [x0, #6416]
ldr x1, [x0, #3400]
str x1, [x0, #6424]
ldr x1, [x0, #3408]
str x1, [x0, #6432]
ldr x1, [x0, #3416]
str x1, [x0, #6440]
ldr x1, [x0, #3424]
str x1, [x0, #6448]
ldr x1, [x0, #3432]
str x1, [x0, #6456]
ldr x1, [x0, #3440]
str x1, [x0, #6464]
ldr x1, [x0, #3448]
str x1, [x0, #6472]
ldr x1, [x0, #3456]
str x1, [x0, #6480]
ldr x1, [x0, #3464]
str x1, [x0, #6488]
ldr x1, [x0, #3472]
str x1, [x0, #6496]
ldr x1, [x0, #3480]
str x1, [x0, #6504]
ldr x1, [x0, #3488]
str x1, [x0, #6512]
ldr x1, [x0, #3496]
str x1, [x0, #6520]
ldr x1, [x0, #3504]
str x1, [x0, #6528]
ldr x1, [x0, #3512]
str x1, [x0, #6536]
ldr x1, [x0, #3520]
str x1, [x0, #6544]
ldr x1, [x0, #3600]
str x1, [x0, #6552]
ldr x1, [x0, #3608]
str x1, [x0, #6560]
ldr x1, [x0, #3616]
str x1, [x0, #6568]
ldr x1, [x0, #3624]
str x1, [x0, #6576]
ldr x1, [x0, #3632]
str x1, [x0, #6584]
ldr x1, [x0, #3640]
str x1, [x0, #6592]
ldr x1, [x0, #3648]
str x1, [x0, #6600]
ldr x1, [x0, #3656]
str x1, [x0, #6608]
ldr x1, [x0, #3664]
str x1, [x0, #6616]
ldr x1, [x0, #3672]
str x1, [x0, #6624]
ldr x1, [x0, #3680]
str x1, [x0, #6632]
ldr x1, [x0, #3688]
str x1, [x0, #6640]
ldr x1, [x0, #3696]
str x1, [x0, #6648]
ldr x1, [x0, #3704]
str x1, [x0, #6656]
ldr x1, [x0, #3712]
str x1, [x0, #6664]
ldr x1, [x0, #3720]
str x1, [x0, #6672]
ldr x1, [x0, #3728]
str x1, [x0, #6680]
ldr x1, [x0, #3736]
str x1, [x0, #6688]
ldr x1, [x0, #3816]
str x1, [x0, #6696]
ldr x1, [x0, #3824]
str x1, [x0, #6704]
ldr x1, [x0, #3832]
str x1, [x0, #6712]
ldr x1, [x0, #3840]
str x1, [x0, #6720]
ldr x1, [x0, #3848]
str x1, [x0, #6728]
ldr x1, [x0, #3856]
str x1, [x0, #6736]
ldr x1, [x0, #3864]
str x1, [x0, #6744]
ldr x1, [x0, #3872]
str x1, [x0, #6752]
ldr x1, [x0, #3880]
str x1, [x0, #6760]
ldr x1, [x0, #3888]
str x1, [x0, #6768]
ldr x1, [x0, #3896]
str x1, [x0, #6776]
ldr x1, [x0, #3904]
str x1, [x0, #6784]
ldr x1, [x0, #3912]
str x1, [x0, #6792]
ldr x1, [x0, #3920]
str x1, [x0, #6800]
ldr x1, [x0, #3928]
str x1, [x0, #6808]
ldr x1, [x0, #3936]
str x1, [x0, #6816]
ldr x1, [x0, #3944]
str x1, [x0, #6824]
ldr x1, [x0, #3952]
str x1, [x0, #6832]
ldr x1, [x0, #4032]
str x1, [x0, #6840]
ldr x1, [x0, #4040]
str x1, [x0, #6848]
ldr x1, [x0, #4048]
str x1, [x0, #6856]
ldr x1, [x0, #4056]
str x1, [x0, #6864]
ldr x1, [x0, #4064]
str x1, [x0, #6872]
ldr x1, [x0, #4072]
str x1, [x0, #6880]
ldr x1, [x0, #4080]
str x1, [x0, #6888]
ldr x1, [x0, #4088]
str x1, [x0, #6896]
ldr x1, [x0, #4096]
str x1, [x0, #6904]
ldr x1, [x0, #4104]
str x1, [x0, #6912]
ldr x1, [x0, #4112]
str x1, [x0, #6920]
ldr x1, [x0, #4120]
str x1, [x0, #6928]
ldr x1, [x0, #4128]
str x1, [x0, #6936]
ldr x1, [x0, #4136]
str x1, [x0, #6944]
ldr x1, [x0, #4144]
str x1, [x0, #6952]
ldr x1, [x0, #4152]
str x1, [x0, #6960]
ldr x1, [x0, #4160]
str x1, [x0, #6968]
ldr x1, [x0, #4168]
str x1, [x0, #6976]
ldr x1, [x0, #4248]
str x1, [x0, #6984]
ldr x1, [x0, #4256]
str x1, [x0, #6992]
ldr x1, [x0, #4264]
str x1, [x0, #7000]
ldr x1, [x0, #4272]
str x1, [x0, #7008]
ldr x1, [x0, #4280]
str x1, [x0, #7016]
ldr x1, [x0, #4288]
str x1, [x0, #7024]
ldr x1, [x0, #4296]
str x1, [x0, #7032]
ldr x1, [x0, #4304]
str x1, [x0, #7040]
ldr x1, [x0, #4312]
str x1, [x0, #7048]
ldr x1, [x0, #4320]
str x1, [x0, #7056]
ldr x1, [x0, #4328]
str x1, [x0, #7064]
ldr x1, [x0, #4336]
str x1, [x0, #7072]
ldr x1, [x0, #4344]
str x1, [x0, #7080]
ldr x1, [x0, #4352]
str x1, [x0, #7088]
ldr x1, [x0, #4360]
str x1, [x0, #7096]
ldr x1, [x0, #4368]
str x1, [x0, #7104]
ldr x1, [x0, #4376]
str x1, [x0, #7112]
ldr x1, [x0, #4384]
str x1, [x0, #7120]
ldr x1, [x0, #4464]
str x1, [x0, #7128]
ldr x1, [x0, #4472]
str x1, [x0, #7136]
ldr x1, [x0, #4480]
str x1, [x0, #7144]
ldr x1, [x0, #4488]
str x1, [x0, #7152]
ldr x1, [x0, #4496]
str x1, [x0, #7160]
ldr x1, [x0, #4504]
str x1, [x0, #7168]
ldr x1, [x0, #4512]
str x1, [x0, #7176]
ldr x1, [x0, #4520]
str x1, [x0, #7184]
ldr x1, [x0, #4528]
str x1, [x0, #7192]
ldr x1, [x0, #4536]
str x1, [x0, #7200]
ldr x1, [x0, #4544]
str x1, [x0, #7208]
ldr x1, [x0, #4552]
str x1, [x0, #7216]
ldr x1, [x0, #4560]
str x1, [x0, #7224]
ldr x1, [x0, #4568]
str x1, [x0, #7232]
ldr x1, [x0, #4576]
str x1, [x0, #7240]
ldr x1, [x0, #4584]
str x1, [x0, #7248]
ldr x1, [x0, #4592]
str x1, [x0, #7256]
ldr x1, [x0, #4600]
str x1, [x0, #7264]
ldr x1, [x0, #4680]
str x1, [x0, #7272]
ldr x1, [x0, #4688]
str x1, [x0, #7280]
ldr x1, [x0, #4696]
str x1, [x0, #7288]
ldr x1, [x0, #4704]
str x1, [x0, #7296]
ldr x1, [x0, #4712]
str x1, [x0, #7304]
ldr x1, [x0, #4720]
str x1, [x0, #7312]
ldr x1, [x0, #4728]
str x1, [x0, #7320]
ldr x1, [x0, #4736]
str x1, [x0, #7328]
ldr x1, [x0, #4744]
str x1, [x0, #7336]
ldr x1, [x0, #4752]
str x1, [x0, #7344]
ldr x1, [x0, #4760]
str x1, [x0, #7352]
ldr x1, [x0, #4768]
str x1, [x0, #7360]
ldr x1, [x0, #4776]
str x1, [x0, #7368]
ldr x1, [x0, #4784]
str x1, [x0, #7376]
ldr x1, [x0, #4792]
str x1, [x0, #7384]
ldr x1, [x0, #4800]
str x1, [x0, #7392]
ldr x1, [x0, #4808]
str x1, [x0, #7400]
ldr x1, [x0, #4816]
str x1, [x0, #7408]
ldr x1, [x0, #4896]
str x1, [x0, #7416]
ldr x1, [x0, #4904]
str x1, [x0, #7424]
ldr x1, [x0, #4912]
str x1, [x0, #7432]
ldr x1, [x0, #4920]
str x1, [x0, #7440]
ldr x1, [x0, #4928]
str x1, [x0, #7448]
ldr x1, [x0, #4936]
str x1, [x0, #7456]
ldr x1, [x0, #4944]
str x1, [x0, #7464]
ldr x1, [x0, #4952]
str x1, [x0, #7472]
ldr x1, [x0, #4960]
str x1, [x0, #7480]
ldr x1, [x0, #4968]
str x1, [x0, #7488]
ldr x1, [x0, #4976]
str x1, [x0, #7496]
ldr x1, [x0, #4984]
str x1, [x0, #7504]
ldr x1, [x0, #4992]
str x1, [x0, #7512]
ldr x1, [x0, #5000]
str x1, [x0, #7520]
ldr x1, [x0, #5008]
str x1, [x0, #7528]
ldr x1, [x0, #5016]
str x1, [x0, #7536]
ldr x1, [x0, #5024]
str x1, [x0, #7544]
ldr x1, [x0, #5032]
str x1, [x0, #7552]
ldr x1, [x0, #5112]
str x1, [x0, #7560]
ldr x1, [x0, #5120]
str x1, [x0, #7568]
ldr x1, [x0, #5128]
str x1, [x0, #7576]
ldr x1, [x0, #5136]
str x1, [x0, #7584]
ldr x1, [x0, #5144]
str x1, [x0, #7592]
ldr x1, [x0, #5152]
str x1, [x0, #7600]
ldr x1, [x0, #5160]
str x1, [x0, #7608]
ldr x1, [x0, #5168]
str x1, [x0, #7616]
ldr x1, [x0, #5176]
str x1, [x0, #7624]
ldr x1, [x0, #5184]
str x1, [x0, #7632]
ldr x1, [x0, #5192]
str x1, [x0, #7640]
ldr x1, [x0, #5200]
str x1, [x0, #7648]
ldr x1, [x0, #5208]
str x1, [x0, #7656]
ldr x1, [x0, #5216]
str x1, [x0, #7664]
ldr x1, [x0, #5224]
str x1, [x0, #7672]
ldr x1, [x0, #5232]
str x1, [x0, #7680]
ldr x1, [x0, #5240]
str x1, [x0, #7688]
ldr x1, [x0, #5248]
str x1, [x0, #7696]
ldr x1, [x0, #5400]
str x1, [x0, #2520]
ldr x1, [x0, #5408]
str x1, [x0, #2528]
ldr x1, [x0, #5416]
str x1, [x0, #2536]
ldr x1, [x0, #5424]
str x1, [x0, #2544]
ldr x1, [x0, #5432]
str x1, [x0, #2552]
ldr x1, [x0, #5440]
str x1, [x0, #2560]
ldr x1, [x0, #5448]
str x1, [x0, #2568]
ldr x1, [x0, #5456]
str x1, [x0, #2576]
ldr x1, [x0, #5464]
str x1, [x0, #2584]
ldr x1, [x0, #5472]
str x1, [x0, #2592]
ldr x1, [x0, #5480]
str x1, [x0, #2600]
ldr x1, [x0, #5488]
str x1, [x0, #2608]
ldr x1, [x0, #5496]
str x1, [x0, #2616]
ldr x1, [x0, #5504]
str x1, [x0, #2624]
ldr x1, [x0, #5512]
str x1, [x0, #2632]
ldr x1, [x0, #5520]
str x1, [x0, #2640]
ldr x1, [x0, #5528]
str x1, [x0, #2648]
ldr x1, [x0, #5536]
str x1, [x0, #2656]
ldr x1, [x0, #5544]
str x1, [x0, #2664]
ldr x1, [x0, #5552]
str x1, [x0, #2672]
ldr x1, [x0, #5560]
str x1, [x0, #2680]
ldr x1, [x0, #5568]
str x1, [x0, #2688]
ldr x1, [x0, #5576]
str x1, [x0, #2696]
ldr x1, [x0, #5584]
str x1, [x0, #2704]
ldr x1, [x0, #5592]
str x1, [x0, #2712]
ldr x1, [x0, #5600]
str x1, [x0, #2720]
ldr x1, [x0, #5608]
str x1, [x0, #2728]
ldr x1, [x0, #5616]
str x1, [x0, #2736]
ldr x1, [x0, #5624]
str x1, [x0, #2744]
ldr x1, [x0, #5632]
str x1, [x0, #2752]
ldr x1, [x0, #5640]
str x1, [x0, #2760]
ldr x1, [x0, #5648]
str x1, [x0, #2768]
ldr x1, [x0, #5656]
str x1, [x0, #2776]
ldr x1, [x0, #5664]
str x1, [x0, #2784]
ldr x1, [x0, #5672]
str x1, [x0, #2792]
ldr x1, [x0, #5680]
str x1, [x0, #2800]
ldr x1, [x0, #5688]
str x1, [x0, #2808]
ldr x1, [x0, #5696]
str x1, [x0, #2816]
ldr x1, [x0, #5704]
str x1, [x0, #2824]
ldr x1, [x0, #5712]
str x1, [x0, #2832]
ldr x1, [x0, #5720]
str x1, [x0, #2840]
ldr x1, [x0, #5728]
str x1, [x0, #2848]
ldr x1, [x0, #5736]
str x1, [x0, #2856]
ldr x1, [x0, #5744]
str x1, [x0, #2864]
ldr x1, [x0, #5752]
str x1, [x0, #2872]
ldr x1, [x0, #5760]
str x1, [x0, #2880]
ldr x1, [x0, #5768]
str x1, [x0, #2888]
ldr x1, [x0, #5776]
str x1, [x0, #2896]
ldr x1, [x0, #5784]
str x1, [x0, #2904]
ldr x1, [x0, #5792]
str x1, [x0, #2912]
ldr x1, [x0, #5800]
str x1, [x0, #2920]
ldr x1, [x0, #5808]
str x1, [x0, #2928]
ldr x1, [x0, #5816]
str x1, [x0, #2936]
ldr x1, [x0, #5824]
str x1, [x0, #2944]
ldr x1, [x0, #5832]
str x1, [x0, #2952]
ldr x1, [x0, #5840]
str x1, [x0, #2960]
ldr x1, [x0, #5848]
str x1, [x0, #2968]
ldr x1, [x0, #5856]
str x1, [x0, #2976]
ldr x1, [x0, #5864]
str x1, [x0, #2984]
ldr x1, [x0, #5872]
str x1, [x0, #2992]
ldr x1, [x0, #5880]
str x1, [x0, #3000]
ldr x1, [x0, #5888]
str x1, [x0, #3008]
ldr x1, [x0, #5896]
str x1, [x0, #3016]
ldr x1, [x0, #5904]
str x1, [x0, #3024]
ldr x1, [x0, #5912]
str x1, [x0, #3032]
ldr x1, [x0, #5920]
str x1, [x0, #3040]
ldr x1, [x0, #5928]
str x1, [x0, #3048]
ldr x1, [x0, #5936]
str x1, [x0, #3056]
ldr x1, [x0, #5944]
str x1, [x0, #3064]
ldr x1, [x0, #5952]
str x1, [x0, #3072]
ldr x1, [x0, #5960]
str x1, [x0, #3080]
ldr x1, [x0, #5968]
str x1, [x0, #3088]
ldr x1, [x0, #5976]
str x1, [x0, #3096]
ldr x1, [x0, #5984]
str x1, [x0, #3104]
ldr x1, [x0, #5992]
str x1, [x0, #3112]
ldr x1, [x0, #6000]
str x1, [x0, #3120]
ldr x1, [x0, #6008]
str x1, [x0, #3128]
ldr x1, [x0, #6016]
str x1, [x0, #3136]
ldr x1, [x0, #6024]
str x1, [x0, #3144]
ldr x1, [x0, #6032]
str x1, [x0, #3152]
ldr x1, [x0, #6040]
str x1, [x0, #3160]
ldr x1, [x0, #6048]
str x1, [x0, #3168]
ldr x1, [x0, #6056]
str x1, [x0, #3176]
ldr x1, [x0, #6064]
str x1, [x0, #3184]
ldr x1, [x0, #6072]
str x1, [x0, #3192]
ldr x1, [x0, #6080]
str x1, [x0, #3200]
ldr x1, [x0, #6088]
str x1, [x0, #3208]
ldr x1, [x0, #6096]
str x1, [x0, #3216]
ldr x1, [x0, #6104]
str x1, [x0, #3224]
ldr x1, [x0, #6112]
str x1, [x0, #3232]
ldr x1, [x0, #6120]
str x1, [x0, #3240]
ldr x1, [x0, #6128]
str x1, [x0, #3248]
ldr x1, [x0, #6136]
str x1, [x0, #3256]
ldr x1, [x0, #6144]
str x1, [x0, #3264]
ldr x1, [x0, #6152]
str x1, [x0, #3272]
ldr x1, [x0, #6160]
str x1, [x0, #3280]
ldr x1, [x0, #6168]
str x1, [x0, #3288]
ldr x1, [x0, #6176]
str x1, [x0, #3296]
ldr x1, [x0, #6184]
str x1, [x0, #3304]
ldr x1, [x0, #6192]
str x1, [x0, #3312]
ldr x1, [x0, #6200]
str x1, [x0, #3320]
ldr x1, [x0, #6208]
str x1, [x0, #3328]
ldr x1, [x0, #6216]
str x1, [x0, #3336]
ldr x1, [x0, #6224]
str x1, [x0, #3344]
ldr x1, [x0, #6232]
str x1, [x0, #3352]
ldr x1, [x0, #6240]
str x1, [x0, #3360]
ldr x1, [x0, #6248]
str x1, [x0, #3368]
ldr x1, [x0, #6256]
str x1, [x0, #3376]
ldr x1, [x0, #6264]
str x1, [x0, #3384]
ldr x1, [x0, #6272]
str x1, [x0, #3392]
ldr x1, [x0, #6280]
str x1, [x0, #3400]
ldr x1, [x0, #6288]
str x1, [x0, #3408]
ldr x1, [x0, #6296]
str x1, [x0, #3416]
ldr x1, [x0, #6304]
str x1, [x0, #3424]
ldr x1, [x0, #6312]
str x1, [x0, #3432]
ldr x1, [x0, #6320]
str x1, [x0, #3440]
ldr x1, [x0, #6328]
str x1, [x0, #3448]
ldr x1, [x0, #6336]
str x1, [x0, #3456]
ldr x1, [x0, #6344]
str x1, [x0, #3464]
ldr x1, [x0, #6352]
str x1, [x0, #3472]
ldr x1, [x0, #6360]
str x1, [x0, #3480]
ldr x1, [x0, #6368]
str x1, [x0, #3488]
ldr x1, [x0, #6376]
str x1, [x0, #3496]
ldr x1, [x0, #6384]
str x1, [x0, #3504]
ldr x1, [x0, #6392]
str x1, [x0, #3512]
ldr x1, [x0, #6400]
str x1, [x0, #3520]
ldr x1, [x0, #6408]
str x1, [x0, #3528]
ldr x1, [x0, #6416]
str x1, [x0, #3536]
ldr x1, [x0, #6424]
str x1, [x0, #3544]
ldr x1, [x0, #6432]
str x1, [x0, #3552]
ldr x1, [x0, #6440]
str x1, [x0, #3560]
ldr x1, [x0, #6448]
str x1, [x0, #3568]
ldr x1, [x0, #6456]
str x1, [x0, #3576]
ldr x1, [x0, #6464]
str x1, [x0, #3584]
ldr x1, [x0, #6472]
str x1, [x0, #3592]
ldr x1, [x0, #6480]
str x1, [x0, #3600]
ldr x1, [x0, #6488]
str x1, [x0, #3608]
ldr x1, [x0, #6496]
str x1, [x0, #3616]
ldr x1, [x0, #6504]
str x1, [x0, #3624]
ldr x1, [x0, #6512]
str x1, [x0, #3632]
ldr x1, [x0, #6520]
str x1, [x0, #3640]
ldr x1, [x0, #6528]
str x1, [x0, #3648]
ldr x1, [x0, #6536]
str x1, [x0, #3656]
ldr x1, [x0, #6544]
str x1, [x0, #3664]
ldr x1, [x0, #6552]
str x1, [x0, #3672]
ldr x1, [x0, #6560]
str x1, [x0, #3680]
ldr x1, [x0, #6568]
str x1, [x0, #3688]
ldr x1, [x0, #6576]
str x1, [x0, #3696]
ldr x1, [x0, #6584]
str x1, [x0, #3704]
ldr x1, [x0, #6592]
str x1, [x0, #3712]
ldr x1, [x0, #6600]
str x1, [x0, #3720]
ldr x1, [x0, #6608]
str x1, [x0, #3728]
ldr x1, [x0, #6616]
str x1, [x0, #3736]
ldr x1, [x0, #6624]
str x1, [x0, #3744]
ldr x1, [x0, #6632]
str x1, [x0, #3752]
ldr x1, [x0, #6640]
str x1, [x0, #3760]
ldr x1, [x0, #6648]
str x1, [x0, #3768]
ldr x1, [x0, #6656]
str x1, [x0, #3776]
ldr x1, [x0, #6664]
str x1, [x0, #3784]
ldr x1, [x0, #6672]
str x1, [x0, #3792]
ldr x1, [x0, #6680]
str x1, [x0, #3800]
ldr x1, [x0, #6688]
str x1, [x0, #3808]
ldr x1, [x0, #6696]
str x1, [x0, #3816]
ldr x1, [x0, #6704]
str x1, [x0, #3824]
ldr x1, [x0, #6712]
str x1, [x0, #3832]
ldr x1, [x0, #6720]
str x1, [x0, #3840]
ldr x1, [x0, #6728]
str x1, [x0, #3848]
ldr x1, [x0, #6736]
str x1, [x0, #3856]
ldr x1, [x0, #6744]
str x1, [x0, #3864]
ldr x1, [x0, #6752]
str x1, [x0, #3872]
ldr x1, [x0, #6760]
str x1, [x0, #3880]
ldr x1, [x0, #6768]
str x1, [x0, #3888]
ldr x1, [x0, #6776]
str x1, [x0, #3896]
ldr x1, [x0, #6784]
str x1, [x0, #3904]
ldr x1, [x0, #6792]
str x1, [x0, #3912]
ldr x1, [x0, #6800]
str x1, [x0, #3920]
ldr x1, [x0, #6808]
str x1, [x0, #3928]
ldr x1, [x0, #6816]
str x1, [x0, #3936]
ldr x1, [x0, #6824]
str x1, [x0, #3944]
ldr x1, [x0, #6832]
str x1, [x0, #3952]
ldr x1, [x0, #6840]
str x1, [x0, #3960]
ldr x1, [x0, #6848]
str x1, [x0, #3968]
ldr x1, [x0, #6856]
str x1, [x0, #3976]
ldr x1, [x0, #6864]
str x1, [x0, #3984]
ldr x1, [x0, #6872]
str x1, [x0, #3992]
ldr x1, [x0, #6880]
str x1, [x0, #4000]
ldr x1, [x0, #6888]
str x1, [x0, #4008]
ldr x1, [x0, #6896]
str x1, [x0, #4016]
ldr x1, [x0, #6904]
str x1, [x0, #4024]
ldr x1, [x0, #6912]
str x1, [x0, #4032]
ldr x1, [x0, #6920]
str x1, [x0, #4040]
ldr x1, [x0, #6928]
str x1, [x0, #4048]
ldr x1, [x0, #6936]
str x1, [x0, #4056]
ldr x1, [x0, #6944]
str x1, [x0, #4064]
ldr x1, [x0, #6952]
str x1, [x0, #4072]
ldr x1, [x0, #6960]
str x1, [x0, #4080]
ldr x1, [x0, #6968]
str x1, [x0, #4088]
ldr x1, [x0, #6976]
str x1, [x0, #4096]
ldr x1, [x0, #6984]
str x1, [x0, #4104]
ldr x1, [x0, #6992]
str x1, [x0, #4112]
ldr x1, [x0, #7000]
str x1, [x0, #4120]
ldr x1, [x0, #7008]
str x1, [x0, #4128]
ldr x1, [x0, #7016]
str x1, [x0, #4136]
ldr x1, [x0, #7024]
str x1, [x0, #4144]
ldr x1, [x0, #7032]
str x1, [x0, #4152]
ldr x1, [x0, #7040]
str x1, [x0, #4160]
ldr x1, [x0, #7048]
str x1, [x0, #4168]
ldr x1, [x0, #7056]
str x1, [x0, #4176]
ldr x1, [x0, #7064]
str x1, [x0, #4184]
ldr x1, [x0, #7072]
str x1, [x0, #4192]
ldr x1, [x0, #7080]
str x1, [x0, #4200]
ldr x1, [x0, #7088]
str x1, [x0, #4208]
ldr x1, [x0, #7096]
str x1, [x0, #4216]
ldr x1, [x0, #7104]
str x1, [x0, #4224]
ldr x1, [x0, #7112]
str x1, [x0, #4232]
ldr x1, [x0, #7120]
str x1, [x0, #4240]
ldr x1, [x0, #7128]
str x1, [x0, #4248]
ldr x1, [x0, #7136]
str x1, [x0, #4256]
ldr x1, [x0, #7144]
str x1, [x0, #4264]
ldr x1, [x0, #7152]
str x1, [x0, #4272]
ldr x1, [x0, #7160]
str x1, [x0, #4280]
ldr x1, [x0, #7168]
str x1, [x0, #4288]
ldr x1, [x0, #7176]
str x1, [x0, #4296]
ldr x1, [x0, #7184]
str x1, [x0, #4304]
ldr x1, [x0, #7192]
str x1, [x0, #4312]
ldr x1, [x0, #7200]
str x1, [x0, #4320]
ldr x1, [x0, #7208]
str x1, [x0, #4328]
ldr x1, [x0, #7216]
str x1, [x0, #4336]
ldr x1, [x0, #7224]
str x1, [x0, #4344]
ldr x1, [x0, #7232]
str x1, [x0, #4352]
ldr x1, [x0, #7240]
str x1, [x0, #4360]
ldr x1, [x0, #7248]
str x1, [x0, #4368]
ldr x1, [x0, #7256]
str x1, [x0, #4376]
ldr x1, [x0, #7264]
str x1, [x0, #4384]
ldr x1, [x0, #7272]
str x1, [x0, #4392]
ldr x1, [x0, #7280]
str x1, [x0, #4400]
ldr x1, [x0, #7288]
str x1, [x0, #4408]
ldr x1, [x0, #7296]
str x1, [x0, #4416]
ldr x1, [x0, #7304]
str x1, [x0, #4424]
ldr x1, [x0, #7312]
str x1, [x0, #4432]
ldr x1, [x0, #7320]
str x1, [x0, #4440]
ldr x1, [x0, #7328]
str x1, [x0, #4448]
ldr x1, [x0, #7336]
str x1, [x0, #4456]
ldr x1, [x0, #7344]
str x1, [x0, #4464]
ldr x1, [x0, #7352]
str x1, [x0, #4472]
ldr x1, [x0, #7360]
str x1, [x0, #4480]
ldr x1, [x0, #7368]
str x1, [x0, #4488]
ldr x1, [x0, #7376]
str x1, [x0, #4496]
ldr x1, [x0, #7384]
str x1, [x0, #4504]
ldr x1, [x0, #7392]
str x1, [x0, #4512]
ldr x1, [x0, #7400]
str x1, [x0, #4520]
ldr x1, [x0, #7408]
str x1, [x0, #4528]
ldr x1, [x0, #7416]
str x1, [x0, #4536]
ldr x1, [x0, #7424]
str x1, [x0, #4544]
ldr x1, [x0, #7432]
str x1, [x0, #4552]
ldr x1, [x0, #7440]
str x1, [x0, #4560]
ldr x1, [x0, #7448]
str x1, [x0, #4568]
ldr x1, [x0, #7456]
str x1, [x0, #4576]
ldr x1, [x0, #7464]
str x1, [x0, #4584]
ldr x1, [x0, #7472]
str x1, [x0, #4592]
ldr x1, [x0, #7480]
str x1, [x0, #4600]
ldr x1, [x0, #7488]
str x1, [x0, #4608]
ldr x1, [x0, #7496]
str x1, [x0, #4616]
ldr x1, [x0, #7504]
str x1, [x0, #4624]
ldr x1, [x0, #7512]
str x1, [x0, #4632]
ldr x1, [x0, #7520]
str x1, [x0, #4640]
ldr x1, [x0, #7528]
str x1, [x0, #4648]
ldr x1, [x0, #7536]
str x1, [x0, #4656]
ldr x1, [x0, #7544]
str x1, [x0, #4664]
ldr x1, [x0, #7552]
str x1, [x0, #4672]
ldr x1, [x0, #7560]
str x1, [x0, #4680]
ldr x1, [x0, #7568]
str x1, [x0, #4688]
ldr x1, [x0, #7576]
str x1, [x0, #4696]
ldr x1, [x0, #7584]
str x1, [x0, #4704]
ldr x1, [x0, #7592]
str x1, [x0, #4712]
ldr x1, [x0, #7600]
str x1, [x0, #4720]
ldr x1, [x0, #7608]
str x1, [x0, #4728]
ldr x1, [x0, #7616]
str x1, [x0, #4736]
ldr x1, [x0, #7624]
str x1, [x0, #4744]
ldr x1, [x0, #7632]
str x1, [x0, #4752]
ldr x1, [x0, #7640]
str x1, [x0, #4760]
ldr x1, [x0, #7648]
str x1, [x0, #4768]
ldr x1, [x0, #7656]
str x1, [x0, #4776]
ldr x1, [x0, #7664]
str x1, [x0, #4784]
ldr x1, [x0, #7672]
str x1, [x0, #4792]
ldr x1, [x0, #7680]
str x1, [x0, #4800]
ldr x1, [x0, #7688]
str x1, [x0, #4808]
ldr x1, [x0, #7696]
str x1, [x0, #4816]
add x27, x0, #1296
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1368
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
subs x10, x10, x1
sbcs x11, x11, x2
sbcs x12, x12, x3
sbcs x13, x13, x4
sbcs x14, x14, x5
sbcs x15, x15, x6
sbcs x19, x19, x7
sbcs x20, x20, x8
sbcs x21, x21, x9
movz x17, #1, lsl #0
and x16, x1, x17
subs x16, x16, x17
csel x1, x1, x10, hs
csel x2, x2, x11, hs
csel x3, x3, x12, hs
csel x4, x4, x13, hs
csel x5, x5, x14, hs
csel x6, x6, x15, hs
csel x7, x7, x19, hs
csel x8, x8, x20, hs
csel x9, x9, x21, hs
extr x9, x9, x8, #9
extr x8, x8, x7, #9
extr x7, x7, x6, #9
extr x6, x6, x5, #9
extr x5, x5, x4, #9
extr x4, x4, x3, #9
extr x3, x3, x2, #9
extr x2, x2, x1, #9
lsl x1, x1, #55
add x27, x0, #1080
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
str q30, [x0, #448]
movz x1, #1, lsl #0
movz x2, #0, lsl #0
movn x3, #5, lsl #0
movn x4, #56, lsl #0
movn x5, #57, lsl #0
movn x6, #0, lsl #0
lsr x6, x6, #6
lsr x7, x6, #1
mov v27.d[0], x1
mov v27.d[1], x2
mov v28.d[0], x3
mov v28.d[1], x2
mov v29.d[0], x4
mov v29.d[1], x5
mov v30.d[0], x6
mov v30.d[1], x6
mov v31.d[0], x6
mov v31.d[1], x7
add x26, x0, #1536
movz x1, #4, lsl #0
lsl x2, x1, #58
sub x3, x2, #4
sub x4, x2, #9
movz x5, #9, lsl #0
lsl x5, x5, #57
sub x5, x5, #4
stp x3, x3, [x26, #272]
stp x3, x3, [x26, #288]
stp x3, x5, [x26, #304]
stp x4, x3, [x26, #320]
stp x3, x3, [x26, #336]
movz x1, #14, lsl #0
lsl x2, x1, #58
sub x3, x2, #14
sub x4, x2, #29
movz x5, #29, lsl #0
lsl x5, x5, #57
sub x5, x5, #14
stp x3, x3, [x26, #352]
stp x3, x3, [x26, #368]
stp x3, x5, [x26, #384]
stp x4, x3, [x26, #400]
stp x3, x3, [x26, #416]
movz x1, #22, lsl #0
lsl x2, x1, #58
sub x3, x2, #22
sub x4, x2, #45
movz x5, #45, lsl #0
lsl x5, x5, #57
sub x5, x5, #22
stp x3, x3, [x26, #432]
stp x3, x3, [x26, #448]
stp x3, x5, [x26, #464]
stp x4, x3, [x26, #480]
stp x3, x3, [x26, #496]
add x27, x0, #2520
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #936
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #2592
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1008
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
movz x16, #104, lsl #0
str x16, [x0, #464]
add x16, x0, #936
ldp q0, q1, [x16, #0]
ldp q2, q3, [x16, #32]
ldr q4, [x16, #64]
ext v5.16b, v0.16b, v1.16b, #8
ext v6.16b, v3.16b, v4.16b, #8
ext v7.16b, v1.16b, v1.16b, #8
zip1 v16.2d, v0.2d, v7.2d
zip1 v17.2d, v16.2d, v5.2d
ext v18.16b, v16.16b, v2.16b, #8
zip1 v19.2d, v3.2d, v6.2d
zip2 v20.2d, v6.2d, v5.2d
ext v21.16b, v2.16b, v2.16b, #8
ushl v22.2d, v20.2d, v29.2d
and v23.16b, v5.16b, v30.16b
usra v23.2d, v17.2d, #58
and v24.16b, v2.16b, v30.16b
usra v24.2d, v18.2d, #58
and v25.16b, v6.16b, v31.16b
usra v25.2d, v19.2d, #58
and v26.16b, v16.16b, v30.16b
add v1.2d, v26.2d, v22.2d
and v0.16b, v3.16b, v30.16b
usra v0.2d, v21.2d, #58
shl v7.2d, v23.2d, #3
shl v20.2d, v24.2d, #3
shl v5.2d, v25.2d, #3
shl v17.2d, v1.2d, #3
shl v2.2d, v0.2d, #3
str q7, [x0, #2256]
str q20, [x0, #2272]
str q5, [x0, #2288]
str q17, [x0, #2304]
str q2, [x0, #2320]
ldp q18, q6, [x16, #80]
ldp q19, q16, [x16, #112]
ext v26.16b, v4.16b, v6.16b, #8
ext v22.16b, v6.16b, v19.16b, #8
ext v3.16b, v19.16b, v19.16b, #8
zip1 v21.2d, v26.2d, v18.2d
ext v23.16b, v26.16b, v22.16b, #8
zip1 v24.2d, v3.2d, v16.2d
zip2 v25.2d, v16.2d, v18.2d
ext v1.16b, v22.16b, v22.16b, #8
ushl v0.2d, v25.2d, v29.2d
and v7.16b, v18.16b, v30.16b
usra v7.2d, v21.2d, #58
and v20.16b, v22.16b, v30.16b
usra v20.2d, v23.2d, #58
and v5.16b, v16.16b, v31.16b
usra v5.2d, v24.2d, #58
and v17.16b, v26.16b, v30.16b
add v2.2d, v17.2d, v0.2d
and v4.16b, v3.16b, v30.16b
usra v4.2d, v1.2d, #58
shl v6.2d, v7.2d, #3
shl v19.2d, v20.2d, #3
shl v25.2d, v5.2d, #3
shl v18.2d, v2.2d, #3
shl v21.2d, v4.2d, #3
stp q6, q19, [x0, #288]
stp q25, q18, [x0, #320]
str q21, [x0, #352]
ldr q0, [x0, #2256]
ldr q1, [x0, #2272]
ldr q2, [x0, #2288]
ldr q3, [x0, #2304]
ldr q4, [x0, #2320]
str q0, [x0, #1152]
str q1, [x0, #1168]
str q2, [x0, #1184]
str q3, [x0, #1200]
str q4, [x0, #1216]
ldr q0, [x0, #288]
ushr v1.2d, v0.2d, #3
ldr q2, [x0, #304]
ushr v3.2d, v2.2d, #3
ldr q4, [x0, #320]
ushr v5.2d, v4.2d, #3
ldr q6, [x0, #336]
ushr v7.2d, v6.2d, #3
ldr q16, [x0, #352]
ushr v17.2d, v16.2d, #3
shl v18.2d, v1.2d, #1
shl v19.2d, v3.2d, #1
shl v20.2d, v5.2d, #1
shl v21.2d, v7.2d, #1
shl v22.2d, v17.2d, #1
zip1 v23.2d, v21.2d, v18.2d
ext v24.16b, v21.16b, v19.16b, #8
zip1 v25.2d, v22.2d, v20.2d
zip2 v26.2d, v20.2d, v18.2d
ext v0.16b, v19.16b, v19.16b, #8
ushl v2.2d, v26.2d, v29.2d
and v4.16b, v18.16b, v30.16b
usra v4.2d, v23.2d, #58
and v6.16b, v19.16b, v30.16b
usra v6.2d, v24.2d, #58
and v16.16b, v20.16b, v31.16b
usra v16.2d, v25.2d, #58
and v1.16b, v21.16b, v30.16b
add v3.2d, v1.2d, v2.2d
and v5.16b, v22.16b, v30.16b
usra v5.2d, v0.2d, #58
shl v7.2d, v4.2d, #3
shl v17.2d, v6.2d, #3
shl v26.2d, v16.2d, #3
shl v18.2d, v3.2d, #3
shl v23.2d, v5.2d, #3
stp q7, q17, [x0, #368]
stp q26, q18, [x0, #400]
str q23, [x0, #432]
movi v0.2d, #0
str q0, [x0, #80]
str q0, [x0, #96]
str q0, [x0, #112]
str q0, [x0, #128]
str q0, [x0, #144]
str q0, [x0, #1360]
str q0, [x0, #1376]
str q0, [x0, #1392]
str q0, [x0, #1408]
str q0, [x0, #1424]
str q0, [x0, #1440]
str q0, [x0, #1456]
str q0, [x0, #1472]
str q0, [x0, #1488]
str q0, [x0, #1504]
str q0, [x0, #1520]
str q0, [x0, #1536]
str q0, [x0, #1552]
movz x16, #8, lsl #0
str x16, [x0, #128]
str x16, [x0, #1408]
str x16, [x0, #1536]
str x16, [x0, #1544]
str x16, [x0, #1560]
bl hx_p521_start58
20:
add x24, x0, #512
add x25, x0, #1024
add x26, x0, #1536
bl hx_p521_double58
bl hx_p521_double58
bl hx_p521_double58
bl hx_p521_double58
bl hx_p521_double58
bl hx_p521_ecdh_digit58
bl hx_p521_add58
ldr x16, [x0, #464]
sub x16, x16, #1
str x16, [x0, #464]
cbnz x16, 20b
ldr q30, [x0, #448]
ldr x16, [x0, #1200]
lsr x16, x16, #3
str x16, [x0, #288]
ldr x16, [x0, #1152]
lsr x16, x16, #3
str x16, [x0, #296]
ldr x16, [x0, #1160]
lsr x16, x16, #3
str x16, [x0, #304]
ldr x16, [x0, #1208]
lsr x16, x16, #3
str x16, [x0, #312]
ldr x16, [x0, #1168]
lsr x16, x16, #3
str x16, [x0, #320]
ldr x16, [x0, #1176]
lsr x16, x16, #3
str x16, [x0, #328]
ldr x16, [x0, #1216]
lsr x16, x16, #3
str x16, [x0, #336]
ldr x16, [x0, #1184]
lsr x16, x16, #3
str x16, [x0, #344]
ldr x16, [x0, #1192]
lsr x16, x16, #3
str x16, [x0, #352]
ldr x16, [x0, #1408]
lsr x16, x16, #3
str x16, [x0, #432]
ldr x16, [x0, #1360]
lsr x16, x16, #3
str x16, [x0, #440]
ldr x16, [x0, #1368]
lsr x16, x16, #3
str x16, [x0, #448]
ldr x16, [x0, #1416]
lsr x16, x16, #3
str x16, [x0, #456]
ldr x16, [x0, #1376]
lsr x16, x16, #3
str x16, [x0, #464]
ldr x16, [x0, #1384]
lsr x16, x16, #3
str x16, [x0, #472]
ldr x16, [x0, #1424]
lsr x16, x16, #3
str x16, [x0, #480]
ldr x16, [x0, #1392]
lsr x16, x16, #3
str x16, [x0, #488]
ldr x16, [x0, #1400]
lsr x16, x16, #3
str x16, [x0, #496]
movz x16, #0, lsl #0
movz x17, #1, lsl #0
str x17, [x0, #360]
str x16, [x0, #368]
str x16, [x0, #376]
str x16, [x0, #384]
str x16, [x0, #392]
str x16, [x0, #400]
str x16, [x0, #408]
str x16, [x0, #416]
str x16, [x0, #424]
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #1
add x1, x1, x16
lsl x16, x2, #1
add x2, x2, x16
lsl x16, x3, #1
add x3, x3, x16
lsl x16, x4, #1
add x4, x4, x16
lsl x16, x5, #1
add x5, x5, x16
lsl x16, x6, #1
add x6, x6, x16
lsl x16, x7, #1
add x7, x7, x16
lsl x16, x8, #1
add x8, x8, x16
lsl x16, x9, #1
add x9, x9, x16
add x27, x0, #504
bl hx_p521_sqr58
add x27, x0, #360
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #1
add x1, x1, x16
lsl x16, x2, #1
add x2, x2, x16
lsl x16, x3, #1
add x3, x3, x16
lsl x16, x4, #1
add x4, x4, x16
lsl x16, x5, #1
add x5, x5, x16
lsl x16, x6, #1
add x6, x6, x16
lsl x16, x7, #1
add x7, x7, x16
lsl x16, x8, #1
add x8, x8, x16
lsl x16, x9, #1
add x9, x9, x16
add x27, x0, #288
bl hx_p521_mul58
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1152
lsl x16, x1, #55
str x16, [x27, #0]
lsr x16, x1, #9
str x16, [x27, #8]
lsl x16, x3, #43
str x16, [x27, #16]
lsr x16, x3, #21
str x16, [x27, #24]
lsl x16, x5, #31
str x16, [x27, #32]
lsr x16, x5, #33
str x16, [x27, #40]
lsl x16, x7, #19
str x16, [x27, #48]
lsr x16, x7, #45
str x16, [x27, #56]
lsl x16, x9, #62
lsr x16, x16, #55
str x16, [x27, #64]
lsr x16, x9, #2
str x16, [x27, #72]
lsl x16, x2, #49
str x16, [x27, #80]
lsr x16, x2, #15
str x16, [x27, #88]
lsl x16, x4, #37
str x16, [x27, #96]
lsr x16, x4, #27
str x16, [x27, #104]
lsl x16, x6, #25
str x16, [x27, #112]
lsr x16, x6, #39
str x16, [x27, #120]
lsl x16, x8, #13
str x16, [x27, #128]
lsr x16, x8, #51
str x16, [x27, #136]
add x27, x0, #504
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1296
lsl x16, x1, #55
str x16, [x27, #0]
lsr x16, x1, #9
str x16, [x27, #8]
lsl x16, x3, #43
str x16, [x27, #16]
lsr x16, x3, #21
str x16, [x27, #24]
lsl x16, x5, #31
str x16, [x27, #32]
lsr x16, x5, #33
str x16, [x27, #40]
lsl x16, x7, #19
str x16, [x27, #48]
lsr x16, x7, #45
str x16, [x27, #56]
lsl x16, x9, #62
lsr x16, x16, #55
str x16, [x27, #64]
lsr x16, x9, #2
str x16, [x27, #72]
lsl x16, x2, #49
str x16, [x27, #80]
lsr x16, x2, #15
str x16, [x27, #88]
lsl x16, x4, #37
str x16, [x27, #96]
lsr x16, x4, #27
str x16, [x27, #104]
lsl x16, x6, #25
str x16, [x27, #112]
lsr x16, x6, #39
str x16, [x27, #120]
lsl x16, x8, #13
str x16, [x27, #128]
lsr x16, x8, #51
str x16, [x27, #136]
umov x20, v30.d[1]
ldr x26, [x0, #5328]
ldr x27, [x0, #5336]
sub x0, x0, #2048
sub x0, x0, #2048
ldr x8, [x0, #5248]
ldr x9, [x0, #5256]
ldr x10, [x0, #5264]
ldr x11, [x0, #5272]
ldr x12, [x0, #5280]
ldr x13, [x0, #5288]
ldr x14, [x0, #5296]
ldr x15, [x0, #5304]
ldr x21, [x0, #5312]
movz x7, #0, lsl #0
ldr x2, [x0, #5320]
adds x8, x8, x2
ldr x2, [x0, #5328]
adcs x9, x9, x2
ldr x2, [x0, #5336]
adcs x10, x10, x2
ldr x2, [x0, #5344]
adcs x11, x11, x2
ldr x2, [x0, #5352]
adcs x12, x12, x2
ldr x2, [x0, #5360]
adcs x13, x13, x2
ldr x2, [x0, #5368]
adcs x14, x14, x2
ldr x2, [x0, #5376]
adcs x15, x15, x2
ldr x2, [x0, #5384]
adcs x21, x21, x2
movz x2, #1, lsl #0
subs x1, x7, x2
movz x2, #511, lsl #0
subs x8, x8, x1
sbcs x9, x9, x1
sbcs x10, x10, x1
sbcs x11, x11, x1
sbcs x12, x12, x1
sbcs x13, x13, x1
sbcs x14, x14, x1
sbcs x15, x15, x1
sbcs x21, x21, x2
sbcs x1, x7, x7
and x2, x1, x2
adds x8, x8, x1
adcs x9, x9, x1
adcs x10, x10, x1
adcs x11, x11, x1
adcs x12, x12, x1
adcs x13, x13, x1
adcs x14, x14, x1
adcs x15, x15, x1
adcs x21, x21, x2
str x8, [x0, #1072]
str x9, [x0, #1080]
str x10, [x0, #1088]
str x11, [x0, #1096]
str x12, [x0, #1104]
str x13, [x0, #1112]
str x14, [x0, #1120]
str x15, [x0, #1128]
str x21, [x0, #1136]
ldr x8, [x0, #5392]
ldr x9, [x0, #5400]
ldr x10, [x0, #5408]
ldr x11, [x0, #5416]
ldr x12, [x0, #5424]
ldr x13, [x0, #5432]
ldr x14, [x0, #5440]
ldr x15, [x0, #5448]
ldr x21, [x0, #5456]
movz x7, #0, lsl #0
ldr x2, [x0, #5464]
adds x8, x8, x2
ldr x2, [x0, #5472]
adcs x9, x9, x2
ldr x2, [x0, #5480]
adcs x10, x10, x2
ldr x2, [x0, #5488]
adcs x11, x11, x2
ldr x2, [x0, #5496]
adcs x12, x12, x2
ldr x2, [x0, #5504]
adcs x13, x13, x2
ldr x2, [x0, #5512]
adcs x14, x14, x2
ldr x2, [x0, #5520]
adcs x15, x15, x2
ldr x2, [x0, #5528]
adcs x21, x21, x2
movz x2, #1, lsl #0
subs x1, x7, x2
movz x2, #511, lsl #0
subs x8, x8, x1
sbcs x9, x9, x1
sbcs x10, x10, x1
sbcs x11, x11, x1
sbcs x12, x12, x1
sbcs x13, x13, x1
sbcs x14, x14, x1
sbcs x15, x15, x1
sbcs x21, x21, x2
sbcs x1, x7, x7
and x2, x1, x2
adds x8, x8, x1
adcs x9, x9, x1
adcs x10, x10, x1
adcs x11, x11, x1
adcs x12, x12, x1
adcs x13, x13, x1
adcs x14, x14, x1
adcs x15, x15, x1
adcs x21, x21, x2
str x8, [x0, #1216]
str x9, [x0, #1224]
str x10, [x0, #1232]
str x11, [x0, #1240]
str x12, [x0, #1248]
str x13, [x0, #1256]
str x14, [x0, #1264]
str x15, [x0, #1272]
str x21, [x0, #1280]
dup v25.2d, x30
bl hx_p521_ecdh_finish
umov x30, v25.d[0]
add x9, x30, #0
bl hx_clear_regs
add x30, x9, #0
add w0, w0, #0
ldp x29, x30, [sp], #16
ret
.p2align 6
.globl hx_p521_ecdh_start
hx_p521_ecdh_start:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
dup v21.2d, x30
umov x30, v25.d[0]
add x4, x3, #0
add x6, x2, #0
add x3, x1, #0
add x2, x2, #1
stp x19, x20, [x4, #0]
stp x21, x22, [x4, #16]
stp x23, x24, [x4, #32]
stp x25, x30, [x4, #48]
add x20, x0, #0
add x0, x4, #0
bl hx_p521_setup
ldr x30, [x0, #56]
movz x19, #72, lsl #0
movz x5, #1, lsl #0
20:
sub x19, x19, #1
add x16, x0, x19
ldrb w1, [x16, #2296]
lsl x17, x19, #3
add x17, x0, x17
and x2, x1, x5
strb w2, [x17, #3304]
lsr x2, x1, #1
and x2, x2, x5
strb w2, [x17, #3305]
lsr x2, x1, #2
and x2, x2, x5
strb w2, [x17, #3306]
lsr x2, x1, #3
and x2, x2, x5
strb w2, [x17, #3307]
lsr x2, x1, #4
and x2, x2, x5
strb w2, [x17, #3308]
lsr x2, x1, #5
and x2, x2, x5
strb w2, [x17, #3309]
lsr x2, x1, #6
and x2, x2, x5
strb w2, [x17, #3310]
lsr x2, x1, #7
and x2, x2, x5
strb w2, [x17, #3311]
cbnz x19, 20b
str xzr, [x0, #2872]
movz x1, #16384, lsl #32
str x1, [x0, #2880]
str xzr, [x0, #2888]
str xzr, [x0, #2896]
str xzr, [x0, #2904]
str xzr, [x0, #2912]
str xzr, [x0, #2920]
str xzr, [x0, #2928]
str xzr, [x0, #2936]
movz x1, #25479, lsl #0
movk x1, #44632, lsl #16
movk x1, #25935, lsl #32
movk x1, #32788, lsl #48
str x1, [x0, #2944]
movz x1, #43039, lsl #0
movk x1, #59957, lsl #16
movk x1, #41615, lsl #32
movk x1, #30967, lsl #48
str x1, [x0, #2952]
movz x1, #38426, lsl #0
movk x1, #50206, lsl #16
movk x1, #47599, lsl #32
movk x1, #33690, lsl #48
str x1, [x0, #2960]
movz x1, #55519, lsl #0
movk x1, #24221, lsl #16
movk x1, #10592, lsl #32
movk x1, #48523, lsl #48
str x1, [x0, #2968]
movz x1, #16201, lsl #0
movk x1, #43254, lsl #16
movk x1, #3228, lsl #32
movk x1, #61611, lsl #48
str x1, [x0, #2976]
movz x1, #30852, lsl #0
movk x1, #51399, lsl #16
movk x1, #23108, lsl #32
movk x1, #63964, lsl #48
str x1, [x0, #2984]
movz x1, #55690, lsl #0
movk x1, #11724, lsl #16
movk x1, #27961, lsl #32
movk x1, #30545, lsl #48
str x1, [x0, #2992]
movz x1, #17056, lsl #0
movk x1, #53339, lsl #16
movk x1, #19728, lsl #32
movk x1, #4041, lsl #48
str x1, [x0, #3000]
movz x1, #77, lsl #0
str x1, [x0, #3008]
add x2, x6, #67
add x17, x2, #58
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2656]
add x17, x2, #50
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2664]
add x17, x2, #42
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2672]
add x17, x2, #34
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2680]
add x17, x2, #26
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2688]
add x17, x2, #18
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2696]
add x17, x2, #10
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2704]
add x17, x2, #2
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2712]
ldr x5, [x2, #0]
rev x5, x5
lsr x5, x5, #48
str x5, [x0, #2720]
movz x7, #0, lsl #0
ldrb w1, [x6, #0]
movz x5, #4, lsl #0
eor x1, x1, x5
movz x5, #1, lsl #0
subs x16, x1, x5
sbc x2, x7, x7
ldr x1, [x0, #3232]
and x1, x1, x2
str x1, [x0, #3232]
mov v28.d[0], x30
bl hx_p521_check_point
umov x30, v28.d[0]
dup v25.2d, x30
umov x30, v21.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.globl hx_p521_setup
hx_p521_setup:
add x17, x3, #58
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2296]
add x17, x3, #50
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2304]
add x17, x3, #42
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2312]
add x17, x3, #34
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2320]
add x17, x3, #26
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2328]
add x17, x3, #18
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2336]
add x17, x3, #10
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2344]
add x17, x3, #2
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2352]
ldr x5, [x3, #0]
rev x5, x5
lsr x5, x5, #48
str x5, [x0, #2360]
add x17, x1, #58
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2368]
add x17, x1, #50
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2376]
add x17, x1, #42
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2384]
add x17, x1, #34
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2392]
add x17, x1, #26
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2400]
add x17, x1, #18
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2408]
add x17, x1, #10
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2416]
add x17, x1, #2
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2424]
ldr x5, [x1, #0]
rev x5, x5
lsr x5, x5, #48
str x5, [x0, #2432]
add x17, x2, #58
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2440]
add x17, x2, #50
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2448]
add x17, x2, #42
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2456]
add x17, x2, #34
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2464]
add x17, x2, #26
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2472]
add x17, x2, #18
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2480]
add x17, x2, #10
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2488]
add x17, x2, #2
ldr x5, [x17, #0]
rev x5, x5
str x5, [x0, #2496]
ldr x5, [x2, #0]
rev x5, x5
lsr x5, x5, #48
str x5, [x0, #2504]
movn x1, #0, lsl #48
str x1, [x0, #64]
str x1, [x0, #72]
str x1, [x0, #80]
str x1, [x0, #88]
str x1, [x0, #96]
str x1, [x0, #104]
str x1, [x0, #112]
str x1, [x0, #120]
str x1, [x0, #176]
str x1, [x0, #184]
str x1, [x0, #192]
str x1, [x0, #504]
str x1, [x0, #512]
str x1, [x0, #520]
str x1, [x0, #528]
str x1, [x0, #536]
str x1, [x0, #544]
str x1, [x0, #552]
movz x1, #511, lsl #0
str x1, [x0, #128]
str x1, [x0, #200]
str x1, [x0, #560]
movz x1, #25609, lsl #0
movk x1, #37176, lsl #16
movk x1, #46878, lsl #32
movk x1, #47983, lsl #48
str x1, [x0, #136]
movz x1, #18350, lsl #0
movk x1, #35228, lsl #16
movk x1, #51640, lsl #32
movk x1, #15285, lsl #48
str x1, [x0, #144]
movz x1, #42448, lsl #0
movk x1, #63241, lsl #16
movk x1, #328, lsl #32
movk x1, #32716, lsl #48
str x1, [x0, #152]
movz x1, #38507, lsl #0
movk x1, #48943, lsl #16
movk x1, #34691, lsl #32
movk x1, #20870, lsl #48
str x1, [x0, #160]
movn x1, #5, lsl #0
str x1, [x0, #168]
movz x1, #0, lsl #48
str x1, [x0, #280]
str x1, [x0, #288]
str x1, [x0, #296]
str x1, [x0, #304]
str x1, [x0, #312]
str x1, [x0, #320]
str x1, [x0, #328]
str x1, [x0, #336]
str x1, [x0, #344]
str x1, [x0, #360]
str x1, [x0, #368]
str x1, [x0, #376]
str x1, [x0, #384]
str x1, [x0, #392]
str x1, [x0, #400]
str x1, [x0, #408]
str x1, [x0, #416]
str x1, [x0, #432]
str x1, [x0, #440]
str x1, [x0, #448]
str x1, [x0, #456]
str x1, [x0, #464]
str x1, [x0, #472]
str x1, [x0, #480]
str x1, [x0, #488]
str x1, [x0, #896]
str x1, [x0, #904]
str x1, [x0, #912]
str x1, [x0, #920]
str x1, [x0, #1072]
str x1, [x0, #1080]
str x1, [x0, #1088]
str x1, [x0, #1096]
str x1, [x0, #1104]
str x1, [x0, #1112]
str x1, [x0, #1120]
str x1, [x0, #1128]
str x1, [x0, #1136]
str x1, [x0, #1152]
str x1, [x0, #1160]
str x1, [x0, #1168]
str x1, [x0, #1176]
str x1, [x0, #1184]
str x1, [x0, #1192]
str x1, [x0, #1200]
str x1, [x0, #1208]
str x1, [x0, #1216]
str x1, [x0, #1224]
str x1, [x0, #1232]
str x1, [x0, #1240]
str x1, [x0, #1248]
str x1, [x0, #1256]
str x1, [x0, #1264]
str x1, [x0, #1272]
str x1, [x0, #1280]
movz x1, #1, lsl #0
str x1, [x0, #352]
movz x1, #128, lsl #48
str x1, [x0, #424]
str x1, [x0, #1144]
movn x1, #384, lsl #48
str x1, [x0, #496]
movz x1, #25479, lsl #0
movk x1, #44632, lsl #16
movk x1, #25935, lsl #32
movk x1, #32788, lsl #48
str x1, [x0, #568]
movz x1, #43039, lsl #0
movk x1, #59957, lsl #16
movk x1, #41615, lsl #32
movk x1, #30967, lsl #48
str x1, [x0, #576]
movz x1, #38426, lsl #0
movk x1, #50206, lsl #16
movk x1, #47599, lsl #32
movk x1, #33690, lsl #48
str x1, [x0, #584]
movz x1, #55519, lsl #0
movk x1, #24221, lsl #16
movk x1, #10592, lsl #32
movk x1, #48523, lsl #48
str x1, [x0, #592]
movz x1, #16201, lsl #0
movk x1, #43254, lsl #16
movk x1, #3228, lsl #32
movk x1, #61611, lsl #48
str x1, [x0, #600]
movz x1, #30852, lsl #0
movk x1, #51399, lsl #16
movk x1, #23108, lsl #32
movk x1, #63964, lsl #48
str x1, [x0, #608]
movz x1, #55690, lsl #0
movk x1, #11724, lsl #16
movk x1, #27961, lsl #32
movk x1, #30545, lsl #48
str x1, [x0, #616]
movz x1, #17056, lsl #0
movk x1, #53339, lsl #16
movk x1, #19728, lsl #32
movk x1, #4041, lsl #48
str x1, [x0, #624]
movz x1, #77, lsl #0
str x1, [x0, #632]
movz x1, #49409, lsl #0
movk x1, #33197, lsl #16
movk x1, #41315, lsl #32
movk x1, #45873, lsl #48
str x1, [x0, #640]
movz x1, #29406, lsl #0
movk x1, #6369, lsl #16
movk x1, #48959, lsl #32
movk x1, #19964, lsl #48
str x1, [x0, #648]
movz x1, #46369, lsl #0
movk x1, #57538, lsl #16
movk x1, #42073, lsl #32
movk x1, #28441, lsl #48
str x1, [x0, #656]
movz x1, #32724, lsl #0
movk x1, #37841, lsl #16
movk x1, #3808, lsl #32
movk x1, #38015, lsl #48
str x1, [x0, #664]
movz x1, #62380, lsl #0
movk x1, #15351, lsl #16
movk x1, #42415, lsl #32
movk x1, #56656, lsl #48
str x1, [x0, #672]
movz x1, #42654, lsl #0
movk x1, #45109, lsl #16
movk x1, #5207, lsl #32
movk x1, #37116, lsl #48
str x1, [x0, #680]
movz x1, #40922, lsl #0
movk x1, #40066, lsl #16
movk x1, #12864, lsl #32
movk x1, #8526, lsl #48
str x1, [x0, #688]
movz x1, #51930, lsl #0
movk x1, #45841, lsl #16
movk x1, #8037, lsl #32
movk x1, #59087, lsl #48
str x1, [x0, #696]
movz x1, #116, lsl #0
str x1, [x0, #704]
movz x1, #9870, lsl #0
movk x1, #23198, lsl #16
movk x1, #3658, lsl #32
movk x1, #10310, lsl #48
str x1, [x0, #712]
movz x1, #59571, lsl #0
movk x1, #15183, lsl #16
movk x1, #24394, lsl #32
movk x1, #8260, lsl #48
str x1, [x0, #720]
movz x1, #14689, lsl #0
movk x1, #17233, lsl #16
movk x1, #40504, lsl #32
movk x1, #45210, lsl #48
str x1, [x0, #728]
movz x1, #54915, lsl #0
movk x1, #32927, lsl #16
movk x1, #43100, lsl #32
movk x1, #8290, lsl #48
str x1, [x0, #736]
movz x1, #31251, lsl #0
movk x1, #19631, lsl #16
movk x1, #63289, lsl #32
movk x1, #5707, lsl #48
str x1, [x0, #744]
movz x1, #40755, lsl #0
movk x1, #35731, lsl #16
movk x1, #55262, lsl #32
movk x1, #13323, lsl #48
str x1, [x0, #752]
movz x1, #52642, lsl #0
movk x1, #9387, lsl #16
movk x1, #31394, lsl #32
movk x1, #60620, lsl #48
str x1, [x0, #760]
movz x1, #16013, lsl #0
movk x1, #55830, lsl #16
movk x1, #17711, lsl #32
movk x1, #558, lsl #48
str x1, [x0, #768]
movz x1, #480, lsl #0
str x1, [x0, #776]
movz x1, #56580, lsl #0
movk x1, #53013, lsl #16
movk x1, #53325, lsl #32
movk x1, #4988, lsl #48
str x1, [x0, #784]
movz x1, #32419, lsl #0
movk x1, #58708, lsl #16
movk x1, #47836, lsl #32
movk x1, #63239, lsl #48
str x1, [x0, #792]
movz x1, #29695, lsl #0
movk x1, #31045, lsl #16
movk x1, #36152, lsl #32
movk x1, #4775, lsl #48
str x1, [x0, #800]
movz x1, #24070, lsl #0
movk x1, #22519, lsl #16
movk x1, #7925, lsl #32
movk x1, #54130, lsl #48
str x1, [x0, #808]
movz x1, #51163, lsl #0
movk x1, #11849, lsl #16
movk x1, #9176, lsl #32
movk x1, #56686, lsl #48
str x1, [x0, #816]
movz x1, #28222, lsl #0
movk x1, #46965, lsl #16
movk x1, #53570, lsl #32
movk x1, #53235, lsl #48
str x1, [x0, #824]
movz x1, #26556, lsl #0
movk x1, #43237, lsl #16
movk x1, #28001, lsl #32
movk x1, #23500, lsl #48
str x1, [x0, #832]
movz x1, #3397, lsl #0
movk x1, #18733, lsl #16
movk x1, #977, lsl #32
movk x1, #11662, lsl #48
str x1, [x0, #840]
movz x1, #61, lsl #0
str x1, [x0, #848]
movz x1, #64384, lsl #48
str x1, [x0, #856]
movz x1, #25549, lsl #0
movk x1, #28855, lsl #16
movk x1, #18468, lsl #32
movk x1, #10402, lsl #48
str x1, [x0, #864]
movz x1, #12764, lsl #0
movk x1, #9147, lsl #16
movk x1, #9499, lsl #32
movk x1, #6114, lsl #48
str x1, [x0, #872]
movz x1, #31533, lsl #0
movk x1, #23428, lsl #16
movk x1, #6655, lsl #32
movk x1, #51776, lsl #48
str x1, [x0, #880]
movz x1, #26676, lsl #0
movk x1, #15904, lsl #16
movk x1, #15548, lsl #32
movk x1, #727, lsl #48
str x1, [x0, #888]
movn x1, #0, lsl #48
str x1, [x0, #3232]
ret
.p2align 6
.globl hx_p521_check_point
hx_p521_check_point:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v24.d[0], x21
mov v24.d[1], x22
mov v25.d[0], x23
mov v25.d[1], x24
mov v26.d[0], x25
movz x7, #0, lsl #0
ldr x1, [x0, #2440]
ldr x2, [x0, #64]
subs x16, x1, x2
ldr x1, [x0, #2448]
ldr x2, [x0, #72]
sbcs x16, x1, x2
ldr x1, [x0, #2456]
ldr x2, [x0, #80]
sbcs x16, x1, x2
ldr x1, [x0, #2464]
ldr x2, [x0, #88]
sbcs x16, x1, x2
ldr x1, [x0, #2472]
ldr x2, [x0, #96]
sbcs x16, x1, x2
ldr x1, [x0, #2480]
ldr x2, [x0, #104]
sbcs x16, x1, x2
ldr x1, [x0, #2488]
ldr x2, [x0, #112]
sbcs x16, x1, x2
ldr x1, [x0, #2496]
ldr x2, [x0, #120]
sbcs x16, x1, x2
ldr x1, [x0, #2504]
ldr x2, [x0, #128]
sbcs x16, x1, x2
sbc x2, x7, x7
ldr x1, [x0, #3232]
and x1, x1, x2
str x1, [x0, #3232]
movz x7, #0, lsl #0
ldr x1, [x0, #2656]
ldr x2, [x0, #64]
subs x16, x1, x2
ldr x1, [x0, #2664]
ldr x2, [x0, #72]
sbcs x16, x1, x2
ldr x1, [x0, #2672]
ldr x2, [x0, #80]
sbcs x16, x1, x2
ldr x1, [x0, #2680]
ldr x2, [x0, #88]
sbcs x16, x1, x2
ldr x1, [x0, #2688]
ldr x2, [x0, #96]
sbcs x16, x1, x2
ldr x1, [x0, #2696]
ldr x2, [x0, #104]
sbcs x16, x1, x2
ldr x1, [x0, #2704]
ldr x2, [x0, #112]
sbcs x16, x1, x2
ldr x1, [x0, #2712]
ldr x2, [x0, #120]
sbcs x16, x1, x2
ldr x1, [x0, #2720]
ldr x2, [x0, #128]
sbcs x16, x1, x2
sbc x2, x7, x7
ldr x1, [x0, #3232]
and x1, x1, x2
str x1, [x0, #3232]
mov v29.d[0], x30
movz x1, #2512, lsl #0
movz x2, #2440, lsl #0
movz x3, #2872, lsl #0
bl hx_p521_mul_mod_p
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2584, lsl #0
movz x2, #2656, lsl #0
movz x3, #2872, lsl #0
bl hx_p521_mul_mod_p
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2728, lsl #0
movz x2, #2584, lsl #0
movz x3, #2584, lsl #0
bl hx_p521_sqr_mod_p
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #3016, lsl #0
movz x2, #2512, lsl #0
movz x3, #2512, lsl #0
bl hx_p521_sqr_mod_p
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #3088, lsl #0
movz x2, #3016, lsl #0
movz x3, #2512, lsl #0
bl hx_p521_prod_mod_p
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #3016, lsl #0
movz x2, #496, lsl #0
movz x3, #2512, lsl #0
bl hx_p521_prod_mod_p
umov x30, v29.d[0]
ldr x8, [x0, #3088]
ldr x9, [x0, #3096]
ldr x10, [x0, #3104]
ldr x11, [x0, #3112]
ldr x12, [x0, #3120]
ldr x13, [x0, #3128]
ldr x14, [x0, #3136]
ldr x15, [x0, #3144]
ldr x21, [x0, #3152]
movz x7, #0, lsl #0
ldr x2, [x0, #3016]
adds x8, x8, x2
ldr x2, [x0, #3024]
adcs x9, x9, x2
ldr x2, [x0, #3032]
adcs x10, x10, x2
ldr x2, [x0, #3040]
adcs x11, x11, x2
ldr x2, [x0, #3048]
adcs x12, x12, x2
ldr x2, [x0, #3056]
adcs x13, x13, x2
ldr x2, [x0, #3064]
adcs x14, x14, x2
ldr x2, [x0, #3072]
adcs x15, x15, x2
ldr x2, [x0, #3080]
adcs x21, x21, x2
movz x2, #1, lsl #0
subs x1, x7, x2
movz x2, #511, lsl #0
subs x8, x8, x1
sbcs x9, x9, x1
sbcs x10, x10, x1
sbcs x11, x11, x1
sbcs x12, x12, x1
sbcs x13, x13, x1
sbcs x14, x14, x1
sbcs x15, x15, x1
sbcs x21, x21, x2
sbcs x1, x7, x7
and x2, x1, x2
adds x8, x8, x1
adcs x9, x9, x1
adcs x10, x10, x1
adcs x11, x11, x1
adcs x12, x12, x1
adcs x13, x13, x1
adcs x14, x14, x1
adcs x15, x15, x1
adcs x21, x21, x2
str x8, [x0, #2800]
str x9, [x0, #2808]
str x10, [x0, #2816]
str x11, [x0, #2824]
str x12, [x0, #2832]
str x13, [x0, #2840]
str x14, [x0, #2848]
str x15, [x0, #2856]
str x21, [x0, #2864]
ldr x8, [x0, #2800]
ldr x9, [x0, #2808]
ldr x10, [x0, #2816]
ldr x11, [x0, #2824]
ldr x12, [x0, #2832]
ldr x13, [x0, #2840]
ldr x14, [x0, #2848]
ldr x15, [x0, #2856]
ldr x21, [x0, #2864]
movz x7, #0, lsl #0
ldr x2, [x0, #2944]
adds x8, x8, x2
ldr x2, [x0, #2952]
adcs x9, x9, x2
ldr x2, [x0, #2960]
adcs x10, x10, x2
ldr x2, [x0, #2968]
adcs x11, x11, x2
ldr x2, [x0, #2976]
adcs x12, x12, x2
ldr x2, [x0, #2984]
adcs x13, x13, x2
ldr x2, [x0, #2992]
adcs x14, x14, x2
ldr x2, [x0, #3000]
adcs x15, x15, x2
ldr x2, [x0, #3008]
adcs x21, x21, x2
movz x2, #1, lsl #0
subs x1, x7, x2
movz x2, #511, lsl #0
subs x8, x8, x1
sbcs x9, x9, x1
sbcs x10, x10, x1
sbcs x11, x11, x1
sbcs x12, x12, x1
sbcs x13, x13, x1
sbcs x14, x14, x1
sbcs x15, x15, x1
sbcs x21, x21, x2
sbcs x1, x7, x7
and x2, x1, x2
adds x8, x8, x1
adcs x9, x9, x1
adcs x10, x10, x1
adcs x11, x11, x1
adcs x12, x12, x1
adcs x13, x13, x1
adcs x14, x14, x1
adcs x15, x15, x1
adcs x21, x21, x2
str x8, [x0, #3088]
str x9, [x0, #3096]
str x10, [x0, #3104]
str x11, [x0, #3112]
str x12, [x0, #3120]
str x13, [x0, #3128]
str x14, [x0, #3136]
str x15, [x0, #3144]
str x21, [x0, #3152]
ldr x8, [x0, #2728]
ldr x9, [x0, #2736]
ldr x10, [x0, #2744]
ldr x11, [x0, #2752]
ldr x12, [x0, #2760]
ldr x13, [x0, #2768]
ldr x14, [x0, #2776]
ldr x15, [x0, #2784]
ldr x21, [x0, #2792]
movz x7, #0, lsl #0
ldr x2, [x0, #3088]
subs x8, x8, x2
ldr x2, [x0, #3096]
sbcs x9, x9, x2
ldr x2, [x0, #3104]
sbcs x10, x10, x2
ldr x2, [x0, #3112]
sbcs x11, x11, x2
ldr x2, [x0, #3120]
sbcs x12, x12, x2
ldr x2, [x0, #3128]
sbcs x13, x13, x2
ldr x2, [x0, #3136]
sbcs x14, x14, x2
ldr x2, [x0, #3144]
sbcs x15, x15, x2
ldr x2, [x0, #3152]
sbcs x21, x21, x2
sbcs x8, x8, x7
sbcs x9, x9, x7
sbcs x10, x10, x7
sbcs x11, x11, x7
sbcs x12, x12, x7
sbcs x13, x13, x7
sbcs x14, x14, x7
sbcs x15, x15, x7
sbcs x21, x21, x7
movz x2, #511, lsl #0
and x21, x21, x2
str x8, [x0, #3016]
str x9, [x0, #3024]
str x10, [x0, #3032]
str x11, [x0, #3040]
str x12, [x0, #3048]
str x13, [x0, #3056]
str x14, [x0, #3064]
str x15, [x0, #3072]
str x21, [x0, #3080]
movz x7, #0, lsl #0
ldr x1, [x0, #3016]
ldr x2, [x0, #3024]
orr x1, x1, x2
ldr x2, [x0, #3032]
orr x1, x1, x2
ldr x2, [x0, #3040]
orr x1, x1, x2
ldr x2, [x0, #3048]
orr x1, x1, x2
ldr x2, [x0, #3056]
orr x1, x1, x2
ldr x2, [x0, #3064]
orr x1, x1, x2
ldr x2, [x0, #3072]
orr x1, x1, x2
ldr x2, [x0, #3080]
orr x1, x1, x2
movz x5, #1, lsl #0
subs x16, x1, x5
sbc x2, x7, x7
ldr x1, [x0, #3232]
and x1, x1, x2
str x1, [x0, #3232]
ldr x3, [x0, #3232]
ldr x1, [x0, #640]
ldr x2, [x0, #2512]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2800]
ldr x1, [x0, #648]
ldr x2, [x0, #2520]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2808]
ldr x1, [x0, #656]
ldr x2, [x0, #2528]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2816]
ldr x1, [x0, #664]
ldr x2, [x0, #2536]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2824]
ldr x1, [x0, #672]
ldr x2, [x0, #2544]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2832]
ldr x1, [x0, #680]
ldr x2, [x0, #2552]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2840]
ldr x1, [x0, #688]
ldr x2, [x0, #2560]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2848]
ldr x1, [x0, #696]
ldr x2, [x0, #2568]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2856]
ldr x1, [x0, #704]
ldr x2, [x0, #2576]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2864]
ldr x1, [x0, #712]
ldr x2, [x0, #2584]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #3160]
ldr x1, [x0, #720]
ldr x2, [x0, #2592]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #3168]
ldr x1, [x0, #728]
ldr x2, [x0, #2600]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #3176]
ldr x1, [x0, #736]
ldr x2, [x0, #2608]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #3184]
ldr x1, [x0, #744]
ldr x2, [x0, #2616]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #3192]
ldr x1, [x0, #752]
ldr x2, [x0, #2624]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #3200]
ldr x1, [x0, #760]
ldr x2, [x0, #2632]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #3208]
ldr x1, [x0, #768]
ldr x2, [x0, #2640]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #3216]
ldr x1, [x0, #776]
ldr x2, [x0, #2648]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #3224]
umov x21, v24.d[0]
umov x22, v24.d[1]
umov x23, v25.d[0]
umov x24, v25.d[1]
umov x25, v26.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.globl hx_p521_mul_mod_p
hx_p521_mul_mod_p:
add w1, w1, #0
add w2, w2, #0
add w3, w3, #0
mov v16.d[0], x21
mov v16.d[1], x22
mov v17.d[0], x23
mov v17.d[1], x24
mov v18.d[0], x25
mov v18.d[1], x26
mov v19.d[0], x27
mov v19.d[1], x19
mov v20.d[0], x30
add x30, x0, x1
add x19, x0, x2
add x3, x0, x3
ldr x4, [x3, #0]
ldr x5, [x3, #8]
ldr x16, [x3, #16]
ldr x17, [x3, #24]
ldr x6, [x3, #32]
ldr x24, [x3, #40]
ldr x25, [x3, #48]
ldr x26, [x3, #56]
ldr x27, [x3, #64]
movz x7, #0, lsl #0
movz x8, #0, lsl #0
movz x9, #0, lsl #0
movz x10, #0, lsl #0
movz x11, #0, lsl #0
movz x12, #0, lsl #0
movz x13, #0, lsl #0
movz x14, #0, lsl #0
movz x15, #0, lsl #0
movz x21, #0, lsl #0
movz x22, #0, lsl #0
movz x23, #0, lsl #0
ldr x1, [x19, #0]
mul x2, x1, x4
adds x8, x8, x2
mul x2, x1, x5
adcs x9, x9, x2
mul x2, x1, x16
adcs x10, x10, x2
mul x2, x1, x17
adcs x11, x11, x2
mul x2, x1, x6
adcs x12, x12, x2
mul x2, x1, x24
adcs x13, x13, x2
mul x2, x1, x25
adcs x14, x14, x2
mul x2, x1, x26
adcs x15, x15, x2
mul x2, x1, x27
adcs x21, x21, x2
umulh x2, x1, x27
adcs x22, x22, x2
umulh x2, x1, x4
adds x9, x9, x2
umulh x2, x1, x5
adcs x10, x10, x2
umulh x2, x1, x16
adcs x11, x11, x2
umulh x2, x1, x17
adcs x12, x12, x2
umulh x2, x1, x6
adcs x13, x13, x2
umulh x2, x1, x24
adcs x14, x14, x2
umulh x2, x1, x25
adcs x15, x15, x2
umulh x2, x1, x26
adcs x21, x21, x2
adcs x22, x22, x7
lsl x2, x8, #9
adds x21, x21, x2
lsr x2, x8, #55
adcs x22, x22, x2
adcs x23, x23, x7
movz x8, #0, lsl #0
ldr x1, [x19, #8]
mul x2, x1, x4
adds x9, x9, x2
mul x2, x1, x5
adcs x10, x10, x2
mul x2, x1, x16
adcs x11, x11, x2
mul x2, x1, x17
adcs x12, x12, x2
mul x2, x1, x6
adcs x13, x13, x2
mul x2, x1, x24
adcs x14, x14, x2
mul x2, x1, x25
adcs x15, x15, x2
mul x2, x1, x26
adcs x21, x21, x2
mul x2, x1, x27
adcs x22, x22, x2
umulh x2, x1, x27
adcs x23, x23, x2
umulh x2, x1, x4
adds x10, x10, x2
umulh x2, x1, x5
adcs x11, x11, x2
umulh x2, x1, x16
adcs x12, x12, x2
umulh x2, x1, x17
adcs x13, x13, x2
umulh x2, x1, x6
adcs x14, x14, x2
umulh x2, x1, x24
adcs x15, x15, x2
umulh x2, x1, x25
adcs x21, x21, x2
umulh x2, x1, x26
adcs x22, x22, x2
adcs x23, x23, x7
lsl x2, x9, #9
adds x22, x22, x2
lsr x2, x9, #55
adcs x23, x23, x2
adcs x8, x8, x7
movz x9, #0, lsl #0
ldr x1, [x19, #16]
mul x2, x1, x4
adds x10, x10, x2
mul x2, x1, x5
adcs x11, x11, x2
mul x2, x1, x16
adcs x12, x12, x2
mul x2, x1, x17
adcs x13, x13, x2
mul x2, x1, x6
adcs x14, x14, x2
mul x2, x1, x24
adcs x15, x15, x2
mul x2, x1, x25
adcs x21, x21, x2
mul x2, x1, x26
adcs x22, x22, x2
mul x2, x1, x27
adcs x23, x23, x2
umulh x2, x1, x27
adcs x8, x8, x2
umulh x2, x1, x4
adds x11, x11, x2
umulh x2, x1, x5
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
umulh x2, x1, x17
adcs x14, x14, x2
umulh x2, x1, x6
adcs x15, x15, x2
umulh x2, x1, x24
adcs x21, x21, x2
umulh x2, x1, x25
adcs x22, x22, x2
umulh x2, x1, x26
adcs x23, x23, x2
adcs x8, x8, x7
lsl x2, x10, #9
adds x23, x23, x2
lsr x2, x10, #55
adcs x8, x8, x2
adcs x9, x9, x7
movz x10, #0, lsl #0
ldr x1, [x19, #24]
mul x2, x1, x4
adds x11, x11, x2
mul x2, x1, x5
adcs x12, x12, x2
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x17
adcs x14, x14, x2
mul x2, x1, x6
adcs x15, x15, x2
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
adcs x22, x22, x2
mul x2, x1, x26
adcs x23, x23, x2
mul x2, x1, x27
adcs x8, x8, x2
umulh x2, x1, x27
adcs x9, x9, x2
umulh x2, x1, x4
adds x12, x12, x2
umulh x2, x1, x5
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
umulh x2, x1, x17
adcs x15, x15, x2
umulh x2, x1, x6
adcs x21, x21, x2
umulh x2, x1, x24
adcs x22, x22, x2
umulh x2, x1, x25
adcs x23, x23, x2
umulh x2, x1, x26
adcs x8, x8, x2
adcs x9, x9, x7
lsl x2, x11, #9
adds x8, x8, x2
lsr x2, x11, #55
adcs x9, x9, x2
adcs x10, x10, x7
movz x11, #0, lsl #0
ldr x1, [x19, #32]
mul x2, x1, x4
adds x12, x12, x2
mul x2, x1, x5
adcs x13, x13, x2
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x17
adcs x15, x15, x2
mul x2, x1, x6
adcs x21, x21, x2
mul x2, x1, x24
adcs x22, x22, x2
mul x2, x1, x25
adcs x23, x23, x2
mul x2, x1, x26
adcs x8, x8, x2
mul x2, x1, x27
adcs x9, x9, x2
umulh x2, x1, x27
adcs x10, x10, x2
umulh x2, x1, x4
adds x13, x13, x2
umulh x2, x1, x5
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x17
adcs x21, x21, x2
umulh x2, x1, x6
adcs x22, x22, x2
umulh x2, x1, x24
adcs x23, x23, x2
umulh x2, x1, x25
adcs x8, x8, x2
umulh x2, x1, x26
adcs x9, x9, x2
adcs x10, x10, x7
lsl x2, x12, #9
adds x9, x9, x2
lsr x2, x12, #55
adcs x10, x10, x2
adcs x11, x11, x7
movz x12, #0, lsl #0
ldr x1, [x19, #40]
mul x2, x1, x4
adds x13, x13, x2
mul x2, x1, x5
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x17
adcs x21, x21, x2
mul x2, x1, x6
adcs x22, x22, x2
mul x2, x1, x24
adcs x23, x23, x2
mul x2, x1, x25
adcs x8, x8, x2
mul x2, x1, x26
adcs x9, x9, x2
mul x2, x1, x27
adcs x10, x10, x2
umulh x2, x1, x27
adcs x11, x11, x2
umulh x2, x1, x4
adds x14, x14, x2
umulh x2, x1, x5
adcs x15, x15, x2
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x17
adcs x22, x22, x2
umulh x2, x1, x6
adcs x23, x23, x2
umulh x2, x1, x24
adcs x8, x8, x2
umulh x2, x1, x25
adcs x9, x9, x2
umulh x2, x1, x26
adcs x10, x10, x2
adcs x11, x11, x7
lsl x2, x13, #9
adds x10, x10, x2
lsr x2, x13, #55
adcs x11, x11, x2
adcs x12, x12, x7
movz x13, #0, lsl #0
ldr x1, [x19, #48]
mul x2, x1, x4
adds x14, x14, x2
mul x2, x1, x5
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
mul x2, x1, x17
adcs x22, x22, x2
mul x2, x1, x6
adcs x23, x23, x2
mul x2, x1, x24
adcs x8, x8, x2
mul x2, x1, x25
adcs x9, x9, x2
mul x2, x1, x26
adcs x10, x10, x2
mul x2, x1, x27
adcs x11, x11, x2
umulh x2, x1, x27
adcs x12, x12, x2
umulh x2, x1, x4
adds x15, x15, x2
umulh x2, x1, x5
adcs x21, x21, x2
umulh x2, x1, x16
adcs x22, x22, x2
umulh x2, x1, x17
adcs x23, x23, x2
umulh x2, x1, x6
adcs x8, x8, x2
umulh x2, x1, x24
adcs x9, x9, x2
umulh x2, x1, x25
adcs x10, x10, x2
umulh x2, x1, x26
adcs x11, x11, x2
adcs x12, x12, x7
lsl x2, x14, #9
adds x11, x11, x2
lsr x2, x14, #55
adcs x12, x12, x2
adcs x13, x13, x7
movz x14, #0, lsl #0
ldr x1, [x19, #56]
mul x2, x1, x4
adds x15, x15, x2
mul x2, x1, x5
adcs x21, x21, x2
mul x2, x1, x16
adcs x22, x22, x2
mul x2, x1, x17
adcs x23, x23, x2
mul x2, x1, x6
adcs x8, x8, x2
mul x2, x1, x24
adcs x9, x9, x2
mul x2, x1, x25
adcs x10, x10, x2
mul x2, x1, x26
adcs x11, x11, x2
mul x2, x1, x27
adcs x12, x12, x2
umulh x2, x1, x27
adcs x13, x13, x2
umulh x2, x1, x4
adds x21, x21, x2
umulh x2, x1, x5
adcs x22, x22, x2
umulh x2, x1, x16
adcs x23, x23, x2
umulh x2, x1, x17
adcs x8, x8, x2
umulh x2, x1, x6
adcs x9, x9, x2
umulh x2, x1, x24
adcs x10, x10, x2
umulh x2, x1, x25
adcs x11, x11, x2
umulh x2, x1, x26
adcs x12, x12, x2
adcs x13, x13, x7
lsl x2, x15, #9
adds x12, x12, x2
lsr x2, x15, #55
adcs x13, x13, x2
adcs x14, x14, x7
movz x15, #0, lsl #0
ldr x1, [x19, #64]
mul x2, x1, x4
adds x21, x21, x2
mul x2, x1, x5
adcs x22, x22, x2
mul x2, x1, x16
adcs x23, x23, x2
mul x2, x1, x17
adcs x8, x8, x2
mul x2, x1, x6
adcs x9, x9, x2
mul x2, x1, x24
adcs x10, x10, x2
mul x2, x1, x25
adcs x11, x11, x2
mul x2, x1, x26
adcs x12, x12, x2
mul x2, x1, x27
adcs x13, x13, x2
umulh x2, x1, x27
adcs x14, x14, x2
umulh x2, x1, x4
adds x22, x22, x2
umulh x2, x1, x5
adcs x23, x23, x2
umulh x2, x1, x16
adcs x8, x8, x2
umulh x2, x1, x17
adcs x9, x9, x2
umulh x2, x1, x6
adcs x10, x10, x2
umulh x2, x1, x24
adcs x11, x11, x2
umulh x2, x1, x25
adcs x12, x12, x2
umulh x2, x1, x26
adcs x13, x13, x2
adcs x14, x14, x7
lsl x2, x21, #9
adds x13, x13, x2
lsr x2, x21, #55
adcs x14, x14, x2
adcs x15, x15, x7
movz x21, #0, lsl #0
movz x26, #65535, lsl #0
movk x26, #65535, lsl #16
movk x26, #65535, lsl #32
movk x26, #65535, lsl #48
movz x27, #511, lsl #0
subs x1, x22, x26
sbcs x3, x23, x26
sbcs x4, x8, x26
sbcs x5, x9, x26
sbcs x6, x10, x26
sbcs x16, x11, x26
sbcs x17, x12, x26
sbcs x24, x13, x26
sbcs x25, x14, x27
sbcs x2, x15, x7
csel x22, x1, x22, hs
csel x23, x3, x23, hs
csel x8, x4, x8, hs
csel x9, x5, x9, hs
csel x10, x6, x10, hs
csel x11, x16, x11, hs
csel x12, x17, x12, hs
csel x13, x24, x13, hs
csel x14, x25, x14, hs
str x22, [x30, #0]
str x23, [x30, #8]
str x8, [x30, #16]
str x9, [x30, #24]
str x10, [x30, #32]
str x11, [x30, #40]
str x12, [x30, #48]
str x13, [x30, #56]
str x14, [x30, #64]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x19, v19.d[1]
umov x30, v20.d[0]
ret
.p2align 6
.globl hx_p521_sqr_mod_p
hx_p521_sqr_mod_p:
add w1, w1, #0
add w2, w2, #0
add w3, w3, #0
mov v16.d[0], x21
mov v16.d[1], x22
mov v17.d[0], x23
mov v17.d[1], x24
mov v18.d[0], x25
mov v18.d[1], x26
mov v19.d[0], x27
mov v19.d[1], x19
mov v20.d[0], x30
add x30, x0, x1
add x19, x0, x2
add x3, x0, x3
ldr x1, [x19, #8]
ldr x3, [x19, #16]
extr x4, x3, x1, #63
ldr x1, [x19, #24]
extr x5, x1, x3, #63
ldr x3, [x19, #32]
extr x6, x3, x1, #63
ldr x1, [x19, #40]
extr x16, x1, x3, #63
ldr x3, [x19, #48]
extr x17, x3, x1, #63
ldr x1, [x19, #56]
extr x24, x1, x3, #63
ldr x3, [x19, #64]
extr x25, x3, x1, #63
movz x7, #0, lsl #0
ldr x1, [x19, #0]
ldr x3, [x19, #8]
lsl x3, x3, #1
mul x8, x1, x1
mul x9, x1, x3
mul x10, x1, x4
mul x11, x1, x5
mul x12, x1, x6
mul x13, x1, x16
mul x14, x1, x17
mul x15, x1, x24
mul x21, x1, x25
umulh x2, x1, x1
adds x9, x9, x2
umulh x2, x1, x3
adcs x10, x10, x2
umulh x2, x1, x4
adcs x11, x11, x2
umulh x2, x1, x5
adcs x12, x12, x2
umulh x2, x1, x6
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
umulh x2, x1, x17
adcs x15, x15, x2
umulh x2, x1, x24
adcs x21, x21, x2
umulh x2, x1, x25
adc x22, x2, x7
ldr x1, [x19, #8]
ldr x3, [x19, #16]
lsl x3, x3, #1
mul x2, x1, x1
adds x10, x10, x2
mul x2, x1, x3
adcs x11, x11, x2
mul x2, x1, x5
adcs x12, x12, x2
mul x2, x1, x6
adcs x13, x13, x2
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x17
adcs x15, x15, x2
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
adcs x22, x22, x2
umulh x2, x1, x25
adc x4, x2, x7
umulh x2, x1, x1
adds x11, x11, x2
umulh x2, x1, x3
adcs x12, x12, x2
umulh x2, x1, x5
adcs x13, x13, x2
umulh x2, x1, x6
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x17
adcs x21, x21, x2
umulh x2, x1, x24
adcs x22, x22, x2
adc x4, x4, x7
ldr x1, [x19, #16]
ldr x3, [x19, #24]
lsl x3, x3, #1
mul x2, x1, x1
adds x12, x12, x2
mul x2, x1, x3
adcs x13, x13, x2
mul x2, x1, x6
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x17
adcs x21, x21, x2
mul x2, x1, x24
adcs x22, x22, x2
mul x2, x1, x25
adcs x4, x4, x2
umulh x2, x1, x25
adc x5, x2, x7
umulh x2, x1, x1
adds x13, x13, x2
umulh x2, x1, x3
adcs x14, x14, x2
umulh x2, x1, x6
adcs x15, x15, x2
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x17
adcs x22, x22, x2
umulh x2, x1, x24
adcs x4, x4, x2
adc x5, x5, x7
ldr x1, [x19, #24]
ldr x3, [x19, #32]
lsl x3, x3, #1
mul x2, x1, x1
adds x14, x14, x2
mul x2, x1, x3
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
mul x2, x1, x17
adcs x22, x22, x2
mul x2, x1, x24
adcs x4, x4, x2
mul x2, x1, x25
adcs x5, x5, x2
umulh x2, x1, x25
adc x6, x2, x7
umulh x2, x1, x1
adds x15, x15, x2
umulh x2, x1, x3
adcs x21, x21, x2
umulh x2, x1, x16
adcs x22, x22, x2
umulh x2, x1, x17
adcs x4, x4, x2
umulh x2, x1, x24
adcs x5, x5, x2
adc x6, x6, x7
ldr x1, [x19, #32]
ldr x3, [x19, #40]
lsl x3, x3, #1
mul x2, x1, x1
adds x21, x21, x2
mul x2, x1, x3
adcs x22, x22, x2
mul x2, x1, x17
adcs x4, x4, x2
mul x2, x1, x24
adcs x5, x5, x2
mul x2, x1, x25
adcs x6, x6, x2
umulh x2, x1, x25
adc x16, x2, x7
umulh x2, x1, x1
adds x22, x22, x2
umulh x2, x1, x3
adcs x4, x4, x2
umulh x2, x1, x17
adcs x5, x5, x2
umulh x2, x1, x24
adcs x6, x6, x2
adc x16, x16, x7
ldr x1, [x19, #40]
ldr x3, [x19, #48]
lsl x3, x3, #1
mul x2, x1, x1
adds x4, x4, x2
mul x2, x1, x3
adcs x5, x5, x2
mul x2, x1, x24
adcs x6, x6, x2
mul x2, x1, x25
adcs x16, x16, x2
umulh x2, x1, x25
adc x17, x2, x7
umulh x2, x1, x1
adds x5, x5, x2
umulh x2, x1, x3
adcs x6, x6, x2
umulh x2, x1, x24
adcs x16, x16, x2
adc x17, x17, x7
ldr x1, [x19, #48]
ldr x3, [x19, #56]
lsl x3, x3, #1
mul x2, x1, x1
adds x6, x6, x2
mul x2, x1, x3
adcs x16, x16, x2
mul x2, x1, x25
adcs x17, x17, x2
umulh x2, x1, x25
adc x24, x2, x7
umulh x2, x1, x1
adds x16, x16, x2
umulh x2, x1, x3
adcs x17, x17, x2
adc x24, x24, x7
ldr x1, [x19, #56]
ldr x3, [x19, #64]
lsl x3, x3, #1
mul x2, x1, x1
adds x17, x17, x2
mul x2, x1, x3
adcs x24, x24, x2
umulh x2, x1, x3
adc x25, x2, x7
umulh x2, x1, x1
adds x24, x24, x2
adc x25, x25, x7
ldr x1, [x19, #64]
mul x2, x1, x1
add x25, x25, x2
lsl x2, x8, #9
adds x21, x21, x2
extr x8, x9, x8, #55
extr x9, x10, x9, #55
extr x10, x11, x10, #55
extr x11, x12, x11, #55
extr x12, x13, x12, #55
extr x13, x14, x13, #55
extr x14, x15, x14, #55
extr x15, x21, x15, #55
lsr x21, x21, #55
adcs x8, x22, x8
adcs x9, x4, x9
adcs x10, x5, x10
adcs x11, x6, x11
adcs x12, x16, x12
adcs x13, x17, x13
adcs x14, x24, x14
adcs x15, x25, x15
adc x21, x21, x7
lsr x1, x21, #9
movz x2, #511, lsl #0
and x21, x21, x2
adds x8, x8, x1
adcs x9, x9, x7
adcs x10, x10, x7
adcs x11, x11, x7
adcs x12, x12, x7
adcs x13, x13, x7
adcs x14, x14, x7
adcs x15, x15, x7
adc x21, x21, x7
str x8, [x30, #0]
str x9, [x30, #8]
str x10, [x30, #16]
str x11, [x30, #24]
str x12, [x30, #32]
str x13, [x30, #40]
str x14, [x30, #48]
str x15, [x30, #56]
str x21, [x30, #64]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x19, v19.d[1]
umov x30, v20.d[0]
ret
.p2align 6
.globl hx_p521_prod_mod_p
hx_p521_prod_mod_p:
add w1, w1, #0
add w2, w2, #0
add w3, w3, #0
mov v16.d[0], x21
mov v16.d[1], x22
mov v17.d[0], x23
mov v17.d[1], x24
mov v18.d[0], x25
mov v18.d[1], x26
mov v19.d[0], x27
mov v19.d[1], x19
mov v20.d[0], x30
add x30, x0, x1
add x19, x0, x2
add x3, x0, x3
add x27, x3, #0
ldr x3, [x27, #0]
ldr x4, [x27, #8]
ldr x5, [x27, #16]
ldr x6, [x27, #24]
ldr x16, [x27, #32]
ldr x17, [x27, #40]
ldr x24, [x27, #48]
ldr x25, [x27, #56]
movz x7, #0, lsl #0
ldr x1, [x19, #0]
mul x8, x1, x3
mul x9, x1, x4
mul x10, x1, x5
mul x11, x1, x6
mul x12, x1, x16
mul x13, x1, x17
mul x14, x1, x24
mul x15, x1, x25
ldr x2, [x27, #64]
mul x21, x1, x2
umulh x2, x1, x3
adds x9, x9, x2
umulh x2, x1, x4
adcs x10, x10, x2
umulh x2, x1, x5
adcs x11, x11, x2
umulh x2, x1, x6
adcs x12, x12, x2
umulh x2, x1, x16
adcs x13, x13, x2
umulh x2, x1, x17
adcs x14, x14, x2
umulh x2, x1, x24
adcs x15, x15, x2
umulh x2, x1, x25
adcs x21, x21, x2
ldr x2, [x27, #64]
umulh x2, x1, x2
adc x22, x2, x7
ldr x1, [x19, #8]
mul x2, x1, x3
adds x9, x9, x2
mul x2, x1, x4
adcs x10, x10, x2
mul x2, x1, x5
adcs x11, x11, x2
mul x2, x1, x6
adcs x12, x12, x2
mul x2, x1, x16
adcs x13, x13, x2
mul x2, x1, x17
adcs x14, x14, x2
mul x2, x1, x24
adcs x15, x15, x2
mul x2, x1, x25
adcs x21, x21, x2
ldr x2, [x27, #64]
mul x2, x1, x2
adcs x22, x22, x2
ldr x2, [x27, #64]
umulh x2, x1, x2
adc x23, x2, x7
umulh x2, x1, x3
adds x10, x10, x2
umulh x2, x1, x4
adcs x11, x11, x2
umulh x2, x1, x5
adcs x12, x12, x2
umulh x2, x1, x6
adcs x13, x13, x2
umulh x2, x1, x16
adcs x14, x14, x2
umulh x2, x1, x17
adcs x15, x15, x2
umulh x2, x1, x24
adcs x21, x21, x2
umulh x2, x1, x25
adcs x22, x22, x2
adc x23, x23, x7
lsl x2, x8, #9
extr x8, x9, x8, #55
lsr x9, x9, #55
adds x21, x21, x2
adcs x22, x22, x8
adc x23, x23, x9
ldr x1, [x19, #16]
mul x2, x1, x3
adds x10, x10, x2
mul x2, x1, x4
adcs x11, x11, x2
mul x2, x1, x5
adcs x12, x12, x2
mul x2, x1, x6
adcs x13, x13, x2
mul x2, x1, x16
adcs x14, x14, x2
mul x2, x1, x17
adcs x15, x15, x2
mul x2, x1, x24
adcs x21, x21, x2
mul x2, x1, x25
adcs x22, x22, x2
ldr x2, [x27, #64]
mul x2, x1, x2
adcs x23, x23, x2
ldr x2, [x27, #64]
umulh x2, x1, x2
adc x8, x2, x7
umulh x2, x1, x3
adds x11, x11, x2
umulh x2, x1, x4
adcs x12, x12, x2
umulh x2, x1, x5
adcs x13, x13, x2
umulh x2, x1, x6
adcs x14, x14, x2
umulh x2, x1, x16
adcs x15, x15, x2
umulh x2, x1, x17
adcs x21, x21, x2
umulh x2, x1, x24
adcs x22, x22, x2
umulh x2, x1, x25
adcs x23, x23, x2
adc x8, x8, x7
ldr x1, [x19, #24]
mul x2, x1, x3
adds x11, x11, x2
mul x2, x1, x4
adcs x12, x12, x2
mul x2, x1, x5
adcs x13, x13, x2
mul x2, x1, x6
adcs x14, x14, x2
mul x2, x1, x16
adcs x15, x15, x2
mul x2, x1, x17
adcs x21, x21, x2
mul x2, x1, x24
adcs x22, x22, x2
mul x2, x1, x25
adcs x23, x23, x2
ldr x2, [x27, #64]
mul x2, x1, x2
adcs x8, x8, x2
ldr x2, [x27, #64]
umulh x2, x1, x2
adc x9, x2, x7
umulh x2, x1, x3
adds x12, x12, x2
umulh x2, x1, x4
adcs x13, x13, x2
umulh x2, x1, x5
adcs x14, x14, x2
umulh x2, x1, x6
adcs x15, x15, x2
umulh x2, x1, x16
adcs x21, x21, x2
umulh x2, x1, x17
adcs x22, x22, x2
umulh x2, x1, x24
adcs x23, x23, x2
umulh x2, x1, x25
adcs x8, x8, x2
adc x9, x9, x7
lsl x2, x10, #9
extr x10, x11, x10, #55
lsr x11, x11, #55
adds x23, x23, x2
adcs x8, x8, x10
adc x9, x9, x11
ldr x1, [x19, #32]
mul x2, x1, x3
adds x12, x12, x2
mul x2, x1, x4
adcs x13, x13, x2
mul x2, x1, x5
adcs x14, x14, x2
mul x2, x1, x6
adcs x15, x15, x2
mul x2, x1, x16
adcs x21, x21, x2
mul x2, x1, x17
adcs x22, x22, x2
mul x2, x1, x24
adcs x23, x23, x2
mul x2, x1, x25
adcs x8, x8, x2
ldr x2, [x27, #64]
mul x2, x1, x2
adcs x9, x9, x2
ldr x2, [x27, #64]
umulh x2, x1, x2
adc x10, x2, x7
umulh x2, x1, x3
adds x13, x13, x2
umulh x2, x1, x4
adcs x14, x14, x2
umulh x2, x1, x5
adcs x15, x15, x2
umulh x2, x1, x6
adcs x21, x21, x2
umulh x2, x1, x16
adcs x22, x22, x2
umulh x2, x1, x17
adcs x23, x23, x2
umulh x2, x1, x24
adcs x8, x8, x2
umulh x2, x1, x25
adcs x9, x9, x2
adc x10, x10, x7
ldr x1, [x19, #40]
mul x2, x1, x3
adds x13, x13, x2
mul x2, x1, x4
adcs x14, x14, x2
mul x2, x1, x5
adcs x15, x15, x2
mul x2, x1, x6
adcs x21, x21, x2
mul x2, x1, x16
adcs x22, x22, x2
mul x2, x1, x17
adcs x23, x23, x2
mul x2, x1, x24
adcs x8, x8, x2
mul x2, x1, x25
adcs x9, x9, x2
ldr x2, [x27, #64]
mul x2, x1, x2
adcs x10, x10, x2
ldr x2, [x27, #64]
umulh x2, x1, x2
adc x11, x2, x7
umulh x2, x1, x3
adds x14, x14, x2
umulh x2, x1, x4
adcs x15, x15, x2
umulh x2, x1, x5
adcs x21, x21, x2
umulh x2, x1, x6
adcs x22, x22, x2
umulh x2, x1, x16
adcs x23, x23, x2
umulh x2, x1, x17
adcs x8, x8, x2
umulh x2, x1, x24
adcs x9, x9, x2
umulh x2, x1, x25
adcs x10, x10, x2
adc x11, x11, x7
lsl x2, x12, #9
extr x12, x13, x12, #55
lsr x13, x13, #55
adds x9, x9, x2
adcs x10, x10, x12
adc x11, x11, x13
ldr x1, [x19, #48]
mul x2, x1, x3
adds x14, x14, x2
mul x2, x1, x4
adcs x15, x15, x2
mul x2, x1, x5
adcs x21, x21, x2
mul x2, x1, x6
adcs x22, x22, x2
mul x2, x1, x16
adcs x23, x23, x2
mul x2, x1, x17
adcs x8, x8, x2
mul x2, x1, x24
adcs x9, x9, x2
mul x2, x1, x25
adcs x10, x10, x2
ldr x2, [x27, #64]
mul x2, x1, x2
adcs x11, x11, x2
ldr x2, [x27, #64]
umulh x2, x1, x2
adc x12, x2, x7
umulh x2, x1, x3
adds x15, x15, x2
umulh x2, x1, x4
adcs x21, x21, x2
umulh x2, x1, x5
adcs x22, x22, x2
umulh x2, x1, x6
adcs x23, x23, x2
umulh x2, x1, x16
adcs x8, x8, x2
umulh x2, x1, x17
adcs x9, x9, x2
umulh x2, x1, x24
adcs x10, x10, x2
umulh x2, x1, x25
adcs x11, x11, x2
adc x12, x12, x7
ldr x1, [x19, #56]
mul x2, x1, x3
adds x15, x15, x2
mul x2, x1, x4
adcs x21, x21, x2
mul x2, x1, x5
adcs x22, x22, x2
mul x2, x1, x6
adcs x23, x23, x2
mul x2, x1, x16
adcs x8, x8, x2
mul x2, x1, x17
adcs x9, x9, x2
mul x2, x1, x24
adcs x10, x10, x2
mul x2, x1, x25
adcs x11, x11, x2
ldr x2, [x27, #64]
mul x2, x1, x2
adcs x12, x12, x2
ldr x2, [x27, #64]
umulh x2, x1, x2
adc x13, x2, x7
umulh x2, x1, x3
adds x21, x21, x2
umulh x2, x1, x4
adcs x22, x22, x2
umulh x2, x1, x5
adcs x23, x23, x2
umulh x2, x1, x6
adcs x8, x8, x2
umulh x2, x1, x16
adcs x9, x9, x2
umulh x2, x1, x17
adcs x10, x10, x2
umulh x2, x1, x24
adcs x11, x11, x2
umulh x2, x1, x25
adcs x12, x12, x2
adc x13, x13, x7
lsl x2, x14, #9
extr x14, x15, x14, #55
lsr x15, x15, #55
adds x11, x11, x2
adcs x12, x12, x14
adc x13, x13, x15
ldr x1, [x19, #64]
mul x2, x1, x3
adds x21, x21, x2
mul x2, x1, x4
adcs x22, x22, x2
mul x2, x1, x5
adcs x23, x23, x2
mul x2, x1, x6
adcs x8, x8, x2
mul x2, x1, x16
adcs x9, x9, x2
mul x2, x1, x17
adcs x10, x10, x2
mul x2, x1, x24
adcs x11, x11, x2
mul x2, x1, x25
adcs x12, x12, x2
ldr x2, [x27, #64]
mul x2, x1, x2
adcs x13, x13, x2
umulh x2, x1, x3
adds x22, x22, x2
umulh x2, x1, x4
adcs x23, x23, x2
umulh x2, x1, x5
adcs x8, x8, x2
umulh x2, x1, x6
adcs x9, x9, x2
umulh x2, x1, x16
adcs x10, x10, x2
umulh x2, x1, x17
adcs x11, x11, x2
umulh x2, x1, x24
adcs x12, x12, x2
umulh x2, x1, x25
adcs x13, x13, x2
lsl x2, x21, #9
lsr x14, x21, #55
adds x13, x13, x2
adc x14, x14, x7
lsr x1, x14, #9
movz x2, #511, lsl #0
and x14, x14, x2
adds x22, x22, x1
adcs x23, x23, x7
adcs x8, x8, x7
adcs x9, x9, x7
adcs x10, x10, x7
adcs x11, x11, x7
adcs x12, x12, x7
adcs x13, x13, x7
adc x14, x14, x7
str x22, [x30, #0]
str x23, [x30, #8]
str x8, [x30, #16]
str x9, [x30, #24]
str x10, [x30, #32]
str x11, [x30, #40]
str x12, [x30, #48]
str x13, [x30, #56]
str x14, [x30, #64]
umov x21, v16.d[0]
umov x22, v16.d[1]
umov x23, v17.d[0]
umov x24, v17.d[1]
umov x25, v18.d[0]
umov x26, v18.d[1]
umov x27, v19.d[0]
umov x19, v19.d[1]
umov x30, v20.d[0]
ret
.p2align 6
.globl hx_p521_ecdh_table58
hx_p521_ecdh_table58:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
dup v25.2d, x30
ldr x1, [x0, #2800]
str x1, [x0, #5248]
ldr x1, [x0, #2808]
str x1, [x0, #5256]
ldr x1, [x0, #2816]
str x1, [x0, #5264]
ldr x1, [x0, #2824]
str x1, [x0, #5272]
ldr x1, [x0, #2832]
str x1, [x0, #5280]
ldr x1, [x0, #2840]
str x1, [x0, #5288]
ldr x1, [x0, #2848]
str x1, [x0, #5296]
ldr x1, [x0, #2856]
str x1, [x0, #5304]
ldr x1, [x0, #2864]
str x1, [x0, #5312]
ldr x1, [x0, #3160]
str x1, [x0, #5320]
ldr x1, [x0, #3168]
str x1, [x0, #5328]
ldr x1, [x0, #3176]
str x1, [x0, #5336]
ldr x1, [x0, #3184]
str x1, [x0, #5344]
ldr x1, [x0, #3192]
str x1, [x0, #5352]
ldr x1, [x0, #3200]
str x1, [x0, #5360]
ldr x1, [x0, #3208]
str x1, [x0, #5368]
ldr x1, [x0, #3216]
str x1, [x0, #5376]
ldr x1, [x0, #3224]
str x1, [x0, #5384]
add x0, x0, #2048
add x0, x0, #2048
str x26, [x0, #5328]
str x27, [x0, #5336]
mov v30.d[1], x20
movz x16, #16, lsl #0
mov v26.d[0], x16
bl hx_p521_tfwd58
umov x20, v30.d[1]
ldr x26, [x0, #5328]
ldr x27, [x0, #5336]
sub x0, x0, #2048
sub x0, x0, #2048
ldr x8, [x0, #5248]
ldr x9, [x0, #5256]
ldr x10, [x0, #5264]
ldr x11, [x0, #5272]
ldr x12, [x0, #5280]
ldr x13, [x0, #5288]
ldr x14, [x0, #5296]
ldr x15, [x0, #5304]
ldr x21, [x0, #5312]
movz x7, #0, lsl #0
ldr x2, [x0, #5320]
adds x8, x8, x2
ldr x2, [x0, #5328]
adcs x9, x9, x2
ldr x2, [x0, #5336]
adcs x10, x10, x2
ldr x2, [x0, #5344]
adcs x11, x11, x2
ldr x2, [x0, #5352]
adcs x12, x12, x2
ldr x2, [x0, #5360]
adcs x13, x13, x2
ldr x2, [x0, #5368]
adcs x14, x14, x2
ldr x2, [x0, #5376]
adcs x15, x15, x2
ldr x2, [x0, #5384]
adcs x21, x21, x2
movz x2, #1, lsl #0
subs x1, x7, x2
movz x2, #511, lsl #0
subs x8, x8, x1
sbcs x9, x9, x1
sbcs x10, x10, x1
sbcs x11, x11, x1
sbcs x12, x12, x1
sbcs x13, x13, x1
sbcs x14, x14, x1
sbcs x15, x15, x1
sbcs x21, x21, x2
sbcs x1, x7, x7
and x2, x1, x2
adds x8, x8, x1
adcs x9, x9, x1
adcs x10, x10, x1
adcs x11, x11, x1
adcs x12, x12, x1
adcs x13, x13, x1
adcs x14, x14, x1
adcs x15, x15, x1
adcs x21, x21, x2
str x8, [x0, #1216]
str x9, [x0, #1224]
str x10, [x0, #1232]
str x11, [x0, #1240]
str x12, [x0, #1248]
str x13, [x0, #1256]
str x14, [x0, #1264]
str x15, [x0, #1272]
str x21, [x0, #1280]
ldr x1, [x0, #64]
str x1, [x0, #5728]
ldr x1, [x0, #72]
str x1, [x0, #5736]
ldr x1, [x0, #80]
str x1, [x0, #5744]
ldr x1, [x0, #88]
str x1, [x0, #5752]
ldr x1, [x0, #96]
str x1, [x0, #5760]
ldr x1, [x0, #104]
str x1, [x0, #5768]
ldr x1, [x0, #112]
str x1, [x0, #5776]
ldr x1, [x0, #120]
str x1, [x0, #5784]
ldr x1, [x0, #128]
str x1, [x0, #5792]
ldr x1, [x0, #1216]
str x1, [x0, #5800]
ldr x1, [x0, #1224]
str x1, [x0, #5808]
ldr x1, [x0, #1232]
str x1, [x0, #5816]
ldr x1, [x0, #1240]
str x1, [x0, #5824]
ldr x1, [x0, #1248]
str x1, [x0, #5832]
ldr x1, [x0, #1256]
str x1, [x0, #5840]
ldr x1, [x0, #1264]
str x1, [x0, #5848]
ldr x1, [x0, #1272]
str x1, [x0, #5856]
ldr x1, [x0, #1280]
str x1, [x0, #5864]
str xzr, [x0, #5872]
str xzr, [x0, #5880]
str xzr, [x0, #5888]
movz x1, #128, lsl #16
str x1, [x0, #5896]
str xzr, [x0, #5904]
str xzr, [x0, #5912]
str xzr, [x0, #5920]
str xzr, [x0, #5928]
str xzr, [x0, #5936]
movz x1, #1, lsl #0
str x1, [x0, #5944]
mov v29.d[0], x30
bl hx_inv9
umov x30, v29.d[0]
ldr x1, [x0, #2152]
str x1, [x0, #5248]
ldr x1, [x0, #2160]
str x1, [x0, #5256]
ldr x1, [x0, #2168]
str x1, [x0, #5264]
ldr x1, [x0, #2176]
str x1, [x0, #5272]
ldr x1, [x0, #2184]
str x1, [x0, #5280]
ldr x1, [x0, #2192]
str x1, [x0, #5288]
ldr x1, [x0, #2200]
str x1, [x0, #5296]
ldr x1, [x0, #2208]
str x1, [x0, #5304]
ldr x1, [x0, #2216]
str x1, [x0, #5312]
umov x30, v25.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.globl hx_p521_tfwd58
hx_p521_tfwd58:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v24.d[0], x30
add x27, x0, #1152
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #9
lsr x16, x16, #7
extr x1, x2, x1, #55
and x1, x1, #0x3ffffffffffffff
extr x2, x3, x2, #49
and x2, x2, #0x3ffffffffffffff
extr x3, x4, x3, #43
and x3, x3, #0x3ffffffffffffff
extr x4, x5, x4, #37
and x4, x4, #0x3ffffffffffffff
extr x5, x6, x5, #31
and x5, x5, #0x3ffffffffffffff
extr x6, x7, x6, #25
and x6, x6, #0x3ffffffffffffff
extr x7, x8, x7, #19
and x7, x7, #0x3ffffffffffffff
extr x8, x9, x8, #13
and x8, x8, #0x3ffffffffffffff
lsr x9, x9, #7
add x9, x9, x16
add x27, x0, #288
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #1224
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #9
lsr x16, x16, #7
extr x1, x2, x1, #55
and x1, x1, #0x3ffffffffffffff
extr x2, x3, x2, #49
and x2, x2, #0x3ffffffffffffff
extr x3, x4, x3, #43
and x3, x3, #0x3ffffffffffffff
extr x4, x5, x4, #37
and x4, x4, #0x3ffffffffffffff
extr x5, x6, x5, #31
and x5, x5, #0x3ffffffffffffff
extr x6, x7, x6, #25
and x6, x6, #0x3ffffffffffffff
extr x7, x8, x7, #19
and x7, x7, #0x3ffffffffffffff
extr x8, x9, x8, #13
and x8, x8, #0x3ffffffffffffff
lsr x9, x9, #7
add x9, x9, x16
add x27, x0, #360
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1872
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1944
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
movz x16, #0, lsl #0
movz x17, #1, lsl #0
str x17, [x0, #432]
str x16, [x0, #440]
str x16, [x0, #448]
str x16, [x0, #456]
str x16, [x0, #464]
str x16, [x0, #472]
str x16, [x0, #480]
str x16, [x0, #488]
str x16, [x0, #496]
bl hx_p521_dbl58
add x27, x0, #576
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
lsl x10, x10, #2
lsl x11, x11, #2
lsl x12, x12, #2
lsl x13, x13, #2
lsl x14, x14, #2
lsl x15, x15, #2
lsl x19, x19, #2
lsl x20, x20, #2
lsl x21, x21, #2
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x1, x1, #1
lsl x2, x2, #1
lsl x3, x3, #1
lsl x4, x4, #1
lsl x5, x5, #1
lsl x6, x6, #1
lsl x7, x7, #1
lsl x8, x8, #1
lsl x9, x9, #1
add x27, x0, #792
bl hx_p521_mul58
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #720]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #728]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #736]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #744]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #752]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #760]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #768]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #776]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #784]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #432
bl hx_p521_mul58
umov x16, v26.d[0]
sub x16, x16, #1
mov v30.d[0], x16
20:
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #720]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #728]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #736]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #744]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #752]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #760]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #768]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #776]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #784]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #504
bl hx_p521_sqr58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #288
bl hx_p521_mul58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl hx_p521_mul58
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #15, lsl #0
movk x22, #8191, lsl #48
movn x23, #7, lsl #0
movk x23, #8191, lsl #48
sub x16, x22, x1
sub x16, x16, x10
str x16, [x0, #864]
sub x16, x23, x2
sub x16, x16, x11
str x16, [x0, #872]
sub x16, x23, x3
sub x16, x16, x12
str x16, [x0, #880]
sub x16, x23, x4
sub x16, x16, x13
str x16, [x0, #888]
sub x16, x23, x5
sub x16, x16, x14
str x16, [x0, #896]
sub x16, x23, x6
sub x16, x16, x15
str x16, [x0, #904]
sub x16, x23, x7
sub x16, x16, x19
str x16, [x0, #912]
sub x16, x23, x8
sub x16, x16, x20
str x16, [x0, #920]
sub x16, x23, x9
sub x16, x16, x21
str x16, [x0, #928]
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #792]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #800]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #808]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #816]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #824]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #832]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #840]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #848]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #856]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #720
bl hx_p521_sqr58_add
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #504]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #512]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #520]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #528]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #536]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #544]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #552]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #560]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #568]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #576
bl hx_p521_mul58
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #15, lsl #0
movk x22, #8191, lsl #48
movn x23, #7, lsl #0
movk x23, #8191, lsl #48
sub x16, x22, x1
str x16, [x0, #864]
sub x16, x23, x2
str x16, [x0, #872]
sub x16, x23, x3
str x16, [x0, #880]
sub x16, x23, x4
str x16, [x0, #888]
sub x16, x23, x5
str x16, [x0, #896]
sub x16, x23, x6
str x16, [x0, #904]
sub x16, x23, x7
str x16, [x0, #912]
sub x16, x23, x8
str x16, [x0, #920]
sub x16, x23, x9
str x16, [x0, #928]
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #720]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #728]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #736]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #744]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #752]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #760]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #768]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #776]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #784]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #792]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #800]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #808]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #816]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #824]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #832]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #840]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #848]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #856]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #792
bl hx_p521_mul58_add
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #720]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #728]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #736]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #744]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #752]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #760]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #768]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #776]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #784]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #432
bl hx_p521_mul58
umov x16, v30.d[0]
umov x17, v26.d[0]
sub x16, x17, x16
movz x17, #216, lsl #0
mul x16, x16, x17
add x17, x0, #1872
add x17, x17, x16
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #360
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
stp x1, x2, [x17, #0]
stp x3, x4, [x17, #16]
stp x5, x6, [x17, #32]
stp x7, x8, [x17, #48]
str x9, [x17, #64]
add x27, x0, #792
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
stp x1, x2, [x17, #72]
stp x3, x4, [x17, #88]
stp x5, x6, [x17, #104]
stp x7, x8, [x17, #120]
str x9, [x17, #136]
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
stp x1, x2, [x17, #144]
stp x3, x4, [x17, #160]
stp x5, x6, [x17, #176]
stp x7, x8, [x17, #192]
str x9, [x17, #208]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 20b
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #1152
lsl x16, x1, #55
str x16, [x27, #0]
lsr x16, x1, #9
str x16, [x27, #8]
lsl x16, x3, #43
str x16, [x27, #16]
lsr x16, x3, #21
str x16, [x27, #24]
lsl x16, x5, #31
str x16, [x27, #32]
lsr x16, x5, #33
str x16, [x27, #40]
lsl x16, x7, #19
str x16, [x27, #48]
lsr x16, x7, #45
str x16, [x27, #56]
lsl x16, x9, #62
lsr x16, x16, #55
str x16, [x27, #64]
lsr x16, x9, #2
str x16, [x27, #72]
lsl x16, x2, #49
str x16, [x27, #80]
lsr x16, x2, #15
str x16, [x27, #88]
lsl x16, x4, #37
str x16, [x27, #96]
lsr x16, x4, #27
str x16, [x27, #104]
lsl x16, x6, #25
str x16, [x27, #112]
lsr x16, x6, #39
str x16, [x27, #120]
lsl x16, x8, #13
str x16, [x27, #128]
lsr x16, x8, #51
str x16, [x27, #136]
umov x30, v24.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.globl hx_p521_dbl58
hx_p521_dbl58:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v31.d[0], x30
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl hx_p521_sqr58
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #576
bl hx_p521_sqr58
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #15, lsl #0
movk x22, #8191, lsl #48
movn x23, #7, lsl #0
movk x23, #8191, lsl #48
sub x16, x22, x1
sub x16, x16, x10
str x16, [x0, #864]
sub x16, x23, x2
sub x16, x16, x11
str x16, [x0, #872]
sub x16, x23, x3
sub x16, x16, x12
str x16, [x0, #880]
sub x16, x23, x4
sub x16, x16, x13
str x16, [x0, #888]
sub x16, x23, x5
sub x16, x16, x14
str x16, [x0, #896]
sub x16, x23, x6
sub x16, x16, x15
str x16, [x0, #904]
sub x16, x23, x7
sub x16, x16, x19
str x16, [x0, #912]
sub x16, x23, x8
sub x16, x16, x20
str x16, [x0, #920]
sub x16, x23, x9
sub x16, x16, x21
str x16, [x0, #928]
add x27, x0, #360
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
ldr x16, [x0, #432]
add x1, x1, x16
ldr x16, [x0, #440]
add x2, x2, x16
ldr x16, [x0, #448]
add x3, x3, x16
ldr x16, [x0, #456]
add x4, x4, x16
ldr x16, [x0, #464]
add x5, x5, x16
ldr x16, [x0, #472]
add x6, x6, x16
ldr x16, [x0, #480]
add x7, x7, x16
ldr x16, [x0, #488]
add x8, x8, x16
ldr x16, [x0, #496]
add x9, x9, x16
add x27, x0, #432
bl hx_p521_sqr58_add
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
ldr x16, [x0, #504]
add x10, x10, x16
ldr x16, [x0, #512]
add x11, x11, x16
ldr x16, [x0, #520]
add x12, x12, x16
ldr x16, [x0, #528]
add x13, x13, x16
ldr x16, [x0, #536]
add x14, x14, x16
ldr x16, [x0, #544]
add x15, x15, x16
ldr x16, [x0, #552]
add x19, x19, x16
ldr x16, [x0, #560]
add x20, x20, x16
ldr x16, [x0, #568]
add x21, x21, x16
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #504]
add x1, x1, x22
sub x1, x1, x16
ldr x16, [x0, #512]
add x2, x2, x23
sub x2, x2, x16
ldr x16, [x0, #520]
add x3, x3, x23
sub x3, x3, x16
ldr x16, [x0, #528]
add x4, x4, x23
sub x4, x4, x16
ldr x16, [x0, #536]
add x5, x5, x23
sub x5, x5, x16
ldr x16, [x0, #544]
add x6, x6, x23
sub x6, x6, x16
ldr x16, [x0, #552]
add x7, x7, x23
sub x7, x7, x16
ldr x16, [x0, #560]
add x8, x8, x23
sub x8, x8, x16
ldr x16, [x0, #568]
add x9, x9, x23
sub x9, x9, x16
add x27, x0, #648
bl hx_p521_mul58
add x27, x0, #576
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
lsl x10, x10, #2
lsl x11, x11, #2
lsl x12, x12, #2
lsl x13, x13, #2
lsl x14, x14, #2
lsl x15, x15, #2
lsl x19, x19, #2
lsl x20, x20, #2
lsl x21, x21, #2
add x27, x0, #288
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #720
bl hx_p521_mul58
add x27, x0, #576
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x1, x1, #1
lsl x2, x2, #1
lsl x3, x3, #1
lsl x4, x4, #1
lsl x5, x5, #1
lsl x6, x6, #1
lsl x7, x7, #1
lsl x8, x8, #1
lsl x9, x9, #1
add x27, x0, #792
bl hx_p521_sqr58
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x1, x1, #1
lsl x2, x2, #1
lsl x3, x3, #1
lsl x4, x4, #1
lsl x5, x5, #1
lsl x6, x6, #1
lsl x7, x7, #1
lsl x8, x8, #1
lsl x9, x9, #1
movn x22, #15, lsl #0
movk x22, #8191, lsl #48
movn x23, #7, lsl #0
movk x23, #8191, lsl #48
sub x16, x22, x1
str x16, [x0, #864]
sub x16, x23, x2
str x16, [x0, #872]
sub x16, x23, x3
str x16, [x0, #880]
sub x16, x23, x4
str x16, [x0, #888]
sub x16, x23, x5
str x16, [x0, #896]
sub x16, x23, x6
str x16, [x0, #904]
sub x16, x23, x7
str x16, [x0, #912]
sub x16, x23, x8
str x16, [x0, #920]
sub x16, x23, x9
str x16, [x0, #928]
add x27, x0, #648
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #1
add x1, x1, x16
lsl x16, x2, #1
add x2, x2, x16
lsl x16, x3, #1
add x3, x3, x16
lsl x16, x4, #1
add x4, x4, x16
lsl x16, x5, #1
add x5, x5, x16
lsl x16, x6, #1
add x6, x6, x16
lsl x16, x7, #1
add x7, x7, x16
lsl x16, x8, #1
add x8, x8, x16
lsl x16, x9, #1
add x9, x9, x16
add x27, x0, #288
bl hx_p521_sqr58_add
add x27, x0, #792
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x1, x1, #1
lsl x2, x2, #1
lsl x3, x3, #1
lsl x4, x4, #1
lsl x5, x5, #1
lsl x6, x6, #1
lsl x7, x7, #1
lsl x8, x8, #1
lsl x9, x9, #1
movn x22, #15, lsl #0
movk x22, #8191, lsl #48
movn x23, #7, lsl #0
movk x23, #8191, lsl #48
sub x16, x22, x1
str x16, [x0, #864]
sub x16, x23, x2
str x16, [x0, #872]
sub x16, x23, x3
str x16, [x0, #880]
sub x16, x23, x4
str x16, [x0, #888]
sub x16, x23, x5
str x16, [x0, #896]
sub x16, x23, x6
str x16, [x0, #904]
sub x16, x23, x7
str x16, [x0, #912]
sub x16, x23, x8
str x16, [x0, #920]
sub x16, x23, x9
str x16, [x0, #928]
add x27, x0, #720
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #288]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #296]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #304]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #312]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #320]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #328]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #336]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #344]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #352]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #648
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #1
add x1, x1, x16
lsl x16, x2, #1
add x2, x2, x16
lsl x16, x3, #1
add x3, x3, x16
lsl x16, x4, #1
add x4, x4, x16
lsl x16, x5, #1
add x5, x5, x16
lsl x16, x6, #1
add x6, x6, x16
lsl x16, x7, #1
add x7, x7, x16
lsl x16, x8, #1
add x8, x8, x16
lsl x16, x9, #1
add x9, x9, x16
add x27, x0, #360
bl hx_p521_mul58_add
umov x30, v31.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.globl hx_p521_sqr58
hx_p521_sqr58:
add x10, x1, x1
add x11, x2, x2
add x12, x3, x3
add x13, x4, x4
add x14, x5, x5
add x15, x6, x6
add x19, x7, x7
add x20, x8, x8
add x21, x9, x9
mul x22, x11, x21
umulh x23, x11, x21
mul x24, x12, x20
umulh x17, x12, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x19
umulh x17, x13, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x15
umulh x17, x14, x15
adds x22, x22, x24
adc x23, x23, x17
mul x24, x1, x1
umulh x17, x1, x1
adds x22, x22, x24
adc x23, x23, x17
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #0]
lsr x26, x23, #58
mul x22, x10, x2
umulh x23, x10, x2
mul x24, x12, x21
umulh x17, x12, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x20
umulh x17, x13, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x19
umulh x17, x14, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x6
umulh x17, x15, x6
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #8]
lsr x26, x23, #58
mul x22, x10, x3
umulh x23, x10, x3
mul x24, x13, x21
umulh x17, x13, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x20
umulh x17, x14, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x19
umulh x17, x15, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x2, x2
umulh x17, x2, x2
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #16]
lsr x26, x23, #58
mul x22, x10, x4
umulh x23, x10, x4
mul x24, x11, x3
umulh x17, x11, x3
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x21
umulh x17, x14, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x20
umulh x17, x15, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x7
umulh x17, x19, x7
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #24]
lsr x26, x23, #58
mul x22, x10, x5
umulh x23, x10, x5
mul x24, x11, x4
umulh x17, x11, x4
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x21
umulh x17, x15, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x20
umulh x17, x19, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x3, x3
umulh x17, x3, x3
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #32]
lsr x26, x23, #58
mul x22, x10, x6
umulh x23, x10, x6
mul x24, x11, x5
umulh x17, x11, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x4
umulh x17, x12, x4
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x21
umulh x17, x19, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x20, x8
umulh x17, x20, x8
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #40]
lsr x26, x23, #58
mul x22, x10, x7
umulh x23, x10, x7
mul x24, x11, x6
umulh x17, x11, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x5
umulh x17, x12, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x20, x21
umulh x17, x20, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x4, x4
umulh x17, x4, x4
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #48]
lsr x26, x23, #58
mul x22, x10, x8
umulh x23, x10, x8
mul x24, x11, x7
umulh x17, x11, x7
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x6
umulh x17, x12, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x5
umulh x17, x13, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x21, x9
umulh x17, x21, x9
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #56]
lsr x26, x23, #58
mul x22, x10, x9
umulh x23, x10, x9
mul x24, x11, x8
umulh x17, x11, x8
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x7
umulh x17, x12, x7
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x6
umulh x17, x13, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x5, x5
umulh x17, x5, x5
adds x22, x22, x24
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #64]
lsr x26, x23, #58
ldp x16, x17, [x27, #0]
extr x26, x26, x25, #57
lsl x25, x25, #1
and x25, x25, #0x3ffffffffffffff
add x16, x16, x25
add x17, x17, x26
stp x16, x17, [x27, #0]
ret
.p2align 6
.globl hx_p521_sqr58_add
hx_p521_sqr58_add:
add x10, x1, x1
add x11, x2, x2
add x12, x3, x3
add x13, x4, x4
add x14, x5, x5
add x15, x6, x6
add x19, x7, x7
add x20, x8, x8
add x21, x9, x9
mul x22, x11, x21
umulh x23, x11, x21
mul x24, x12, x20
umulh x17, x12, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x19
umulh x17, x13, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x15
umulh x17, x14, x15
adds x22, x22, x24
adc x23, x23, x17
mul x24, x1, x1
umulh x17, x1, x1
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #864]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #0]
lsr x26, x23, #58
mul x22, x10, x2
umulh x23, x10, x2
mul x24, x12, x21
umulh x17, x12, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x20
umulh x17, x13, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x19
umulh x17, x14, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x6
umulh x17, x15, x6
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #872]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #8]
lsr x26, x23, #58
mul x22, x10, x3
umulh x23, x10, x3
mul x24, x13, x21
umulh x17, x13, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x20
umulh x17, x14, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x19
umulh x17, x15, x19
adds x22, x22, x24
adc x23, x23, x17
mul x24, x2, x2
umulh x17, x2, x2
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #880]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #16]
lsr x26, x23, #58
mul x22, x10, x4
umulh x23, x10, x4
mul x24, x11, x3
umulh x17, x11, x3
adds x22, x22, x24
adc x23, x23, x17
mul x24, x14, x21
umulh x17, x14, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x20
umulh x17, x15, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x7
umulh x17, x19, x7
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #888]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #24]
lsr x26, x23, #58
mul x22, x10, x5
umulh x23, x10, x5
mul x24, x11, x4
umulh x17, x11, x4
adds x22, x22, x24
adc x23, x23, x17
mul x24, x15, x21
umulh x17, x15, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x20
umulh x17, x19, x20
adds x22, x22, x24
adc x23, x23, x17
mul x24, x3, x3
umulh x17, x3, x3
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #896]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #32]
lsr x26, x23, #58
mul x22, x10, x6
umulh x23, x10, x6
mul x24, x11, x5
umulh x17, x11, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x4
umulh x17, x12, x4
adds x22, x22, x24
adc x23, x23, x17
mul x24, x19, x21
umulh x17, x19, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x20, x8
umulh x17, x20, x8
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #904]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #40]
lsr x26, x23, #58
mul x22, x10, x7
umulh x23, x10, x7
mul x24, x11, x6
umulh x17, x11, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x5
umulh x17, x12, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x20, x21
umulh x17, x20, x21
adds x22, x22, x24
adc x23, x23, x17
mul x24, x4, x4
umulh x17, x4, x4
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #912]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #48]
lsr x26, x23, #58
mul x22, x10, x8
umulh x23, x10, x8
mul x24, x11, x7
umulh x17, x11, x7
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x6
umulh x17, x12, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x5
umulh x17, x13, x5
adds x22, x22, x24
adc x23, x23, x17
mul x24, x21, x9
umulh x17, x21, x9
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #920]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #56]
lsr x26, x23, #58
mul x22, x10, x9
umulh x23, x10, x9
mul x24, x11, x8
umulh x17, x11, x8
adds x22, x22, x24
adc x23, x23, x17
mul x24, x12, x7
umulh x17, x12, x7
adds x22, x22, x24
adc x23, x23, x17
mul x24, x13, x6
umulh x17, x13, x6
adds x22, x22, x24
adc x23, x23, x17
mul x24, x5, x5
umulh x17, x5, x5
adds x22, x22, x24
adc x23, x23, x17
ldr x16, [x0, #928]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #64]
lsr x26, x23, #58
ldp x16, x17, [x27, #0]
extr x26, x26, x25, #57
lsl x25, x25, #1
and x25, x25, #0x3ffffffffffffff
add x16, x16, x25
add x17, x17, x26
stp x16, x17, [x27, #0]
ret
.p2align 6
.globl hx_p521_mul58
hx_p521_mul58:
mul x25, x1, x10
umulh x26, x1, x10
stp x25, x26, [x0, #0]
mul x16, x2, x11
umulh x17, x2, x11
stp x16, x17, [x0, #16]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x3, x12
umulh x17, x3, x12
stp x16, x17, [x0, #32]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x4, x13
umulh x17, x4, x13
stp x16, x17, [x0, #48]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x5, x14
umulh x17, x5, x14
stp x16, x17, [x0, #64]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x6, x15
umulh x17, x6, x15
stp x16, x17, [x0, #80]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x7, x19
umulh x17, x7, x19
stp x16, x17, [x0, #96]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x8, x20
umulh x17, x8, x20
stp x16, x17, [x0, #112]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x9, x21
umulh x17, x9, x21
stp x16, x17, [x0, #128]
adds x25, x25, x16
adc x26, x26, x17
adds x25, x25, x25
adc x26, x26, x26
ldp x16, x17, [x0, #0]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #144]
ldp x16, x17, [x0, #16]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #160]
ldp x16, x17, [x0, #32]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #176]
ldp x16, x17, [x0, #48]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #192]
ldp x16, x17, [x0, #64]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #208]
ldp x16, x17, [x0, #80]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #224]
ldp x16, x17, [x0, #96]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #240]
ldp x16, x17, [x0, #112]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #256]
ldp x16, x17, [x0, #128]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #272]
ldp x22, x23, [x0, #0]
add x16, x2, x9
add x17, x11, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x8
add x17, x12, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x7
add x17, x13, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x6
add x17, x14, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
ldp x16, x17, [x0, #144]
subs x22, x22, x16
sbc x23, x23, x17
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #0]
lsr x26, x23, #58
ldp x22, x23, [x0, #80]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x3, x9
add x17, x12, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x8
add x17, x13, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x7
add x17, x14, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x2
add x17, x10, x11
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #160]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #8]
lsr x26, x23, #58
ldp x22, x23, [x0, #16]
add x16, x4, x9
add x17, x13, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x8
add x17, x14, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x6, x7
add x17, x15, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x3
add x17, x10, x12
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #176]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #16]
lsr x26, x23, #58
ldp x22, x23, [x0, #96]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x5, x9
add x17, x14, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x6, x8
add x17, x15, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x4
add x17, x10, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x3
add x17, x11, x12
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #192]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #24]
lsr x26, x23, #58
ldp x22, x23, [x0, #32]
add x16, x6, x9
add x17, x15, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x7, x8
add x17, x19, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x5
add x17, x10, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x4
add x17, x11, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #208]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #32]
lsr x26, x23, #58
ldp x22, x23, [x0, #112]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x7, x9
add x17, x19, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x6
add x17, x10, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x5
add x17, x11, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x4
add x17, x12, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #224]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #40]
lsr x26, x23, #58
ldp x22, x23, [x0, #48]
add x16, x8, x9
add x17, x20, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x7
add x17, x10, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x6
add x17, x11, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x5
add x17, x12, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #240]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #48]
lsr x26, x23, #58
ldp x22, x23, [x0, #128]
extr x23, x23, x22, #63
lsl x22, x22, #1
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x8
add x17, x10, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x7
add x17, x11, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x6
add x17, x12, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x5
add x17, x13, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #256]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #56]
lsr x26, x23, #58
ldp x22, x23, [x0, #64]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x9
add x17, x10, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x8
add x17, x11, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x7
add x17, x12, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x6
add x17, x13, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #272]
subs x22, x22, x16
sbc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #64]
lsr x26, x23, #58
ldp x16, x17, [x27, #0]
extr x26, x26, x25, #57
lsl x25, x25, #1
and x25, x25, #0x3ffffffffffffff
add x16, x16, x25
add x17, x17, x26
stp x16, x17, [x27, #0]
ret
.p2align 6
.globl hx_p521_mul58_add
hx_p521_mul58_add:
mul x25, x1, x10
umulh x26, x1, x10
stp x25, x26, [x0, #0]
mul x16, x2, x11
umulh x17, x2, x11
stp x16, x17, [x0, #16]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x3, x12
umulh x17, x3, x12
stp x16, x17, [x0, #32]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x4, x13
umulh x17, x4, x13
stp x16, x17, [x0, #48]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x5, x14
umulh x17, x5, x14
stp x16, x17, [x0, #64]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x6, x15
umulh x17, x6, x15
stp x16, x17, [x0, #80]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x7, x19
umulh x17, x7, x19
stp x16, x17, [x0, #96]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x8, x20
umulh x17, x8, x20
stp x16, x17, [x0, #112]
adds x25, x25, x16
adc x26, x26, x17
mul x16, x9, x21
umulh x17, x9, x21
stp x16, x17, [x0, #128]
adds x25, x25, x16
adc x26, x26, x17
adds x25, x25, x25
adc x26, x26, x26
ldp x16, x17, [x0, #0]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #144]
ldp x16, x17, [x0, #16]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #160]
ldp x16, x17, [x0, #32]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #176]
ldp x16, x17, [x0, #48]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #192]
ldp x16, x17, [x0, #64]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #208]
ldp x16, x17, [x0, #80]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #224]
ldp x16, x17, [x0, #96]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #240]
ldp x16, x17, [x0, #112]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #256]
ldp x16, x17, [x0, #128]
subs x25, x25, x16
sbc x26, x26, x17
stp x25, x26, [x0, #272]
ldp x22, x23, [x0, #0]
add x16, x2, x9
add x17, x11, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x8
add x17, x12, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x7
add x17, x13, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x6
add x17, x14, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
ldp x16, x17, [x0, #144]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #864]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #0]
lsr x26, x23, #58
ldp x22, x23, [x0, #80]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x3, x9
add x17, x12, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x8
add x17, x13, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x7
add x17, x14, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x2
add x17, x10, x11
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #160]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #872]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #8]
lsr x26, x23, #58
ldp x22, x23, [x0, #16]
add x16, x4, x9
add x17, x13, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x5, x8
add x17, x14, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x6, x7
add x17, x15, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x3
add x17, x10, x12
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #176]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #880]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #16]
lsr x26, x23, #58
ldp x22, x23, [x0, #96]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x5, x9
add x17, x14, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x6, x8
add x17, x15, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x4
add x17, x10, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x3
add x17, x11, x12
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #192]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #888]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #24]
lsr x26, x23, #58
ldp x22, x23, [x0, #32]
add x16, x6, x9
add x17, x15, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x7, x8
add x17, x19, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x5
add x17, x10, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x4
add x17, x11, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #208]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #896]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #32]
lsr x26, x23, #58
ldp x22, x23, [x0, #112]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x7, x9
add x17, x19, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x6
add x17, x10, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x5
add x17, x11, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x4
add x17, x12, x13
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #224]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #904]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #40]
lsr x26, x23, #58
ldp x22, x23, [x0, #48]
add x16, x8, x9
add x17, x20, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x7
add x17, x10, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x6
add x17, x11, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x5
add x17, x12, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #240]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #912]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #48]
lsr x26, x23, #58
ldp x22, x23, [x0, #128]
extr x23, x23, x22, #63
lsl x22, x22, #1
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x8
add x17, x10, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x7
add x17, x11, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x6
add x17, x12, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x5
add x17, x13, x14
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #256]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #920]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #56]
lsr x26, x23, #58
ldp x22, x23, [x0, #64]
extr x23, x23, x22, #63
lsl x22, x22, #1
add x16, x1, x9
add x17, x10, x21
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x2, x8
add x17, x11, x20
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x3, x7
add x17, x12, x19
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
add x16, x4, x6
add x17, x13, x15
mul x24, x16, x17
umulh x17, x16, x17
adds x22, x22, x24
adc x23, x23, x17
ldp x16, x17, [x0, #272]
subs x22, x22, x16
sbc x23, x23, x17
ldr x16, [x0, #928]
movz x17, #0, lsl #0
adds x22, x22, x16
adc x23, x23, x17
adds x22, x22, x25
adc x23, x23, x26
and x16, x22, #0x3ffffffffffffff
extr x25, x23, x22, #58
str x16, [x27, #64]
lsr x26, x23, #58
ldp x16, x17, [x27, #0]
extr x26, x26, x25, #57
lsl x25, x25, #1
and x25, x25, #0x3ffffffffffffff
add x16, x16, x25
add x17, x17, x26
stp x16, x17, [x27, #0]
ret
.p2align 6
.globl hx_inv9
hx_inv9:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
str x19, [x0, #5680]
str x21, [x0, #5688]
str x22, [x0, #5696]
str x23, [x0, #5704]
str x24, [x0, #5712]
str x25, [x0, #5720]
movz x11, #1, lsl #0
movz x12, #0, lsl #0
movz x1, #1, lsl #0
movz x19, #21, lsl #0
ldr x2, [x0, #5728]
str x2, [x0, #5040]
ldr x2, [x0, #5736]
str x2, [x0, #5048]
ldr x2, [x0, #5744]
str x2, [x0, #5056]
ldr x2, [x0, #5752]
str x2, [x0, #5064]
ldr x2, [x0, #5760]
str x2, [x0, #5072]
ldr x2, [x0, #5768]
str x2, [x0, #5080]
ldr x2, [x0, #5776]
str x2, [x0, #5088]
ldr x2, [x0, #5784]
str x2, [x0, #5096]
ldr x2, [x0, #5792]
str x2, [x0, #5104]
str x12, [x0, #5112]
ldr x2, [x0, #5800]
str x2, [x0, #5128]
ldr x2, [x0, #5808]
str x2, [x0, #5136]
ldr x2, [x0, #5816]
str x2, [x0, #5144]
ldr x2, [x0, #5824]
str x2, [x0, #5152]
ldr x2, [x0, #5832]
str x2, [x0, #5160]
ldr x2, [x0, #5840]
str x2, [x0, #5168]
ldr x2, [x0, #5848]
str x2, [x0, #5176]
ldr x2, [x0, #5856]
str x2, [x0, #5184]
ldr x2, [x0, #5864]
str x2, [x0, #5192]
str x12, [x0, #5200]
str x12, [x0, #5216]
str x12, [x0, #5224]
str x12, [x0, #5232]
str x12, [x0, #5240]
str x12, [x0, #5248]
str x12, [x0, #5256]
str x12, [x0, #5264]
str x12, [x0, #5272]
str x12, [x0, #5280]
str x12, [x0, #5288]
ldr x2, [x0, #5872]
str x2, [x0, #5304]
ldr x2, [x0, #5880]
str x2, [x0, #5312]
ldr x2, [x0, #5888]
str x2, [x0, #5320]
ldr x2, [x0, #5896]
str x2, [x0, #5328]
ldr x2, [x0, #5904]
str x2, [x0, #5336]
ldr x2, [x0, #5912]
str x2, [x0, #5344]
ldr x2, [x0, #5920]
str x2, [x0, #5352]
ldr x2, [x0, #5928]
str x2, [x0, #5360]
ldr x2, [x0, #5936]
str x2, [x0, #5368]
str x12, [x0, #5376]
20:
sub x19, x19, #1
movz x11, #1, lsl #0
movz x12, #0, lsl #0
ldr x2, [x0, #5040]
ldr x3, [x0, #5128]
movz x4, #1, lsl #0
movz x5, #0, lsl #0
movz x6, #0, lsl #0
movz x7, #1, lsl #0
mov v31.d[0], x30
bl hx_divsteps59
umov x30, v31.d[0]
movz x24, #5032, lsl #0
add x24, x24, x0
movz x21, #5120, lsl #0
add x21, x21, x0
movz x22, #10, lsl #0
mov v31.d[0], x30
bl hx_inv_fg
umov x30, v31.d[0]
str x1, [x0, #5384]
movz x21, #5296, lsl #0
add x21, x21, x0
movz x1, #5728, lsl #0
add x1, x1, x0
movz x22, #9, lsl #0
ldr x8, [x0, #5944]
movz x24, #5208, lsl #0
add x0, x0, x24
mov v31.d[0], x30
bl hx_inv_ab
umov x30, v31.d[0]
movz x17, #5280, lsl #0
sub x0, x0, x17
ldr x1, [x0, #5384]
cbnz x19, 20b
movz x12, #0, lsl #0
ldr x3, [x0, #5288]
lsr x9, x3, #63
sub x9, x12, x9
ldr x3, [x0, #5216]
ldr x2, [x0, #5728]
and x2, x2, x9
adds x3, x3, x2
str x3, [x0, #5216]
ldr x3, [x0, #5224]
ldr x2, [x0, #5736]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5224]
ldr x3, [x0, #5232]
ldr x2, [x0, #5744]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5232]
ldr x3, [x0, #5240]
ldr x2, [x0, #5752]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5240]
ldr x3, [x0, #5248]
ldr x2, [x0, #5760]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5248]
ldr x3, [x0, #5256]
ldr x2, [x0, #5768]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5256]
ldr x3, [x0, #5264]
ldr x2, [x0, #5776]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5264]
ldr x3, [x0, #5272]
ldr x2, [x0, #5784]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5272]
ldr x3, [x0, #5280]
ldr x2, [x0, #5792]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5280]
ldr x3, [x0, #5288]
add x2, x12, x12
adcs x3, x3, x2
str x3, [x0, #5288]
ldr x3, [x0, #5216]
ldr x2, [x0, #5728]
subs x3, x3, x2
str x3, [x0, #5216]
ldr x3, [x0, #5224]
ldr x2, [x0, #5736]
sbcs x3, x3, x2
str x3, [x0, #5224]
ldr x3, [x0, #5232]
ldr x2, [x0, #5744]
sbcs x3, x3, x2
str x3, [x0, #5232]
ldr x3, [x0, #5240]
ldr x2, [x0, #5752]
sbcs x3, x3, x2
str x3, [x0, #5240]
ldr x3, [x0, #5248]
ldr x2, [x0, #5760]
sbcs x3, x3, x2
str x3, [x0, #5248]
ldr x3, [x0, #5256]
ldr x2, [x0, #5768]
sbcs x3, x3, x2
str x3, [x0, #5256]
ldr x3, [x0, #5264]
ldr x2, [x0, #5776]
sbcs x3, x3, x2
str x3, [x0, #5264]
ldr x3, [x0, #5272]
ldr x2, [x0, #5784]
sbcs x3, x3, x2
str x3, [x0, #5272]
ldr x3, [x0, #5280]
ldr x2, [x0, #5792]
sbcs x3, x3, x2
str x3, [x0, #5280]
ldr x3, [x0, #5288]
add x2, x12, x12
sbcs x3, x3, x2
str x3, [x0, #5288]
ldr x3, [x0, #5288]
lsr x9, x3, #63
sub x9, x12, x9
ldr x3, [x0, #5216]
ldr x2, [x0, #5728]
and x2, x2, x9
adds x3, x3, x2
str x3, [x0, #5216]
ldr x3, [x0, #5224]
ldr x2, [x0, #5736]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5224]
ldr x3, [x0, #5232]
ldr x2, [x0, #5744]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5232]
ldr x3, [x0, #5240]
ldr x2, [x0, #5752]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5240]
ldr x3, [x0, #5248]
ldr x2, [x0, #5760]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5248]
ldr x3, [x0, #5256]
ldr x2, [x0, #5768]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5256]
ldr x3, [x0, #5264]
ldr x2, [x0, #5776]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5264]
ldr x3, [x0, #5272]
ldr x2, [x0, #5784]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5272]
ldr x3, [x0, #5280]
ldr x2, [x0, #5792]
and x2, x2, x9
adcs x3, x3, x2
str x3, [x0, #5280]
ldr x3, [x0, #5288]
add x2, x12, x12
adcs x3, x3, x2
str x3, [x0, #5288]
str x12, [x0, #5128]
str x12, [x0, #5136]
str x12, [x0, #5144]
str x12, [x0, #5152]
str x12, [x0, #5160]
str x12, [x0, #5168]
str x12, [x0, #5176]
str x12, [x0, #5184]
str x12, [x0, #5192]
movz x7, #0, lsl #0
ldr x8, [x0, #5128]
ldr x9, [x0, #5136]
ldr x10, [x0, #5144]
ldr x11, [x0, #5152]
ldr x12, [x0, #5160]
ldr x13, [x0, #5168]
ldr x14, [x0, #5176]
ldr x15, [x0, #5184]
ldr x21, [x0, #5192]
ldr x2, [x0, #5216]
subs x8, x8, x2
ldr x2, [x0, #5224]
sbcs x9, x9, x2
ldr x2, [x0, #5232]
sbcs x10, x10, x2
ldr x2, [x0, #5240]
sbcs x11, x11, x2
ldr x2, [x0, #5248]
sbcs x12, x12, x2
ldr x2, [x0, #5256]
sbcs x13, x13, x2
ldr x2, [x0, #5264]
sbcs x14, x14, x2
ldr x2, [x0, #5272]
sbcs x15, x15, x2
ldr x2, [x0, #5280]
sbcs x21, x21, x2
sbc x17, x7, x7
ldr x2, [x0, #5728]
and x2, x2, x17
adds x8, x8, x2
ldr x2, [x0, #5736]
and x2, x2, x17
adcs x9, x9, x2
ldr x2, [x0, #5744]
and x2, x2, x17
adcs x10, x10, x2
ldr x2, [x0, #5752]
and x2, x2, x17
adcs x11, x11, x2
ldr x2, [x0, #5760]
and x2, x2, x17
adcs x12, x12, x2
ldr x2, [x0, #5768]
and x2, x2, x17
adcs x13, x13, x2
ldr x2, [x0, #5776]
and x2, x2, x17
adcs x14, x14, x2
ldr x2, [x0, #5784]
and x2, x2, x17
adcs x15, x15, x2
ldr x2, [x0, #5792]
and x2, x2, x17
adcs x21, x21, x2
str x8, [x0, #2152]
str x9, [x0, #2160]
str x10, [x0, #2168]
str x11, [x0, #2176]
str x12, [x0, #2184]
str x13, [x0, #2192]
str x14, [x0, #2200]
str x15, [x0, #2208]
str x21, [x0, #2216]
movz x12, #0, lsl #0
ldr x3, [x0, #5112]
lsr x3, x3, #63
sub x3, x12, x3
ldr x1, [x0, #5216]
ldr x2, [x0, #2152]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2152]
ldr x1, [x0, #5224]
ldr x2, [x0, #2160]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2160]
ldr x1, [x0, #5232]
ldr x2, [x0, #2168]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2168]
ldr x1, [x0, #5240]
ldr x2, [x0, #2176]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2176]
ldr x1, [x0, #5248]
ldr x2, [x0, #2184]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2184]
ldr x1, [x0, #5256]
ldr x2, [x0, #2192]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2192]
ldr x1, [x0, #5264]
ldr x2, [x0, #2200]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2200]
ldr x1, [x0, #5272]
ldr x2, [x0, #2208]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2208]
ldr x1, [x0, #5280]
ldr x2, [x0, #2216]
eor x2, x2, x1
and x2, x2, x3
eor x1, x1, x2
str x1, [x0, #2216]
ldr x19, [x0, #5680]
ldr x21, [x0, #5688]
ldr x22, [x0, #5696]
ldr x23, [x0, #5704]
ldr x24, [x0, #5712]
ldr x25, [x0, #5720]
ldp x29, x30, [sp], #16
ret
.p2align 6
.globl hx_divsteps59
hx_divsteps59:
movz x13, #16384, lsl #16
movk x13, #8192, lsl #32
movk x13, #8192, lsl #48
movz x17, #16384, lsl #0
movz x12, #1, lsl #0
sub x1, x12, x1
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mov x4, x8
mov x5, x11
mov x6, x10
mov x7, x9
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mul x16, x10, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x9, x6, x16
mul x16, x10, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x9, x7, x16
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mul x16, x10, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x9, x6, x16
mul x16, x10, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x9, x7, x16
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #2, #0, ne
csel x10, x11, x10, mi
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #2, #0, ne
csel x9, x11, x9, mi
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, mi
sub x12, x1, #2
csneg x1, x12, x1, pl
add x8, x8, x13
add x9, x9, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x10, x9, #47
sub x10, x10, x17
ubfx x9, x9, #31, #16
sub x9, x9, x17
mul x16, x9, x4
mul x12, x11, x6
madd x4, x8, x4, x12
madd x6, x10, x6, x16
mul x16, x9, x5
mul x12, x11, x7
madd x5, x8, x5, x12
madd x7, x10, x7, x16
movz x12, #1, lsl #0
sub x1, x12, x1
ret
.p2align 6
.globl hx_inv_fg
hx_inv_fg:
asr x9, x4, #63
asr x10, x5, #63
asr x11, x6, #63
asr x12, x7, #63
movz x13, #0, lsl #0
movz x14, #0, lsl #0
20:
ldr x2, [x24, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
umulh x16, x4, x2
and x17, x2, x9
sub x16, x16, x17
mul x17, x5, x3
adds x8, x8, x17
umulh x17, x5, x3
adc x16, x16, x17
and x17, x3, x10
sub x16, x16, x17
asr x17, x13, #63
adds x8, x8, x13
adc x13, x16, x17
extr x17, x8, x15, #59
str x17, [x24, #0]
mov x15, x8
mul x8, x6, x2
umulh x16, x6, x2
and x17, x2, x11
sub x16, x16, x17
mul x17, x7, x3
adds x8, x8, x17
umulh x17, x7, x3
adc x16, x16, x17
and x17, x3, x12
sub x16, x16, x17
asr x17, x14, #63
adds x8, x8, x14
adc x14, x16, x17
extr x17, x8, x23, #59
str x17, [x21, #0]
mov x23, x8
add x24, x24, #8
add x21, x21, #8
sub x22, x22, #1
cbnz x22, 20b
asr x17, x15, #59
str x17, [x24, #0]
asr x17, x23, #59
str x17, [x21, #0]
ret
.p2align 6
.globl hx_inv_ab
hx_inv_ab:
asr x9, x4, #63
asr x10, x5, #63
asr x11, x6, #63
asr x12, x7, #63
movz x13, #0, lsl #0
movz x14, #0, lsl #0
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x24, x4, x2
madd x24, x5, x3, x24
mul x24, x24, x8
mul x25, x6, x2
madd x25, x7, x3, x25
mul x25, x25, x8
movz x15, #0, lsl #0
movz x23, #0, lsl #0
20:
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
umulh x16, x4, x2
and x17, x2, x9
sub x16, x16, x17
mul x17, x5, x3
adds x8, x8, x17
umulh x17, x5, x3
adc x16, x16, x17
and x17, x3, x10
sub x16, x16, x17
asr x17, x13, #63
adds x8, x8, x13
adc x13, x16, x17
ldr x17, [x1, #0]
mul x16, x24, x17
umulh x17, x24, x17
adds x16, x16, x15
csinc x17, x17, x17, lo
adds x8, x8, x16
csinc x15, x17, x17, lo
str x8, [x0, #0]
mul x8, x6, x2
umulh x16, x6, x2
and x17, x2, x11
sub x16, x16, x17
mul x17, x7, x3
adds x8, x8, x17
umulh x17, x7, x3
adc x16, x16, x17
and x17, x3, x12
sub x16, x16, x17
asr x17, x14, #63
adds x8, x8, x14
adc x14, x16, x17
ldr x17, [x1, #0]
mul x16, x25, x17
umulh x17, x25, x17
adds x16, x16, x23
csinc x17, x17, x17, lo
adds x8, x8, x16
csinc x23, x17, x17, lo
str x8, [x21, #0]
add x0, x0, #8
add x21, x21, #8
add x1, x1, #8
sub x22, x22, #1
cbnz x22, 20b
ldr x2, [x0, #8]
ldr x3, [x21, #8]
mul x8, x4, x2
madd x8, x5, x3, x8
add x8, x8, x13
asr x16, x8, #63
adds x8, x8, x15
csinc x16, x16, x16, lo
str x8, [x0, #0]
str x16, [x0, #8]
mul x8, x6, x2
madd x8, x7, x3, x8
add x8, x8, x14
asr x16, x8, #63
adds x8, x8, x23
csinc x16, x16, x16, lo
str x8, [x21, #0]
str x16, [x21, #8]
ret
.p2align 6
.globl hx_p521_tback58
hx_p521_tback58:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
mov v24.d[0], x30
add x27, x0, #1152
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsl x16, x1, #9
lsr x16, x16, #7
extr x1, x2, x1, #55
and x1, x1, #0x3ffffffffffffff
extr x2, x3, x2, #49
and x2, x2, #0x3ffffffffffffff
extr x3, x4, x3, #43
and x3, x3, #0x3ffffffffffffff
extr x4, x5, x4, #37
and x4, x4, #0x3ffffffffffffff
extr x5, x6, x5, #31
and x5, x5, #0x3ffffffffffffff
extr x6, x7, x6, #25
and x6, x6, #0x3ffffffffffffff
extr x7, x8, x7, #19
and x7, x7, #0x3ffffffffffffff
extr x8, x9, x8, #13
and x8, x8, #0x3ffffffffffffff
lsr x9, x9, #7
add x9, x9, x16
add x27, x0, #432
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
umov x16, v26.d[0]
sub x16, x16, #1
mov v30.d[0], x16
20:
umov x16, v30.d[0]
movz x17, #216, lsl #0
mul x16, x16, x17
add x17, x0, #1872
add x17, x17, x16
ldp x1, x2, [x17, #0]
ldp x3, x4, [x17, #16]
ldp x5, x6, [x17, #32]
ldp x7, x8, [x17, #48]
ldr x9, [x17, #64]
add x27, x0, #720
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
ldp x1, x2, [x17, #72]
ldp x3, x4, [x17, #88]
ldp x5, x6, [x17, #104]
ldp x7, x8, [x17, #120]
ldr x9, [x17, #136]
add x27, x0, #792
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
ldp x1, x2, [x17, #144]
ldp x3, x4, [x17, #160]
ldp x5, x6, [x17, #176]
ldp x7, x8, [x17, #192]
ldr x9, [x17, #208]
add x27, x0, #288
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
add x27, x0, #288
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
ldr x16, [x0, #720]
add x10, x10, x22
sub x10, x10, x16
ldr x16, [x0, #728]
add x11, x11, x23
sub x11, x11, x16
ldr x16, [x0, #736]
add x12, x12, x23
sub x12, x12, x16
ldr x16, [x0, #744]
add x13, x13, x23
sub x13, x13, x16
ldr x16, [x0, #752]
add x14, x14, x23
sub x14, x14, x16
ldr x16, [x0, #760]
add x15, x15, x23
sub x15, x15, x16
ldr x16, [x0, #768]
add x19, x19, x23
sub x19, x19, x16
ldr x16, [x0, #776]
add x20, x20, x23
sub x20, x20, x16
ldr x16, [x0, #784]
add x21, x21, x23
sub x21, x21, x16
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #432
bl hx_p521_mul58
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl hx_p521_sqr58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #720
bl hx_p521_mul58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #432
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #504
bl hx_p521_mul58
add x27, x0, #504
ldp x10, x11, [x27, #0]
ldp x12, x13, [x27, #16]
ldp x14, x15, [x27, #32]
ldp x19, x20, [x27, #48]
ldr x21, [x27, #64]
add x27, x0, #792
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
add x27, x0, #792
bl hx_p521_mul58
umov x16, v30.d[0]
movz x17, #216, lsl #0
mul x16, x16, x17
add x17, x0, #1872
add x17, x17, x16
add x27, x0, #720
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
stp x1, x2, [x17, #0]
stp x3, x4, [x17, #16]
stp x5, x6, [x17, #32]
stp x7, x8, [x17, #48]
str x9, [x17, #64]
add x27, x0, #792
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
stp x1, x2, [x17, #72]
stp x3, x4, [x17, #88]
stp x5, x6, [x17, #104]
stp x7, x8, [x17, #120]
str x9, [x17, #136]
umov x16, v30.d[0]
sub x16, x16, #1
mov v30.d[0], x16
cbnz x16, 20b
umov x30, v24.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.globl hx_p521_start58
hx_p521_start58:
add x24, x0, #512
add x25, x0, #1024
add x26, x0, #1536
ldp x2, x3, [x0, #368]
ldr q0, [x25, #128]
ldp x5, x6, [x0, #384]
ldr q1, [x0, #80]
ldp x8, x9, [x0, #400]
add v2.2d, v0.2d, v1.2d
ldp x1, x4, [x0, #416]
str q2, [x0, #0]
ldr x7, [x0, #432]
shl v3.2d, v0.2d, #1
add x10, x2, x2
add v4.2d, v0.2d, v3.2d
add x11, x3, x3
add x12, x4, x4
ushr v5.2d, v4.2d, #3
add x13, x5, x5
ldr q6, [x26, #272]
add x14, x6, x6
add v7.2d, v6.2d, v5.2d
add x15, x7, x7
ushr v16.2d, v1.2d, #3
add x16, x8, x8
shl v17.2d, v16.2d, #1
add x17, x9, x9
mul x19, x1, x1
add v18.2d, v17.2d, v16.2d
umulh x20, x1, x1
sub v19.2d, v7.2d, v18.2d
mul x21, x10, x17
ldr q20, [x25, #144]
umulh x22, x10, x17
ldr q21, [x0, #96]
adds x19, x19, x21
add v22.2d, v20.2d, v21.2d
adc x20, x20, x22
str q22, [x0, #16]
mul x21, x11, x16
umulh x22, x11, x16
shl v23.2d, v20.2d, #1
adds x19, x19, x21
add v24.2d, v20.2d, v23.2d
adc x20, x20, x22
ushr v25.2d, v24.2d, #3
mul x21, x12, x15
ldr q26, [x26, #288]
umulh x22, x12, x15
add v2.2d, v26.2d, v25.2d
adds x19, x19, x21
adc x20, x20, x22
ushr v0.2d, v21.2d, #3
mul x21, x13, x14
shl v3.2d, v0.2d, #1
umulh x22, x13, x14
add v4.2d, v3.2d, v0.2d
adds x19, x19, x21
sub v6.2d, v2.2d, v4.2d
adc x20, x20, x22
ldr q1, [x25, #160]
str x19, [x26, #128]
ldr q17, [x0, #112]
str x20, [x26, #48]
mul x19, x1, x10
add v16.2d, v1.2d, v17.2d
umulh x20, x1, x10
str q16, [x0, #32]
mul x21, x11, x17
shl v7.2d, v1.2d, #1
umulh x22, x11, x17
add v18.2d, v1.2d, v7.2d
adds x19, x19, x21
ushr v22.2d, v18.2d, #3
adc x20, x20, x22
mul x21, x12, x16
ldr q20, [x26, #304]
umulh x22, x12, x16
add v23.2d, v20.2d, v22.2d
adds x19, x19, x21
ushr v24.2d, v17.2d, #3
adc x20, x20, x22
shl v26.2d, v24.2d, #1
mul x21, x13, x15
add v21.2d, v26.2d, v24.2d
umulh x22, x13, x15
sub v3.2d, v23.2d, v21.2d
adds x19, x19, x21
adc x20, x20, x22
ldr q0, [x25, #176]
mul x21, x14, x6
ldr q2, [x0, #128]
umulh x22, x14, x6
add v4.2d, v0.2d, v2.2d
adds x19, x19, x21
str q4, [x0, #48]
adc x20, x20, x22
shl v16.2d, v0.2d, #1
str x19, [x26, #32]
str x20, [x26, #56]
add v1.2d, v0.2d, v16.2d
mul x19, x1, x11
ushr v7.2d, v1.2d, #3
umulh x20, x1, x11
ldr q18, [x26, #320]
mul x21, x2, x2
add v20.2d, v18.2d, v7.2d
umulh x22, x2, x2
ushr v17.2d, v2.2d, #3
adds x19, x19, x21
adc x20, x20, x22
shl v26.2d, v17.2d, #1
mul x21, x12, x17
add v24.2d, v26.2d, v17.2d
umulh x22, x12, x17
sub v23.2d, v20.2d, v24.2d
adds x19, x19, x21
ldr q21, [x25, #192]
adc x20, x20, x22
ldr q4, [x0, #144]
mul x21, x13, x16
add v0.2d, v21.2d, v4.2d
umulh x22, x13, x16
adds x19, x19, x21
str q0, [x0, #64]
adc x20, x20, x22
shl v16.2d, v21.2d, #1
mul x21, x14, x15
add v1.2d, v21.2d, v16.2d
umulh x22, x14, x15
ushr v18.2d, v1.2d, #3
adds x19, x19, x21
ldr q2, [x26, #336]
adc x20, x20, x22
str x19, [x26, #40]
add v26.2d, v2.2d, v18.2d
str x20, [x26, #152]
ushr v17.2d, v4.2d, #3
mul x19, x1, x12
shl v20.2d, v17.2d, #1
umulh x20, x1, x12
add v24.2d, v20.2d, v17.2d
mul x21, x2, x11
sub v0.2d, v26.2d, v24.2d
umulh x22, x2, x11
zip1 v21.2d, v23.2d, v19.2d
adds x19, x19, x21
adc x20, x20, x22
ext v16.16b, v23.16b, v6.16b, #8
mul x21, x13, x17
zip1 v1.2d, v0.2d, v3.2d
umulh x22, x13, x17
zip2 v2.2d, v3.2d, v19.2d
adds x19, x19, x21
ext v4.16b, v6.16b, v6.16b, #8
adc x20, x20, x22
ushl v20.2d, v2.2d, v29.2d
mul x21, x14, x16
umulh x22, x14, x16
and v17.16b, v19.16b, v30.16b
adds x19, x19, x21
orr v26.16b, v17.16b, v17.16b
adc x20, x20, x22
usra v26.2d, v21.2d, #58
mul x21, x15, x7
and v24.16b, v6.16b, v30.16b
umulh x22, x15, x7
orr v2.16b, v24.16b, v24.16b
adds x19, x19, x21
usra v2.2d, v16.2d, #58
adc x20, x20, x22
str x19, [x26, #136]
and v19.16b, v3.16b, v31.16b
str x20, [x26, #80]
orr v21.16b, v19.16b, v19.16b
mul x19, x1, x13
usra v21.2d, v1.2d, #58
umulh x20, x1, x13
and v6.16b, v23.16b, v30.16b
mul x21, x2, x12
add v16.2d, v6.2d, v20.2d
umulh x22, x2, x12
adds x19, x19, x21
and v3.16b, v0.16b, v30.16b
adc x20, x20, x22
orr v1.16b, v3.16b, v3.16b
mul x21, x3, x3
usra v1.2d, v4.2d, #58
umulh x22, x3, x3
shl v23.2d, v26.2d, #3
adds x19, x19, x21
shl v0.2d, v2.2d, #3
adc x20, x20, x22
mul x21, x14, x17
shl v4.2d, v21.2d, #3
umulh x22, x14, x17
shl v26.2d, v16.2d, #3
adds x19, x19, x21
shl v2.2d, v1.2d, #3
adc x20, x20, x22
stp q23, q0, [x0, #80]
mul x21, x15, x16
stp q4, q26, [x0, #112]
umulh x22, x15, x16
str q2, [x0, #144]
adds x19, x19, x21
adc x20, x20, x22
add v21.2d, v0.2d, v0.2d
str x19, [x26, #64]
str q21, [x0, #160]
str x20, [x26, #88]
add v16.2d, v4.2d, v4.2d
mul x19, x1, x14
str q16, [x0, #176]
umulh x20, x1, x14
add v1.2d, v23.2d, v0.2d
mul x21, x2, x13
umulh x22, x2, x13
add v21.2d, v1.2d, v4.2d
adds x19, x19, x21
str q21, [x0, #192]
adc x20, x20, x22
add v16.2d, v21.2d, v4.2d
mul x21, x3, x12
str q16, [x0, #208]
umulh x22, x3, x12
add v1.2d, v16.2d, v0.2d
adds x19, x19, x21
str q1, [x0, #224]
adc x20, x20, x22
mul x21, x15, x17
add v21.2d, v1.2d, v23.2d
umulh x22, x15, x17
str q21, [x0, #240]
adds x19, x19, x21
ext v4.16b, v26.16b, v26.16b, #8
adc x20, x20, x22
add v16.2d, v26.2d, v4.2d
mul x21, x16, x8
add v0.2d, v16.2d, v2.2d
umulh x22, x16, x8
adds x19, x19, x21
add v1.2d, v0.2d, v2.2d
adc x20, x20, x22
add v23.2d, v1.2d, v4.2d
str x19, [x26, #72]
zip1 v21.2d, v1.2d, v23.2d
str x20, [x26, #176]
str q21, [x0, #256]
mul x19, x1, x15
add v26.2d, v2.2d, v2.2d
umulh x20, x1, x15
zip1 v16.2d, v26.2d, v0.2d
mul x21, x2, x14
umulh x22, x2, x14
str q16, [x0, #272]
adds x19, x19, x21
zip1 v4.2d, v7.2d, v5.2d
adc x20, x20, x22
ext v1.16b, v7.16b, v25.16b, #8
mul x21, x3, x13
zip1 v23.2d, v18.2d, v22.2d
umulh x22, x3, x13
zip2 v21.2d, v22.2d, v5.2d
adds x19, x19, x21
adc x20, x20, x22
ext v2.16b, v25.16b, v25.16b, #8
mul x21, x4, x4
ushl v26.2d, v21.2d, v29.2d
umulh x22, x4, x4
and v0.16b, v5.16b, v30.16b
adds x19, x19, x21
usra v0.2d, v4.2d, #58
adc x20, x20, x22
and v16.16b, v25.16b, v30.16b
mul x21, x16, x17
umulh x22, x16, x17
usra v16.2d, v1.2d, #58
adds x19, x19, x21
and v21.16b, v22.16b, v31.16b
adc x20, x20, x22
usra v21.2d, v23.2d, #58
str x19, [x26, #160]
and v5.16b, v7.16b, v30.16b
str x20, [x26, #112]
add v4.2d, v5.2d, v26.2d
mul x19, x1, x16
and v25.16b, v18.16b, v30.16b
umulh x20, x1, x16
mul x21, x2, x15
usra v25.2d, v2.2d, #58
umulh x22, x2, x15
shl v1.2d, v0.2d, #3
adds x19, x19, x21
shl v22.2d, v16.2d, #3
adc x20, x20, x22
shl v23.2d, v21.2d, #3
mul x21, x3, x14
shl v7.2d, v4.2d, #3
umulh x22, x3, x14
adds x19, x19, x21
shl v5.2d, v25.2d, #3
adc x20, x20, x22
stp q1, q22, [x25, #128]
mul x21, x4, x13
stp q23, q7, [x25, #160]
umulh x22, x4, x13
str q5, [x25, #192]
adds x19, x19, x21
add v26.2d, v22.2d, v22.2d
adc x20, x20, x22
str q26, [x25, #208]
mul x21, x17, x9
umulh x22, x17, x9
add v18.2d, v23.2d, v23.2d
adds x19, x19, x21
str q18, [x25, #224]
adc x20, x20, x22
add v2.2d, v1.2d, v22.2d
str x19, [x26, #96]
add v0.2d, v2.2d, v23.2d
str x20, [x26, #120]
str q0, [x25, #240]
mul x19, x1, x17
umulh x20, x1, x17
add v16.2d, v0.2d, v23.2d
mul x21, x2, x16
str q16, [x25, #256]
umulh x22, x2, x16
add v21.2d, v16.2d, v22.2d
adds x19, x19, x21
str q21, [x25, #272]
adc x20, x20, x22
add v4.2d, v21.2d, v1.2d
mul x21, x3, x15
str q4, [x25, #288]
umulh x22, x3, x15
adds x19, x19, x21
ext v25.16b, v7.16b, v7.16b, #8
adc x20, x20, x22
add v26.2d, v7.2d, v25.2d
mul x21, x4, x14
add v18.2d, v26.2d, v5.2d
umulh x22, x4, x14
add v2.2d, v18.2d, v5.2d
adds x19, x19, x21
add v0.2d, v2.2d, v25.2d
adc x20, x20, x22
mul x21, x5, x5
zip1 v23.2d, v2.2d, v0.2d
umulh x22, x5, x5
str q23, [x25, #304]
adds x19, x19, x21
add v16.2d, v5.2d, v5.2d
adc x20, x20, x22
zip1 v22.2d, v16.2d, v18.2d
str x19, [x26, #104]
str q22, [x25, #320]
str x20, [x26, #144]
ldp q0, q1, [x26, #32]
usra v1.2d, v0.2d, #6
ldp q2, q3, [x26, #64]
usra v3.2d, v2.2d, #6
ldp q4, q5, [x26, #96]
usra v5.2d, v4.2d, #6
ldp q6, q7, [x26, #128]
ushl v16.2d, v7.2d, v27.2d
usra v16.2d, v6.2d, #6
ldp q17, q18, [x26, #160]
usra v18.2d, v17.2d, #6
stp q1, q3, [x26, #192]
stp q5, q16, [x26, #224]
str q18, [x26, #256]
ret
.p2align 6
.globl hx_p521_double58
hx_p521_double58:
ldp x2, x3, [x0, #0]
ldp q0, q1, [x26, #32]
ldp x5, x6, [x0, #16]
ldp x8, x9, [x0, #32]
ldp x1, x4, [x0, #48]
ldr x7, [x0, #64]
ldp x13, x14, [x0, #224]
ldp x10, x11, [x0, #240]
usra v1.2d, v0.2d, #6
ldr x12, [x0, #264]
mul x15, x12, x7
umulh x16, x12, x7
mul x17, x13, x7
umulh x19, x13, x7
mul x20, x14, x7
umulh x21, x14, x7
ldp q2, q3, [x26, #64]
mul x22, x11, x8
umulh x23, x11, x8
adds x15, x15, x22
adc x16, x16, x23
mul x22, x12, x8
umulh x23, x12, x8
usra v3.2d, v2.2d, #6
adds x17, x17, x22
adc x19, x19, x23
mul x22, x13, x8
umulh x23, x13, x8
adds x20, x20, x22
adc x21, x21, x23
mul x22, x10, x9
ldp q4, q5, [x26, #96]
umulh x23, x10, x9
adds x15, x15, x22
adc x16, x16, x23
mul x22, x11, x9
umulh x23, x11, x9
adds x17, x17, x22
adc x19, x19, x23
usra v5.2d, v4.2d, #6
mul x22, x12, x9
umulh x23, x12, x9
adds x20, x20, x22
adc x21, x21, x23
stp x17, x20, [x24, #128]
stp x16, x19, [x24, #144]
ldp q6, q7, [x26, #128]
stp x15, x21, [x24, #160]
ldp x13, x14, [x0, #208]
ldp x10, x11, [x0, #224]
ldr x12, [x0, #256]
mul x15, x12, x4
umulh x16, x12, x4
mul x17, x13, x4
ushl v16.2d, v7.2d, v27.2d
umulh x19, x13, x4
mul x20, x14, x4
umulh x21, x14, x4
mul x22, x11, x5
umulh x23, x11, x5
adds x15, x15, x22
adc x16, x16, x23
usra v16.2d, v6.2d, #6
mul x22, x12, x5
umulh x23, x12, x5
adds x17, x17, x22
adc x19, x19, x23
mul x22, x13, x5
umulh x23, x13, x5
ldp q17, q18, [x26, #160]
adds x20, x20, x22
adc x21, x21, x23
mul x22, x10, x6
umulh x23, x10, x6
adds x15, x15, x22
adc x16, x16, x23
mul x22, x11, x6
usra v18.2d, v17.2d, #6
umulh x23, x11, x6
adds x17, x17, x22
adc x19, x19, x23
mul x22, x12, x6
umulh x23, x12, x6
adds x20, x20, x22
adc x21, x21, x23
zip1 v19.2d, v16.2d, v1.2d
stp x17, x20, [x24, #176]
stp x16, x19, [x24, #192]
stp x15, x21, [x24, #208]
ldp x13, x14, [x0, #192]
ldp x10, x11, [x0, #208]
ldr x12, [x0, #280]
ext v20.16b, v16.16b, v3.16b, #8
mul x15, x12, x1
umulh x16, x12, x1
mul x17, x13, x1
umulh x19, x13, x1
mul x20, x14, x1
umulh x21, x14, x1
mul x22, x11, x2
zip1 v21.2d, v18.2d, v5.2d
umulh x23, x11, x2
adds x15, x15, x22
adc x16, x16, x23
mul x22, x12, x2
umulh x23, x12, x2
adds x17, x17, x22
adc x19, x19, x23
zip2 v22.2d, v5.2d, v1.2d
mul x22, x13, x2
umulh x23, x13, x2
adds x20, x20, x22
adc x21, x21, x23
mul x22, x10, x3
umulh x23, x10, x3
ext v23.16b, v3.16b, v3.16b, #8
adds x15, x15, x22
adc x16, x16, x23
mul x22, x11, x3
umulh x23, x11, x3
adds x17, x17, x22
adc x19, x19, x23
mul x22, x12, x3
ushl v24.2d, v22.2d, v29.2d
umulh x23, x12, x3
adds x20, x20, x22
adc x21, x21, x23
stp x17, x20, [x24, #224]
stp x16, x19, [x24, #240]
stp x15, x21, [x24, #256]
sub x22, x1, x4
and v25.16b, v1.16b, v30.16b
sub x1, x7, x1
sub x4, x4, x7
add x7, x22, #0
sub x22, x2, x5
sub x2, x8, x2
sub x5, x5, x8
usra v25.2d, v19.2d, #58
add x8, x22, #0
sub x22, x3, x6
sub x3, x9, x3
sub x6, x6, x9
add x9, x22, #0
ldp x10, x11, [x0, #160]
ldp x13, x14, [x0, #176]
and v26.16b, v3.16b, v30.16b
ldr x12, [x0, #272]
mul x15, x12, x4
smulh x16, x12, x4
mul x17, x13, x4
smulh x19, x13, x4
mul x20, x14, x4
smulh x21, x14, x4
usra v26.2d, v20.2d, #58
mul x22, x11, x5
smulh x23, x11, x5
adds x15, x15, x22
adc x16, x16, x23
mul x22, x12, x5
smulh x23, x12, x5
and v0.16b, v5.16b, v31.16b
adds x17, x17, x22
adc x19, x19, x23
mul x22, x13, x5
smulh x23, x13, x5
adds x20, x20, x22
adc x21, x21, x23
mul x22, x10, x6
usra v0.2d, v21.2d, #58
smulh x23, x10, x6
adds x15, x15, x22
adc x16, x16, x23
mul x22, x11, x6
smulh x23, x11, x6
adds x17, x17, x22
adc x19, x19, x23
and v2.16b, v16.16b, v30.16b
mul x22, x12, x6
smulh x23, x12, x6
adds x20, x20, x22
adc x21, x21, x23
stp x17, x20, [x0, #496]
stp x16, x19, [x24, #0]
add v4.2d, v2.2d, v24.2d
stp x15, x21, [x24, #16]
ldp x13, x14, [x0, #80]
ldr x12, [x0, #128]
ldp x10, x11, [x0, #176]
mul x15, x12, x1
smulh x16, x12, x1
mul x17, x13, x1
and v7.16b, v18.16b, v30.16b
smulh x19, x13, x1
mul x20, x14, x1
smulh x21, x14, x1
mul x22, x11, x2
smulh x23, x11, x2
adds x15, x15, x22
adc x16, x16, x23
usra v7.2d, v23.2d, #58
mul x22, x12, x2
smulh x23, x12, x2
adds x17, x17, x22
adc x19, x19, x23
mul x22, x13, x2
smulh x23, x13, x2
shl v6.2d, v25.2d, #3
adds x20, x20, x22
adc x21, x21, x23
mul x22, x10, x3
smulh x23, x10, x3
adds x15, x15, x22
adc x16, x16, x23
mul x22, x11, x3
shl v17.2d, v26.2d, #3
smulh x23, x11, x3
adds x17, x17, x22
adc x19, x19, x23
mul x22, x12, x3
smulh x23, x12, x3
adds x20, x20, x22
adc x21, x21, x23
shl v22.2d, v0.2d, #3
stp x17, x20, [x24, #32]
stp x16, x19, [x24, #48]
stp x15, x21, [x24, #64]
ldp x10, x11, [x0, #80]
ldp x13, x14, [x0, #96]
ldr x12, [x0, #136]
shl v1.2d, v4.2d, #3
mul x15, x12, x7
smulh x16, x12, x7
mul x17, x13, x7
smulh x19, x13, x7
mul x20, x14, x7
smulh x21, x14, x7
mul x22, x11, x8
shl v19.2d, v7.2d, #3
smulh x23, x11, x8
adds x15, x15, x22
adc x16, x16, x23
mul x22, x12, x8
smulh x23, x12, x8
adds x17, x17, x22
adc x19, x19, x23
stp q6, q17, [x0, #288]
mul x22, x13, x8
smulh x23, x13, x8
adds x20, x20, x22
adc x21, x21, x23
mul x22, x10, x9
smulh x23, x10, x9
stp q22, q1, [x0, #320]
adds x15, x15, x22
adc x16, x16, x23
mul x22, x11, x9
smulh x23, x11, x9
adds x17, x17, x22
adc x19, x19, x23
mul x22, x12, x9
str q19, [x0, #352]
smulh x23, x12, x9
adds x20, x20, x22
adc x21, x21, x23
stp x17, x20, [x24, #80]
stp x16, x19, [x24, #96]
stp x15, x21, [x24, #112]
ldp x2, x3, [x0, #288]
ldr q0, [x0, #496]
ldp x5, x6, [x0, #304]
ldp q1, q2, [x24, #0]
ldp x8, x9, [x0, #320]
ldp x1, x4, [x0, #336]
usra v1.2d, v0.2d, #6
ldr x7, [x0, #352]
ldp x13, x14, [x25, #272]
ushl v3.2d, v2.2d, v28.2d
ldp x10, x11, [x25, #288]
ldr x12, [x25, #312]
ldp q4, q5, [x24, #32]
mul x15, x12, x7
umulh x16, x12, x7
ldr q6, [x24, #64]
mul x17, x13, x7
umulh x19, x13, x7
usra v5.2d, v4.2d, #6
mul x20, x14, x7
umulh x21, x14, x7
ushl v7.2d, v6.2d, v28.2d
mul x22, x11, x8
umulh x23, x11, x8
ldp q16, q17, [x24, #80]
adds x15, x15, x22
adc x16, x16, x23
ldr q18, [x24, #112]
mul x22, x12, x8
umulh x23, x12, x8
usra v17.2d, v16.2d, #6
adds x17, x17, x22
adc x19, x19, x23
ushl v19.2d, v18.2d, v28.2d
mul x22, x13, x8
ldp q20, q21, [x24, #128]
umulh x23, x13, x8
adds x20, x20, x22
ldr q22, [x24, #160]
adc x21, x21, x23
mul x22, x10, x9
usra v21.2d, v20.2d, #6
umulh x23, x10, x9
adds x15, x15, x22
ushl v23.2d, v22.2d, v28.2d
adc x16, x16, x23
mul x22, x11, x9
ldp q24, q25, [x24, #176]
umulh x23, x11, x9
adds x17, x17, x22
ldr q26, [x24, #208]
adc x19, x19, x23
mul x22, x12, x9
usra v25.2d, v24.2d, #6
umulh x23, x12, x9
adds x20, x20, x22
ushl v0.2d, v26.2d, v28.2d
adc x21, x21, x23
stp x17, x20, [x24, #416]
ldp q2, q4, [x24, #224]
stp x16, x19, [x24, #432]
stp x15, x21, [x24, #448]
ldr q6, [x24, #256]
ldp x13, x14, [x25, #256]
ldp x10, x11, [x25, #272]
usra v4.2d, v2.2d, #6
ldr x12, [x25, #304]
ushl v16.2d, v6.2d, v28.2d
mul x15, x12, x4
umulh x16, x12, x4
sub v18.2d, v1.2d, v5.2d
mul x17, x13, x4
umulh x19, x13, x4
add v20.2d, v18.2d, v21.2d
mul x20, x14, x4
umulh x21, x14, x4
sub v22.2d, v3.2d, v7.2d
mul x22, x11, x5
umulh x23, x11, x5
add v24.2d, v22.2d, v23.2d
adds x15, x15, x22
adc x16, x16, x23
sub v26.2d, v17.2d, v1.2d
mul x22, x12, x5
umulh x23, x12, x5
add v2.2d, v26.2d, v25.2d
adds x17, x17, x22
adc x19, x19, x23
sub v6.2d, v19.2d, v3.2d
mul x22, x13, x5
umulh x23, x13, x5
add v18.2d, v6.2d, v0.2d
adds x20, x20, x22
adc x21, x21, x23
sub v21.2d, v5.2d, v17.2d
mul x22, x10, x6
umulh x23, x10, x6
add v22.2d, v21.2d, v4.2d
adds x15, x15, x22
sub v23.2d, v7.2d, v19.2d
adc x16, x16, x23
mul x22, x11, x6
add v1.2d, v23.2d, v16.2d
umulh x23, x11, x6
adds x17, x17, x22
zip1 v26.2d, v24.2d, v18.2d
adc x19, x19, x23
mul x22, x12, x6
zip2 v25.2d, v1.2d, v24.2d
umulh x23, x12, x6
adds x20, x20, x22
ushl v3.2d, v25.2d, v27.2d
adc x21, x21, x23
stp x17, x20, [x24, #464]
add v6.2d, v26.2d, v3.2d
stp x16, x19, [x24, #480]
stp x15, x21, [x24, #496]
ext v0.16b, v18.16b, v18.16b, #8
ldp x13, x14, [x25, #240]
ldp x10, x11, [x25, #256]
add v5.2d, v1.2d, v0.2d
ldr x12, [x25, #328]
mul x15, x12, x1
ldp q17, q21, [x26, #192]
umulh x16, x12, x1
mul x17, x13, x1
ldp q4, q7, [x26, #224]
umulh x19, x13, x1
mul x20, x14, x1
ldr q19, [x26, #256]
umulh x21, x14, x1
ldr q23, [x0, #288]
mul x22, x11, x2
umulh x23, x11, x2
ushr v16.2d, v23.2d, #3
adds x15, x15, x22
adc x16, x16, x23
ldr q24, [x0, #304]
mul x22, x12, x2
umulh x23, x12, x2
ushr v25.2d, v24.2d, #3
adds x17, x17, x22
adc x19, x19, x23
ldr q26, [x0, #320]
mul x22, x13, x2
umulh x23, x13, x2
ushr v3.2d, v26.2d, #3
adds x20, x20, x22
adc x21, x21, x23
ldr q18, [x0, #336]
mul x22, x10, x3
umulh x23, x10, x3
ushr v1.2d, v18.2d, #3
adds x15, x15, x22
adc x16, x16, x23
ldr q0, [x0, #352]
mul x22, x11, x3
umulh x23, x11, x3
ushr v23.2d, v0.2d, #3
adds x17, x17, x22
adc x19, x19, x23
ldr q24, [x26, #432]
mul x22, x12, x3
add v26.2d, v24.2d, v20.2d
umulh x23, x12, x3
adds x20, x20, x22
sub v18.2d, v26.2d, v17.2d
adc x21, x21, x23
stp x17, x20, [x25, #0]
add v0.2d, v18.2d, v16.2d
stp x16, x19, [x25, #16]
stp x15, x21, [x25, #32]
ldr q24, [x26, #448]
sub x22, x1, x4
sub x1, x7, x1
add v20.2d, v24.2d, v2.2d
sub x4, x4, x7
add x7, x22, #0
sub v26.2d, v20.2d, v21.2d
sub x22, x2, x5
sub x2, x8, x2
add v17.2d, v26.2d, v25.2d
sub x5, x5, x8
add x8, x22, #0
ldr q18, [x26, #464]
sub x22, x3, x6
sub x3, x9, x3
add v16.2d, v18.2d, v22.2d
sub x6, x6, x9
add x9, x22, #0
sub v24.2d, v16.2d, v4.2d
ldp x10, x11, [x25, #208]
ldp x13, x14, [x25, #224]
add v2.2d, v24.2d, v3.2d
ldr x12, [x25, #320]
ldr q20, [x26, #480]
mul x15, x12, x4
smulh x16, x12, x4
add v21.2d, v20.2d, v6.2d
mul x17, x13, x4
smulh x19, x13, x4
sub v26.2d, v21.2d, v7.2d
mul x20, x14, x4
smulh x21, x14, x4
add v25.2d, v26.2d, v1.2d
mul x22, x11, x5
smulh x23, x11, x5
ldr q18, [x26, #496]
adds x15, x15, x22
adc x16, x16, x23
add v22.2d, v18.2d, v5.2d
mul x22, x12, x5
smulh x23, x12, x5
sub v16.2d, v22.2d, v19.2d
adds x17, x17, x22
adc x19, x19, x23
add v4.2d, v16.2d, v23.2d
mul x22, x13, x5
smulh x23, x13, x5
zip1 v24.2d, v25.2d, v0.2d
adds x20, x20, x22
adc x21, x21, x23
ext v3.16b, v25.16b, v17.16b, #8
mul x22, x10, x6
smulh x23, x10, x6
zip1 v20.2d, v4.2d, v2.2d
adds x15, x15, x22
zip2 v6.2d, v2.2d, v0.2d
adc x16, x16, x23
mul x22, x11, x6
ext v21.16b, v17.16b, v17.16b, #8
smulh x23, x11, x6
adds x17, x17, x22
ushl v7.2d, v6.2d, v29.2d
adc x19, x19, x23
mul x22, x12, x6
and v26.16b, v0.16b, v30.16b
smulh x23, x12, x6
adds x20, x20, x22
usra v26.2d, v24.2d, #58
adc x21, x21, x23
stp x17, x20, [x24, #272]
and v1.16b, v17.16b, v30.16b
stp x16, x19, [x24, #288]
stp x15, x21, [x24, #304]
usra v1.2d, v3.2d, #58
ldp x13, x14, [x25, #128]
ldr x12, [x25, #176]
and v18.16b, v2.16b, v31.16b
ldp x10, x11, [x25, #224]
mul x15, x12, x1
usra v18.2d, v20.2d, #58
smulh x16, x12, x1
mul x17, x13, x1
and v5.16b, v25.16b, v30.16b
smulh x19, x13, x1
mul x20, x14, x1
add v22.2d, v5.2d, v7.2d
smulh x21, x14, x1
and v19.16b, v4.16b, v30.16b
mul x22, x11, x2
smulh x23, x11, x2
usra v19.2d, v21.2d, #58
adds x15, x15, x22
adc x16, x16, x23
shl v16.2d, v26.2d, #3
mul x22, x12, x2
smulh x23, x12, x2
shl v23.2d, v1.2d, #3
adds x17, x17, x22
adc x19, x19, x23
shl v6.2d, v18.2d, #3
mul x22, x13, x2
smulh x23, x13, x2
shl v0.2d, v22.2d, #3
adds x20, x20, x22
adc x21, x21, x23
shl v24.2d, v19.2d, #3
mul x22, x10, x3
smulh x23, x10, x3
stp q16, q23, [x0, #80]
adds x15, x15, x22
adc x16, x16, x23
stp q6, q0, [x0, #112]
mul x22, x11, x3
smulh x23, x11, x3
str q24, [x0, #144]
adds x17, x17, x22
adc x19, x19, x23
add v17.2d, v23.2d, v23.2d
mul x22, x12, x3
str q17, [x0, #160]
smulh x23, x12, x3
adds x20, x20, x22
add v3.2d, v6.2d, v6.2d
adc x21, x21, x23
stp x17, x20, [x24, #320]
str q3, [x0, #176]
stp x16, x19, [x24, #336]
stp x15, x21, [x24, #352]
add v2.2d, v16.2d, v23.2d
ldp x10, x11, [x25, #128]
ldp x13, x14, [x25, #144]
add v20.2d, v2.2d, v6.2d
ldr x12, [x25, #184]
mul x15, x12, x7
str q20, [x0, #192]
smulh x16, x12, x7
mul x17, x13, x7
add v25.2d, v20.2d, v6.2d
smulh x19, x13, x7
mul x20, x14, x7
str q25, [x0, #208]
smulh x21, x14, x7
mul x22, x11, x8
add v5.2d, v25.2d, v23.2d
smulh x23, x11, x8
adds x15, x15, x22
str q5, [x0, #224]
adc x16, x16, x23
mul x22, x12, x8
add v7.2d, v5.2d, v16.2d
smulh x23, x12, x8
str q7, [x0, #240]
adds x17, x17, x22
adc x19, x19, x23
ext v4.16b, v0.16b, v0.16b, #8
mul x22, x13, x8
smulh x23, x13, x8
add v21.2d, v0.2d, v4.2d
adds x20, x20, x22
adc x21, x21, x23
add v26.2d, v21.2d, v24.2d
mul x22, x10, x9
smulh x23, x10, x9
add v1.2d, v26.2d, v24.2d
adds x15, x15, x22
adc x16, x16, x23
add v18.2d, v1.2d, v4.2d
mul x22, x11, x9
smulh x23, x11, x9
zip1 v22.2d, v1.2d, v18.2d
adds x17, x17, x22
adc x19, x19, x23
str q22, [x0, #256]
mul x22, x12, x9
smulh x23, x12, x9
add v19.2d, v24.2d, v24.2d
adds x20, x20, x22
adc x21, x21, x23
zip1 v17.2d, v19.2d, v26.2d
stp x17, x20, [x24, #368]
stp x16, x19, [x24, #384]
str q17, [x0, #272]
stp x15, x21, [x24, #400]
ldp x2, x3, [x0, #80]
ldp q0, q1, [x24, #272]
ldp x5, x6, [x0, #96]
ldp x8, x9, [x0, #112]
ldp x1, x4, [x0, #128]
ldr x7, [x0, #144]
ldr q2, [x24, #304]
add x10, x2, x2
add x11, x3, x3
add x12, x4, x4
add x13, x5, x5
usra v1.2d, v0.2d, #6
add x14, x6, x6
add x15, x7, x7
add x16, x8, x8
add x17, x9, x9
ushl v3.2d, v2.2d, v28.2d
mul x19, x1, x1
umulh x20, x1, x1
mul x21, x10, x17
umulh x22, x10, x17
adds x19, x19, x21
ldp q4, q5, [x24, #320]
adc x20, x20, x22
mul x21, x11, x16
umulh x22, x11, x16
adds x19, x19, x21
ldr q6, [x24, #352]
adc x20, x20, x22
mul x21, x12, x15
umulh x22, x12, x15
adds x19, x19, x21
usra v5.2d, v4.2d, #6
adc x20, x20, x22
mul x21, x13, x14
umulh x22, x13, x14
adds x19, x19, x21
adc x20, x20, x22
ushl v7.2d, v6.2d, v28.2d
str x19, [x24, #80]
str x20, [x24, #0]
mul x19, x1, x10
umulh x20, x1, x10
ldp q16, q17, [x24, #368]
mul x21, x11, x17
umulh x22, x11, x17
adds x19, x19, x21
adc x20, x20, x22
ldr q18, [x24, #400]
mul x21, x12, x16
umulh x22, x12, x16
adds x19, x19, x21
adc x20, x20, x22
usra v17.2d, v16.2d, #6
mul x21, x13, x15
umulh x22, x13, x15
adds x19, x19, x21
adc x20, x20, x22
mul x21, x14, x6
ushl v19.2d, v18.2d, v28.2d
umulh x22, x14, x6
adds x19, x19, x21
adc x20, x20, x22
str x19, [x0, #496]
ldp q20, q21, [x24, #416]
str x20, [x24, #8]
mul x19, x1, x11
umulh x20, x1, x11
mul x21, x2, x2
ldr q22, [x24, #448]
umulh x22, x2, x2
adds x19, x19, x21
adc x20, x20, x22
mul x21, x12, x17
umulh x22, x12, x17
usra v21.2d, v20.2d, #6
adds x19, x19, x21
adc x20, x20, x22
mul x21, x13, x16
umulh x22, x13, x16
ushl v23.2d, v22.2d, v28.2d
adds x19, x19, x21
adc x20, x20, x22
mul x21, x14, x15
umulh x22, x14, x15
ldp q24, q25, [x24, #464]
adds x19, x19, x21
adc x20, x20, x22
str x19, [x0, #504]
str x20, [x24, #104]
ldr q26, [x24, #496]
mul x19, x1, x12
umulh x20, x1, x12
mul x21, x2, x11
umulh x22, x2, x11
adds x19, x19, x21
usra v25.2d, v24.2d, #6
adc x20, x20, x22
mul x21, x13, x17
umulh x22, x13, x17
adds x19, x19, x21
ushl v0.2d, v26.2d, v28.2d
adc x20, x20, x22
mul x21, x14, x16
umulh x22, x14, x16
adds x19, x19, x21
ldp q2, q4, [x25, #0]
adc x20, x20, x22
mul x21, x15, x7
umulh x22, x15, x7
adds x19, x19, x21
adc x20, x20, x22
ldr q6, [x25, #32]
str x19, [x24, #88]
str x20, [x24, #32]
mul x19, x1, x13
umulh x20, x1, x13
usra v4.2d, v2.2d, #6
mul x21, x2, x12
umulh x22, x2, x12
adds x19, x19, x21
adc x20, x20, x22
ushl v16.2d, v6.2d, v28.2d
mul x21, x3, x3
umulh x22, x3, x3
adds x19, x19, x21
adc x20, x20, x22
sub v18.2d, v1.2d, v5.2d
mul x21, x14, x17
umulh x22, x14, x17
adds x19, x19, x21
adc x20, x20, x22
mul x21, x15, x16
add v20.2d, v18.2d, v21.2d
umulh x22, x15, x16
adds x19, x19, x21
adc x20, x20, x22
str x19, [x24, #16]
sub v22.2d, v3.2d, v7.2d
str x20, [x24, #40]
mul x19, x1, x14
umulh x20, x1, x14
mul x21, x2, x13
add v24.2d, v22.2d, v23.2d
umulh x22, x2, x13
adds x19, x19, x21
adc x20, x20, x22
mul x21, x3, x12
umulh x22, x3, x12
sub v26.2d, v17.2d, v1.2d
adds x19, x19, x21
adc x20, x20, x22
mul x21, x15, x17
umulh x22, x15, x17
add v2.2d, v26.2d, v25.2d
adds x19, x19, x21
adc x20, x20, x22
mul x21, x16, x8
umulh x22, x16, x8
sub v6.2d, v19.2d, v3.2d
adds x19, x19, x21
adc x20, x20, x22
str x19, [x24, #24]
str x20, [x24, #128]
add v18.2d, v6.2d, v0.2d
mul x19, x1, x15
umulh x20, x1, x15
mul x21, x2, x14
umulh x22, x2, x14
adds x19, x19, x21
sub v21.2d, v5.2d, v17.2d
adc x20, x20, x22
mul x21, x3, x13
umulh x22, x3, x13
adds x19, x19, x21
add v22.2d, v21.2d, v4.2d
adc x20, x20, x22
mul x21, x4, x4
umulh x22, x4, x4
adds x19, x19, x21
sub v23.2d, v7.2d, v19.2d
adc x20, x20, x22
mul x21, x16, x17
umulh x22, x16, x17
adds x19, x19, x21
adc x20, x20, x22
add v1.2d, v23.2d, v16.2d
str x19, [x24, #112]
str x20, [x24, #64]
mul x19, x1, x16
umulh x20, x1, x16
zip1 v26.2d, v24.2d, v18.2d
mul x21, x2, x15
umulh x22, x2, x15
adds x19, x19, x21
adc x20, x20, x22
zip2 v25.2d, v1.2d, v24.2d
mul x21, x3, x14
umulh x22, x3, x14
adds x19, x19, x21
adc x20, x20, x22
ushl v3.2d, v25.2d, v27.2d
mul x21, x4, x13
umulh x22, x4, x13
adds x19, x19, x21
adc x20, x20, x22
mul x21, x17, x9
add v6.2d, v26.2d, v3.2d
umulh x22, x17, x9
adds x19, x19, x21
adc x20, x20, x22
str x19, [x24, #48]
ext v0.16b, v18.16b, v18.16b, #8
str x20, [x24, #72]
mul x19, x1, x17
umulh x20, x1, x17
mul x21, x2, x16
add v5.2d, v1.2d, v0.2d
umulh x22, x2, x16
adds x19, x19, x21
adc x20, x20, x22
mul x21, x3, x15
umulh x22, x3, x15
stp q20, q2, [x26, #32]
adds x19, x19, x21
adc x20, x20, x22
mul x21, x4, x14
umulh x22, x4, x14
stp q22, q6, [x26, #64]
adds x19, x19, x21
adc x20, x20, x22
mul x21, x5, x5
umulh x22, x5, x5
str q5, [x26, #96]
adds x19, x19, x21
adc x20, x20, x22
str x19, [x24, #56]
str x20, [x24, #96]
ldp x2, x3, [x0, #288]
ldr q0, [x0, #496]
ldp x5, x6, [x0, #304]
ldp x8, x9, [x0, #320]
ldp x1, x4, [x0, #336]
ldr q1, [x24, #0]
ldr x7, [x0, #352]
add x10, x2, x2
add x11, x3, x3
add x12, x4, x4
usra v1.2d, v0.2d, #6
add x13, x5, x5
add x14, x6, x6
add x15, x7, x7
ldp q2, q3, [x24, #16]
add x16, x8, x8
add x17, x9, x9
mul x19, x1, x1
umulh x20, x1, x1
usra v3.2d, v2.2d, #6
mul x21, x10, x17
umulh x22, x10, x17
adds x19, x19, x21
ldp q4, q5, [x24, #48]
adc x20, x20, x22
mul x21, x11, x16
umulh x22, x11, x16
adds x19, x19, x21
usra v5.2d, v4.2d, #6
adc x20, x20, x22
mul x21, x12, x15
umulh x22, x12, x15
adds x19, x19, x21
ldp q6, q7, [x24, #80]
adc x20, x20, x22
mul x21, x13, x14
umulh x22, x13, x14
ushl v16.2d, v7.2d, v27.2d
adds x19, x19, x21
adc x20, x20, x22
str x19, [x24, #368]
str x20, [x24, #288]
usra v16.2d, v6.2d, #6
mul x19, x1, x10
umulh x20, x1, x10
mul x21, x11, x17
ldp q17, q18, [x24, #112]
umulh x22, x11, x17
adds x19, x19, x21
adc x20, x20, x22
mul x21, x12, x16
usra v18.2d, v17.2d, #6
umulh x22, x12, x16
adds x19, x19, x21
adc x20, x20, x22
ldp q19, q20, [x26, #32]
mul x21, x13, x15
umulh x22, x13, x15
adds x19, x19, x21
adc x20, x20, x22
ldp q21, q22, [x26, #64]
mul x21, x14, x6
umulh x22, x14, x6
adds x19, x19, x21
adc x20, x20, x22
ldr q23, [x26, #96]
str x19, [x24, #272]
str x20, [x24, #296]
mul x19, x1, x11
ldr q24, [x26, #432]
umulh x20, x1, x11
mul x21, x2, x2
umulh x22, x2, x2
adds x19, x19, x21
add v25.2d, v24.2d, v1.2d
adc x20, x20, x22
mul x21, x12, x17
umulh x22, x12, x17
sub v26.2d, v25.2d, v19.2d
adds x19, x19, x21
adc x20, x20, x22
mul x21, x13, x16
umulh x22, x13, x16
ldr q0, [x26, #448]
adds x19, x19, x21
adc x20, x20, x22
mul x21, x14, x15
add v2.2d, v0.2d, v3.2d
umulh x22, x14, x15
adds x19, x19, x21
adc x20, x20, x22
str x19, [x24, #280]
sub v4.2d, v2.2d, v20.2d
str x20, [x24, #392]
mul x19, x1, x12
umulh x20, x1, x12
mul x21, x2, x11
ldr q7, [x26, #464]
umulh x22, x2, x11
adds x19, x19, x21
adc x20, x20, x22
add v6.2d, v7.2d, v5.2d
mul x21, x13, x17
umulh x22, x13, x17
adds x19, x19, x21
adc x20, x20, x22
sub v17.2d, v6.2d, v21.2d
mul x21, x14, x16
umulh x22, x14, x16
adds x19, x19, x21
ldr q24, [x26, #480]
adc x20, x20, x22
mul x21, x15, x7
umulh x22, x15, x7
adds x19, x19, x21
add v1.2d, v24.2d, v16.2d
adc x20, x20, x22
str x19, [x24, #376]
str x20, [x24, #320]
sub v25.2d, v1.2d, v22.2d
mul x19, x1, x13
umulh x20, x1, x13
mul x21, x2, x12
umulh x22, x2, x12
ldr q19, [x26, #496]
adds x19, x19, x21
adc x20, x20, x22
mul x21, x3, x3
umulh x22, x3, x3
add v0.2d, v19.2d, v18.2d
adds x19, x19, x21
adc x20, x20, x22
mul x21, x14, x17
sub v3.2d, v0.2d, v23.2d
umulh x22, x14, x17
adds x19, x19, x21
adc x20, x20, x22
mul x21, x15, x16
zip1 v2.2d, v25.2d, v26.2d
umulh x22, x15, x16
adds x19, x19, x21
adc x20, x20, x22
ext v20.16b, v25.16b, v4.16b, #8
str x19, [x24, #304]
str x20, [x24, #328]
mul x19, x1, x14
umulh x20, x1, x14
zip1 v7.2d, v3.2d, v17.2d
mul x21, x2, x13
umulh x22, x2, x13
adds x19, x19, x21
zip2 v5.2d, v17.2d, v26.2d
adc x20, x20, x22
mul x21, x3, x12
umulh x22, x3, x12
adds x19, x19, x21
ext v6.16b, v4.16b, v4.16b, #8
adc x20, x20, x22
mul x21, x15, x17
umulh x22, x15, x17
adds x19, x19, x21
ushl v21.2d, v5.2d, v29.2d
adc x20, x20, x22
mul x21, x16, x8
umulh x22, x16, x8
and v24.16b, v26.16b, v30.16b
adds x19, x19, x21
adc x20, x20, x22
str x19, [x24, #312]
str x20, [x24, #416]
usra v24.2d, v2.2d, #58
mul x19, x1, x15
umulh x20, x1, x15
mul x21, x2, x14
and v16.16b, v4.16b, v30.16b
umulh x22, x2, x14
adds x19, x19, x21
adc x20, x20, x22
mul x21, x3, x13
usra v16.2d, v20.2d, #58
umulh x22, x3, x13
adds x19, x19, x21
adc x20, x20, x22
and v1.16b, v17.16b, v31.16b
mul x21, x4, x4
umulh x22, x4, x4
adds x19, x19, x21
adc x20, x20, x22
usra v1.2d, v7.2d, #58
mul x21, x16, x17
umulh x22, x16, x17
adds x19, x19, x21
adc x20, x20, x22
and v22.16b, v25.16b, v30.16b
str x19, [x24, #400]
str x20, [x24, #352]
mul x19, x1, x16
add v19.2d, v22.2d, v21.2d
umulh x20, x1, x16
mul x21, x2, x15
umulh x22, x2, x15
adds x19, x19, x21
and v18.16b, v3.16b, v30.16b
adc x20, x20, x22
mul x21, x3, x14
umulh x22, x3, x14
usra v18.2d, v6.2d, #58
adds x19, x19, x21
adc x20, x20, x22
mul x21, x4, x13
umulh x22, x4, x13
shl v0.2d, v24.2d, #3
adds x19, x19, x21
adc x20, x20, x22
mul x21, x17, x9
shl v23.2d, v16.2d, #3
umulh x22, x17, x9
adds x19, x19, x21
adc x20, x20, x22
str x19, [x24, #336]
shl v5.2d, v1.2d, #3
str x20, [x24, #360]
mul x19, x1, x17
umulh x20, x1, x17
mul x21, x2, x16
shl v26.2d, v19.2d, #3
umulh x22, x2, x16
adds x19, x19, x21
adc x20, x20, x22
shl v2.2d, v18.2d, #3
mul x21, x3, x15
umulh x22, x3, x15
adds x19, x19, x21
adc x20, x20, x22
stp q0, q23, [x0, #0]
mul x21, x4, x14
umulh x22, x4, x14
adds x19, x19, x21
stp q5, q26, [x0, #32]
adc x20, x20, x22
mul x21, x5, x5
umulh x22, x5, x5
adds x19, x19, x21
str q2, [x0, #64]
adc x20, x20, x22
str x19, [x24, #344]
str x20, [x24, #384]
ldp x2, x3, [x0, #0]
ldp q0, q1, [x24, #272]
ldp x5, x6, [x0, #16]
ldp x8, x9, [x0, #32]
usra v1.2d, v0.2d, #6
ldp x1, x4, [x0, #48]
ldr x7, [x0, #64]
ldp q2, q3, [x24, #304]
ldp x13, x14, [x0, #224]
ldp x10, x11, [x0, #240]
ldr x12, [x0, #264]
usra v3.2d, v2.2d, #6
mul x15, x12, x7
umulh x16, x12, x7
ldp q4, q5, [x24, #336]
mul x17, x13, x7
umulh x19, x13, x7
usra v5.2d, v4.2d, #6
mul x20, x14, x7
umulh x21, x14, x7
mul x22, x11, x8
ldp q6, q7, [x24, #368]
umulh x23, x11, x8
adds x15, x15, x22
ushl v16.2d, v7.2d, v27.2d
adc x16, x16, x23
mul x22, x12, x8
usra v16.2d, v6.2d, #6
umulh x23, x12, x8
adds x17, x17, x22
adc x19, x19, x23
ldp q17, q18, [x24, #400]
mul x22, x13, x8
umulh x23, x13, x8
usra v18.2d, v17.2d, #6
adds x20, x20, x22
adc x21, x21, x23
stp q1, q3, [x26, #112]
mul x22, x10, x9
umulh x23, x10, x9
adds x15, x15, x22
stp q5, q16, [x26, #144]
adc x16, x16, x23
mul x22, x11, x9
str q18, [x26, #176]
umulh x23, x11, x9
adds x17, x17, x22
ldr q19, [x0, #0]
adc x19, x19, x23
mul x22, x12, x9
umulh x23, x12, x9
ushr v20.2d, v19.2d, #3
adds x20, x20, x22
adc x21, x21, x23
ldr q21, [x0, #16]
stp x17, x20, [x24, #128]
stp x16, x19, [x24, #144]
stp x15, x21, [x24, #160]
ushr v22.2d, v21.2d, #3
ldp x13, x14, [x0, #208]
ldp x10, x11, [x0, #224]
ldr q23, [x0, #32]
ldr x12, [x0, #256]
mul x15, x12, x4
ushr v24.2d, v23.2d, #3
umulh x16, x12, x4
mul x17, x13, x4
umulh x19, x13, x4
ldr q25, [x0, #48]
mul x20, x14, x4
umulh x21, x14, x4
ushr v26.2d, v25.2d, #3
mul x22, x11, x5
umulh x23, x11, x5
ldr q0, [x0, #64]
adds x15, x15, x22
adc x16, x16, x23
mul x22, x12, x5
ushr v2.2d, v0.2d, #3
umulh x23, x12, x5
adds x17, x17, x22
ldp q4, q7, [x26, #32]
adc x19, x19, x23
mul x22, x13, x5
ldp q6, q17, [x26, #64]
umulh x23, x13, x5
adds x20, x20, x22
adc x21, x21, x23
ldr q1, [x26, #96]
mul x22, x10, x6
umulh x23, x10, x6
ldr q3, [x26, #272]
adds x15, x15, x22
adc x16, x16, x23
add v5.2d, v3.2d, v20.2d
mul x22, x11, x6
umulh x23, x11, x6
adds x17, x17, x22
shl v16.2d, v20.2d, #1
adc x19, x19, x23
mul x22, x12, x6
add v18.2d, v5.2d, v16.2d
umulh x23, x12, x6
adds x20, x20, x22
add v19.2d, v18.2d, v4.2d
adc x21, x21, x23
stp x17, x20, [x24, #176]
stp x16, x19, [x24, #192]
ldr q21, [x26, #288]
stp x15, x21, [x24, #208]
ldp x13, x14, [x0, #192]
add v23.2d, v21.2d, v22.2d
ldp x10, x11, [x0, #208]
ldr x12, [x0, #280]
mul x15, x12, x1
shl v25.2d, v22.2d, #1
umulh x16, x12, x1
mul x17, x13, x1
add v0.2d, v23.2d, v25.2d
umulh x19, x13, x1
mul x20, x14, x1
add v3.2d, v0.2d, v7.2d
umulh x21, x14, x1
mul x22, x11, x2
umulh x23, x11, x2
ldr q20, [x26, #304]
adds x15, x15, x22
adc x16, x16, x23
add v5.2d, v20.2d, v24.2d
mul x22, x12, x2
umulh x23, x12, x2
shl v16.2d, v24.2d, #1
adds x17, x17, x22
adc x19, x19, x23
mul x22, x13, x2
add v18.2d, v5.2d, v16.2d
umulh x23, x13, x2
adds x20, x20, x22
add v4.2d, v18.2d, v6.2d
adc x21, x21, x23
mul x22, x10, x3
ldr q21, [x26, #320]
umulh x23, x10, x3
adds x15, x15, x22
adc x16, x16, x23
add v22.2d, v21.2d, v26.2d
mul x22, x11, x3
umulh x23, x11, x3
shl v23.2d, v26.2d, #1
adds x17, x17, x22
adc x19, x19, x23
add v25.2d, v22.2d, v23.2d
mul x22, x12, x3
umulh x23, x12, x3
adds x20, x20, x22
add v0.2d, v25.2d, v17.2d
adc x21, x21, x23
stp x17, x20, [x24, #224]
ldr q7, [x26, #336]
stp x16, x19, [x24, #240]
stp x15, x21, [x24, #256]
add v20.2d, v7.2d, v2.2d
sub x22, x1, x4
sub x1, x7, x1
sub x4, x4, x7
shl v24.2d, v2.2d, #1
add x7, x22, #0
sub x22, x2, x5
add v5.2d, v20.2d, v24.2d
sub x2, x8, x2
sub x5, x5, x8
add x8, x22, #0
add v16.2d, v5.2d, v1.2d
sub x22, x3, x6
sub x3, x9, x3
zip1 v18.2d, v0.2d, v19.2d
sub x6, x6, x9
add x9, x22, #0
ext v6.16b, v0.16b, v3.16b, #8
ldp x10, x11, [x0, #160]
ldp x13, x14, [x0, #176]
ldr x12, [x0, #272]
zip1 v21.2d, v16.2d, v4.2d
mul x15, x12, x4
smulh x16, x12, x4
zip2 v26.2d, v4.2d, v19.2d
mul x17, x13, x4
smulh x19, x13, x4
ext v22.16b, v3.16b, v3.16b, #8
mul x20, x14, x4
smulh x21, x14, x4
mul x22, x11, x5
ushl v23.2d, v26.2d, v29.2d
smulh x23, x11, x5
adds x15, x15, x22
and v25.16b, v19.16b, v30.16b
adc x16, x16, x23
mul x22, x12, x5
usra v25.2d, v18.2d, #58
smulh x23, x12, x5
adds x17, x17, x22
adc x19, x19, x23
and v17.16b, v3.16b, v30.16b
mul x22, x13, x5
smulh x23, x13, x5
usra v17.2d, v6.2d, #58
adds x20, x20, x22
adc x21, x21, x23
and v7.16b, v4.16b, v31.16b
mul x22, x10, x6
smulh x23, x10, x6
adds x15, x15, x22
usra v7.2d, v21.2d, #58
adc x16, x16, x23
mul x22, x11, x6
and v2.16b, v0.16b, v30.16b
smulh x23, x11, x6
adds x17, x17, x22
add v20.2d, v2.2d, v23.2d
adc x19, x19, x23
mul x22, x12, x6
smulh x23, x12, x6
and v24.16b, v16.16b, v30.16b
adds x20, x20, x22
adc x21, x21, x23
usra v24.2d, v22.2d, #58
stp x17, x20, [x0, #496]
stp x16, x19, [x24, #0]
stp x15, x21, [x24, #16]
shl v5.2d, v25.2d, #3
ldp x13, x14, [x0, #80]
ldr x12, [x0, #128]
shl v1.2d, v17.2d, #3
ldp x10, x11, [x0, #176]
mul x15, x12, x1
shl v26.2d, v7.2d, #3
smulh x16, x12, x1
mul x17, x13, x1
smulh x19, x13, x1
shl v19.2d, v20.2d, #3
mul x20, x14, x1
smulh x21, x14, x1
shl v18.2d, v24.2d, #3
mul x22, x11, x2
smulh x23, x11, x2
stp q5, q1, [x25, #128]
adds x15, x15, x22
adc x16, x16, x23
mul x22, x12, x2
stp q26, q19, [x25, #160]
smulh x23, x12, x2
adds x17, x17, x22
str q18, [x25, #192]
adc x19, x19, x23
mul x22, x13, x2
add v3.2d, v1.2d, v1.2d
smulh x23, x13, x2
adds x20, x20, x22
adc x21, x21, x23
str q3, [x25, #208]
mul x22, x10, x3
smulh x23, x10, x3
add v6.2d, v26.2d, v26.2d
adds x15, x15, x22
adc x16, x16, x23
str q6, [x25, #224]
mul x22, x11, x3
smulh x23, x11, x3
adds x17, x17, x22
add v4.2d, v5.2d, v1.2d
adc x19, x19, x23
mul x22, x12, x3
add v21.2d, v4.2d, v26.2d
smulh x23, x12, x3
adds x20, x20, x22
str q21, [x25, #240]
adc x21, x21, x23
stp x17, x20, [x24, #32]
stp x16, x19, [x24, #48]
add v0.2d, v21.2d, v26.2d
stp x15, x21, [x24, #64]
ldp x10, x11, [x0, #80]
str q0, [x25, #256]
ldp x13, x14, [x0, #96]
ldr x12, [x0, #136]
mul x15, x12, x7
add v2.2d, v0.2d, v1.2d
smulh x16, x12, x7
mul x17, x13, x7
str q2, [x25, #272]
smulh x19, x13, x7
mul x20, x14, x7
add v23.2d, v2.2d, v5.2d
smulh x21, x14, x7
mul x22, x11, x8
smulh x23, x11, x8
str q23, [x25, #288]
adds x15, x15, x22
adc x16, x16, x23
ext v16.16b, v19.16b, v19.16b, #8
mul x22, x12, x8
smulh x23, x12, x8
add v22.2d, v19.2d, v16.2d
adds x17, x17, x22
adc x19, x19, x23
mul x22, x13, x8
add v25.2d, v22.2d, v18.2d
smulh x23, x13, x8
adds x20, x20, x22
add v17.2d, v25.2d, v18.2d
adc x21, x21, x23
mul x22, x10, x9
add v7.2d, v17.2d, v16.2d
smulh x23, x10, x9
adds x15, x15, x22
adc x16, x16, x23
zip1 v20.2d, v17.2d, v7.2d
mul x22, x11, x9
smulh x23, x11, x9
str q20, [x25, #304]
adds x17, x17, x22
adc x19, x19, x23
add v24.2d, v18.2d, v18.2d
mul x22, x12, x9
smulh x23, x12, x9
adds x20, x20, x22
zip1 v3.2d, v24.2d, v25.2d
adc x21, x21, x23
stp x17, x20, [x24, #80]
str q3, [x25, #320]
stp x16, x19, [x24, #96]
stp x15, x21, [x24, #112]
ldp x2, x3, [x0, #368]
ldr q0, [x0, #496]
ldp x5, x6, [x0, #384]
ldp x8, x9, [x0, #400]
ldp q1, q2, [x24, #0]
ldp x1, x4, [x0, #416]
ldr x7, [x0, #432]
ldp x13, x14, [x25, #480]
usra v1.2d, v0.2d, #6
ldp x10, x11, [x25, #496]
ldr x12, [x26, #8]
ushl v3.2d, v2.2d, v28.2d
mul x15, x12, x7
umulh x16, x12, x7
mul x17, x13, x7
ldp q4, q5, [x24, #32]
umulh x19, x13, x7
mul x20, x14, x7
ldr q6, [x24, #64]
umulh x21, x14, x7
mul x22, x11, x8
umulh x23, x11, x8
usra v5.2d, v4.2d, #6
adds x15, x15, x22
adc x16, x16, x23
ushl v7.2d, v6.2d, v28.2d
mul x22, x12, x8
umulh x23, x12, x8
adds x17, x17, x22
ldp q16, q17, [x24, #80]
adc x19, x19, x23
mul x22, x13, x8
ldr q18, [x24, #112]
umulh x23, x13, x8
adds x20, x20, x22
adc x21, x21, x23
usra v17.2d, v16.2d, #6
mul x22, x10, x9
umulh x23, x10, x9
ushl v19.2d, v18.2d, v28.2d
adds x15, x15, x22
adc x16, x16, x23
mul x22, x11, x9
ldp q20, q21, [x24, #128]
umulh x23, x11, x9
adds x17, x17, x22
ldr q22, [x24, #160]
adc x19, x19, x23
mul x22, x12, x9
umulh x23, x12, x9
usra v21.2d, v20.2d, #6
adds x20, x20, x22
adc x21, x21, x23
ushl v23.2d, v22.2d, v28.2d
stp x17, x20, [x24, #416]
stp x16, x19, [x24, #432]
stp x15, x21, [x24, #448]
ldp q24, q25, [x24, #176]
ldp x13, x14, [x25, #464]
ldp x10, x11, [x25, #480]
ldr x12, [x26, #0]
ldr q26, [x24, #208]
mul x15, x12, x4
umulh x16, x12, x4
usra v25.2d, v24.2d, #6
mul x17, x13, x4
umulh x19, x13, x4
mul x20, x14, x4
ushl v0.2d, v26.2d, v28.2d
umulh x21, x14, x4
mul x22, x11, x5
ldp q2, q4, [x24, #224]
umulh x23, x11, x5
adds x15, x15, x22
adc x16, x16, x23
ldr q6, [x24, #256]
mul x22, x12, x5
umulh x23, x12, x5
usra v4.2d, v2.2d, #6
adds x17, x17, x22
adc x19, x19, x23
mul x22, x13, x5
ushl v16.2d, v6.2d, v28.2d
umulh x23, x13, x5
adds x20, x20, x22
sub v18.2d, v1.2d, v5.2d
adc x21, x21, x23
mul x22, x10, x6
umulh x23, x10, x6
add v20.2d, v18.2d, v21.2d
adds x15, x15, x22
adc x16, x16, x23
sub v22.2d, v3.2d, v7.2d
mul x22, x11, x6
umulh x23, x11, x6
adds x17, x17, x22
add v24.2d, v22.2d, v23.2d
adc x19, x19, x23
mul x22, x12, x6
sub v26.2d, v17.2d, v1.2d
umulh x23, x12, x6
adds x20, x20, x22
adc x21, x21, x23
add v2.2d, v26.2d, v25.2d
stp x17, x20, [x24, #464]
stp x16, x19, [x24, #480]
sub v6.2d, v19.2d, v3.2d
stp x15, x21, [x24, #496]
ldp x13, x14, [x25, #448]
ldp x10, x11, [x25, #464]
add v18.2d, v6.2d, v0.2d
ldr x12, [x26, #24]
mul x15, x12, x1
umulh x16, x12, x1
sub v21.2d, v5.2d, v17.2d
mul x17, x13, x1
umulh x19, x13, x1
add v22.2d, v21.2d, v4.2d
mul x20, x14, x1
umulh x21, x14, x1
mul x22, x11, x2
sub v23.2d, v7.2d, v19.2d
umulh x23, x11, x2
adds x15, x15, x22
add v1.2d, v23.2d, v16.2d
adc x16, x16, x23
mul x22, x12, x2
umulh x23, x12, x2
zip1 v26.2d, v24.2d, v18.2d
adds x17, x17, x22
adc x19, x19, x23
zip2 v25.2d, v1.2d, v24.2d
mul x22, x13, x2
umulh x23, x13, x2
adds x20, x20, x22
ushl v3.2d, v25.2d, v27.2d
adc x21, x21, x23
mul x22, x10, x3
add v6.2d, v26.2d, v3.2d
umulh x23, x10, x3
adds x15, x15, x22
adc x16, x16, x23
ext v0.16b, v18.16b, v18.16b, #8
mul x22, x11, x3
umulh x23, x11, x3
add v5.2d, v1.2d, v0.2d
adds x17, x17, x22
adc x19, x19, x23
mul x22, x12, x3
stp q20, q2, [x26, #192]
umulh x23, x12, x3
adds x20, x20, x22
stp q22, q6, [x26, #224]
adc x21, x21, x23
stp x17, x20, [x25, #0]
stp x16, x19, [x25, #16]
str q5, [x26, #256]
stp x15, x21, [x25, #32]
sub x22, x1, x4
ldp q17, q21, [x26, #112]
sub x1, x7, x1
sub x4, x4, x7
add x7, x22, #0
ldp q4, q7, [x26, #144]
sub x22, x2, x5
sub x2, x8, x2
sub x5, x5, x8
ldr q19, [x26, #176]
add x8, x22, #0
sub x22, x3, x6
ldr q23, [x26, #272]
sub x3, x9, x3
sub x6, x6, x9
add x9, x22, #0
shl v16.2d, v20.2d, #1
ldp x10, x11, [x25, #416]
ldp x13, x14, [x25, #432]
add v24.2d, v23.2d, v16.2d
ldr x12, [x26, #16]
mul x15, x12, x4
smulh x16, x12, x4
add v25.2d, v24.2d, v17.2d
mul x17, x13, x4
smulh x19, x13, x4
ldr q26, [x26, #288]
mul x20, x14, x4
smulh x21, x14, x4
mul x22, x11, x5
shl v3.2d, v2.2d, #1
smulh x23, x11, x5
adds x15, x15, x22
add v18.2d, v26.2d, v3.2d
adc x16, x16, x23
mul x22, x12, x5
smulh x23, x12, x5
add v1.2d, v18.2d, v21.2d
adds x17, x17, x22
adc x19, x19, x23
ldr q0, [x26, #304]
mul x22, x13, x5
smulh x23, x13, x5
adds x20, x20, x22
shl v20.2d, v22.2d, #1
adc x21, x21, x23
mul x22, x10, x6
add v23.2d, v0.2d, v20.2d
smulh x23, x10, x6
adds x15, x15, x22
adc x16, x16, x23
add v16.2d, v23.2d, v4.2d
mul x22, x11, x6
smulh x23, x11, x6
ldr q24, [x26, #320]
adds x17, x17, x22
adc x19, x19, x23
mul x22, x12, x6
shl v17.2d, v6.2d, #1
smulh x23, x12, x6
adds x20, x20, x22
adc x21, x21, x23
add v2.2d, v24.2d, v17.2d
stp x17, x20, [x24, #272]
stp x16, x19, [x24, #288]
add v26.2d, v2.2d, v7.2d
stp x15, x21, [x24, #304]
ldp x13, x14, [x25, #336]
ldr x12, [x25, #384]
ldr q3, [x26, #336]
ldp x10, x11, [x25, #432]
mul x15, x12, x1
shl v18.2d, v5.2d, #1
smulh x16, x12, x1
mul x17, x13, x1
smulh x19, x13, x1
add v21.2d, v3.2d, v18.2d
mul x20, x14, x1
smulh x21, x14, x1
add v22.2d, v21.2d, v19.2d
mul x22, x11, x2
smulh x23, x11, x2
adds x15, x15, x22
zip1 v0.2d, v26.2d, v25.2d
adc x16, x16, x23
mul x22, x12, x2
ext v20.16b, v26.16b, v1.16b, #8
smulh x23, x12, x2
adds x17, x17, x22
adc x19, x19, x23
zip1 v23.2d, v22.2d, v16.2d
mul x22, x13, x2
smulh x23, x13, x2
zip2 v4.2d, v16.2d, v25.2d
adds x20, x20, x22
adc x21, x21, x23
mul x22, x10, x3
ext v6.16b, v1.16b, v1.16b, #8
smulh x23, x10, x3
adds x15, x15, x22
ushl v24.2d, v4.2d, v29.2d
adc x16, x16, x23
mul x22, x11, x3
smulh x23, x11, x3
and v17.16b, v25.16b, v30.16b
adds x17, x17, x22
adc x19, x19, x23
usra v17.2d, v0.2d, #58
mul x22, x12, x3
smulh x23, x12, x3
adds x20, x20, x22
and v2.16b, v1.16b, v30.16b
adc x21, x21, x23
stp x17, x20, [x24, #320]
stp x16, x19, [x24, #336]
usra v2.2d, v20.2d, #58
stp x15, x21, [x24, #352]
ldp x10, x11, [x25, #336]
and v7.16b, v16.16b, v31.16b
ldp x13, x14, [x25, #352]
ldr x12, [x25, #392]
mul x15, x12, x7
usra v7.2d, v23.2d, #58
smulh x16, x12, x7
mul x17, x13, x7
and v5.16b, v26.16b, v30.16b
smulh x19, x13, x7
mul x20, x14, x7
smulh x21, x14, x7
add v3.2d, v5.2d, v24.2d
mul x22, x11, x8
smulh x23, x11, x8
and v18.16b, v22.16b, v30.16b
adds x15, x15, x22
adc x16, x16, x23
mul x22, x12, x8
usra v18.2d, v6.2d, #58
smulh x23, x12, x8
adds x17, x17, x22
shl v21.2d, v17.2d, #3
adc x19, x19, x23
mul x22, x13, x8
smulh x23, x13, x8
shl v19.2d, v2.2d, #3
adds x20, x20, x22
adc x21, x21, x23
shl v4.2d, v7.2d, #3
mul x22, x10, x9
smulh x23, x10, x9
adds x15, x15, x22
shl v25.2d, v3.2d, #3
adc x16, x16, x23
mul x22, x11, x9
shl v0.2d, v18.2d, #3
smulh x23, x11, x9
adds x17, x17, x22
adc x19, x19, x23
stp q21, q19, [x0, #368]
mul x22, x12, x9
smulh x23, x12, x9
stp q4, q25, [x0, #400]
adds x20, x20, x22
adc x21, x21, x23
stp x17, x20, [x24, #368]
str q0, [x0, #432]
stp x16, x19, [x24, #384]
stp x15, x21, [x24, #400]
ldp x2, x3, [x0, #368]
ldp q0, q1, [x24, #272]
ldr q2, [x24, #304]
ldp x5, x6, [x0, #384]
usra v1.2d, v0.2d, #6
ldp x8, x9, [x0, #400]
ushl v3.2d, v2.2d, v28.2d
ldp x1, x4, [x0, #416]
ldp q4, q5, [x24, #320]
ldr x7, [x0, #432]
ldr q6, [x24, #352]
add x10, x2, x2
usra v5.2d, v4.2d, #6
add x11, x3, x3
ushl v7.2d, v6.2d, v28.2d
add x12, x4, x4
ldp q16, q17, [x24, #368]
add x13, x5, x5
ldr q18, [x24, #400]
add x14, x6, x6
usra v17.2d, v16.2d, #6
add x15, x7, x7
ushl v19.2d, v18.2d, v28.2d
add x16, x8, x8
ldp q20, q21, [x24, #416]
add x17, x9, x9
ldr q22, [x24, #448]
mul x19, x1, x1
usra v21.2d, v20.2d, #6
umulh x20, x1, x1
ushl v23.2d, v22.2d, v28.2d
mul x21, x10, x17
ldp q24, q25, [x24, #464]
umulh x22, x10, x17
ldr q26, [x24, #496]
adds x19, x19, x21
usra v25.2d, v24.2d, #6
adc x20, x20, x22
ushl v0.2d, v26.2d, v28.2d
mul x21, x11, x16
ldp q2, q4, [x25, #0]
umulh x22, x11, x16
ldr q6, [x25, #32]
adds x19, x19, x21
usra v4.2d, v2.2d, #6
adc x20, x20, x22
ushl v16.2d, v6.2d, v28.2d
mul x21, x12, x15
sub v18.2d, v1.2d, v5.2d
umulh x22, x12, x15
add v20.2d, v18.2d, v21.2d
adds x19, x19, x21
sub v22.2d, v3.2d, v7.2d
adc x20, x20, x22
add v24.2d, v22.2d, v23.2d
mul x21, x13, x14
sub v26.2d, v17.2d, v1.2d
add v2.2d, v26.2d, v25.2d
umulh x22, x13, x14
sub v6.2d, v19.2d, v3.2d
adds x19, x19, x21
add v18.2d, v6.2d, v0.2d
adc x20, x20, x22
sub v21.2d, v5.2d, v17.2d
str x19, [x26, #128]
add v22.2d, v21.2d, v4.2d
str x20, [x26, #48]
sub v23.2d, v7.2d, v19.2d
mul x19, x1, x10
add v1.2d, v23.2d, v16.2d
umulh x20, x1, x10
zip1 v26.2d, v24.2d, v18.2d
mul x21, x11, x17
zip2 v25.2d, v1.2d, v24.2d
umulh x22, x11, x17
ushl v3.2d, v25.2d, v27.2d
adds x19, x19, x21
add v6.2d, v26.2d, v3.2d
adc x20, x20, x22
ext v0.16b, v18.16b, v18.16b, #8
mul x21, x12, x16
add v5.2d, v1.2d, v0.2d
umulh x22, x12, x16
ldr q17, [x26, #272]
adds x19, x19, x21
add v21.2d, v17.2d, v20.2d
adc x20, x20, x22
ldr q4, [x26, #288]
mul x21, x13, x15
add v7.2d, v4.2d, v2.2d
umulh x22, x13, x15
ldr q19, [x26, #304]
adds x19, x19, x21
add v23.2d, v19.2d, v22.2d
adc x20, x20, x22
ldr q16, [x26, #320]
mul x21, x14, x6
add v24.2d, v16.2d, v6.2d
umulh x22, x14, x6
ldr q25, [x26, #336]
adds x19, x19, x21
add v26.2d, v25.2d, v5.2d
adc x20, x20, x22
zip1 v3.2d, v24.2d, v21.2d
str x19, [x26, #32]
ext v18.16b, v24.16b, v7.16b, #8
str x20, [x26, #56]
zip1 v1.2d, v26.2d, v23.2d
mul x19, x1, x11
zip2 v0.2d, v23.2d, v21.2d
umulh x20, x1, x11
ext v17.16b, v7.16b, v7.16b, #8
mul x21, x2, x2
ushl v20.2d, v0.2d, v29.2d
and v4.16b, v21.16b, v30.16b
umulh x22, x2, x2
orr v2.16b, v4.16b, v4.16b
adds x19, x19, x21
usra v2.2d, v3.2d, #58
adc x20, x20, x22
and v19.16b, v7.16b, v30.16b
mul x21, x12, x17
orr v22.16b, v19.16b, v19.16b
umulh x22, x12, x17
usra v22.2d, v18.2d, #58
adds x19, x19, x21
and v16.16b, v23.16b, v31.16b
adc x20, x20, x22
orr v6.16b, v16.16b, v16.16b
mul x21, x13, x16
usra v6.2d, v1.2d, #58
umulh x22, x13, x16
and v25.16b, v24.16b, v30.16b
adds x19, x19, x21
add v5.2d, v25.2d, v20.2d
adc x20, x20, x22
and v0.16b, v26.16b, v30.16b
mul x21, x14, x15
orr v21.16b, v0.16b, v0.16b
umulh x22, x14, x15
usra v21.2d, v17.2d, #58
adds x19, x19, x21
shl v3.2d, v2.2d, #3
adc x20, x20, x22
shl v7.2d, v22.2d, #3
str x19, [x26, #40]
shl v18.2d, v6.2d, #3
str x20, [x26, #152]
shl v23.2d, v5.2d, #3
mul x19, x1, x12
shl v1.2d, v21.2d, #3
umulh x20, x1, x12
stp q3, q7, [x25, #336]
mul x21, x2, x11
stp q18, q23, [x25, #368]
umulh x22, x2, x11
str q1, [x25, #400]
adds x19, x19, x21
add v24.2d, v7.2d, v7.2d
adc x20, x20, x22
str q24, [x25, #416]
mul x21, x13, x17
add v26.2d, v18.2d, v18.2d
umulh x22, x13, x17
str q26, [x25, #432]
adds x19, x19, x21
add v17.2d, v3.2d, v7.2d
adc x20, x20, x22
add v2.2d, v17.2d, v18.2d
str q2, [x25, #448]
mul x21, x14, x16
add v22.2d, v2.2d, v18.2d
umulh x22, x14, x16
str q22, [x25, #464]
adds x19, x19, x21
add v6.2d, v22.2d, v7.2d
adc x20, x20, x22
str q6, [x25, #480]
mul x21, x15, x7
add v5.2d, v6.2d, v3.2d
umulh x22, x15, x7
str q5, [x25, #496]
adds x19, x19, x21
ext v21.16b, v23.16b, v23.16b, #8
adc x20, x20, x22
add v24.2d, v23.2d, v21.2d
str x19, [x26, #136]
add v26.2d, v24.2d, v1.2d
str x20, [x26, #80]
add v17.2d, v26.2d, v1.2d
mul x19, x1, x13
add v2.2d, v17.2d, v21.2d
umulh x20, x1, x13
zip1 v18.2d, v17.2d, v2.2d
mul x21, x2, x12
str q18, [x26, #0]
umulh x22, x2, x12
add v22.2d, v1.2d, v1.2d
adds x19, x19, x21
zip1 v7.2d, v22.2d, v26.2d
adc x20, x20, x22
str q7, [x26, #16]
mul x21, x3, x3
ldr q6, [x0, #368]
umulh x22, x3, x3
ldr q3, [x0, #0]
adds x19, x19, x21
add v5.2d, v3.2d, v6.2d
adc x20, x20, x22
str q5, [x0, #0]
mul x21, x14, x17
ldr q23, [x26, #272]
umulh x22, x14, x17
usra v23.2d, v3.2d, #3
adds x19, x19, x21
ldr q24, [x0, #80]
adc x20, x20, x22
usra v23.2d, v24.2d, #3
mul x21, x15, x16
ushr v21.2d, v6.2d, #3
umulh x22, x15, x16
sub v17.2d, v23.2d, v21.2d
adds x19, x19, x21
ldr q2, [x0, #384]
adc x20, x20, x22
ldr q18, [x0, #16]
add v1.2d, v18.2d, v2.2d
str x19, [x26, #64]
str q1, [x0, #16]
str x20, [x26, #88]
ldr q22, [x26, #288]
mul x19, x1, x14
usra v22.2d, v18.2d, #3
umulh x20, x1, x14
ldr q26, [x0, #96]
mul x21, x2, x13
usra v22.2d, v26.2d, #3
umulh x22, x2, x13
ushr v7.2d, v2.2d, #3
adds x19, x19, x21
sub v5.2d, v22.2d, v7.2d
adc x20, x20, x22
ldr q3, [x0, #400]
mul x21, x3, x12
ldr q24, [x0, #32]
umulh x22, x3, x12
add v6.2d, v24.2d, v3.2d
adds x19, x19, x21
str q6, [x0, #32]
adc x20, x20, x22
ldr q23, [x26, #304]
mul x21, x15, x17
usra v23.2d, v24.2d, #3
umulh x22, x15, x17
ldr q21, [x0, #112]
adds x19, x19, x21
usra v23.2d, v21.2d, #3
adc x20, x20, x22
ushr v1.2d, v3.2d, #3
mul x21, x16, x8
sub v18.2d, v23.2d, v1.2d
umulh x22, x16, x8
ldr q26, [x0, #416]
adds x19, x19, x21
ldr q2, [x0, #48]
adc x20, x20, x22
add v22.2d, v2.2d, v26.2d
str x19, [x26, #72]
str q22, [x0, #48]
str x20, [x26, #176]
ldr q7, [x26, #320]
mul x19, x1, x15
usra v7.2d, v2.2d, #3
umulh x20, x1, x15
ldr q6, [x0, #128]
mul x21, x2, x14
usra v7.2d, v6.2d, #3
umulh x22, x2, x14
ushr v24.2d, v26.2d, #3
adds x19, x19, x21
sub v21.2d, v7.2d, v24.2d
ldr q3, [x0, #432]
adc x20, x20, x22
ldr q23, [x0, #64]
mul x21, x3, x13
add v1.2d, v23.2d, v3.2d
umulh x22, x3, x13
str q1, [x0, #64]
adds x19, x19, x21
ldr q22, [x26, #336]
adc x20, x20, x22
usra v22.2d, v23.2d, #3
mul x21, x4, x4
ldr q2, [x0, #144]
umulh x22, x4, x4
usra v22.2d, v2.2d, #3
adds x19, x19, x21
ushr v6.2d, v3.2d, #3
adc x20, x20, x22
sub v26.2d, v22.2d, v6.2d
mul x21, x16, x17
zip1 v7.2d, v21.2d, v17.2d
umulh x22, x16, x17
ext v24.16b, v21.16b, v5.16b, #8
adds x19, x19, x21
zip1 v1.2d, v26.2d, v18.2d
adc x20, x20, x22
zip2 v23.2d, v18.2d, v17.2d
str x19, [x26, #160]
ext v2.16b, v5.16b, v5.16b, #8
str x20, [x26, #112]
ushl v3.2d, v23.2d, v29.2d
mul x19, x1, x16
and v22.16b, v17.16b, v30.16b
umulh x20, x1, x16
usra v22.2d, v7.2d, #58
mul x21, x2, x15
and v6.16b, v5.16b, v30.16b
umulh x22, x2, x15
usra v6.2d, v24.2d, #58
adds x19, x19, x21
and v23.16b, v18.16b, v31.16b
adc x20, x20, x22
usra v23.2d, v1.2d, #58
mul x21, x3, x14
and v17.16b, v21.16b, v30.16b
umulh x22, x3, x14
add v7.2d, v17.2d, v3.2d
adds x19, x19, x21
and v5.16b, v26.16b, v30.16b
adc x20, x20, x22
usra v5.2d, v2.2d, #58
mul x21, x4, x13
shl v24.2d, v22.2d, #3
umulh x22, x4, x13
shl v18.2d, v6.2d, #3
adds x19, x19, x21
shl v1.2d, v23.2d, #3
shl v21.2d, v7.2d, #3
adc x20, x20, x22
shl v17.2d, v5.2d, #3
mul x21, x17, x9
stp q24, q18, [x0, #80]
umulh x22, x17, x9
stp q1, q21, [x0, #112]
adds x19, x19, x21
str q17, [x0, #144]
adc x20, x20, x22
add v3.2d, v18.2d, v18.2d
str x19, [x26, #96]
str q3, [x0, #160]
str x20, [x26, #120]
add v26.2d, v1.2d, v1.2d
mul x19, x1, x17
str q26, [x0, #176]
umulh x20, x1, x17
add v2.2d, v24.2d, v18.2d
mul x21, x2, x16
add v22.2d, v2.2d, v1.2d
umulh x22, x2, x16
str q22, [x0, #192]
adds x19, x19, x21
add v6.2d, v22.2d, v1.2d
adc x20, x20, x22
str q6, [x0, #208]
mul x21, x3, x15
add v23.2d, v6.2d, v18.2d
umulh x22, x3, x15
str q23, [x0, #224]
adds x19, x19, x21
add v7.2d, v23.2d, v24.2d
adc x20, x20, x22
str q7, [x0, #240]
mul x21, x4, x14
ext v5.16b, v21.16b, v21.16b, #8
umulh x22, x4, x14
add v3.2d, v21.2d, v5.2d
adds x19, x19, x21
add v26.2d, v3.2d, v17.2d
adc x20, x20, x22
add v2.2d, v26.2d, v17.2d
mul x21, x5, x5
add v22.2d, v2.2d, v5.2d
umulh x22, x5, x5
zip1 v1.2d, v2.2d, v22.2d
adds x19, x19, x21
str q1, [x0, #256]
adc x20, x20, x22
add v6.2d, v17.2d, v17.2d
str x19, [x26, #104]
zip1 v18.2d, v6.2d, v26.2d
str x20, [x26, #144]
str q18, [x0, #272]
ret
.p2align 6
.globl hx_p521_ecdh_digit58
hx_p521_ecdh_digit58:
add x27, x0, #1080
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
lsr x10, x9, #59
extr x9, x9, x8, #59
extr x8, x8, x7, #59
extr x7, x7, x6, #59
extr x6, x6, x5, #59
extr x5, x5, x4, #59
extr x4, x4, x3, #59
extr x3, x3, x2, #59
extr x2, x2, x1, #59
lsl x1, x1, #5
add x27, x0, #1080
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
lsr x17, x10, #4
sub x17, x17, #1
eor x17, x10, x17
movz x16, #15, lsl #0
and x17, x17, x16
dup v24.2d, x17
lsr x10, x10, #1
add x16, x0, #2520
movz x17, #1, lsl #0
dup v20.2d, x17
movi v19.2d, #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
movi v7.2d, #0
movi v16.2d, #0
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
cmeq v18.2d, v19.2d, v24.2d
add v19.2d, v19.2d, v20.2d
ldr q17, [x16, #0]
bit v0.16b, v17.16b, v18.16b
ldr q17, [x16, #16]
bit v1.16b, v17.16b, v18.16b
ldr q17, [x16, #32]
bit v2.16b, v17.16b, v18.16b
ldr q17, [x16, #48]
bit v3.16b, v17.16b, v18.16b
ldr q17, [x16, #64]
bit v4.16b, v17.16b, v18.16b
ldr q17, [x16, #80]
bit v5.16b, v17.16b, v18.16b
ldr q17, [x16, #96]
bit v6.16b, v17.16b, v18.16b
ldr q17, [x16, #112]
bit v7.16b, v17.16b, v18.16b
ldr q17, [x16, #128]
bit v16.16b, v17.16b, v18.16b
add x16, x16, #144
add x16, x0, #936
str q0, [x16, #0]
str q1, [x16, #16]
str q2, [x16, #32]
str q3, [x16, #48]
str q4, [x16, #64]
str q5, [x16, #80]
str q6, [x16, #96]
str q7, [x16, #112]
str q16, [x16, #128]
add x27, x0, #1008
ldp x1, x2, [x27, #0]
ldp x3, x4, [x27, #16]
ldp x5, x6, [x27, #32]
ldp x7, x8, [x27, #48]
ldr x9, [x27, #64]
movn x22, #7, lsl #0
movk x22, #4095, lsl #48
movn x23, #3, lsl #0
movk x23, #4095, lsl #48
movz x17, #8, lsl #0
subs x16, x10, x17
sub x16, x22, x1
csel x1, x1, x16, hs
sub x16, x23, x2
csel x2, x2, x16, hs
sub x16, x23, x3
csel x3, x3, x16, hs
sub x16, x23, x4
csel x4, x4, x16, hs
sub x16, x23, x5
csel x5, x5, x16, hs
sub x16, x23, x6
csel x6, x6, x16, hs
sub x16, x23, x7
csel x7, x7, x16, hs
sub x16, x23, x8
csel x8, x8, x16, hs
sub x16, x23, x9
csel x9, x9, x16, hs
add x27, x0, #1008
stp x1, x2, [x27, #0]
stp x3, x4, [x27, #16]
stp x5, x6, [x27, #32]
stp x7, x8, [x27, #48]
str x9, [x27, #64]
ret
.p2align 6
.globl hx_p521_add58
hx_p521_add58:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
str x30, [x0, #472]
add x16, x0, #936
ldp q0, q1, [x16, #0]
ldp q2, q3, [x16, #32]
ldr q4, [x16, #64]
ext v5.16b, v0.16b, v1.16b, #8
ext v6.16b, v3.16b, v4.16b, #8
ext v7.16b, v1.16b, v1.16b, #8
zip1 v16.2d, v0.2d, v7.2d
zip1 v17.2d, v16.2d, v5.2d
ext v18.16b, v16.16b, v2.16b, #8
zip1 v19.2d, v3.2d, v6.2d
zip2 v20.2d, v6.2d, v5.2d
ext v21.16b, v2.16b, v2.16b, #8
ushl v22.2d, v20.2d, v29.2d
and v23.16b, v5.16b, v30.16b
usra v23.2d, v17.2d, #58
and v24.16b, v2.16b, v30.16b
usra v24.2d, v18.2d, #58
and v25.16b, v6.16b, v31.16b
usra v25.2d, v19.2d, #58
and v26.16b, v16.16b, v30.16b
add v1.2d, v26.2d, v22.2d
and v0.16b, v3.16b, v30.16b
usra v0.2d, v21.2d, #58
shl v7.2d, v23.2d, #3
shl v20.2d, v24.2d, #3
shl v5.2d, v25.2d, #3
shl v17.2d, v1.2d, #3
shl v2.2d, v0.2d, #3
str q7, [x0, #2256]
str q20, [x0, #2272]
str q5, [x0, #2288]
str q17, [x0, #2304]
str q2, [x0, #2320]
ldp q18, q6, [x16, #80]
ldp q19, q16, [x16, #112]
ext v26.16b, v4.16b, v6.16b, #8
ext v22.16b, v6.16b, v19.16b, #8
ext v3.16b, v19.16b, v19.16b, #8
zip1 v21.2d, v26.2d, v18.2d
ext v23.16b, v26.16b, v22.16b, #8
zip1 v24.2d, v3.2d, v16.2d
zip2 v25.2d, v16.2d, v18.2d
ext v1.16b, v22.16b, v22.16b, #8
ushl v0.2d, v25.2d, v29.2d
and v7.16b, v18.16b, v30.16b
usra v7.2d, v21.2d, #58
and v20.16b, v22.16b, v30.16b
usra v20.2d, v23.2d, #58
and v5.16b, v16.16b, v31.16b
usra v5.2d, v24.2d, #58
and v17.16b, v26.16b, v30.16b
add v2.2d, v17.2d, v0.2d
and v4.16b, v3.16b, v30.16b
usra v4.2d, v1.2d, #58
shl v6.2d, v7.2d, #3
shl v19.2d, v20.2d, #3
shl v25.2d, v5.2d, #3
shl v18.2d, v2.2d, #3
shl v21.2d, v4.2d, #3
stp q6, q19, [x0, #288]
stp q25, q18, [x0, #320]
str q21, [x0, #352]
ldr q0, [x0, #1360]
ushr v1.2d, v0.2d, #3
ldr q2, [x0, #1376]
ushr v3.2d, v2.2d, #3
ldr q4, [x0, #1392]
ushr v5.2d, v4.2d, #3
ldr q6, [x0, #1408]
ushr v7.2d, v6.2d, #3
ldr q16, [x0, #1424]
ushr v17.2d, v16.2d, #3
shl v18.2d, v1.2d, #1
add v19.2d, v1.2d, v18.2d
shl v20.2d, v3.2d, #1
add v21.2d, v3.2d, v20.2d
shl v22.2d, v5.2d, #1
add v23.2d, v5.2d, v22.2d
shl v24.2d, v7.2d, #1
add v25.2d, v7.2d, v24.2d
shl v26.2d, v17.2d, #1
add v0.2d, v17.2d, v26.2d
zip1 v2.2d, v25.2d, v19.2d
ext v4.16b, v25.16b, v21.16b, #8
zip1 v6.2d, v0.2d, v23.2d
zip2 v16.2d, v23.2d, v19.2d
ext v1.16b, v21.16b, v21.16b, #8
ushl v18.2d, v16.2d, v29.2d
and v3.16b, v19.16b, v30.16b
usra v3.2d, v2.2d, #58
and v20.16b, v21.16b, v30.16b
usra v20.2d, v4.2d, #58
and v5.16b, v23.16b, v31.16b
usra v5.2d, v6.2d, #58
and v22.16b, v25.16b, v30.16b
add v7.2d, v22.2d, v18.2d
and v24.16b, v0.16b, v30.16b
usra v24.2d, v1.2d, #58
shl v17.2d, v3.2d, #3
shl v26.2d, v20.2d, #3
shl v16.2d, v5.2d, #3
shl v19.2d, v7.2d, #3
shl v2.2d, v24.2d, #3
stp q17, q26, [x0, #0]
stp q16, q19, [x0, #32]
str q2, [x0, #64]
add x23, x0, #1360
add x22, x0, #0
add x24, x0, #784
add x25, x0, #496
add x26, x0, #2048
bl hx_p521_mulfin58
ldr q5, [x0, #1808]
ldr q6, [x0, #1824]
ldr q7, [x0, #1840]
ldr q16, [x0, #1856]
ldr q17, [x0, #1872]
orr v0.16b, v5.16b, v5.16b
orr v1.16b, v6.16b, v6.16b
orr v2.16b, v7.16b, v7.16b
orr v3.16b, v16.16b, v16.16b
orr v4.16b, v17.16b, v17.16b
movi v26.2d, #0
add x25, x0, #784
add x26, x0, #80
bl hx_p521_fin58
add x23, x0, #80
add x22, x0, #2256
add x24, x0, #496
add x25, x0, #784
add x26, x0, #2048
bl hx_p521_mulfin58
ldr q5, [x0, #1152]
ushr v6.2d, v5.2d, #3
ldr q7, [x0, #1168]
ushr v16.2d, v7.2d, #3
ldr q17, [x0, #1184]
ushr v18.2d, v17.2d, #3
ldr q19, [x0, #1200]
ushr v20.2d, v19.2d, #3
ldr q21, [x0, #1216]
ushr v22.2d, v21.2d, #3
ldr q23, [x0, #1808]
sub v24.2d, v23.2d, v6.2d
ldr q25, [x0, #1824]
sub v5.2d, v25.2d, v16.2d
ldr q7, [x0, #1840]
sub v17.2d, v7.2d, v18.2d
ldr q19, [x0, #1856]
sub v21.2d, v19.2d, v20.2d
ldr q23, [x0, #1872]
sub v6.2d, v23.2d, v22.2d
orr v0.16b, v24.16b, v24.16b
orr v1.16b, v5.16b, v5.16b
orr v2.16b, v17.16b, v17.16b
orr v3.16b, v21.16b, v21.16b
orr v4.16b, v6.16b, v6.16b
movi v26.2d, #0
add x23, x0, #80
add x22, x0, #0
add x24, x0, #784
add x25, x0, #496
add x26, x0, #1568
bl hx_p521_mulfin58
ldr q0, [x0, #1568]
ldr q1, [x0, #1584]
ldr q2, [x0, #1600]
ldr q3, [x0, #1616]
ldr q4, [x0, #1632]
shl v5.2d, v0.2d, #1
add v6.2d, v0.2d, v5.2d
shl v7.2d, v1.2d, #1
add v16.2d, v1.2d, v7.2d
shl v17.2d, v2.2d, #1
add v18.2d, v2.2d, v17.2d
shl v19.2d, v3.2d, #1
add v20.2d, v3.2d, v19.2d
shl v21.2d, v4.2d, #1
add v22.2d, v4.2d, v21.2d
str q6, [x0, #2256]
str q16, [x0, #2272]
str q18, [x0, #2288]
str q20, [x0, #2304]
str q22, [x0, #2320]
ldr q5, [x0, #1808]
ldr q6, [x0, #1824]
ldr q7, [x0, #1840]
ldr q16, [x0, #1856]
ldr q17, [x0, #1872]
orr v0.16b, v5.16b, v5.16b
orr v1.16b, v6.16b, v6.16b
orr v2.16b, v7.16b, v7.16b
orr v3.16b, v16.16b, v16.16b
orr v4.16b, v17.16b, v17.16b
movi v26.2d, #0
add x23, x0, #1568
add x22, x0, #2256
add x24, x0, #496
add x25, x0, #784
add x26, x0, #2048
bl hx_p521_mulfin58
ldr q5, [x0, #1808]
ldr q6, [x0, #1824]
ldr q7, [x0, #1840]
ldr q16, [x0, #1856]
ldr q17, [x0, #1872]
orr v0.16b, v5.16b, v5.16b
orr v1.16b, v6.16b, v6.16b
orr v2.16b, v7.16b, v7.16b
orr v3.16b, v16.16b, v16.16b
orr v4.16b, v17.16b, v17.16b
movi v26.2d, #0
add x23, x0, #2048
add x22, x0, #288
add x24, x0, #784
add x25, x0, #496
add x26, x0, #80
bl hx_p521_mulfin58
ldr q5, [x0, #368]
ushr v6.2d, v5.2d, #3
ldr q7, [x0, #384]
ushr v16.2d, v7.2d, #3
ldr q17, [x0, #400]
ushr v18.2d, v17.2d, #3
ldr q19, [x0, #416]
ushr v20.2d, v19.2d, #3
ldr q21, [x0, #432]
ushr v22.2d, v21.2d, #3
ldr q23, [x0, #1808]
add v24.2d, v23.2d, v6.2d
shl v25.2d, v6.2d, #3
add v5.2d, v24.2d, v25.2d
ldr q7, [x0, #1824]
add v17.2d, v7.2d, v16.2d
shl v19.2d, v16.2d, #3
add v21.2d, v17.2d, v19.2d
ldr q23, [x0, #1840]
add v6.2d, v23.2d, v18.2d
shl v24.2d, v18.2d, #3
add v25.2d, v6.2d, v24.2d
ldr q7, [x0, #1856]
add v16.2d, v7.2d, v20.2d
shl v17.2d, v20.2d, #3
add v19.2d, v16.2d, v17.2d
ldr q23, [x0, #1872]
add v18.2d, v23.2d, v22.2d
shl v6.2d, v22.2d, #3
add v24.2d, v18.2d, v6.2d
orr v0.16b, v5.16b, v5.16b
orr v1.16b, v21.16b, v21.16b
orr v2.16b, v25.16b, v25.16b
orr v3.16b, v19.16b, v19.16b
orr v4.16b, v24.16b, v24.16b
zip1 v26.2d, v27.2d, v27.2d
add x23, x0, #1152
add x22, x0, #80
add x24, x0, #496
add x25, x0, #784
add x26, x0, #2256
bl hx_p521_mulfin58
ldr q5, [x0, #1808]
ldr q6, [x0, #1824]
ldr q7, [x0, #1840]
ldr q16, [x0, #1856]
ldr q17, [x0, #1872]
orr v0.16b, v5.16b, v5.16b
orr v1.16b, v6.16b, v6.16b
orr v2.16b, v7.16b, v7.16b
orr v3.16b, v16.16b, v16.16b
orr v4.16b, v17.16b, v17.16b
movi v26.2d, #0
add x23, x0, #1568
add x22, x0, #0
add x24, x0, #784
add x25, x0, #496
add x26, x0, #2048
bl hx_p521_mulfin58
ldr q5, [x0, #1808]
ldr q6, [x0, #1824]
ldr q7, [x0, #1840]
ldr q16, [x0, #1856]
ldr q17, [x0, #1872]
orr v0.16b, v5.16b, v5.16b
orr v1.16b, v6.16b, v6.16b
orr v2.16b, v7.16b, v7.16b
orr v3.16b, v16.16b, v16.16b
orr v4.16b, v17.16b, v17.16b
zip1 v26.2d, v27.2d, v27.2d
add x23, x0, #1568
add x22, x0, #80
add x24, x0, #496
add x25, x0, #784
add x26, x0, #1360
bl hx_p521_mulfin58
ldr q5, [x0, #1808]
ldr q6, [x0, #1824]
ldr q7, [x0, #1840]
ldr q16, [x0, #1856]
ldr q17, [x0, #1872]
orr v0.16b, v5.16b, v5.16b
orr v1.16b, v6.16b, v6.16b
orr v2.16b, v7.16b, v7.16b
orr v3.16b, v16.16b, v16.16b
orr v4.16b, v17.16b, v17.16b
movi v26.2d, #0
add x23, x0, #2256
add x22, x0, #2256
add x24, x0, #784
add x25, x0, #496
add x26, x0, #80
bl hx_p521_mulfin58
ldr q5, [x0, #80]
ushr v6.2d, v5.2d, #3
ldr q7, [x0, #96]
ushr v16.2d, v7.2d, #3
ldr q17, [x0, #112]
ushr v18.2d, v17.2d, #3
ldr q19, [x0, #128]
ushr v20.2d, v19.2d, #3
ldr q21, [x0, #144]
ushr v22.2d, v21.2d, #3
ldr q23, [x0, #2048]
ushr v24.2d, v23.2d, #3
ldr q25, [x0, #2064]
ushr v5.2d, v25.2d, #3
ldr q7, [x0, #2080]
ushr v17.2d, v7.2d, #3
ldr q19, [x0, #2096]
ushr v21.2d, v19.2d, #3
ldr q23, [x0, #2112]
ushr v25.2d, v23.2d, #3
ldr q7, [x0, #1888]
shl v19.2d, v6.2d, #2
sub v23.2d, v7.2d, v19.2d
shl v6.2d, v24.2d, #3
sub v7.2d, v23.2d, v6.2d
ldr q19, [x0, #1904]
shl v24.2d, v16.2d, #2
sub v23.2d, v19.2d, v24.2d
shl v6.2d, v5.2d, #3
sub v16.2d, v23.2d, v6.2d
ldr q19, [x0, #1920]
shl v24.2d, v18.2d, #2
sub v5.2d, v19.2d, v24.2d
shl v23.2d, v17.2d, #3
sub v6.2d, v5.2d, v23.2d
ldr q18, [x0, #1936]
shl v19.2d, v20.2d, #2
sub v24.2d, v18.2d, v19.2d
shl v17.2d, v21.2d, #3
sub v5.2d, v24.2d, v17.2d
ldr q23, [x0, #1952]
shl v20.2d, v22.2d, #2
sub v18.2d, v23.2d, v20.2d
shl v19.2d, v25.2d, #3
sub v21.2d, v18.2d, v19.2d
orr v0.16b, v7.16b, v7.16b
orr v1.16b, v16.16b, v16.16b
orr v2.16b, v6.16b, v6.16b
orr v3.16b, v5.16b, v5.16b
orr v4.16b, v21.16b, v21.16b
movi v26.2d, #0
add x23, x0, #80
add x22, x0, #368
add x24, x0, #496
add x25, x0, #784
add x26, x0, #1152
bl hx_p521_mulfin58
ldr q0, [x0, #2048]
ushr v1.2d, v0.2d, #3
ldr q2, [x0, #2064]
ushr v3.2d, v2.2d, #3
ldr q4, [x0, #2080]
ushr v5.2d, v4.2d, #3
ldr q6, [x0, #2096]
ushr v7.2d, v6.2d, #3
ldr q16, [x0, #2112]
ushr v17.2d, v16.2d, #3
ldr q18, [x0, #1152]
ushr v19.2d, v18.2d, #3
ldr q20, [x0, #1168]
ushr v21.2d, v20.2d, #3
ldr q22, [x0, #1184]
ushr v23.2d, v22.2d, #3
ldr q24, [x0, #1200]
ushr v25.2d, v24.2d, #3
ldr q26, [x0, #1216]
ushr v0.2d, v26.2d, #3
ldr q2, [x0, #1808]
shl v4.2d, v1.2d, #2
add v6.2d, v2.2d, v4.2d
sub v16.2d, v6.2d, v19.2d
ldr q18, [x0, #1824]
shl v20.2d, v3.2d, #2
add v22.2d, v18.2d, v20.2d
sub v24.2d, v22.2d, v21.2d
ldr q26, [x0, #1840]
shl v1.2d, v5.2d, #2
add v2.2d, v26.2d, v1.2d
sub v4.2d, v2.2d, v23.2d
ldr q6, [x0, #1856]
shl v19.2d, v7.2d, #2
add v3.2d, v6.2d, v19.2d
sub v18.2d, v3.2d, v25.2d
ldr q20, [x0, #1872]
shl v22.2d, v17.2d, #2
add v21.2d, v20.2d, v22.2d
sub v5.2d, v21.2d, v0.2d
zip1 v26.2d, v18.2d, v16.2d
ext v1.16b, v18.16b, v24.16b, #8
zip1 v2.2d, v5.2d, v4.2d
zip2 v23.2d, v4.2d, v16.2d
ext v7.16b, v24.16b, v24.16b, #8
ushl v6.2d, v23.2d, v29.2d
and v19.16b, v16.16b, v30.16b
usra v19.2d, v26.2d, #58
and v3.16b, v24.16b, v30.16b
usra v3.2d, v1.2d, #58
and v25.16b, v4.16b, v31.16b
usra v25.2d, v2.2d, #58
and v17.16b, v18.16b, v30.16b
add v20.2d, v17.2d, v6.2d
and v22.16b, v5.16b, v30.16b
usra v22.2d, v7.2d, #58
shl v21.2d, v19.2d, #3
shl v0.2d, v3.2d, #3
shl v23.2d, v25.2d, #3
shl v16.2d, v20.2d, #3
shl v26.2d, v22.2d, #3
stp q21, q0, [x0, #0]
stp q23, q16, [x0, #32]
str q26, [x0, #64]
ldr q5, [x0, #1808]
ldr q6, [x0, #1824]
ldr q7, [x0, #1840]
ldr q16, [x0, #1856]
ldr q17, [x0, #1872]
orr v0.16b, v5.16b, v5.16b
orr v1.16b, v6.16b, v6.16b
orr v2.16b, v7.16b, v7.16b
orr v3.16b, v16.16b, v16.16b
orr v4.16b, v17.16b, v17.16b
movi v26.2d, #0
add x23, x0, #2256
add x22, x0, #0
add x24, x0, #784
add x25, x0, #496
add x26, x0, #80
bl hx_p521_mulfin58
ldr q0, [x0, #80]
ushr v1.2d, v0.2d, #3
ldr q2, [x0, #96]
ushr v3.2d, v2.2d, #3
ldr q4, [x0, #112]
ushr v5.2d, v4.2d, #3
ldr q6, [x0, #128]
ushr v7.2d, v6.2d, #3
ldr q16, [x0, #144]
ushr v17.2d, v16.2d, #3
shl v18.2d, v1.2d, #2
shl v19.2d, v3.2d, #2
shl v20.2d, v5.2d, #2
shl v21.2d, v7.2d, #2
shl v22.2d, v17.2d, #2
zip1 v23.2d, v21.2d, v18.2d
ext v24.16b, v21.16b, v19.16b, #8
zip1 v25.2d, v22.2d, v20.2d
zip2 v26.2d, v20.2d, v18.2d
ext v0.16b, v19.16b, v19.16b, #8
ushl v2.2d, v26.2d, v29.2d
and v4.16b, v18.16b, v30.16b
usra v4.2d, v23.2d, #58
and v6.16b, v19.16b, v30.16b
usra v6.2d, v24.2d, #58
and v16.16b, v20.16b, v31.16b
usra v16.2d, v25.2d, #58
and v1.16b, v21.16b, v30.16b
add v3.2d, v1.2d, v2.2d
and v5.16b, v22.16b, v30.16b
usra v5.2d, v0.2d, #58
shl v7.2d, v4.2d, #3
shl v17.2d, v6.2d, #3
shl v26.2d, v16.2d, #3
shl v18.2d, v3.2d, #3
shl v23.2d, v5.2d, #3
stp q7, q17, [x0, #0]
stp q26, q18, [x0, #32]
str q23, [x0, #64]
ldr q5, [x0, #0]
ushr v6.2d, v5.2d, #3
ldr q7, [x0, #16]
ushr v16.2d, v7.2d, #3
ldr q17, [x0, #32]
ushr v18.2d, v17.2d, #3
ldr q19, [x0, #48]
ushr v20.2d, v19.2d, #3
ldr q21, [x0, #64]
ushr v22.2d, v21.2d, #3
ldr q23, [x0, #1808]
shl v24.2d, v6.2d, #1
add v25.2d, v23.2d, v24.2d
shl v5.2d, v6.2d, #4
add v7.2d, v25.2d, v5.2d
ldr q17, [x0, #1824]
shl v19.2d, v16.2d, #1
add v21.2d, v17.2d, v19.2d
shl v23.2d, v16.2d, #4
add v24.2d, v21.2d, v23.2d
ldr q6, [x0, #1840]
shl v25.2d, v18.2d, #1
add v5.2d, v6.2d, v25.2d
shl v17.2d, v18.2d, #4
add v19.2d, v5.2d, v17.2d
ldr q16, [x0, #1856]
shl v21.2d, v20.2d, #1
add v23.2d, v16.2d, v21.2d
shl v6.2d, v20.2d, #4
add v25.2d, v23.2d, v6.2d
ldr q18, [x0, #1872]
shl v5.2d, v22.2d, #1
add v17.2d, v18.2d, v5.2d
shl v16.2d, v22.2d, #4
add v21.2d, v17.2d, v16.2d
orr v0.16b, v7.16b, v7.16b
orr v1.16b, v24.16b, v24.16b
orr v2.16b, v19.16b, v19.16b
orr v3.16b, v25.16b, v25.16b
orr v4.16b, v21.16b, v21.16b
zip1 v26.2d, v27.2d, v27.2d
add x23, x0, #1360
add x22, x0, #1360
add x24, x0, #496
add x25, x0, #784
add x26, x0, #2048
bl hx_p521_mulfin58
ldr q0, [x0, #2048]
ldr q1, [x0, #2064]
ldr q2, [x0, #2080]
ldr q3, [x0, #2096]
ldr q4, [x0, #2112]
stp q0, q1, [x0, #368]
stp q2, q3, [x0, #400]
str q4, [x0, #432]
ldr q5, [x0, #1808]
ldr q6, [x0, #1824]
ldr q7, [x0, #1840]
ldr q16, [x0, #1856]
ldr q17, [x0, #1872]
orr v0.16b, v5.16b, v5.16b
orr v1.16b, v6.16b, v6.16b
orr v2.16b, v7.16b, v7.16b
orr v3.16b, v16.16b, v16.16b
orr v4.16b, v17.16b, v17.16b
movi v26.2d, #0
add x25, x0, #496
add x26, x0, #80
bl hx_p521_fin58
bl hx_p521_start58
ldr x30, [x0, #472]
ldp x29, x30, [sp], #16
ret
.p2align 6
.globl hx_p521_mulfin58
hx_p521_mulfin58:
ldp x2, x3, [x22, #0]
ldp q5, q6, [x25, #0]
ldp x5, x6, [x22, #16]
ldp x8, x9, [x22, #32]
ldr q7, [x25, #32]
ldp x1, x4, [x22, #48]
ldr x7, [x22, #64]
usra v6.2d, v5.2d, #6
ldp x13, x14, [x23, #144]
ldp x10, x11, [x23, #160]
ldr x12, [x23, #184]
ushl v16.2d, v7.2d, v28.2d
mul x15, x12, x7
umulh x16, x12, x7
ldp q17, q18, [x25, #48]
mul x17, x13, x7
umulh x19, x13, x7
ldr q19, [x25, #80]
mul x20, x14, x7
umulh x21, x14, x7
mul x22, x11, x8
usra v18.2d, v17.2d, #6
umulh x27, x11, x8
adds x15, x15, x22
ushl v20.2d, v19.2d, v28.2d
adc x16, x16, x27
mul x22, x12, x8
ldp q21, q22, [x25, #96]
umulh x27, x12, x8
adds x17, x17, x22
adc x19, x19, x27
ldr q23, [x25, #128]
mul x22, x13, x8
umulh x27, x13, x8
usra v22.2d, v21.2d, #6
adds x20, x20, x22
adc x21, x21, x27
ushl v24.2d, v23.2d, v28.2d
mul x22, x10, x9
umulh x27, x10, x9
adds x15, x15, x22
ldp q25, q5, [x25, #144]
adc x16, x16, x27
mul x22, x11, x9
ldr q7, [x25, #176]
umulh x27, x11, x9
adds x17, x17, x22
usra v5.2d, v25.2d, #6
adc x19, x19, x27
mul x22, x12, x9
umulh x27, x12, x9
ushl v17.2d, v7.2d, v28.2d
adds x20, x20, x22
adc x21, x21, x27
ldp q19, q21, [x25, #192]
stp x17, x20, [x24, #144]
stp x16, x19, [x24, #160]
stp x15, x21, [x24, #176]
ldr q23, [x25, #224]
ldp x13, x14, [x23, #128]
ldp x10, x11, [x23, #144]
usra v21.2d, v19.2d, #6
ldr x12, [x23, #176]
mul x15, x12, x4
ushl v25.2d, v23.2d, v28.2d
umulh x16, x12, x4
mul x17, x13, x4
umulh x19, x13, x4
ldp q7, q19, [x25, #240]
mul x20, x14, x4
umulh x21, x14, x4
ldr q23, [x25, #272]
mul x22, x11, x5
umulh x27, x11, x5
usra v19.2d, v7.2d, #6
adds x15, x15, x22
adc x16, x16, x27
mul x22, x12, x5
ushl v7.2d, v23.2d, v28.2d
umulh x27, x12, x5
adds x17, x17, x22
sub v23.2d, v6.2d, v18.2d
adc x19, x19, x27
mul x22, x13, x5
add v23.2d, v23.2d, v5.2d
umulh x27, x13, x5
adds x20, x20, x22
adc x21, x21, x27
sub v5.2d, v16.2d, v20.2d
mul x22, x10, x6
umulh x27, x10, x6
add v5.2d, v5.2d, v17.2d
adds x15, x15, x22
adc x16, x16, x27
sub v17.2d, v22.2d, v6.2d
mul x22, x11, x6
umulh x27, x11, x6
adds x17, x17, x22
add v6.2d, v17.2d, v21.2d
adc x19, x19, x27
mul x22, x12, x6
sub v17.2d, v24.2d, v16.2d
umulh x27, x12, x6
adds x20, x20, x22
add v21.2d, v17.2d, v25.2d
adc x21, x21, x27
stp x17, x20, [x24, #192]
stp x16, x19, [x24, #208]
sub v16.2d, v18.2d, v22.2d
stp x15, x21, [x24, #224]
ldp x13, x14, [x23, #112]
add v17.2d, v16.2d, v19.2d
ldp x10, x11, [x23, #128]
ldr x12, [x23, #200]
mul x15, x12, x1
sub v25.2d, v20.2d, v24.2d
umulh x16, x12, x1
mul x17, x13, x1
add v18.2d, v25.2d, v7.2d
umulh x19, x13, x1
mul x20, x14, x1
zip1 v22.2d, v5.2d, v21.2d
umulh x21, x14, x1
mul x22, x11, x2
umulh x27, x11, x2
zip2 v16.2d, v18.2d, v5.2d
adds x15, x15, x22
adc x16, x16, x27
ushl v19.2d, v16.2d, v27.2d
mul x22, x12, x2
umulh x27, x12, x2
add v20.2d, v22.2d, v19.2d
adds x17, x17, x22
adc x19, x19, x27
mul x22, x13, x2
ext v24.16b, v21.16b, v21.16b, #8
umulh x27, x13, x2
adds x20, x20, x22
add v25.2d, v18.2d, v24.2d
adc x21, x21, x27
mul x22, x10, x3
ushl v7.2d, v23.2d, v26.2d
umulh x27, x10, x3
adds x15, x15, x22
adc x16, x16, x27
add v5.2d, v7.2d, v0.2d
mul x22, x11, x3
umulh x27, x11, x3
ushl v16.2d, v6.2d, v26.2d
adds x17, x17, x22
adc x19, x19, x27
add v22.2d, v16.2d, v1.2d
mul x22, x12, x3
umulh x27, x12, x3
adds x20, x20, x22
ushl v19.2d, v17.2d, v26.2d
adc x21, x21, x27
stp x17, x20, [x24, #240]
add v21.2d, v19.2d, v2.2d
stp x16, x19, [x24, #256]
stp x15, x21, [x24, #272]
ushl v18.2d, v20.2d, v26.2d
sub x22, x1, x4
sub x1, x7, x1
sub x4, x4, x7
add v24.2d, v18.2d, v3.2d
add x7, x22, #0
sub x22, x2, x5
ushl v23.2d, v25.2d, v26.2d
sub x2, x8, x2
sub x5, x5, x8
add x8, x22, #0
add v7.2d, v23.2d, v4.2d
sub x22, x3, x6
sub x3, x9, x3
zip1 v6.2d, v24.2d, v5.2d
sub x6, x6, x9
add x9, x22, #0
ext v16.16b, v24.16b, v22.16b, #8
ldp x10, x11, [x23, #80]
ldp x13, x14, [x23, #96]
ldr x12, [x23, #192]
zip1 v17.2d, v7.2d, v21.2d
mul x15, x12, x4
smulh x16, x12, x4
zip2 v19.2d, v21.2d, v5.2d
mul x17, x13, x4
smulh x19, x13, x4
ext v20.16b, v22.16b, v22.16b, #8
mul x20, x14, x4
smulh x21, x14, x4
mul x22, x11, x5
ushl v18.2d, v19.2d, v29.2d
smulh x27, x11, x5
adds x15, x15, x22
and v25.16b, v5.16b, v30.16b
adc x16, x16, x27
mul x22, x12, x5
usra v25.2d, v6.2d, #58
smulh x27, x12, x5
adds x17, x17, x22
adc x19, x19, x27
and v23.16b, v22.16b, v30.16b
mul x22, x13, x5
smulh x27, x13, x5
usra v23.2d, v16.2d, #58
adds x20, x20, x22
adc x21, x21, x27
and v19.16b, v21.16b, v31.16b
mul x22, x10, x6
smulh x27, x10, x6
adds x15, x15, x22
usra v19.2d, v17.2d, #58
adc x16, x16, x27
mul x22, x11, x6
and v5.16b, v24.16b, v30.16b
smulh x27, x11, x6
adds x17, x17, x22
add v6.2d, v5.2d, v18.2d
adc x19, x19, x27
mul x22, x12, x6
smulh x27, x12, x6
and v22.16b, v7.16b, v30.16b
adds x20, x20, x22
adc x21, x21, x27
usra v22.2d, v20.2d, #58
stp x17, x20, [x24, #0]
stp x16, x19, [x24, #16]
stp x15, x21, [x24, #32]
shl v16.2d, v25.2d, #3
ldp x13, x14, [x23, #0]
ldr x12, [x23, #48]
shl v21.2d, v23.2d, #3
ldp x10, x11, [x23, #96]
mul x15, x12, x1
shl v17.2d, v19.2d, #3
smulh x16, x12, x1
mul x17, x13, x1
smulh x19, x13, x1
shl v24.2d, v6.2d, #3
mul x20, x14, x1
smulh x21, x14, x1
shl v5.2d, v22.2d, #3
mul x22, x11, x2
smulh x27, x11, x2
stp q16, q21, [x26, #0]
adds x15, x15, x22
adc x16, x16, x27
mul x22, x12, x2
stp q17, q24, [x26, #32]
smulh x27, x12, x2
adds x17, x17, x22
str q5, [x26, #64]
adc x19, x19, x27
mul x22, x13, x2
add v18.2d, v21.2d, v21.2d
smulh x27, x13, x2
adds x20, x20, x22
adc x21, x21, x27
str q18, [x26, #80]
mul x22, x10, x3
smulh x27, x10, x3
add v7.2d, v17.2d, v17.2d
adds x15, x15, x22
adc x16, x16, x27
str q7, [x26, #96]
mul x22, x11, x3
smulh x27, x11, x3
adds x17, x17, x22
add v20.2d, v16.2d, v21.2d
adc x19, x19, x27
mul x22, x12, x3
add v25.2d, v20.2d, v17.2d
smulh x27, x12, x3
adds x20, x20, x22
str q25, [x26, #112]
adc x21, x21, x27
stp x17, x20, [x24, #48]
stp x16, x19, [x24, #64]
add v23.2d, v25.2d, v17.2d
stp x15, x21, [x24, #80]
ldp x10, x11, [x23, #0]
str q23, [x26, #128]
ldp x13, x14, [x23, #16]
ldr x12, [x23, #56]
mul x15, x12, x7
add v19.2d, v23.2d, v21.2d
smulh x16, x12, x7
mul x17, x13, x7
str q19, [x26, #144]
smulh x19, x13, x7
mul x20, x14, x7
add v6.2d, v19.2d, v16.2d
smulh x21, x14, x7
mul x22, x11, x8
smulh x27, x11, x8
str q6, [x26, #160]
adds x15, x15, x22
adc x16, x16, x27
ext v22.16b, v24.16b, v24.16b, #8
mul x22, x12, x8
smulh x27, x12, x8
add v18.2d, v24.2d, v22.2d
adds x17, x17, x22
adc x19, x19, x27
mul x22, x13, x8
add v7.2d, v18.2d, v5.2d
smulh x27, x13, x8
adds x20, x20, x22
add v20.2d, v7.2d, v5.2d
adc x21, x21, x27
mul x22, x10, x9
add v25.2d, v20.2d, v22.2d
smulh x27, x10, x9
adds x15, x15, x22
adc x16, x16, x27
zip1 v17.2d, v20.2d, v25.2d
mul x22, x11, x9
smulh x27, x11, x9
str q17, [x26, #176]
adds x17, x17, x22
adc x19, x19, x27
add v23.2d, v5.2d, v5.2d
mul x22, x12, x9
smulh x27, x12, x9
adds x20, x20, x22
zip1 v21.2d, v23.2d, v7.2d
adc x21, x21, x27
stp x17, x20, [x24, #96]
str q21, [x26, #192]
stp x16, x19, [x24, #112]
stp x15, x21, [x24, #128]
ret
.p2align 6
.globl hx_p521_fin58
hx_p521_fin58:
ldp q5, q6, [x25, #0]
ldr q7, [x25, #32]
usra v6.2d, v5.2d, #6
ushl v16.2d, v7.2d, v28.2d
ldp q17, q18, [x25, #48]
ldr q19, [x25, #80]
usra v18.2d, v17.2d, #6
ushl v20.2d, v19.2d, v28.2d
ldp q21, q22, [x25, #96]
ldr q23, [x25, #128]
usra v22.2d, v21.2d, #6
ushl v24.2d, v23.2d, v28.2d
ldp q25, q5, [x25, #144]
ldr q7, [x25, #176]
usra v5.2d, v25.2d, #6
ushl v17.2d, v7.2d, v28.2d
ldp q19, q21, [x25, #192]
ldr q23, [x25, #224]
usra v21.2d, v19.2d, #6
ushl v25.2d, v23.2d, v28.2d
ldp q7, q19, [x25, #240]
ldr q23, [x25, #272]
usra v19.2d, v7.2d, #6
ushl v7.2d, v23.2d, v28.2d
sub v23.2d, v6.2d, v18.2d
add v23.2d, v23.2d, v5.2d
sub v5.2d, v16.2d, v20.2d
add v5.2d, v5.2d, v17.2d
sub v17.2d, v22.2d, v6.2d
add v6.2d, v17.2d, v21.2d
sub v17.2d, v24.2d, v16.2d
add v21.2d, v17.2d, v25.2d
sub v16.2d, v18.2d, v22.2d
add v17.2d, v16.2d, v19.2d
sub v25.2d, v20.2d, v24.2d
add v18.2d, v25.2d, v7.2d
zip1 v22.2d, v5.2d, v21.2d
zip2 v16.2d, v18.2d, v5.2d
ushl v19.2d, v16.2d, v27.2d
add v20.2d, v22.2d, v19.2d
ext v24.16b, v21.16b, v21.16b, #8
add v25.2d, v18.2d, v24.2d
ushl v7.2d, v23.2d, v26.2d
add v5.2d, v7.2d, v0.2d
ushl v16.2d, v6.2d, v26.2d
add v22.2d, v16.2d, v1.2d
ushl v19.2d, v17.2d, v26.2d
add v21.2d, v19.2d, v2.2d
ushl v18.2d, v20.2d, v26.2d
add v24.2d, v18.2d, v3.2d
ushl v23.2d, v25.2d, v26.2d
add v7.2d, v23.2d, v4.2d
zip1 v6.2d, v24.2d, v5.2d
ext v16.16b, v24.16b, v22.16b, #8
zip1 v17.2d, v7.2d, v21.2d
zip2 v19.2d, v21.2d, v5.2d
ext v20.16b, v22.16b, v22.16b, #8
ushl v18.2d, v19.2d, v29.2d
and v25.16b, v5.16b, v30.16b
usra v25.2d, v6.2d, #58
and v23.16b, v22.16b, v30.16b
usra v23.2d, v16.2d, #58
and v19.16b, v21.16b, v31.16b
usra v19.2d, v17.2d, #58
and v5.16b, v24.16b, v30.16b
add v6.2d, v5.2d, v18.2d
and v22.16b, v7.16b, v30.16b
usra v22.2d, v20.2d, #58
shl v16.2d, v25.2d, #3
shl v21.2d, v23.2d, #3
shl v17.2d, v19.2d, #3
shl v24.2d, v6.2d, #3
shl v5.2d, v22.2d, #3
stp q16, q21, [x26, #0]
stp q17, q24, [x26, #32]
str q5, [x26, #64]
add v18.2d, v21.2d, v21.2d
str q18, [x26, #80]
add v7.2d, v17.2d, v17.2d
str q7, [x26, #96]
add v20.2d, v16.2d, v21.2d
add v25.2d, v20.2d, v17.2d
str q25, [x26, #112]
add v23.2d, v25.2d, v17.2d
str q23, [x26, #128]
add v19.2d, v23.2d, v21.2d
str q19, [x26, #144]
add v6.2d, v19.2d, v16.2d
str q6, [x26, #160]
ext v22.16b, v24.16b, v24.16b, #8
add v18.2d, v24.2d, v22.2d
add v7.2d, v18.2d, v5.2d
add v20.2d, v7.2d, v5.2d
add v25.2d, v20.2d, v22.2d
zip1 v17.2d, v20.2d, v25.2d
str q17, [x26, #176]
add v23.2d, v5.2d, v5.2d
zip1 v21.2d, v23.2d, v7.2d
str q21, [x26, #192]
ret
.p2align 6
.globl hx_p521_ecdh_finish
hx_p521_ecdh_finish:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
dup v21.2d, x30
umov x30, v25.d[0]
ldr x1, [x0, #64]
str x1, [x0, #5728]
ldr x1, [x0, #72]
str x1, [x0, #5736]
ldr x1, [x0, #80]
str x1, [x0, #5744]
ldr x1, [x0, #88]
str x1, [x0, #5752]
ldr x1, [x0, #96]
str x1, [x0, #5760]
ldr x1, [x0, #104]
str x1, [x0, #5768]
ldr x1, [x0, #112]
str x1, [x0, #5776]
ldr x1, [x0, #120]
str x1, [x0, #5784]
ldr x1, [x0, #128]
str x1, [x0, #5792]
ldr x1, [x0, #1216]
str x1, [x0, #5800]
ldr x1, [x0, #1224]
str x1, [x0, #5808]
ldr x1, [x0, #1232]
str x1, [x0, #5816]
ldr x1, [x0, #1240]
str x1, [x0, #5824]
ldr x1, [x0, #1248]
str x1, [x0, #5832]
ldr x1, [x0, #1256]
str x1, [x0, #5840]
ldr x1, [x0, #1264]
str x1, [x0, #5848]
ldr x1, [x0, #1272]
str x1, [x0, #5856]
ldr x1, [x0, #1280]
str x1, [x0, #5864]
str xzr, [x0, #5872]
str xzr, [x0, #5880]
str xzr, [x0, #5888]
movz x1, #128, lsl #16
str x1, [x0, #5896]
str xzr, [x0, #5904]
str xzr, [x0, #5912]
str xzr, [x0, #5920]
str xzr, [x0, #5928]
str xzr, [x0, #5936]
movz x1, #1, lsl #0
str x1, [x0, #5944]
mov v29.d[0], x30
bl hx_inv9
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2512, lsl #0
movz x2, #1072, lsl #0
movz x3, #2152, lsl #0
bl hx_p521_mul_mod_p
umov x30, v29.d[0]
mov v29.d[0], x30
movz x1, #2584, lsl #0
movz x2, #2512, lsl #0
movz x3, #352, lsl #0
bl hx_p521_mul_mod_p
umov x30, v29.d[0]
movz x7, #0, lsl #0
ldr x1, [x0, #2368]
ldr x2, [x0, #136]
subs x16, x1, x2
ldr x1, [x0, #2376]
ldr x2, [x0, #144]
sbcs x16, x1, x2
ldr x1, [x0, #2384]
ldr x2, [x0, #152]
sbcs x16, x1, x2
ldr x1, [x0, #2392]
ldr x2, [x0, #160]
sbcs x16, x1, x2
ldr x1, [x0, #2400]
ldr x2, [x0, #168]
sbcs x16, x1, x2
ldr x1, [x0, #2408]
ldr x2, [x0, #176]
sbcs x16, x1, x2
ldr x1, [x0, #2416]
ldr x2, [x0, #184]
sbcs x16, x1, x2
ldr x1, [x0, #2424]
ldr x2, [x0, #192]
sbcs x16, x1, x2
ldr x1, [x0, #2432]
ldr x2, [x0, #200]
sbcs x16, x1, x2
sbc x2, x7, x7
add x4, x2, #0
movz x7, #0, lsl #0
ldr x1, [x0, #2368]
ldr x2, [x0, #2376]
orr x1, x1, x2
ldr x2, [x0, #2384]
orr x1, x1, x2
ldr x2, [x0, #2392]
orr x1, x1, x2
ldr x2, [x0, #2400]
orr x1, x1, x2
ldr x2, [x0, #2408]
orr x1, x1, x2
ldr x2, [x0, #2416]
orr x1, x1, x2
ldr x2, [x0, #2424]
orr x1, x1, x2
ldr x2, [x0, #2432]
orr x1, x1, x2
subs x16, x7, x1
sbc x2, x7, x7
and x2, x2, x4
ldr x1, [x0, #3232]
and x1, x1, x2
str x1, [x0, #3232]
movz x7, #0, lsl #0
ldr x1, [x0, #1216]
ldr x2, [x0, #1224]
orr x1, x1, x2
ldr x2, [x0, #1232]
orr x1, x1, x2
ldr x2, [x0, #1240]
orr x1, x1, x2
ldr x2, [x0, #1248]
orr x1, x1, x2
ldr x2, [x0, #1256]
orr x1, x1, x2
ldr x2, [x0, #1264]
orr x1, x1, x2
ldr x2, [x0, #1272]
orr x1, x1, x2
ldr x2, [x0, #1280]
orr x1, x1, x2
subs x16, x7, x1
sbc x2, x7, x7
ldr x1, [x0, #3232]
and x1, x1, x2
str x1, [x0, #3232]
ldr x3, [x0, #3232]
ldr x1, [x0, #2584]
and x1, x1, x3
rev x1, x1
add x17, x20, #58
str x1, [x17, #0]
ldr x1, [x0, #2592]
and x1, x1, x3
rev x1, x1
add x17, x20, #50
str x1, [x17, #0]
ldr x1, [x0, #2600]
and x1, x1, x3
rev x1, x1
add x17, x20, #42
str x1, [x17, #0]
ldr x1, [x0, #2608]
and x1, x1, x3
rev x1, x1
add x17, x20, #34
str x1, [x17, #0]
ldr x1, [x0, #2616]
and x1, x1, x3
rev x1, x1
add x17, x20, #26
str x1, [x17, #0]
ldr x1, [x0, #2624]
and x1, x1, x3
rev x1, x1
add x17, x20, #18
str x1, [x17, #0]
ldr x1, [x0, #2632]
and x1, x1, x3
rev x1, x1
add x17, x20, #10
str x1, [x17, #0]
ldr x1, [x0, #2640]
and x1, x1, x3
rev x1, x1
add x17, x20, #2
str x1, [x17, #0]
ldr x1, [x0, #2648]
and x1, x1, x3
lsr x2, x1, #8
strb w2, [x20, #0]
strb w1, [x20, #1]
ldp x19, x20, [x0, #0]
ldp x21, x22, [x0, #16]
ldp x23, x24, [x0, #32]
ldp x25, x30, [x0, #48]
movz x1, #1, lsl #0
and x0, x3, x1
dup v25.2d, x30
umov x30, v21.d[0]
ldp x29, x30, [sp], #16
ret
.p2align 6
.globl hx_clear_regs
hx_clear_regs:
movz x1, #0, lsl #0
movz x2, #0, lsl #0
movz x3, #0, lsl #0
movz x4, #0, lsl #0
movz x5, #0, lsl #0
movz x6, #0, lsl #0
movz x7, #0, lsl #0
movz x8, #0, lsl #0
movz x10, #0, lsl #0
movz x11, #0, lsl #0
movz x12, #0, lsl #0
movz x13, #0, lsl #0
movz x14, #0, lsl #0
movz x15, #0, lsl #0
movz x16, #0, lsl #0
movz x17, #0, lsl #0
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v4.2d, #0
movi v5.2d, #0
movi v6.2d, #0
movi v7.2d, #0
movi v16.2d, #0
movi v17.2d, #0
movi v18.2d, #0
movi v19.2d, #0
movi v20.2d, #0
movi v21.2d, #0
movi v22.2d, #0
movi v23.2d, #0
movi v24.2d, #0
movi v25.2d, #0
movi v26.2d, #0
movi v27.2d, #0
movi v28.2d, #0
movi v29.2d, #0
movi v30.2d, #0
movi v31.2d, #0
tst x1, x1
ret
