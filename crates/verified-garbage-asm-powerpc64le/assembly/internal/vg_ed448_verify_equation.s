// The functions of `src/internal/vg_ed448_verify_equation.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_verify_equation:
	mflr %r7
	std %r7, 3536(%r6)
	std %r14, 3544(%r6)
	std %r15, 3552(%r6)
	std %r16, 3560(%r6)
	std %r17, 3568(%r6)
	std %r18, 3576(%r6)
	std %r19, 3584(%r6)
	std %r20, 3592(%r6)
	std %r21, 3600(%r6)
	std %r22, 3608(%r6)
	std %r23, 3616(%r6)
	std %r24, 3624(%r6)
	std %r25, 3632(%r6)
	std %r26, 3640(%r6)
	std %r27, 3648(%r6)
	std %r28, 3656(%r6)
	std %r29, 3664(%r6)
	std %r30, 3672(%r6)
	std %r31, 3680(%r6)
	lwz %r7, 0(%r3)
	stw %r7, 3288(%r6)
	lwz %r7, 4(%r3)
	stw %r7, 3292(%r6)
	lwz %r7, 8(%r3)
	stw %r7, 3296(%r6)
	lwz %r7, 12(%r3)
	stw %r7, 3300(%r6)
	lwz %r7, 16(%r3)
	stw %r7, 3304(%r6)
	lwz %r7, 20(%r3)
	stw %r7, 3308(%r6)
	lwz %r7, 24(%r3)
	stw %r7, 3312(%r6)
	lwz %r7, 28(%r3)
	stw %r7, 3316(%r6)
	lwz %r7, 32(%r3)
	stw %r7, 3320(%r6)
	lwz %r7, 36(%r3)
	stw %r7, 3324(%r6)
	lwz %r7, 40(%r3)
	stw %r7, 3328(%r6)
	lwz %r7, 44(%r3)
	stw %r7, 3332(%r6)
	lwz %r7, 48(%r3)
	stw %r7, 3336(%r6)
	lwz %r7, 52(%r3)
	stw %r7, 3340(%r6)
	lbz %r7, 56(%r3)
	stb %r7, 3344(%r6)
	lwz %r7, 0(%r4)
	stw %r7, 3345(%r6)
	lwz %r7, 4(%r4)
	stw %r7, 3349(%r6)
	lwz %r7, 8(%r4)
	stw %r7, 3353(%r6)
	lwz %r7, 12(%r4)
	stw %r7, 3357(%r6)
	lwz %r7, 16(%r4)
	stw %r7, 3361(%r6)
	lwz %r7, 20(%r4)
	stw %r7, 3365(%r6)
	lwz %r7, 24(%r4)
	stw %r7, 3369(%r6)
	lwz %r7, 28(%r4)
	stw %r7, 3373(%r6)
	lwz %r7, 32(%r4)
	stw %r7, 3377(%r6)
	lwz %r7, 36(%r4)
	stw %r7, 3381(%r6)
	lwz %r7, 40(%r4)
	stw %r7, 3385(%r6)
	lwz %r7, 44(%r4)
	stw %r7, 3389(%r6)
	lwz %r7, 48(%r4)
	stw %r7, 3393(%r6)
	lwz %r7, 52(%r4)
	stw %r7, 3397(%r6)
	lwz %r7, 56(%r4)
	stw %r7, 3401(%r6)
	lwz %r7, 60(%r4)
	stw %r7, 3405(%r6)
	lwz %r7, 64(%r4)
	stw %r7, 3409(%r6)
	lwz %r7, 68(%r4)
	stw %r7, 3413(%r6)
	lwz %r7, 72(%r4)
	stw %r7, 3417(%r6)
	lwz %r7, 76(%r4)
	stw %r7, 3421(%r6)
	lwz %r7, 80(%r4)
	stw %r7, 3425(%r6)
	lwz %r7, 84(%r4)
	stw %r7, 3429(%r6)
	lwz %r7, 88(%r4)
	stw %r7, 3433(%r6)
	lwz %r7, 92(%r4)
	stw %r7, 3437(%r6)
	lwz %r7, 96(%r4)
	stw %r7, 3441(%r6)
	lwz %r7, 100(%r4)
	stw %r7, 3445(%r6)
	lwz %r7, 104(%r4)
	stw %r7, 3449(%r6)
	lwz %r7, 108(%r4)
	stw %r7, 3453(%r6)
	lbz %r7, 112(%r4)
	stb %r7, 3457(%r6)
	lbz %r7, 113(%r4)
	stb %r7, 3458(%r6)
	lwz %r7, 0(%r5)
	stw %r7, 3459(%r6)
	lwz %r7, 4(%r5)
	stw %r7, 3463(%r6)
	lwz %r7, 8(%r5)
	stw %r7, 3467(%r6)
	lwz %r7, 12(%r5)
	stw %r7, 3471(%r6)
	lwz %r7, 16(%r5)
	stw %r7, 3475(%r6)
	lwz %r7, 20(%r5)
	stw %r7, 3479(%r6)
	lwz %r7, 24(%r5)
	stw %r7, 3483(%r6)
	lwz %r7, 28(%r5)
	stw %r7, 3487(%r6)
	lwz %r7, 32(%r5)
	stw %r7, 3491(%r6)
	lwz %r7, 36(%r5)
	stw %r7, 3495(%r6)
	lwz %r7, 40(%r5)
	stw %r7, 3499(%r6)
	lwz %r7, 44(%r5)
	stw %r7, 3503(%r6)
	lwz %r7, 48(%r5)
	stw %r7, 3507(%r6)
	lwz %r7, 52(%r5)
	stw %r7, 3511(%r6)
	lbz %r7, 56(%r5)
	stb %r7, 3515(%r6)
	addi %r3, %r6, 4096
	li %r7, 0
	std %r7, 3520(%r6)
	lis %r7, -1
	ori %r7, %r7, 26454
	stw %r7, 336(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 340(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 344(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 348(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 352(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 356(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 360(%r6)
	lis %r7, -1
	ori %r7, %r7, 65534
	stw %r7, 364(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 368(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 372(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 376(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 380(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 384(%r6)
	lis %r7, -1
	ori %r7, %r7, 65535
	stw %r7, 388(%r6)
	lis %r7, 0
	ori %r7, %r7, 1
	stw %r7, 3232(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3236(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3240(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3244(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3248(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3252(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3256(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3260(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3264(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3268(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3272(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3276(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3280(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 3284(%r6)
	addi %r4, %r6, 3345
	lwz %r7, 0(%r4)
	stw %r7, 1064(%r6)
	lwz %r7, 4(%r4)
	stw %r7, 1068(%r6)
	lwz %r7, 8(%r4)
	stw %r7, 1072(%r6)
	lwz %r7, 12(%r4)
	stw %r7, 1076(%r6)
	lwz %r7, 16(%r4)
	stw %r7, 1080(%r6)
	lwz %r7, 20(%r4)
	stw %r7, 1084(%r6)
	lwz %r7, 24(%r4)
	stw %r7, 1088(%r6)
	lwz %r7, 28(%r4)
	stw %r7, 1092(%r6)
	lwz %r7, 32(%r4)
	stw %r7, 1096(%r6)
	lwz %r7, 36(%r4)
	stw %r7, 1100(%r6)
	lwz %r7, 40(%r4)
	stw %r7, 1104(%r6)
	lwz %r7, 44(%r4)
	stw %r7, 1108(%r6)
	lwz %r7, 48(%r4)
	stw %r7, 1112(%r6)
	lwz %r7, 52(%r4)
	stw %r7, 1116(%r6)
	lbz %r7, 56(%r4)
	stb %r7, 1120(%r6)
	bl {vg_ed448_decode}
	ld %r7, 1128(%r6)
	std %r7, 3120(%r6)
	ld %r7, 1136(%r6)
	std %r7, 3128(%r6)
	ld %r7, 1144(%r6)
	std %r7, 3136(%r6)
	ld %r7, 1152(%r6)
	std %r7, 3144(%r6)
	ld %r7, 1160(%r6)
	std %r7, 3152(%r6)
	ld %r7, 1168(%r6)
	std %r7, 3160(%r6)
	ld %r7, 1176(%r6)
	std %r7, 3168(%r6)
	ld %r7, 1184(%r6)
	std %r7, 3176(%r6)
	ld %r7, 1192(%r6)
	std %r7, 3184(%r6)
	ld %r7, 1200(%r6)
	std %r7, 3192(%r6)
	ld %r7, 1208(%r6)
	std %r7, 3200(%r6)
	ld %r7, 1216(%r6)
	std %r7, 3208(%r6)
	ld %r7, 1224(%r6)
	std %r7, 3216(%r6)
	ld %r7, 1232(%r6)
	std %r7, 3224(%r6)
	addi %r4, %r6, 3288
	lwz %r7, 0(%r4)
	stw %r7, 1064(%r6)
	lwz %r7, 4(%r4)
	stw %r7, 1068(%r6)
	lwz %r7, 8(%r4)
	stw %r7, 1072(%r6)
	lwz %r7, 12(%r4)
	stw %r7, 1076(%r6)
	lwz %r7, 16(%r4)
	stw %r7, 1080(%r6)
	lwz %r7, 20(%r4)
	stw %r7, 1084(%r6)
	lwz %r7, 24(%r4)
	stw %r7, 1088(%r6)
	lwz %r7, 28(%r4)
	stw %r7, 1092(%r6)
	lwz %r7, 32(%r4)
	stw %r7, 1096(%r6)
	lwz %r7, 36(%r4)
	stw %r7, 1100(%r6)
	lwz %r7, 40(%r4)
	stw %r7, 1104(%r6)
	lwz %r7, 44(%r4)
	stw %r7, 1108(%r6)
	lwz %r7, 48(%r4)
	stw %r7, 1112(%r6)
	lwz %r7, 52(%r4)
	stw %r7, 1116(%r6)
	lbz %r7, 56(%r4)
	stb %r7, 1120(%r6)
	bl {vg_ed448_decode}
	ld %r7, 1128(%r6)
	std %r7, 3008(%r6)
	ld %r7, 1136(%r6)
	std %r7, 3016(%r6)
	ld %r7, 1144(%r6)
	std %r7, 3024(%r6)
	ld %r7, 1152(%r6)
	std %r7, 3032(%r6)
	ld %r7, 1160(%r6)
	std %r7, 3040(%r6)
	ld %r7, 1168(%r6)
	std %r7, 3048(%r6)
	ld %r7, 1176(%r6)
	std %r7, 3056(%r6)
	ld %r7, 1184(%r6)
	std %r7, 3064(%r6)
	ld %r7, 1192(%r6)
	std %r7, 3072(%r6)
	ld %r7, 1200(%r6)
	std %r7, 3080(%r6)
	ld %r7, 1208(%r6)
	std %r7, 3088(%r6)
	ld %r7, 1216(%r6)
	std %r7, 3096(%r6)
	ld %r7, 1224(%r6)
	std %r7, 3104(%r6)
	ld %r7, 1232(%r6)
	std %r7, 3112(%r6)
	lwz %r7, 3402(%r6)
	stw %r7, 168(%r6)
	stw %r7, 56(%r6)
	lwz %r7, 3406(%r6)
	stw %r7, 172(%r6)
	stw %r7, 60(%r6)
	lwz %r7, 3410(%r6)
	stw %r7, 176(%r6)
	stw %r7, 64(%r6)
	lwz %r7, 3414(%r6)
	stw %r7, 180(%r6)
	stw %r7, 68(%r6)
	lwz %r7, 3418(%r6)
	stw %r7, 184(%r6)
	stw %r7, 72(%r6)
	lwz %r7, 3422(%r6)
	stw %r7, 188(%r6)
	stw %r7, 76(%r6)
	lwz %r7, 3426(%r6)
	stw %r7, 192(%r6)
	stw %r7, 80(%r6)
	lwz %r7, 3430(%r6)
	stw %r7, 196(%r6)
	stw %r7, 84(%r6)
	lwz %r7, 3434(%r6)
	stw %r7, 200(%r6)
	stw %r7, 88(%r6)
	lwz %r7, 3438(%r6)
	stw %r7, 204(%r6)
	stw %r7, 92(%r6)
	lwz %r7, 3442(%r6)
	stw %r7, 208(%r6)
	stw %r7, 96(%r6)
	lwz %r7, 3446(%r6)
	stw %r7, 212(%r6)
	stw %r7, 100(%r6)
	lwz %r7, 3450(%r6)
	stw %r7, 216(%r6)
	stw %r7, 104(%r6)
	lwz %r7, 3454(%r6)
	stw %r7, 220(%r6)
	stw %r7, 108(%r6)
	li %r8, 1
	lwz %r7, 168(%r6)
	lis %r5, 21671
	ori %r5, %r5, 47884
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 56(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 172(%r6)
	lis %r5, -9081
	ori %r5, %r5, 15725
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 60(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 176(%r6)
	lis %r5, 29242
	ori %r5, %r5, 28842
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 64(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 180(%r6)
	lis %r5, -8557
	ori %r5, %r5, 15757
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 68(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 184(%r6)
	lis %r5, 20777
	ori %r5, %r5, 51567
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 72(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 188(%r6)
	lis %r5, 15281
	ori %r5, %r5, 9398
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 76(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 192(%r6)
	lis %r5, -31947
	ori %r5, %r5, 56342
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 80(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 196(%r6)
	lis %r5, 0
	ori %r5, %r5, 0
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 84(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 200(%r6)
	lis %r5, 0
	ori %r5, %r5, 0
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 88(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 204(%r6)
	lis %r5, 0
	ori %r5, %r5, 0
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 92(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 208(%r6)
	lis %r5, 0
	ori %r5, %r5, 0
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 96(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 212(%r6)
	lis %r5, 0
	ori %r5, %r5, 0
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 100(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 216(%r6)
	lis %r5, 0
	ori %r5, %r5, 0
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 104(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 220(%r6)
	lis %r5, -16384
	ori %r5, %r5, 0
	rlwinm %r5, %r5, 0, 0, 31
	add %r7, %r7, %r5
	add %r7, %r7, %r8
	stw %r7, 108(%r6)
	rldicl %r8, %r7, 32, 32
	ld %r9, 3520(%r6)
	or %r9, %r9, %r8
	std %r9, 3520(%r6)
	lbz %r7, 3458(%r6)
	ld %r9, 3520(%r6)
	or %r9, %r9, %r7
	std %r9, 3520(%r6)
	addi %r9, %r6, 0
	li %r11, 468
	li %r7, 0
20:
	stb %r7, 1064(%r9)
	stb %r7, 1065(%r9)
	stb %r7, 1066(%r9)
	stb %r7, 1067(%r9)
	addi %r9, %r9, 4
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 20b
	addi %r9, %r6, 0
	addi %r4, %r6, 3402
	li %r11, 57
21:
	lbz %r7, 0(%r4)
	rldicr %r8, %r7, 63, 0
	rldicl %r8, %r8, 1, 63
	stb %r8, 1064(%r9)
	rldicr %r8, %r7, 62, 1
	rldicl %r8, %r8, 1, 63
	stb %r8, 1068(%r9)
	rldicr %r8, %r7, 61, 2
	rldicl %r8, %r8, 1, 63
	stb %r8, 1072(%r9)
	rldicr %r8, %r7, 60, 3
	rldicl %r8, %r8, 1, 63
	stb %r8, 1076(%r9)
	rldicr %r8, %r7, 59, 4
	rldicl %r8, %r8, 1, 63
	stb %r8, 1080(%r9)
	rldicr %r8, %r7, 58, 5
	rldicl %r8, %r8, 1, 63
	stb %r8, 1084(%r9)
	rldicr %r8, %r7, 57, 6
	rldicl %r8, %r8, 1, 63
	stb %r8, 1088(%r9)
	rldicr %r8, %r7, 56, 7
	rldicl %r8, %r8, 1, 63
	stb %r8, 1092(%r9)
	addi %r4, %r4, 1
	addi %r9, %r9, 32
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 21b
	addi %r9, %r6, 0
	addi %r4, %r6, 3459
	li %r11, 57
22:
	lbz %r7, 0(%r4)
	rldicr %r8, %r7, 63, 0
	rldicl %r8, %r8, 1, 63
	stb %r8, 1065(%r9)
	rldicr %r8, %r7, 62, 1
	rldicl %r8, %r8, 1, 63
	stb %r8, 1069(%r9)
	rldicr %r8, %r7, 61, 2
	rldicl %r8, %r8, 1, 63
	stb %r8, 1073(%r9)
	rldicr %r8, %r7, 60, 3
	rldicl %r8, %r8, 1, 63
	stb %r8, 1077(%r9)
	rldicr %r8, %r7, 59, 4
	rldicl %r8, %r8, 1, 63
	stb %r8, 1081(%r9)
	rldicr %r8, %r7, 58, 5
	rldicl %r8, %r8, 1, 63
	stb %r8, 1085(%r9)
	rldicr %r8, %r7, 57, 6
	rldicl %r8, %r8, 1, 63
	stb %r8, 1089(%r9)
	rldicr %r8, %r7, 56, 7
	rldicl %r8, %r8, 1, 63
	stb %r8, 1093(%r9)
	addi %r4, %r4, 1
	addi %r9, %r9, 32
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 22b
	addi %r9, %r6, 0
	li %r10, 16
	li %r11, 464
23:
	lbz %r7, 1064(%r9)
	lbz %r8, 1068(%r9)
	rldicr %r8, %r8, 1, 62
	or %r7, %r7, %r8
	lbz %r8, 1072(%r9)
	rldicr %r8, %r8, 2, 61
	or %r7, %r7, %r8
	lbz %r8, 1076(%r9)
	rldicr %r8, %r8, 3, 60
	or %r7, %r7, %r8
	lbz %r8, 1080(%r9)
	rldicr %r8, %r8, 4, 59
	or %r7, %r7, %r8
	add %r8, %r7, %r10
	addi %r8, %r8, 16
	li %r4, 31
	and %r8, %r8, %r4
	li %r4, 1
	and %r5, %r8, %r4
	rldicl %r12, %r8, 60, 4
	rldicr %r12, %r12, 5, 58
	subf %r12, %r12, %r8
	li %r0, 0
	subf %r0, %r5, %r0
	and %r12, %r12, %r0
	stb %r12, 1066(%r9)
	and %r5, %r7, %r4
	add %r10, %r10, %r5
	addi %r10, %r10, 16
	subf %r10, %r12, %r10
	rldicl %r10, %r10, 63, 1
	addi %r9, %r9, 4
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 23b
	addi %r9, %r6, 0
	li %r10, 16
	li %r11, 464
24:
	lbz %r7, 1065(%r9)
	lbz %r8, 1069(%r9)
	rldicr %r8, %r8, 1, 62
	or %r7, %r7, %r8
	lbz %r8, 1073(%r9)
	rldicr %r8, %r8, 2, 61
	or %r7, %r7, %r8
	lbz %r8, 1077(%r9)
	rldicr %r8, %r8, 3, 60
	or %r7, %r7, %r8
	lbz %r8, 1081(%r9)
	rldicr %r8, %r8, 4, 59
	or %r7, %r7, %r8
	add %r8, %r7, %r10
	addi %r8, %r8, 16
	li %r4, 31
	and %r8, %r8, %r4
	li %r4, 1
	and %r5, %r8, %r4
	rldicl %r12, %r8, 60, 4
	rldicr %r12, %r12, 5, 58
	subf %r12, %r12, %r8
	li %r0, 0
	subf %r0, %r5, %r0
	and %r12, %r12, %r0
	stb %r12, 1067(%r9)
	and %r5, %r7, %r4
	add %r10, %r10, %r5
	addi %r10, %r10, 16
	subf %r10, %r12, %r10
	rldicl %r10, %r10, 63, 1
	addi %r9, %r9, 4
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 24b
	ld %r7, 3008(%r6)
	std %r7, 56(%r6)
	ld %r7, 3016(%r6)
	std %r7, 64(%r6)
	ld %r7, 3024(%r6)
	std %r7, 72(%r6)
	ld %r7, 3032(%r6)
	std %r7, 80(%r6)
	ld %r7, 3040(%r6)
	std %r7, 88(%r6)
	ld %r7, 3048(%r6)
	std %r7, 96(%r6)
	ld %r7, 3056(%r6)
	std %r7, 104(%r6)
	ld %r7, 3064(%r6)
	std %r7, 0(%r6)
	ld %r7, 3072(%r6)
	std %r7, 8(%r6)
	ld %r7, 3080(%r6)
	std %r7, 16(%r6)
	ld %r7, 3088(%r6)
	std %r7, 24(%r6)
	ld %r7, 3096(%r6)
	std %r7, 32(%r6)
	ld %r7, 3104(%r6)
	std %r7, 40(%r6)
	ld %r7, 3112(%r6)
	std %r7, 48(%r6)
	ld %r7, 3232(%r6)
	std %r7, 112(%r6)
	ld %r7, 3240(%r6)
	std %r7, 120(%r6)
	ld %r7, 3248(%r6)
	std %r7, 128(%r6)
	ld %r7, 3256(%r6)
	std %r7, 136(%r6)
	ld %r7, 3264(%r6)
	std %r7, 144(%r6)
	ld %r7, 3272(%r6)
	std %r7, 152(%r6)
	ld %r7, 3280(%r6)
	std %r7, 160(%r6)
	ld %r7, 56(%r6)
	std %r7, 4160(%r6)
	ld %r7, 64(%r6)
	std %r7, 4168(%r6)
	ld %r7, 72(%r6)
	std %r7, 4176(%r6)
	ld %r7, 80(%r6)
	std %r7, 4184(%r6)
	ld %r7, 88(%r6)
	std %r7, 4192(%r6)
	ld %r7, 96(%r6)
	std %r7, 4200(%r6)
	ld %r7, 104(%r6)
	std %r7, 4208(%r6)
	ld %r7, 0(%r6)
	std %r7, 4216(%r6)
	ld %r7, 8(%r6)
	std %r7, 4224(%r6)
	ld %r7, 16(%r6)
	std %r7, 4232(%r6)
	ld %r7, 24(%r6)
	std %r7, 4240(%r6)
	ld %r7, 32(%r6)
	std %r7, 4248(%r6)
	ld %r7, 40(%r6)
	std %r7, 4256(%r6)
	ld %r7, 48(%r6)
	std %r7, 4264(%r6)
	ld %r7, 112(%r6)
	std %r7, 4272(%r6)
	ld %r7, 120(%r6)
	std %r7, 4280(%r6)
	ld %r7, 128(%r6)
	std %r7, 4288(%r6)
	ld %r7, 136(%r6)
	std %r7, 4296(%r6)
	ld %r7, 144(%r6)
	std %r7, 4304(%r6)
	ld %r7, 152(%r6)
	std %r7, 4312(%r6)
	ld %r7, 160(%r6)
	std %r7, 4320(%r6)
	bl {vg_ed448_r32_double}
	ld %r7, 56(%r6)
	std %r7, 168(%r6)
	ld %r7, 64(%r6)
	std %r7, 176(%r6)
	ld %r7, 72(%r6)
	std %r7, 184(%r6)
	ld %r7, 80(%r6)
	std %r7, 192(%r6)
	ld %r7, 88(%r6)
	std %r7, 200(%r6)
	ld %r7, 96(%r6)
	std %r7, 208(%r6)
	ld %r7, 104(%r6)
	std %r7, 216(%r6)
	ld %r7, 0(%r6)
	std %r7, 224(%r6)
	ld %r7, 8(%r6)
	std %r7, 232(%r6)
	ld %r7, 16(%r6)
	std %r7, 240(%r6)
	ld %r7, 24(%r6)
	std %r7, 248(%r6)
	ld %r7, 32(%r6)
	std %r7, 256(%r6)
	ld %r7, 40(%r6)
	std %r7, 264(%r6)
	ld %r7, 48(%r6)
	std %r7, 272(%r6)
	ld %r7, 112(%r6)
	std %r7, 280(%r6)
	ld %r7, 120(%r6)
	std %r7, 288(%r6)
	ld %r7, 128(%r6)
	std %r7, 296(%r6)
	ld %r7, 136(%r6)
	std %r7, 304(%r6)
	ld %r7, 144(%r6)
	std %r7, 312(%r6)
	ld %r7, 152(%r6)
	std %r7, 320(%r6)
	ld %r7, 160(%r6)
	std %r7, 328(%r6)
	ld %r7, 4160(%r6)
	std %r7, 56(%r6)
	ld %r7, 4168(%r6)
	std %r7, 64(%r6)
	ld %r7, 4176(%r6)
	std %r7, 72(%r6)
	ld %r7, 4184(%r6)
	std %r7, 80(%r6)
	ld %r7, 4192(%r6)
	std %r7, 88(%r6)
	ld %r7, 4200(%r6)
	std %r7, 96(%r6)
	ld %r7, 4208(%r6)
	std %r7, 104(%r6)
	ld %r7, 4216(%r6)
	std %r7, 0(%r6)
	ld %r7, 4224(%r6)
	std %r7, 8(%r6)
	ld %r7, 4232(%r6)
	std %r7, 16(%r6)
	ld %r7, 4240(%r6)
	std %r7, 24(%r6)
	ld %r7, 4248(%r6)
	std %r7, 32(%r6)
	ld %r7, 4256(%r6)
	std %r7, 40(%r6)
	ld %r7, 4264(%r6)
	std %r7, 48(%r6)
	ld %r7, 4272(%r6)
	std %r7, 112(%r6)
	ld %r7, 4280(%r6)
	std %r7, 120(%r6)
	ld %r7, 4288(%r6)
	std %r7, 128(%r6)
	ld %r7, 4296(%r6)
	std %r7, 136(%r6)
	ld %r7, 4304(%r6)
	std %r7, 144(%r6)
	ld %r7, 4312(%r6)
	std %r7, 152(%r6)
	ld %r7, 4320(%r6)
	std %r7, 160(%r6)
	li %r14, 7
25:
	bl {vg_ed448_r32_add}
	li %r4, 8
	subf %r4, %r14, %r4
	rldicr %r12, %r4, 7, 56
	rldicr %r5, %r4, 5, 58
	add %r12, %r12, %r5
	rldicr %r5, %r4, 3, 60
	add %r12, %r12, %r5
	add %r12, %r12, %r6
	ld %r7, 392(%r6)
	std %r7, 4160(%r12)
	ld %r7, 400(%r6)
	std %r7, 4168(%r12)
	ld %r7, 408(%r6)
	std %r7, 4176(%r12)
	ld %r7, 416(%r6)
	std %r7, 4184(%r12)
	ld %r7, 424(%r6)
	std %r7, 4192(%r12)
	ld %r7, 432(%r6)
	std %r7, 4200(%r12)
	ld %r7, 440(%r6)
	std %r7, 4208(%r12)
	ld %r7, 448(%r6)
	std %r7, 4216(%r12)
	ld %r7, 456(%r6)
	std %r7, 4224(%r12)
	ld %r7, 464(%r6)
	std %r7, 4232(%r12)
	ld %r7, 472(%r6)
	std %r7, 4240(%r12)
	ld %r7, 480(%r6)
	std %r7, 4248(%r12)
	ld %r7, 488(%r6)
	std %r7, 4256(%r12)
	ld %r7, 496(%r6)
	std %r7, 4264(%r12)
	ld %r7, 504(%r6)
	std %r7, 4272(%r12)
	ld %r7, 512(%r6)
	std %r7, 4280(%r12)
	ld %r7, 520(%r6)
	std %r7, 4288(%r12)
	ld %r7, 528(%r6)
	std %r7, 4296(%r12)
	ld %r7, 536(%r6)
	std %r7, 4304(%r12)
	ld %r7, 544(%r6)
	std %r7, 4312(%r12)
	ld %r7, 552(%r6)
	std %r7, 4320(%r12)
	ld %r7, 392(%r6)
	std %r7, 56(%r6)
	ld %r7, 400(%r6)
	std %r7, 64(%r6)
	ld %r7, 408(%r6)
	std %r7, 72(%r6)
	ld %r7, 416(%r6)
	std %r7, 80(%r6)
	ld %r7, 424(%r6)
	std %r7, 88(%r6)
	ld %r7, 432(%r6)
	std %r7, 96(%r6)
	ld %r7, 440(%r6)
	std %r7, 104(%r6)
	ld %r7, 448(%r6)
	std %r7, 0(%r6)
	ld %r7, 456(%r6)
	std %r7, 8(%r6)
	ld %r7, 464(%r6)
	std %r7, 16(%r6)
	ld %r7, 472(%r6)
	std %r7, 24(%r6)
	ld %r7, 480(%r6)
	std %r7, 32(%r6)
	ld %r7, 488(%r6)
	std %r7, 40(%r6)
	ld %r7, 496(%r6)
	std %r7, 48(%r6)
	ld %r7, 504(%r6)
	std %r7, 112(%r6)
	ld %r7, 512(%r6)
	std %r7, 120(%r6)
	ld %r7, 520(%r6)
	std %r7, 128(%r6)
	ld %r7, 528(%r6)
	std %r7, 136(%r6)
	ld %r7, 536(%r6)
	std %r7, 144(%r6)
	ld %r7, 544(%r6)
	std %r7, 152(%r6)
	ld %r7, 552(%r6)
	std %r7, 160(%r6)
	addi %r14, %r14, -1
	cmpldi %cr0, %r14, 0
	bne %cr0, 25b
	lis %r7, -14580
	ori %r7, %r7, 49246
	stw %r7, 5504(%r6)
	lis %r7, 9766
	ori %r7, %r7, 43051
	stw %r7, 5508(%r6)
	lis %r7, -29952
	ori %r7, %r7, 37774
	stw %r7, 5512(%r6)
	lis %r7, 17211
	ori %r7, %r7, 32993
	stw %r7, 5516(%r6)
	lis %r7, 10934
	ori %r7, %r7, 25873
	stw %r7, 5520(%r6)
	lis %r7, 4782
	ori %r7, %r7, 6903
	stw %r7, 5524(%r6)
	lis %r7, -23597
	ori %r7, %r7, 42084
	stw %r7, 5528(%r6)
	lis %r7, -5523
	ori %r7, %r7, 58148
	stw %r7, 5532(%r6)
	lis %r7, 18191
	ori %r7, %r7, 5991
	stw %r7, 5536(%r6)
	lis %r7, -25068
	ori %r7, %r7, 25968
	stw %r7, 5540(%r6)
	lis %r7, 8895
	ori %r7, %r7, 14042
	stw %r7, 5544(%r6)
	lis %r7, 8733
	ori %r7, %r7, 5542
	stw %r7, 5548(%r6)
	lis %r7, 27629
	ori %r7, %r7, 3565
	stw %r7, 5552(%r6)
	lis %r7, 20249
	ori %r7, %r7, 28870
	stw %r7, 5556(%r6)
	lis %r7, -3536
	ori %r7, %r7, 64020
	stw %r7, 5560(%r6)
	lis %r7, -26616
	ori %r7, %r7, 31067
	stw %r7, 5564(%r6)
	lis %r7, 20183
	ori %r7, %r7, 51373
	stw %r7, 5568(%r6)
	lis %r7, -579
	ori %r7, %r7, 4908
	stw %r7, 5572(%r6)
	lis %r7, -6532
	ori %r7, %r7, 14788
	stw %r7, 5576(%r6)
	lis %r7, 15059
	ori %r7, %r7, 65308
	stw %r7, 5580(%r6)
	lis %r7, 1440
	ori %r7, %r7, 49879
	stw %r7, 5584(%r6)
	lis %r7, -30856
	ori %r7, %r7, 39966
	stw %r7, 5588(%r6)
	lis %r7, 27811
	ori %r7, %r7, 38976
	stw %r7, 5592(%r6)
	lis %r7, 19434
	ori %r7, %r7, 29555
	stw %r7, 5596(%r6)
	lis %r7, 22217
	ori %r7, %r7, 51042
	stw %r7, 5600(%r6)
	lis %r7, -30602
	ori %r7, %r7, 8247
	stw %r7, 5604(%r6)
	lis %r7, 28342
	ori %r7, %r7, 48164
	stw %r7, 5608(%r6)
	lis %r7, 26943
	ori %r7, %r7, 18033
	stw %r7, 5612(%r6)
	lis %r7, -30977
	ori %r7, %r7, 12175
	stw %r7, 5616(%r6)
	lis %r7, 22312
	ori %r7, %r7, 5938
	stw %r7, 5620(%r6)
	lis %r7, 18013
	ori %r7, %r7, 43095
	stw %r7, 5624(%r6)
	lis %r7, -6046
	ori %r7, %r7, 46953
	stw %r7, 5628(%r6)
	lis %r7, -2521
	ori %r7, %r7, 8150
	stw %r7, 5632(%r6)
	lis %r7, -9559
	ori %r7, %r7, 52215
	stw %r7, 5636(%r6)
	lis %r7, 19007
	ori %r7, %r7, 53224
	stw %r7, 5640(%r6)
	lis %r7, -7494
	ori %r7, %r7, 1914
	stw %r7, 5644(%r6)
	lis %r7, -29478
	ori %r7, %r7, 33479
	stw %r7, 5648(%r6)
	lis %r7, 12836
	ori %r7, %r7, 7051
	stw %r7, 5652(%r6)
	lis %r7, 27830
	ori %r7, %r7, 37939
	stw %r7, 5656(%r6)
	lis %r7, 21949
	ori %r7, %r7, 25649
	stw %r7, 5660(%r6)
	lis %r7, -28408
	ori %r7, %r7, 44900
	stw %r7, 5664(%r6)
	lis %r7, 2149
	ori %r7, %r7, 34923
	stw %r7, 5668(%r6)
	lis %r7, 22670
	ori %r7, %r7, 55036
	stw %r7, 5672(%r6)
	lis %r7, -18398
	ori %r7, %r7, 44051
	stw %r7, 5676(%r6)
	lis %r7, -304
	ori %r7, %r7, 11695
	stw %r7, 5680(%r6)
	lis %r7, -16390
	ori %r7, %r7, 39528
	stw %r7, 5684(%r6)
	lis %r7, -9369
	ori %r7, %r7, 26608
	stw %r7, 5688(%r6)
	lis %r7, -17606
	ori %r7, %r7, 13083
	stw %r7, 5692(%r6)
	lis %r7, -5042
	ori %r7, %r7, 7512
	stw %r7, 5696(%r6)
	lis %r7, -796
	ori %r7, %r7, 15490
	stw %r7, 5700(%r6)
	lis %r7, 9046
	ori %r7, %r7, 50105
	stw %r7, 5704(%r6)
	lis %r7, -26038
	ori %r7, %r7, 36245
	stw %r7, 5708(%r6)
	lis %r7, -11206
	ori %r7, %r7, 42564
	stw %r7, 5712(%r6)
	lis %r7, 1739
	ori %r7, %r7, 55930
	stw %r7, 5716(%r6)
	lis %r7, -10990
	ori %r7, %r7, 23799
	stw %r7, 5720(%r6)
	lis %r7, -8187
	ori %r7, %r7, 43227
	stw %r7, 5724(%r6)
	lis %r7, -28157
	ori %r7, %r7, 52
	stw %r7, 5728(%r6)
	lis %r7, -12119
	ori %r7, %r7, 40208
	stw %r7, 5732(%r6)
	lis %r7, -4154
	ori %r7, %r7, 63824
	stw %r7, 5736(%r6)
	lis %r7, -3973
	ori %r7, %r7, 11660
	stw %r7, 5740(%r6)
	lis %r7, -28148
	ori %r7, %r7, 15510
	stw %r7, 5744(%r6)
	lis %r7, -29760
	ori %r7, %r7, 54650
	stw %r7, 5748(%r6)
	lis %r7, -27256
	ori %r7, %r7, 4736
	stw %r7, 5752(%r6)
	lis %r7, 22231
	ori %r7, %r7, 25064
	stw %r7, 5756(%r6)
	lis %r7, -31390
	ori %r7, %r7, 44455
	stw %r7, 5760(%r6)
	lis %r7, -32565
	ori %r7, %r7, 53106
	stw %r7, 5764(%r6)
	lis %r7, -4683
	ori %r7, %r7, 3567
	stw %r7, 5768(%r6)
	lis %r7, 11175
	ori %r7, %r7, 24606
	stw %r7, 5772(%r6)
	lis %r7, -23411
	ori %r7, %r7, 51982
	stw %r7, 5776(%r6)
	lis %r7, 31391
	ori %r7, %r7, 37685
	stw %r7, 5780(%r6)
	lis %r7, 29428
	ori %r7, %r7, 13803
	stw %r7, 5784(%r6)
	lis %r7, 17332
	ori %r7, %r7, 29460
	stw %r7, 5788(%r6)
	lis %r7, -30689
	ori %r7, %r7, 8788
	stw %r7, 5792(%r6)
	lis %r7, 22592
	ori %r7, %r7, 21778
	stw %r7, 5796(%r6)
	lis %r7, 22994
	ori %r7, %r7, 45884
	stw %r7, 5800(%r6)
	lis %r7, 10199
	ori %r7, %r7, 42222
	stw %r7, 5804(%r6)
	lis %r7, -18792
	ori %r7, %r7, 369
	stw %r7, 5808(%r6)
	lis %r7, -10139
	ori %r7, %r7, 20983
	stw %r7, 5812(%r6)
	lis %r7, 15025
	ori %r7, %r7, 36814
	stw %r7, 5816(%r6)
	lis %r7, 9740
	ori %r7, %r7, 41346
	stw %r7, 5820(%r6)
	lis %r7, -680
	ori %r7, %r7, 2782
	stw %r7, 5824(%r6)
	lis %r7, -18160
	ori %r7, %r7, 40164
	stw %r7, 5828(%r6)
	lis %r7, 9495
	ori %r7, %r7, 60883
	stw %r7, 5832(%r6)
	lis %r7, -20995
	ori %r7, %r7, 29978
	stw %r7, 5836(%r6)
	lis %r7, -12619
	ori %r7, %r7, 60151
	stw %r7, 5840(%r6)
	lis %r7, -10273
	ori %r7, %r7, 38247
	stw %r7, 5844(%r6)
	lis %r7, 27463
	ori %r7, %r7, 35527
	stw %r7, 5848(%r6)
	lis %r7, 28171
	ori %r7, %r7, 4362
	stw %r7, 5852(%r6)
	lis %r7, 13136
	ori %r7, %r7, 5232
	stw %r7, 5856(%r6)
	lis %r7, -19038
	ori %r7, %r7, 2349
	stw %r7, 5860(%r6)
	lis %r7, 3577
	ori %r7, %r7, 51120
	stw %r7, 5864(%r6)
	lis %r7, -10904
	ori %r7, %r7, 59012
	stw %r7, 5868(%r6)
	lis %r7, -25670
	ori %r7, %r7, 16931
	stw %r7, 5872(%r6)
	lis %r7, -3368
	ori %r7, %r7, 50033
	stw %r7, 5876(%r6)
	lis %r7, -28234
	ori %r7, %r7, 55178
	stw %r7, 5880(%r6)
	lis %r7, 18043
	ori %r7, %r7, 39506
	stw %r7, 5884(%r6)
	lis %r7, -14181
	ori %r7, %r7, 61303
	stw %r7, 5888(%r6)
	lis %r7, 1943
	ori %r7, %r7, 18661
	stw %r7, 5892(%r6)
	lis %r7, -21076
	ori %r7, %r7, 14207
	stw %r7, 5896(%r6)
	lis %r7, 2530
	ori %r7, %r7, 3391
	stw %r7, 5900(%r6)
	lis %r7, 26263
	ori %r7, %r7, 11100
	stw %r7, 5904(%r6)
	lis %r7, -17481
	ori %r7, %r7, 13544
	stw %r7, 5908(%r6)
	lis %r7, 26746
	ori %r7, %r7, 15424
	stw %r7, 5912(%r6)
	lis %r7, 12164
	ori %r7, %r7, 51672
	stw %r7, 5916(%r6)
	lis %r7, 31545
	ori %r7, %r7, 18173
	stw %r7, 5920(%r6)
	lis %r7, -13704
	ori %r7, %r7, 62734
	stw %r7, 5924(%r6)
	lis %r7, 31184
	ori %r7, %r7, 3648
	stw %r7, 5928(%r6)
	lis %r7, -27583
	ori %r7, %r7, 32369
	stw %r7, 5932(%r6)
	lis %r7, 13699
	ori %r7, %r7, 47221
	stw %r7, 5936(%r6)
	lis %r7, 29555
	ori %r7, %r7, 48306
	stw %r7, 5940(%r6)
	lis %r7, -28419
	ori %r7, %r7, 27036
	stw %r7, 5944(%r6)
	lis %r7, 32222
	ori %r7, %r7, 55868
	stw %r7, 5948(%r6)
	lis %r7, 30379
	ori %r7, %r7, 26731
	stw %r7, 5952(%r6)
	lis %r7, 31037
	ori %r7, %r7, 3567
	stw %r7, 5956(%r6)
	lis %r7, 32452
	ori %r7, %r7, 40828
	stw %r7, 5960(%r6)
	lis %r7, -30227
	ori %r7, %r7, 6726
	stw %r7, 5964(%r6)
	lis %r7, 21492
	ori %r7, %r7, 64649
	stw %r7, 5968(%r6)
	lis %r7, 12448
	ori %r7, %r7, 55614
	stw %r7, 5972(%r6)
	lis %r7, 4126
	ori %r7, %r7, 13380
	stw %r7, 5976(%r6)
	lis %r7, 6317
	ori %r7, %r7, 17646
	stw %r7, 5980(%r6)
	lis %r7, 13475
	ori %r7, %r7, 44659
	stw %r7, 5984(%r6)
	lis %r7, 27866
	ori %r7, %r7, 57809
	stw %r7, 5988(%r6)
	lis %r7, -21171
	ori %r7, %r7, 44794
	stw %r7, 5992(%r6)
	lis %r7, -29481
	ori %r7, %r7, 55332
	stw %r7, 5996(%r6)
	lis %r7, -10876
	ori %r7, %r7, 64682
	stw %r7, 6000(%r6)
	lis %r7, -4330
	ori %r7, %r7, 20686
	stw %r7, 6004(%r6)
	lis %r7, 29940
	ori %r7, %r7, 30031
	stw %r7, 6008(%r6)
	lis %r7, -29785
	ori %r7, %r7, 19958
	stw %r7, 6012(%r6)
	lis %r7, -5490
	ori %r7, %r7, 62459
	stw %r7, 6016(%r6)
	lis %r7, 4416
	ori %r7, %r7, 62764
	stw %r7, 6020(%r6)
	lis %r7, -15571
	ori %r7, %r7, 17047
	stw %r7, 6024(%r6)
	lis %r7, 9583
	ori %r7, %r7, 47943
	stw %r7, 6028(%r6)
	lis %r7, 14620
	ori %r7, %r7, 5594
	stw %r7, 6032(%r6)
	lis %r7, -17824
	ori %r7, %r7, 22129
	stw %r7, 6036(%r6)
	lis %r7, -17983
	ori %r7, %r7, 26106
	stw %r7, 6040(%r6)
	lis %r7, -29592
	ori %r7, %r7, 31123
	stw %r7, 6044(%r6)
	lis %r7, -22451
	ori %r7, %r7, 62033
	stw %r7, 6048(%r6)
	lis %r7, -20614
	ori %r7, %r7, 52181
	stw %r7, 6052(%r6)
	lis %r7, -28910
	ori %r7, %r7, 44589
	stw %r7, 6056(%r6)
	lis %r7, 5472
	ori %r7, %r7, 46633
	stw %r7, 6060(%r6)
	lis %r7, 9549
	ori %r7, %r7, 49418
	stw %r7, 6064(%r6)
	lis %r7, -18193
	ori %r7, %r7, 19872
	stw %r7, 6068(%r6)
	lis %r7, -31147
	ori %r7, %r7, 37901
	stw %r7, 6072(%r6)
	lis %r7, 10568
	ori %r7, %r7, 25361
	stw %r7, 6076(%r6)
	lis %r7, 2836
	ori %r7, %r7, 38959
	stw %r7, 6080(%r6)
	lis %r7, 22557
	ori %r7, %r7, 47842
	stw %r7, 6084(%r6)
	lis %r7, 26553
	ori %r7, %r7, 14197
	stw %r7, 6088(%r6)
	lis %r7, 4175
	ori %r7, %r7, 20521
	stw %r7, 6092(%r6)
	lis %r7, 13378
	ori %r7, %r7, 12007
	stw %r7, 6096(%r6)
	lis %r7, 3509
	ori %r7, %r7, 4653
	stw %r7, 6100(%r6)
	lis %r7, -14784
	ori %r7, %r7, 23876
	stw %r7, 6104(%r6)
	lis %r7, -6803
	ori %r7, %r7, 29092
	stw %r7, 6108(%r6)
	lis %r7, 9224
	ori %r7, %r7, 61105
	stw %r7, 6112(%r6)
	lis %r7, -16622
	ori %r7, %r7, 43964
	stw %r7, 6116(%r6)
	lis %r7, 24598
	ori %r7, %r7, 44801
	stw %r7, 6120(%r6)
	lis %r7, -21748
	ori %r7, %r7, 51704
	stw %r7, 6124(%r6)
	lis %r7, 27327
	ori %r7, %r7, 15756
	stw %r7, 6128(%r6)
	lis %r7, -494
	ori %r7, %r7, 34870
	stw %r7, 6132(%r6)
	lis %r7, -8799
	ori %r7, %r7, 14894
	stw %r7, 6136(%r6)
	lis %r7, -12282
	ori %r7, %r7, 29829
	stw %r7, 6140(%r6)
	lis %r7, 14605
	ori %r7, %r7, 62981
	stw %r7, 6144(%r6)
	lis %r7, 1745
	ori %r7, %r7, 34807
	stw %r7, 6148(%r6)
	lis %r7, 8433
	ori %r7, %r7, 36696
	stw %r7, 6152(%r6)
	lis %r7, 255
	ori %r7, %r7, 3165
	stw %r7, 6156(%r6)
	lis %r7, 5939
	ori %r7, %r7, 10441
	stw %r7, 6160(%r6)
	lis %r7, 12417
	ori %r7, %r7, 9184
	stw %r7, 6164(%r6)
	lis %r7, 19442
	ori %r7, %r7, 64941
	stw %r7, 6168(%r6)
	lis %r7, 17107
	ori %r7, %r7, 23381
	stw %r7, 6172(%r6)
	lis %r7, -3329
	ori %r7, %r7, 45553
	stw %r7, 6176(%r6)
	lis %r7, 1280
	ori %r7, %r7, 37173
	stw %r7, 6180(%r6)
	lis %r7, -14360
	ori %r7, %r7, 63942
	stw %r7, 6184(%r6)
	lis %r7, -1446
	ori %r7, %r7, 2463
	stw %r7, 6188(%r6)
	lis %r7, 26586
	ori %r7, %r7, 25195
	stw %r7, 6192(%r6)
	lis %r7, 17493
	ori %r7, %r7, 11212
	stw %r7, 6196(%r6)
	lis %r7, -15994
	ori %r7, %r7, 53539
	stw %r7, 6200(%r6)
	lis %r7, 435
	ori %r7, %r7, 14817
	stw %r7, 6204(%r6)
	lis %r7, -14923
	ori %r7, %r7, 8997
	stw %r7, 6208(%r6)
	lis %r7, 17660
	ori %r7, %r7, 38664
	stw %r7, 6212(%r6)
	lis %r7, 10471
	ori %r7, %r7, 28837
	stw %r7, 6216(%r6)
	lis %r7, -17746
	ori %r7, %r7, 49641
	stw %r7, 6220(%r6)
	lis %r7, -3851
	ori %r7, %r7, 3846
	stw %r7, 6224(%r6)
	lis %r7, 2990
	ori %r7, %r7, 56622
	stw %r7, 6228(%r6)
	lis %r7, -29708
	ori %r7, %r7, 31205
	stw %r7, 6232(%r6)
	lis %r7, -5805
	ori %r7, %r7, 23917
	stw %r7, 6236(%r6)
	lis %r7, 21358
	ori %r7, %r7, 20163
	stw %r7, 6240(%r6)
	lis %r7, -25630
	ori %r7, %r7, 5486
	stw %r7, 6244(%r6)
	lis %r7, 25972
	ori %r7, %r7, 7643
	stw %r7, 6248(%r6)
	lis %r7, -24617
	ori %r7, %r7, 13873
	stw %r7, 6252(%r6)
	lis %r7, -26486
	ori %r7, %r7, 63253
	stw %r7, 6256(%r6)
	lis %r7, -32029
	ori %r7, %r7, 15837
	stw %r7, 6260(%r6)
	lis %r7, 531
	ori %r7, %r7, 55463
	stw %r7, 6264(%r6)
	lis %r7, 16916
	ori %r7, %r7, 59024
	stw %r7, 6268(%r6)
	lis %r7, -23960
	ori %r7, %r7, 21600
	stw %r7, 6272(%r6)
	lis %r7, -10898
	ori %r7, %r7, 2052
	stw %r7, 6276(%r6)
	lis %r7, -6870
	ori %r7, %r7, 19508
	stw %r7, 6280(%r6)
	lis %r7, -14949
	ori %r7, %r7, 34032
	stw %r7, 6284(%r6)
	lis %r7, -3513
	ori %r7, %r7, 10713
	stw %r7, 6288(%r6)
	lis %r7, 10066
	ori %r7, %r7, 23877
	stw %r7, 6292(%r6)
	lis %r7, -21592
	ori %r7, %r7, 28963
	stw %r7, 6296(%r6)
	lis %r7, 13787
	ori %r7, %r7, 22376
	stw %r7, 6300(%r6)
	lis %r7, 24131
	ori %r7, %r7, 46128
	stw %r7, 6304(%r6)
	lis %r7, 10223
	ori %r7, %r7, 8610
	stw %r7, 6308(%r6)
	lis %r7, 5537
	ori %r7, %r7, 61065
	stw %r7, 6312(%r6)
	lis %r7, 5637
	ori %r7, %r7, 24850
	stw %r7, 6316(%r6)
	lis %r7, -1625
	ori %r7, %r7, 34258
	stw %r7, 6320(%r6)
	lis %r7, -1027
	ori %r7, %r7, 20618
	stw %r7, 6324(%r6)
	lis %r7, -22167
	ori %r7, %r7, 17890
	stw %r7, 6328(%r6)
	lis %r7, -2271
	ori %r7, %r7, 41851
	stw %r7, 6332(%r6)
	lis %r7, 5848
	ori %r7, %r7, 54198
	stw %r7, 6336(%r6)
	lis %r7, 12502
	ori %r7, %r7, 55490
	stw %r7, 6340(%r6)
	lis %r7, -31456
	ori %r7, %r7, 29891
	stw %r7, 6344(%r6)
	lis %r7, 20016
	ori %r7, %r7, 26080
	stw %r7, 6348(%r6)
	lis %r7, -19294
	ori %r7, %r7, 41064
	stw %r7, 6352(%r6)
	lis %r7, -1707
	ori %r7, %r7, 64064
	stw %r7, 6356(%r6)
	lis %r7, 4901
	ori %r7, %r7, 42851
	stw %r7, 6360(%r6)
	lis %r7, -3495
	ori %r7, %r7, 133
	stw %r7, 6364(%r6)
	lis %r7, -11025
	ori %r7, %r7, 6601
	stw %r7, 6368(%r6)
	lis %r7, -24730
	ori %r7, %r7, 22358
	stw %r7, 6372(%r6)
	lis %r7, -28551
	ori %r7, %r7, 40070
	stw %r7, 6376(%r6)
	lis %r7, 8739
	ori %r7, %r7, 12585
	stw %r7, 6380(%r6)
	lis %r7, -18430
	ori %r7, %r7, 31493
	stw %r7, 6384(%r6)
	lis %r7, -31038
	ori %r7, %r7, 45709
	stw %r7, 6388(%r6)
	lis %r7, -29986
	ori %r7, %r7, 2761
	stw %r7, 6392(%r6)
	lis %r7, -2929
	ori %r7, %r7, 47346
	stw %r7, 6396(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 56(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 60(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 64(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 68(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 72(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 76(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 80(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 84(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 88(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 92(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 96(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 100(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 104(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 108(%r6)
	lis %r7, 0
	ori %r7, %r7, 1
	stw %r7, 0(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 4(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 8(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 12(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 16(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 20(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 24(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 28(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 32(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 36(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 40(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 44(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 48(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 52(%r6)
	lis %r7, 0
	ori %r7, %r7, 1
	stw %r7, 112(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 116(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 120(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 124(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 128(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 132(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 136(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 140(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 144(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 148(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 152(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 156(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 160(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 164(%r6)
	li %r14, 464
26:
	addi %r14, %r14, -1
	bl {vg_ed448_r32_double}
	rldicr %r9, %r14, 2, 61
	add %r9, %r6, %r9
	lbz %r10, 1066(%r9)
	cmpldi %cr0, %r10, 0
	bne %cr0, 27f
	b 28f
27:
	rldicl %r8, %r10, 57, 7
	li %r12, 0
	subf %r12, %r8, %r12
	xor %r10, %r10, %r12
	subf %r10, %r12, %r10
	li %r8, 255
	and %r10, %r10, %r8
	rldicl %r10, %r10, 63, 1
	rldicr %r9, %r10, 7, 56
	rldicr %r8, %r10, 4, 59
	subf %r9, %r8, %r9
	add %r9, %r9, %r6
	ld %r7, 5504(%r9)
	std %r7, 168(%r6)
	ld %r7, 5512(%r9)
	std %r7, 176(%r6)
	ld %r7, 5520(%r9)
	std %r7, 184(%r6)
	ld %r7, 5528(%r9)
	std %r7, 192(%r6)
	ld %r7, 5536(%r9)
	std %r7, 200(%r6)
	ld %r7, 5544(%r9)
	std %r7, 208(%r6)
	ld %r7, 5552(%r9)
	std %r7, 216(%r6)
	ld %r7, 5560(%r9)
	std %r7, 224(%r6)
	ld %r7, 5568(%r9)
	std %r7, 232(%r6)
	ld %r7, 5576(%r9)
	std %r7, 240(%r6)
	ld %r7, 5584(%r9)
	std %r7, 248(%r6)
	ld %r7, 5592(%r9)
	std %r7, 256(%r6)
	ld %r7, 5600(%r9)
	std %r7, 264(%r6)
	ld %r7, 5608(%r9)
	std %r7, 272(%r6)
	cmpldi %cr0, %r12, 0
	bne %cr0, 29f
	b 210f
29:
	ld %r7, 168(%r6)
	ld %r8, 168(%r6)
	subfc %r7, %r8, %r7
	std %r7, 280(%r6)
	ld %r7, 176(%r6)
	ld %r8, 176(%r6)
	subfe %r7, %r8, %r7
	std %r7, 288(%r6)
	ld %r7, 184(%r6)
	ld %r8, 184(%r6)
	subfe %r7, %r8, %r7
	std %r7, 296(%r6)
	ld %r7, 192(%r6)
	ld %r8, 192(%r6)
	subfe %r7, %r8, %r7
	std %r7, 304(%r6)
	ld %r7, 200(%r6)
	ld %r8, 200(%r6)
	subfe %r7, %r8, %r7
	std %r7, 312(%r6)
	ld %r7, 208(%r6)
	ld %r8, 208(%r6)
	subfe %r7, %r8, %r7
	std %r7, 320(%r6)
	ld %r7, 216(%r6)
	ld %r8, 216(%r6)
	subfe %r7, %r8, %r7
	std %r7, 328(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 280(%r6)
	subfc %r7, %r4, %r7
	std %r7, 280(%r6)
	ld %r7, 288(%r6)
	subfe %r7, %r8, %r7
	std %r7, 288(%r6)
	ld %r7, 296(%r6)
	subfe %r7, %r8, %r7
	std %r7, 296(%r6)
	ld %r7, 304(%r6)
	subfe %r7, %r5, %r7
	std %r7, 304(%r6)
	ld %r7, 312(%r6)
	subfe %r7, %r8, %r7
	std %r7, 312(%r6)
	ld %r7, 320(%r6)
	subfe %r7, %r8, %r7
	std %r7, 320(%r6)
	ld %r7, 328(%r6)
	subfe %r7, %r8, %r7
	std %r7, 328(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 280(%r6)
	subfc %r7, %r4, %r7
	std %r7, 280(%r6)
	ld %r7, 288(%r6)
	subfe %r7, %r8, %r7
	std %r7, 288(%r6)
	ld %r7, 296(%r6)
	subfe %r7, %r8, %r7
	std %r7, 296(%r6)
	ld %r7, 304(%r6)
	subfe %r7, %r5, %r7
	std %r7, 304(%r6)
	ld %r7, 312(%r6)
	subfe %r7, %r8, %r7
	std %r7, 312(%r6)
	ld %r7, 320(%r6)
	subfe %r7, %r8, %r7
	std %r7, 320(%r6)
	ld %r7, 328(%r6)
	subfe %r7, %r8, %r7
	std %r7, 328(%r6)
	ld %r7, 280(%r6)
	ld %r8, 168(%r6)
	subfc %r7, %r8, %r7
	std %r7, 168(%r6)
	ld %r7, 288(%r6)
	ld %r8, 176(%r6)
	subfe %r7, %r8, %r7
	std %r7, 176(%r6)
	ld %r7, 296(%r6)
	ld %r8, 184(%r6)
	subfe %r7, %r8, %r7
	std %r7, 184(%r6)
	ld %r7, 304(%r6)
	ld %r8, 192(%r6)
	subfe %r7, %r8, %r7
	std %r7, 192(%r6)
	ld %r7, 312(%r6)
	ld %r8, 200(%r6)
	subfe %r7, %r8, %r7
	std %r7, 200(%r6)
	ld %r7, 320(%r6)
	ld %r8, 208(%r6)
	subfe %r7, %r8, %r7
	std %r7, 208(%r6)
	ld %r7, 328(%r6)
	ld %r8, 216(%r6)
	subfe %r7, %r8, %r7
	std %r7, 216(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 168(%r6)
	subfc %r7, %r4, %r7
	std %r7, 168(%r6)
	ld %r7, 176(%r6)
	subfe %r7, %r8, %r7
	std %r7, 176(%r6)
	ld %r7, 184(%r6)
	subfe %r7, %r8, %r7
	std %r7, 184(%r6)
	ld %r7, 192(%r6)
	subfe %r7, %r5, %r7
	std %r7, 192(%r6)
	ld %r7, 200(%r6)
	subfe %r7, %r8, %r7
	std %r7, 200(%r6)
	ld %r7, 208(%r6)
	subfe %r7, %r8, %r7
	std %r7, 208(%r6)
	ld %r7, 216(%r6)
	subfe %r7, %r8, %r7
	std %r7, 216(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 168(%r6)
	subfc %r7, %r4, %r7
	std %r7, 168(%r6)
	ld %r7, 176(%r6)
	subfe %r7, %r8, %r7
	std %r7, 176(%r6)
	ld %r7, 184(%r6)
	subfe %r7, %r8, %r7
	std %r7, 184(%r6)
	ld %r7, 192(%r6)
	subfe %r7, %r5, %r7
	std %r7, 192(%r6)
	ld %r7, 200(%r6)
	subfe %r7, %r8, %r7
	std %r7, 200(%r6)
	ld %r7, 208(%r6)
	subfe %r7, %r8, %r7
	std %r7, 208(%r6)
	ld %r7, 216(%r6)
	subfe %r7, %r8, %r7
	std %r7, 216(%r6)
210:
	bl {vg_ed448_r32_add_affine}
28:
	rldicr %r9, %r14, 2, 61
	add %r9, %r6, %r9
	lbz %r10, 1067(%r9)
	cmpldi %cr0, %r10, 0
	bne %cr0, 211f
	b 212f
211:
	rldicl %r8, %r10, 57, 7
	li %r12, 0
	subf %r12, %r8, %r12
	xor %r10, %r10, %r12
	subf %r10, %r12, %r10
	li %r8, 255
	and %r10, %r10, %r8
	rldicl %r10, %r10, 63, 1
	rldicr %r9, %r10, 7, 56
	rldicr %r8, %r10, 5, 58
	add %r9, %r9, %r8
	rldicr %r8, %r10, 3, 60
	add %r9, %r9, %r8
	add %r9, %r9, %r6
	ld %r7, 4160(%r9)
	std %r7, 168(%r6)
	ld %r7, 4168(%r9)
	std %r7, 176(%r6)
	ld %r7, 4176(%r9)
	std %r7, 184(%r6)
	ld %r7, 4184(%r9)
	std %r7, 192(%r6)
	ld %r7, 4192(%r9)
	std %r7, 200(%r6)
	ld %r7, 4200(%r9)
	std %r7, 208(%r6)
	ld %r7, 4208(%r9)
	std %r7, 216(%r6)
	ld %r7, 4216(%r9)
	std %r7, 224(%r6)
	ld %r7, 4224(%r9)
	std %r7, 232(%r6)
	ld %r7, 4232(%r9)
	std %r7, 240(%r6)
	ld %r7, 4240(%r9)
	std %r7, 248(%r6)
	ld %r7, 4248(%r9)
	std %r7, 256(%r6)
	ld %r7, 4256(%r9)
	std %r7, 264(%r6)
	ld %r7, 4264(%r9)
	std %r7, 272(%r6)
	ld %r7, 4272(%r9)
	std %r7, 280(%r6)
	ld %r7, 4280(%r9)
	std %r7, 288(%r6)
	ld %r7, 4288(%r9)
	std %r7, 296(%r6)
	ld %r7, 4296(%r9)
	std %r7, 304(%r6)
	ld %r7, 4304(%r9)
	std %r7, 312(%r6)
	ld %r7, 4312(%r9)
	std %r7, 320(%r6)
	ld %r7, 4320(%r9)
	std %r7, 328(%r6)
	cmpldi %cr0, %r12, 0
	bne %cr0, 213f
	b 214f
213:
	ld %r7, 168(%r6)
	ld %r8, 168(%r6)
	subfc %r7, %r8, %r7
	std %r7, 560(%r6)
	ld %r7, 176(%r6)
	ld %r8, 176(%r6)
	subfe %r7, %r8, %r7
	std %r7, 568(%r6)
	ld %r7, 184(%r6)
	ld %r8, 184(%r6)
	subfe %r7, %r8, %r7
	std %r7, 576(%r6)
	ld %r7, 192(%r6)
	ld %r8, 192(%r6)
	subfe %r7, %r8, %r7
	std %r7, 584(%r6)
	ld %r7, 200(%r6)
	ld %r8, 200(%r6)
	subfe %r7, %r8, %r7
	std %r7, 592(%r6)
	ld %r7, 208(%r6)
	ld %r8, 208(%r6)
	subfe %r7, %r8, %r7
	std %r7, 600(%r6)
	ld %r7, 216(%r6)
	ld %r8, 216(%r6)
	subfe %r7, %r8, %r7
	std %r7, 608(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 560(%r6)
	subfc %r7, %r4, %r7
	std %r7, 560(%r6)
	ld %r7, 568(%r6)
	subfe %r7, %r8, %r7
	std %r7, 568(%r6)
	ld %r7, 576(%r6)
	subfe %r7, %r8, %r7
	std %r7, 576(%r6)
	ld %r7, 584(%r6)
	subfe %r7, %r5, %r7
	std %r7, 584(%r6)
	ld %r7, 592(%r6)
	subfe %r7, %r8, %r7
	std %r7, 592(%r6)
	ld %r7, 600(%r6)
	subfe %r7, %r8, %r7
	std %r7, 600(%r6)
	ld %r7, 608(%r6)
	subfe %r7, %r8, %r7
	std %r7, 608(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 560(%r6)
	subfc %r7, %r4, %r7
	std %r7, 560(%r6)
	ld %r7, 568(%r6)
	subfe %r7, %r8, %r7
	std %r7, 568(%r6)
	ld %r7, 576(%r6)
	subfe %r7, %r8, %r7
	std %r7, 576(%r6)
	ld %r7, 584(%r6)
	subfe %r7, %r5, %r7
	std %r7, 584(%r6)
	ld %r7, 592(%r6)
	subfe %r7, %r8, %r7
	std %r7, 592(%r6)
	ld %r7, 600(%r6)
	subfe %r7, %r8, %r7
	std %r7, 600(%r6)
	ld %r7, 608(%r6)
	subfe %r7, %r8, %r7
	std %r7, 608(%r6)
	ld %r7, 560(%r6)
	ld %r8, 168(%r6)
	subfc %r7, %r8, %r7
	std %r7, 168(%r6)
	ld %r7, 568(%r6)
	ld %r8, 176(%r6)
	subfe %r7, %r8, %r7
	std %r7, 176(%r6)
	ld %r7, 576(%r6)
	ld %r8, 184(%r6)
	subfe %r7, %r8, %r7
	std %r7, 184(%r6)
	ld %r7, 584(%r6)
	ld %r8, 192(%r6)
	subfe %r7, %r8, %r7
	std %r7, 192(%r6)
	ld %r7, 592(%r6)
	ld %r8, 200(%r6)
	subfe %r7, %r8, %r7
	std %r7, 200(%r6)
	ld %r7, 600(%r6)
	ld %r8, 208(%r6)
	subfe %r7, %r8, %r7
	std %r7, 208(%r6)
	ld %r7, 608(%r6)
	ld %r8, 216(%r6)
	subfe %r7, %r8, %r7
	std %r7, 216(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 168(%r6)
	subfc %r7, %r4, %r7
	std %r7, 168(%r6)
	ld %r7, 176(%r6)
	subfe %r7, %r8, %r7
	std %r7, 176(%r6)
	ld %r7, 184(%r6)
	subfe %r7, %r8, %r7
	std %r7, 184(%r6)
	ld %r7, 192(%r6)
	subfe %r7, %r5, %r7
	std %r7, 192(%r6)
	ld %r7, 200(%r6)
	subfe %r7, %r8, %r7
	std %r7, 200(%r6)
	ld %r7, 208(%r6)
	subfe %r7, %r8, %r7
	std %r7, 208(%r6)
	ld %r7, 216(%r6)
	subfe %r7, %r8, %r7
	std %r7, 216(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 168(%r6)
	subfc %r7, %r4, %r7
	std %r7, 168(%r6)
	ld %r7, 176(%r6)
	subfe %r7, %r8, %r7
	std %r7, 176(%r6)
	ld %r7, 184(%r6)
	subfe %r7, %r8, %r7
	std %r7, 184(%r6)
	ld %r7, 192(%r6)
	subfe %r7, %r5, %r7
	std %r7, 192(%r6)
	ld %r7, 200(%r6)
	subfe %r7, %r8, %r7
	std %r7, 200(%r6)
	ld %r7, 208(%r6)
	subfe %r7, %r8, %r7
	std %r7, 208(%r6)
	ld %r7, 216(%r6)
	subfe %r7, %r8, %r7
	std %r7, 216(%r6)
214:
	bl {vg_ed448_r32_add}
	ld %r7, 392(%r6)
	std %r7, 56(%r6)
	ld %r7, 400(%r6)
	std %r7, 64(%r6)
	ld %r7, 408(%r6)
	std %r7, 72(%r6)
	ld %r7, 416(%r6)
	std %r7, 80(%r6)
	ld %r7, 424(%r6)
	std %r7, 88(%r6)
	ld %r7, 432(%r6)
	std %r7, 96(%r6)
	ld %r7, 440(%r6)
	std %r7, 104(%r6)
	ld %r7, 448(%r6)
	std %r7, 0(%r6)
	ld %r7, 456(%r6)
	std %r7, 8(%r6)
	ld %r7, 464(%r6)
	std %r7, 16(%r6)
	ld %r7, 472(%r6)
	std %r7, 24(%r6)
	ld %r7, 480(%r6)
	std %r7, 32(%r6)
	ld %r7, 488(%r6)
	std %r7, 40(%r6)
	ld %r7, 496(%r6)
	std %r7, 48(%r6)
	ld %r7, 504(%r6)
	std %r7, 112(%r6)
	ld %r7, 512(%r6)
	std %r7, 120(%r6)
	ld %r7, 520(%r6)
	std %r7, 128(%r6)
	ld %r7, 528(%r6)
	std %r7, 136(%r6)
	ld %r7, 536(%r6)
	std %r7, 144(%r6)
	ld %r7, 544(%r6)
	std %r7, 152(%r6)
	ld %r7, 552(%r6)
	std %r7, 160(%r6)
212:
	cmpldi %cr0, %r14, 0
	bne %cr0, 26b
	ld %r7, 3120(%r6)
	std %r7, 168(%r6)
	ld %r7, 3128(%r6)
	std %r7, 176(%r6)
	ld %r7, 3136(%r6)
	std %r7, 184(%r6)
	ld %r7, 3144(%r6)
	std %r7, 192(%r6)
	ld %r7, 3152(%r6)
	std %r7, 200(%r6)
	ld %r7, 3160(%r6)
	std %r7, 208(%r6)
	ld %r7, 3168(%r6)
	std %r7, 216(%r6)
	ld %r7, 3176(%r6)
	std %r7, 224(%r6)
	ld %r7, 3184(%r6)
	std %r7, 232(%r6)
	ld %r7, 3192(%r6)
	std %r7, 240(%r6)
	ld %r7, 3200(%r6)
	std %r7, 248(%r6)
	ld %r7, 3208(%r6)
	std %r7, 256(%r6)
	ld %r7, 3216(%r6)
	std %r7, 264(%r6)
	ld %r7, 3224(%r6)
	std %r7, 272(%r6)
	bl {vg_ed448_r32_add_affine}
	bl {vg_ed448_r32_double}
	bl {vg_ed448_r32_double}
	ld %r7, 3536(%r6)
	mtlr %r7
	ld %r14, 3544(%r6)
	ld %r15, 3552(%r6)
	ld %r16, 3560(%r6)
	ld %r17, 3568(%r6)
	ld %r18, 3576(%r6)
	ld %r19, 3584(%r6)
	ld %r20, 3592(%r6)
	ld %r21, 3600(%r6)
	ld %r22, 3608(%r6)
	ld %r23, 3616(%r6)
	ld %r24, 3624(%r6)
	ld %r25, 3632(%r6)
	ld %r26, 3640(%r6)
	ld %r27, 3648(%r6)
	ld %r28, 3656(%r6)
	ld %r29, 3664(%r6)
	ld %r30, 3672(%r6)
	ld %r31, 3680(%r6)
	li %r8, 1
	li %r10, 1
	lwz %r7, 56(%r6)
	add %r7, %r7, %r8
	stw %r7, 896(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 60(%r6)
	add %r7, %r7, %r8
	stw %r7, 900(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 64(%r6)
	add %r7, %r7, %r8
	stw %r7, 904(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 68(%r6)
	add %r7, %r7, %r8
	stw %r7, 908(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 72(%r6)
	add %r7, %r7, %r8
	stw %r7, 912(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 76(%r6)
	add %r7, %r7, %r8
	stw %r7, 916(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 80(%r6)
	add %r7, %r7, %r8
	stw %r7, 920(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 84(%r6)
	add %r7, %r7, %r10
	add %r7, %r7, %r8
	stw %r7, 924(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 88(%r6)
	add %r7, %r7, %r8
	stw %r7, 928(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 92(%r6)
	add %r7, %r7, %r8
	stw %r7, 932(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 96(%r6)
	add %r7, %r7, %r8
	stw %r7, 936(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 100(%r6)
	add %r7, %r7, %r8
	stw %r7, 940(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 104(%r6)
	add %r7, %r7, %r8
	stw %r7, 944(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 108(%r6)
	add %r7, %r7, %r8
	stw %r7, 948(%r6)
	rldicl %r8, %r7, 32, 32
	li %r4, 0
	subf %r11, %r8, %r4
	lwz %r5, 56(%r6)
	lwz %r7, 896(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 0(%r3)
	lwz %r5, 60(%r6)
	lwz %r7, 900(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 4(%r3)
	lwz %r5, 64(%r6)
	lwz %r7, 904(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 8(%r3)
	lwz %r5, 68(%r6)
	lwz %r7, 908(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 12(%r3)
	lwz %r5, 72(%r6)
	lwz %r7, 912(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 16(%r3)
	lwz %r5, 76(%r6)
	lwz %r7, 916(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 20(%r3)
	lwz %r5, 80(%r6)
	lwz %r7, 920(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 24(%r3)
	lwz %r5, 84(%r6)
	lwz %r7, 924(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 28(%r3)
	lwz %r5, 88(%r6)
	lwz %r7, 928(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 32(%r3)
	lwz %r5, 92(%r6)
	lwz %r7, 932(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 36(%r3)
	lwz %r5, 96(%r6)
	lwz %r7, 936(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 40(%r3)
	lwz %r5, 100(%r6)
	lwz %r7, 940(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 44(%r3)
	lwz %r5, 104(%r6)
	lwz %r7, 944(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 48(%r3)
	lwz %r5, 108(%r6)
	lwz %r7, 948(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 52(%r3)
	li %r10, 0
	lwz %r7, 0(%r3)
	or %r10, %r10, %r7
	lwz %r7, 4(%r3)
	or %r10, %r10, %r7
	lwz %r7, 8(%r3)
	or %r10, %r10, %r7
	lwz %r7, 12(%r3)
	or %r10, %r10, %r7
	lwz %r7, 16(%r3)
	or %r10, %r10, %r7
	lwz %r7, 20(%r3)
	or %r10, %r10, %r7
	lwz %r7, 24(%r3)
	or %r10, %r10, %r7
	lwz %r7, 28(%r3)
	or %r10, %r10, %r7
	lwz %r7, 32(%r3)
	or %r10, %r10, %r7
	lwz %r7, 36(%r3)
	or %r10, %r10, %r7
	lwz %r7, 40(%r3)
	or %r10, %r10, %r7
	lwz %r7, 44(%r3)
	or %r10, %r10, %r7
	lwz %r7, 48(%r3)
	or %r10, %r10, %r7
	lwz %r7, 52(%r3)
	or %r10, %r10, %r7
	ld %r9, 3520(%r6)
	or %r9, %r9, %r10
	std %r9, 3520(%r6)
	ld %r7, 0(%r6)
	ld %r8, 112(%r6)
	subfc %r7, %r8, %r7
	std %r7, 560(%r6)
	ld %r7, 8(%r6)
	ld %r8, 120(%r6)
	subfe %r7, %r8, %r7
	std %r7, 568(%r6)
	ld %r7, 16(%r6)
	ld %r8, 128(%r6)
	subfe %r7, %r8, %r7
	std %r7, 576(%r6)
	ld %r7, 24(%r6)
	ld %r8, 136(%r6)
	subfe %r7, %r8, %r7
	std %r7, 584(%r6)
	ld %r7, 32(%r6)
	ld %r8, 144(%r6)
	subfe %r7, %r8, %r7
	std %r7, 592(%r6)
	ld %r7, 40(%r6)
	ld %r8, 152(%r6)
	subfe %r7, %r8, %r7
	std %r7, 600(%r6)
	ld %r7, 48(%r6)
	ld %r8, 160(%r6)
	subfe %r7, %r8, %r7
	std %r7, 608(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 560(%r6)
	subfc %r7, %r4, %r7
	std %r7, 560(%r6)
	ld %r7, 568(%r6)
	subfe %r7, %r8, %r7
	std %r7, 568(%r6)
	ld %r7, 576(%r6)
	subfe %r7, %r8, %r7
	std %r7, 576(%r6)
	ld %r7, 584(%r6)
	subfe %r7, %r5, %r7
	std %r7, 584(%r6)
	ld %r7, 592(%r6)
	subfe %r7, %r8, %r7
	std %r7, 592(%r6)
	ld %r7, 600(%r6)
	subfe %r7, %r8, %r7
	std %r7, 600(%r6)
	ld %r7, 608(%r6)
	subfe %r7, %r8, %r7
	std %r7, 608(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 560(%r6)
	subfc %r7, %r4, %r7
	std %r7, 560(%r6)
	ld %r7, 568(%r6)
	subfe %r7, %r8, %r7
	std %r7, 568(%r6)
	ld %r7, 576(%r6)
	subfe %r7, %r8, %r7
	std %r7, 576(%r6)
	ld %r7, 584(%r6)
	subfe %r7, %r5, %r7
	std %r7, 584(%r6)
	ld %r7, 592(%r6)
	subfe %r7, %r8, %r7
	std %r7, 592(%r6)
	ld %r7, 600(%r6)
	subfe %r7, %r8, %r7
	std %r7, 600(%r6)
	ld %r7, 608(%r6)
	subfe %r7, %r8, %r7
	std %r7, 608(%r6)
	ld %r7, 560(%r6)
	std %r7, 56(%r6)
	ld %r7, 568(%r6)
	std %r7, 64(%r6)
	ld %r7, 576(%r6)
	std %r7, 72(%r6)
	ld %r7, 584(%r6)
	std %r7, 80(%r6)
	ld %r7, 592(%r6)
	std %r7, 88(%r6)
	ld %r7, 600(%r6)
	std %r7, 96(%r6)
	ld %r7, 608(%r6)
	std %r7, 104(%r6)
	li %r8, 1
	li %r10, 1
	lwz %r7, 56(%r6)
	add %r7, %r7, %r8
	stw %r7, 896(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 60(%r6)
	add %r7, %r7, %r8
	stw %r7, 900(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 64(%r6)
	add %r7, %r7, %r8
	stw %r7, 904(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 68(%r6)
	add %r7, %r7, %r8
	stw %r7, 908(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 72(%r6)
	add %r7, %r7, %r8
	stw %r7, 912(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 76(%r6)
	add %r7, %r7, %r8
	stw %r7, 916(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 80(%r6)
	add %r7, %r7, %r8
	stw %r7, 920(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 84(%r6)
	add %r7, %r7, %r10
	add %r7, %r7, %r8
	stw %r7, 924(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 88(%r6)
	add %r7, %r7, %r8
	stw %r7, 928(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 92(%r6)
	add %r7, %r7, %r8
	stw %r7, 932(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 96(%r6)
	add %r7, %r7, %r8
	stw %r7, 936(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 100(%r6)
	add %r7, %r7, %r8
	stw %r7, 940(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 104(%r6)
	add %r7, %r7, %r8
	stw %r7, 944(%r6)
	rldicl %r8, %r7, 32, 32
	lwz %r7, 108(%r6)
	add %r7, %r7, %r8
	stw %r7, 948(%r6)
	rldicl %r8, %r7, 32, 32
	li %r4, 0
	subf %r11, %r8, %r4
	lwz %r5, 56(%r6)
	lwz %r7, 896(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 0(%r3)
	lwz %r5, 60(%r6)
	lwz %r7, 900(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 4(%r3)
	lwz %r5, 64(%r6)
	lwz %r7, 904(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 8(%r3)
	lwz %r5, 68(%r6)
	lwz %r7, 908(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 12(%r3)
	lwz %r5, 72(%r6)
	lwz %r7, 912(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 16(%r3)
	lwz %r5, 76(%r6)
	lwz %r7, 916(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 20(%r3)
	lwz %r5, 80(%r6)
	lwz %r7, 920(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 24(%r3)
	lwz %r5, 84(%r6)
	lwz %r7, 924(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 28(%r3)
	lwz %r5, 88(%r6)
	lwz %r7, 928(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 32(%r3)
	lwz %r5, 92(%r6)
	lwz %r7, 932(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 36(%r3)
	lwz %r5, 96(%r6)
	lwz %r7, 936(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 40(%r3)
	lwz %r5, 100(%r6)
	lwz %r7, 940(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 44(%r3)
	lwz %r5, 104(%r6)
	lwz %r7, 944(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 48(%r3)
	lwz %r5, 108(%r6)
	lwz %r7, 948(%r6)
	xor %r7, %r7, %r5
	and %r7, %r7, %r11
	xor %r5, %r5, %r7
	stw %r5, 52(%r3)
	li %r10, 0
	lwz %r7, 0(%r3)
	or %r10, %r10, %r7
	lwz %r7, 4(%r3)
	or %r10, %r10, %r7
	lwz %r7, 8(%r3)
	or %r10, %r10, %r7
	lwz %r7, 12(%r3)
	or %r10, %r10, %r7
	lwz %r7, 16(%r3)
	or %r10, %r10, %r7
	lwz %r7, 20(%r3)
	or %r10, %r10, %r7
	lwz %r7, 24(%r3)
	or %r10, %r10, %r7
	lwz %r7, 28(%r3)
	or %r10, %r10, %r7
	lwz %r7, 32(%r3)
	or %r10, %r10, %r7
	lwz %r7, 36(%r3)
	or %r10, %r10, %r7
	lwz %r7, 40(%r3)
	or %r10, %r10, %r7
	lwz %r7, 44(%r3)
	or %r10, %r10, %r7
	lwz %r7, 48(%r3)
	or %r10, %r10, %r7
	lwz %r7, 52(%r3)
	or %r10, %r10, %r7
	ld %r9, 3520(%r6)
	or %r9, %r9, %r10
	std %r9, 3520(%r6)
	ld %r9, 3520(%r6)
	li %r8, 0
	subf %r8, %r9, %r8
	or %r9, %r9, %r8
	rldicl %r9, %r9, 1, 63
	li %r3, 1
	subf %r3, %r9, %r3
	blr
