.text
.globl run
// run(f, buf, n): call f n times with x0=buf, w1=0, w2=64, w3=128, x27=buf+1024, x26=buf+1536
.p2align 6
run:
  stp x29, x30, [sp, #-176]!
  mov x29, sp
  stp x19, x20, [sp, #16]
  stp x21, x22, [sp, #32]
  stp x23, x24, [sp, #48]
  stp x25, x26, [sp, #64]
  stp x27, x28, [sp, #80]
  stp d8, d9, [sp, #96]
  stp d10, d11, [sp, #112]
  stp d12, d13, [sp, #128]
  stp d14, d15, [sp, #144]
  str x0, [sp, #160]
  str x1, [sp, #168]
  str w4, [sp, #92]
  mov x28, x2
1:
  str x28, [sp, #88]
  ldr x9, [sp, #160]
  ldr x0, [sp, #168]
  ldr w1, [sp, #92]
  mov w2, #64
  mov w3, #128
  add x27, x0, #1024
  add x26, x0, #1536
  blr x9
  ldr x28, [sp, #88]
  subs x28, x28, #1
  b.ne 1b
  ldp x19, x20, [sp, #16]
  ldp x21, x22, [sp, #32]
  ldp x23, x24, [sp, #48]
  ldp x25, x26, [sp, #64]
  ldp x27, x28, [sp, #80]
  ldp d8, d9, [sp, #96]
  ldp d10, d11, [sp, #112]
  ldp d12, d13, [sp, #128]
  ldp d14, d15, [sp, #144]
  ldp x29, x30, [sp], #176
  ret
.globl nop_fn
nop_fn:
  ret
.globl addchain
// addchain(n): n iterations of 8 dependent adds
addchain:
  mov x1, #0
2:
  add x1, x1, #1
  add x1, x1, #1
  add x1, x1, #1
  add x1, x1, #1
  add x1, x1, #1
  add x1, x1, #1
  add x1, x1, #1
  add x1, x1, #1
  subs x0, x0, #1
  b.ne 2b
  mov x0, x1
  ret
