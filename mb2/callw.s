.text
.globl callw
// callw(f, area): f with x0 = area, callee-saved registers kept
callw:
  stp x29, x30, [sp, #-112]!
  mov x29, sp
  stp x19, x20, [sp, #16]
  stp x21, x22, [sp, #32]
  stp x23, x24, [sp, #48]
  stp x25, x26, [sp, #64]
  stp x27, x28, [sp, #80]
  mov x9, x0
  mov x0, x1
  blr x9
  ldp x19, x20, [sp, #16]
  ldp x21, x22, [sp, #32]
  ldp x23, x24, [sp, #48]
  ldp x25, x26, [sp, #64]
  ldp x27, x28, [sp, #80]
  ldp x29, x30, [sp], #112
  ret
.globl madd_shim
madd_shim:
  adrp x1, VG_P384_COMB
  add x1, x1, :lo12:VG_P384_COMB
  mov v29.d[1], x1
  b vg_p384_comb_madd
.globl look_shim
look_shim:
  mov x1, #4
  mov v30.d[0], x1
  b vg_p384_tree_look
.globl look2_shim
look2_shim:
  mov x1, #4
  mov v30.d[0], x1
  b vg_p384_tree_look2r
.globl look1_shim
look1_shim:
  mov x1, #4
  mov v30.d[0], x1
  b vg_p384_tree_look1r
