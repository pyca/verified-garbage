/*
 * The self-test of vg_unwind_check: functions whose unwind information is
 * right (`vg_good_*`) and wrong (`vg_bad_*`), which `run.py --self-test`
 * checks that it accepts and rejects.
 */
#include <stdio.h>

__asm__(
    ".text\n"
    /* A frame of 24 bytes, a callee-saved register written: right. */
    ".globl vg_good_frame\n.type vg_good_frame,@function\nvg_good_frame:\n"
    ".cfi_startproc\n"
    ".cfi_undefined rbx\n"
    "  sub $24, %rsp\n.cfi_def_cfa_offset 32\n"
    "  mov %rdi, %rbx\n"
    "  mov %rbx, (%rsp)\n"
    "  call vg_good_leaf\n"
    "  add $24, %rsp\n.cfi_def_cfa_offset 8\n"
    "  ret\n.cfi_endproc\n.size vg_good_frame, .-vg_good_frame\n"
    ".globl vg_good_leaf\n.type vg_good_leaf,@function\nvg_good_leaf:\n"
    ".cfi_startproc\n  lea 1(%rdi), %rax\n  ret\n.cfi_endproc\n"
    ".size vg_good_leaf, .-vg_good_leaf\n"
    /* The CFA not moved with the frame: wrong. */
    ".globl vg_bad_cfa\n.type vg_bad_cfa,@function\nvg_bad_cfa:\n"
    ".cfi_startproc\n"
    "  sub $24, %rsp\n"
    "  add $24, %rsp\n"
    "  ret\n.cfi_endproc\n.size vg_bad_cfa, .-vg_bad_cfa\n"
    /* A callee-saved register written but said to keep its value: wrong. */
    ".globl vg_bad_reg\n.type vg_bad_reg,@function\nvg_bad_reg:\n"
    ".cfi_startproc\n"
    "  push %rbx\n.cfi_def_cfa_offset 16\n"
    "  xor %ebx, %ebx\n"
    "  pop %rbx\n.cfi_def_cfa_offset 8\n"
    "  ret\n.cfi_endproc\n.size vg_bad_reg, .-vg_bad_reg\n"
    /* `rbp` written and said not to be known: right, but libunwind ends the
     * walk there, which the checker counts. */
    ".globl vg_good_rbp\n.type vg_good_rbp,@function\nvg_good_rbp:\n"
    ".cfi_startproc\n"
    ".cfi_undefined rbp\n"
    "  push %rbp\n.cfi_def_cfa_offset 16\n"
    "  xor %ebp, %ebp\n"
    "  pop %rbp\n.cfi_def_cfa_offset 8\n"
    "  ret\n.cfi_endproc\n.size vg_good_rbp, .-vg_good_rbp\n");

long vg_good_frame(long);
void vg_bad_cfa(void);
void vg_bad_reg(void);
void vg_good_rbp(void);

int main(int argc, char **argv) {
  long r = vg_good_frame(argc);
  if (argc > 1 && argv[1][0] == 'c') vg_bad_cfa();
  if (argc > 1 && argv[1][0] == 'r') vg_bad_reg();
  if (argc > 1 && argv[1][0] == 'p') vg_good_rbp();
  printf("%ld\n", r);
  return 0;
}
