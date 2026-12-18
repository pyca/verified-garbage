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
    "  ret\n.cfi_endproc\n.size vg_good_rbp, .-vg_good_rbp\n"
    /* A frame whose size is in a register (`allocDyn rcx rax`, of `rdi`
     * bytes) inside one that saves `rbp`, with the rules the emitter writes
     * (`TCB/Unwind.lean`, `allocDynCfa` in `TCB/X86_64/Unwind.lean`): inside
     * its push's loop, the CFA is `rax + rcx - 4072`; then `rax + 16`; then
     * the back chain at `rsp` (plus the frames inside it) plus 16: right. */
    ".globl vg_good_dyn\n.type vg_good_dyn,@function\nvg_good_dyn:\n"
    ".cfi_startproc\n"
    "  push %rbp\n.cfi_def_cfa 7, 16\n.cfi_offset 6, -16\n"
    "  mov %rdi, %rcx\n"
    "  mov %rsp, %rax\n  sub %rcx, %rax\n  add $4088, %rax\n"
    ".cfi_escape 0xf, 0x6, 0x70, 0x98, 0x60, 0x72, 0x0, 0x22\n"
    "  jmp 5f\n4:\n  sub $4096, %rsp\n  testb $0, (%rsp)\n"
    "5:\n  cmp %rax, %rsp\n  ja 4b\n"
    "  lea -4096(%rax), %rsp\n  lea 8(%rsp,%rcx), %rax\n"
    ".cfi_escape 0xf, 0x2, 0x70, 0x10\n"
    "  mov %rax, (%rsp)\n"
    ".cfi_escape 0xf, 0x5, 0x77, 0x0, 0x6, 0x23, 0x10\n"
    "  push %rdx\n.cfi_escape 0xf, 0x5, 0x77, 0x8, 0x6, 0x23, 0x10\n"
    "  xor %ebp, %ebp\n"
    "  call vg_good_leaf\n"
    "  pop %rdx\n.cfi_escape 0xf, 0x5, 0x77, 0x0, 0x6, 0x23, 0x10\n"
    "  pop %rsp\n.cfi_def_cfa 7, 16\n"
    "  pop %rbp\n.cfi_def_cfa 7, 8\n.cfi_same_value 6\n"
    "  ret\n.cfi_endproc\n.size vg_good_dyn, .-vg_good_dyn\n"
    /* The same, but the CFA left on `rsp` in the push's loop: wrong. */
    ".globl vg_bad_dyn\n.type vg_bad_dyn,@function\nvg_bad_dyn:\n"
    ".cfi_startproc\n"
    "  push %rbp\n.cfi_def_cfa 7, 16\n.cfi_offset 6, -16\n"
    "  mov %rdi, %rcx\n"
    "  mov %rsp, %rax\n  sub %rcx, %rax\n  add $4088, %rax\n"
    "  jmp 5f\n4:\n  sub $4096, %rsp\n  testb $0, (%rsp)\n"
    "5:\n  cmp %rax, %rsp\n  ja 4b\n"
    "  lea -4096(%rax), %rsp\n  lea 8(%rsp,%rcx), %rax\n"
    ".cfi_escape 0xf, 0x2, 0x70, 0x10\n"
    "  mov %rax, (%rsp)\n"
    ".cfi_escape 0xf, 0x5, 0x77, 0x0, 0x6, 0x23, 0x10\n"
    "  pop %rsp\n.cfi_def_cfa 7, 16\n"
    "  pop %rbp\n.cfi_def_cfa 7, 8\n.cfi_same_value 6\n"
    "  ret\n.cfi_endproc\n.size vg_bad_dyn, .-vg_bad_dyn\n");

long vg_good_frame(long);
void vg_bad_cfa(void);
void vg_bad_reg(void);
void vg_good_rbp(void);
long vg_good_dyn(long);
void vg_bad_dyn(long);

int main(int argc, char **argv) {
  long r = vg_good_frame(argc);
  /* Three pages and more: the push's loop runs three times. */
  r += vg_good_dyn(3 * 4096 + 16);
  if (argc > 1 && argv[1][0] == 'c') vg_bad_cfa();
  if (argc > 1 && argv[1][0] == 'r') vg_bad_reg();
  if (argc > 1 && argv[1][0] == 'p') vg_good_rbp();
  if (argc > 1 && argv[1][0] == 'd') vg_bad_dyn(2 * 4096 + 8);
  printf("%ld\n", r);
  return 0;
}
