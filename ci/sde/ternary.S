# The inner loops of SDE's four routines that emulate vpternlogd and
# vpternlogq, which take one bit of an element at a time. patch.py assembles
# these (GNU as, x86-64) over them. README.md, bug 5, says why.
.text
.globl dword_memory, dword_register, qword_memory, qword_register, end

# out |= the elements a, b and c (saved on the stack) combined by the truth
# table imm, an element at a time: for each of its bits i that is set, the
# bits where a:b:c is i. a, b, c are complemented so that a & b & c is that.
# SDE has set out to 0, and loads a, b and c again for the next element.
.macro ternary a, b, c, saved, imm, out, i, i8, t
    mov \saved, \c
    mov $7, \i
1:  bt \i, \imm
    jnc 2f
    mov \a, \t
    and \b, \t
    and \c, \t
    or \t, \out
2:  not \c                      # the low bit of i changes every time,
    test $1, \i8
    jnz 3f
    not \b                      # the middle one after an even i,
    test $2, \i8
    jnz 3f
    not \a                      # and the high one after 4
3:  dec \i
    jns 1b
.endm

dword_memory:
    ternary %ebx, %r12d, %r13d, 0x1c(%rsp), %r15d, %edi, %esi, %sil, %eax
dword_register:
    ternary %ebx, %r12d, %r13d, 0x1c(%rsp), %r14d, %edi, %esi, %sil, %eax
qword_memory:
    ternary %r10, %r11, %rbx, 0x18(%rsp), %r12d, %rsi, %edx, %dl, %rax
qword_register:
    ternary %r10, %r11, %rbx, 0x18(%rsp), %r12d, %rsi, %edx, %dl, %rax
end:
