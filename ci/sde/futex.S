# Never enters a futex wait with a signal pending (bug 1 of README.md).
# patch.py assembles it (GNU as, x86-64) for pinbin 10.17.0 only.
.text
.globl dispatch, capture, guard, test1, test2

# Replace the indirect call at 281436. Only wrap futex dispatch.
# The extra stack slot holds the current thread's signal state.
dispatch:
    cmp $202,%r14d
    je wrap
    call *0xc0(%rax)
    jmp original
wrap:
    sub $8,%rsp  # Maintain call alignment with the private slot.
    push $0
    call *0xc0(%rax)
captured:
    mov (%r12),%ecx
    xor %esi,%esi
    mov %rbp,%rdi
    mov $1,%edx
    call emulate
done:
    add $16,%rsp
    jmp after

# At 28bd76 Pin has already resolved the thread. Its frame holds
# three saved registers and 0xa0 local bytes. Only write our own slot.
capture:
    lea captured(%rip),%rdx
    cmp %rdx,0xb8(%rsp)
    jne resume
    mov %rax,0xc0(%rsp)
resume:
    mov 0x5800(%rax),%rdx
    jmp mark

# Called at 27c23d. Match only our wrapper using the return address
# above six saved registers, 0x428 locals and this call's return PC.
guard:
    cmp $202,%r14d
    jne normal
    lea done(%rip),%rax
    cmp %rax,0x460(%rsp)
    jne normal
    mov 0x38(%rdx),%eax
    and $127,%eax
    je waitop
    cmp $9,%eax
    jne normal
waitop:
    mov 0x468(%rsp),%rcx
    test %rcx,%rcx
    je normal
    cmp %rbp,0x10b0a8(%rcx)
    jne normal
    mov before(%rip),%rax
    cmp %rax,0x10b0a0(%rcx)
    jne normal
    # Reproduce the argument setup and saved RBP of the Pin CRT stub.
    # The existing syscall instruction ends with pop rbp and ret.
    push %rbp
    mov 0x30(%rdx),%rdi
    mov 0x38(%rdx),%rsi
    mov 0x48(%rdx),%r10
    mov 0x50(%rdx),%r8
    mov 0x58(%rdx),%r9
    mov 0x40(%rdx),%rdx
    mov $202,%eax
    cmpb $0,0x5800(%rcx)
critical:
    jne retry
    jmp *before(%rip)
retry:
    # The signal was already queued with its mask in effect. Clear
    # the two in-syscall markers and resume Pin's redispatch path.
    movq $-1,0x10b0a0(%rcx)
    movq $0,0x10b0a8(%rcx)
    mov %rbp,%r14
    jmp restart
normal:
    jmp os_syscall

# Extend both saved-PC comparisons to cover a signal that arrived
# after the queue load but before reaching the original syscall PC.
.macro compare name,yes
\name:
    cmp 0x10b0a0(%r12),%rax
    je \yes
    lea critical(%rip),%rcx
    sub %rcx,%rax
    cmp $(retry-critical),%rax
    jb \yes
    jmp no
.endm
compare test1,yes1
compare test2,yes2
