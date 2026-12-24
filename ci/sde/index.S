# An index for Pin's CC_DIR::LookupCCEntryByOaddr (0x132c90), which finds the
# trace whose compiled code holds an address by a scan of every trace.
# patch.py assembles it (GNU as, x86-64). README.md, bug 3, says why it is
# needed, and why it finds what the scan would.
.text
.globl record, lookup
.set MASK, (1 << 24) - 1        # 8-byte granules of code: 128 MiB before two share a slot

# Replaces CODECACHE::InsertRegion's call of CC_DIR::Add, under the code
# cache's write lock. Returns Add's result, a CC_ENTRY* (its map node + 0x28).
record:
    sub $8, %rsp
    call add_region
    add $8, %rsp
    test %rax, %rax
    je 3f
    mov 0x20(%rax), %rcx        # the trace's address in the code cache
    mov 0x28(%rax), %edx        # and size
    cmp $-1, %rcx
    je 3f
    test %rdx, %rdx
    je 3f
    add %rcx, %rdx              # its end
    lea low(%rip), %r8
    cmpq $0, 8(%r8)
    je 1f
    cmp (%r8), %rcx
    jae 2f
1:  mov %rcx, (%r8)
2:  cmp 8(%r8), %rdx
    jbe 4f
    mov %rdx, 8(%r8)
4:  mov -8(%rax), %rdi          # the node's key
    lea table(%rip), %r9
    dec %rdx
    shr $3, %rcx
    shr $3, %rdx
5:  mov %ecx, %esi
    and $MASK, %esi
    mov %rdi, (%r9,%rsi,8)
    inc %rcx
    cmp %rdx, %rcx
    jbe 5b
3:  ret

# Replaces the start of the scan, at 0x132d1d, under the read lock:
# r12 = address, rbp = the map, rbx = its end node. Goes on with what the
# scan would have found, or to the scan.
lookup:
    xor %esi, %esi
    cmp low(%rip), %r12
    jb scan_not_found
    cmp high(%rip), %r12
    jae scan_not_found
    mov %r12, %rax
    shr $3, %rax
    and $MASK, %eax
    lea table(%rip), %rcx
    mov (%rcx,%rax,8), %rcx     # the key of the last trace added here
    mov %rbx, %rdx              # lower_bound(key)
    mov (%rbx), %rax
1:  test %rax, %rax
    je 3f
    cmp %rcx, 0x20(%rax)
    jb 2f
    mov %rax, %rdx
    mov (%rax), %rax
    jmp 1b
2:  mov 8(%rax), %rax
    jmp 1b
3:  cmp %rbx, %rdx              # each node of that key
    je 9f
    cmp %rcx, 0x20(%rdx)
    jne 9f
    mov 0x48(%rdx), %rax
    cmp $-1, %rax
    je 4f
    mov 0x50(%rdx), %edi        # as the scan: address <= r12 <= address + size - 1
    dec %edi
    add %rax, %rdi
    cmp %r12, %rdi
    jb 4f
    cmp %r12, %rax
    jbe scan_found
4:  mov 8(%rdx), %rax           # the next node
    test %rax, %rax
    je 6f
5:  mov %rax, %rdx
    mov (%rax), %rax
    test %rax, %rax
    jne 5b
    jmp 3b
6:  mov %rdx, %rax
    mov 0x10(%rdx), %rdx
    cmp (%rdx), %rax
    jne 6b
    jmp 3b
9:  mov (%rbp), %rdx            # the replaced instructions
    cmp %rbx, %rdx
    jne scan
    jmp scan_not_found
