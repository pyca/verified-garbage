.intel_syntax noprefix
.text
# void tramp(void*fn, u64 regs[8]: rdi rsi rdx rcx r8 r9 r10 rbx r15, u64 n) ; returns cycles
.globl tramp
tramp:
 push rbx; push rbp; push r12; push r13; push r14; push r15; sub rsp,40
 mov [rsp],rdi; mov [rsp+8],rsi; mov [rsp+16],rdx
 lfence; rdtsc; lfence; shl rdx,32; or rax,rdx; mov [rsp+24],rax
1: mov r11,[rsp+8]
 mov rdi,[r11]; mov rsi,[r11+8]; mov rdx,[r11+16]; mov rcx,[r11+24]; mov r8,[r11+32]; mov r9,[r11+40]; mov r10,[r11+48]; mov rbx,[r11+56]; mov r15,[r11+64]; mov r13,[r11+72]
 mov rax,[r11+80]; mov r12,[r11+88]; call [rsp]
 dec qword ptr [rsp+16]
 jnz 1b
 lfence; rdtsc; shl rdx,32; or rax,rdx; sub rax,[rsp+24]
 vzeroupper
 add rsp,40; pop r15; pop r14; pop r13; pop r12; pop rbp; pop rbx; ret
.globl cal
cal: mov ecx,1600000; lfence; rdtsc; shl rdx,32; or rax,rdx; mov rsi,rax
1: .rept 16
 imul rdi,rdi
 .endr
 sub rcx,16; jnz 1b
 lfence; rdtsc; shl rdx,32; or rax,rdx; sub rax,rsi; ret
.section .note.GNU-stack,"",@progbits
