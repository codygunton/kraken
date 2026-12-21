# Test BMI2 parallel bits extract (flags unaffected)
# Tests: pextl, pextq

cmpq $1, %rsi                    # CF = SF = AF = PF = 1, flags pext must keep

# ----- 64-bit pextq (register) -----
movq $0x0123456789ABCDEF, %r8
movq $0xF0F0F0F0F0F0F0F0, %r11
pextq %r11, %r8, %rdx            # rdx = 0x02468ACE

# ----- 64-bit pextq, mask bits at both ends -----
movq $0xF0000000000000FF, %rax
movq $0x8000000000000001, %rcx
pextq %rcx, %rax, %rbx           # rbx = 3

# ----- 32-bit pextl (zero-extends upper 32 bits) -----
movq $-1, %rdi
movl $0xDEADBEEF, %eax
movl $0xFFFF0000, %ecx
pextl %ecx, %eax, %edi           # rdi = 0xDEAD

# ----- Memory mask -----
movq $0xF0F0F0F0F0F0F0F0, %rax
pushq %rax
movq $0x0123456789ABCDEF, %r9
pextq (%rsp), %r9, %r10          # r10 = 0x02468ACE
popq %rax
