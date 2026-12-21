# Test BMI2 parallel bits deposit (flags unaffected)
# Tests: pdepl, pdepq

cmpq $1, %rsi                    # CF = SF = AF = PF = 1, flags pdep must keep

# ----- 64-bit pdepq (register) -----
movq $0xA5, %r8
movq $0xF0F00000000F0F0F, %r11
pdepq %r11, %r8, %rdx            # rdx = 0xA05

# ----- 64-bit pdepq, mask bits at both ends -----
movq $3, %rax
movq $0x8000000000000001, %rcx
pdepq %rcx, %rax, %rbx           # rbx = 0x8000000000000001

# ----- 32-bit pdepl (zero-extends upper 32 bits) -----
movq $-1, %rdi
movl $0xFFFF, %eax
movl $0xF0F0F0F0, %ecx
pdepl %ecx, %eax, %edi           # rdi = 0xF0F0F0F0

# ----- Memory mask -----
movq $0xFFFF0000FFFF0000, %rax
pushq %rax
movq $0x12345678, %r9
pdepq (%rsp), %r9, %r10          # r10 = 0x1234000056780000
popq %rax
