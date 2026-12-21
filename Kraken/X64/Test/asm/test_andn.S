# Undefined flags: pf, af

# Test BMI1 logical AND NOT (dst = ~src1 & src2)
# Tests: andnl, andnq

# ----- 64-bit andnq (register) -----
movq $0xFF00FF00FF00FF00, %r8
movq $0x0123456789ABCDEF, %r10
andnq %r10, %r8, %r8             # r8 = 0x0023006700AB00EF
setz %r12b                       # ZF = 0

# ----- 32-bit andnl (zero-extends upper 32 bits, SF = 1) -----
movq $-1, %rdi
movl $0x0F0F0F0F, %eax
movl $0xFFFF0000, %ecx
andnl %ecx, %eax, %edi           # rdi = 0xF0F00000
sets %r13b                       # SF = 1

# ----- Memory operand & final flag check (ZF = 1, CF = OF = 0) -----
cmpq $1, %rsi                    # CF = 1 before
movq $0x00FF00FF00FF00FF, %rax
pushq %rax
andnq (%rsp), %rax, %rbx         # rbx = 0
popq %rax
