# Undefined flags: pf, af

# Test BMI1 reset lowest set bit (dst = src & (src - 1))
# Tests: blsrl, blsrq

# ----- 32-bit blsrl (zero-extends upper 32 bits) -----
movq $-1, %rbp
movl $0x50, %ebp
blsrl %ebp, %ebp                 # rbp = 0x40

# ----- 64-bit blsrq, single bit (ZF = 1, CF = 0) -----
movq $0x8000000000000000, %r10
blsrq %r10, %r10                 # r10 = 0
setz %r12b                       # ZF = 1
setc %r13b                       # CF = 0

# ----- Zero source (CF = 1) -----
xorl %eax, %eax
blsrq %rax, %rbx                 # rbx = 0
setc %r14b                       # CF = 1

# ----- Memory operand & final flag check (SF = 1, ZF = CF = OF = 0) -----
movq $0x80000001, %rax
pushq %rax
blsrl (%rsp), %ecx               # rcx = 0x80000000
popq %rax
