# Undefined flags: pf, af

# Test BMI2 zero high bits starting with a specified bit position
# Tests: bzhil, bzhiq

# ----- 64-bit bzhiq (register), index from the low byte only -----
movq $0x0123456789ABCDEF, %r8
movq $0x1210, %r10               # index = 0x10 = 16
bzhiq %r10, %r8, %r8             # r8 = 0xCDEF
setc %r12b                       # CF = 0

# ----- 32-bit bzhil, index >= 32 (zero-extends upper 32 bits, CF = 1, SF = 1) -----
movq $-1, %rdi
movl $0xFFFFFFFF, %ecx
movl $40, %edx
bzhil %edx, %ecx, %edi           # rdi = 0xFFFFFFFF
setc %r13b                       # CF = 1
sets %r14b                       # SF = 1

# ----- 64-bit bzhiq, index 64 (keeps everything, CF = 1) -----
movq $64, %rdx
movq $0x8000000000000001, %rax
bzhiq %rdx, %rax, %r9            # r9 = 0x8000000000000001
setc %r15b                       # CF = 1

# ----- Memory operand & final flag check (index 0: ZF = 1, CF = OF = 0) -----
movq $0x0102030405060708, %rax
pushq %rax
xorl %edx, %edx
bzhiq %rdx, (%rsp), %rsi         # rsi = 0
popq %rax
