# Undefined flags: of, sf, pf, af

# Test `rep bsf` and `rep bsr`, the encodings of tzcnt and lzcnt
# Tests: rep bsfl, rep bsfq, rep bsrq

# ----- rep bsfl (tzcntl) -----
movl $0x00800400, %eax
rep bsfl %eax, %eax              # rax = 10

# ----- rep bsfq of zero (tzcntq: operand size, CF = 1) -----
xorl %ecx, %ecx
rep bsfq %rcx, %rdx              # rdx = 64
setc %r12b                       # CF = 1

# ----- rep bsrq (lzcntq) -----
movq $0x0000010000000000, %rcx
rep bsrq %rcx, %rsi              # rsi = 23

# ----- Memory operand & final flag check (ZF = 1, CF = 0 when the LSB is set) -----
movq $0x0000800000000001, %rax
pushq %rax
rep bsfq (%rsp), %r13            # r13 = 0
popq %rax
