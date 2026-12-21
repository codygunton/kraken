# Test: vtestps and vtestpd set ZF when the AND of the sign bits of the operands' lanes is zero and CF
# when that of the source with the complement of the destination is, and clear the other flags

subq $0x40, %rsp
movq $0x7fffffff80000000, %rax
movq %rax, 0(%rsp)
movq %rax, 8(%rsp)
movq %rax, 16(%rsp)
movq %rax, 24(%rsp)
movq $0x800000007fffffff, %rax
movq %rax, 32(%rsp)
movq %rax, 40(%rsp)
movq %rax, 48(%rsp)
movq %rax, 56(%rsp)
vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
movq $-1, %rax
addq $1, %rax

vtestps %ymm1, %ymm0
setz %al
setc %bl
sets %cl
seto %dl
vtestps %ymm0, %ymm0
setz %sil
setc %dil
vtestpd %ymm1, %ymm0
setz %r8b
setc %r9b
vtestpd %xmm0, %xmm0
setz %r10b
vtestps 1(%rsp), %xmm1
setz %r11b
setc %r12b
vtestpd %ymm0, %ymm1

leaq 0x40(%rsp), %rsp
