# Test: vmovlps stores the low 64 bits of an xmm register

subq $0x40, %rsp
movq $0x0123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
vmovdqu 0(%rsp), %xmm0
movq %rsp, %r14
movq $8, %r15

vmovlps %xmm0, 1(%r14,%r15)
vmovlps %xmm0, 21(%rsp)
vmovdqu 0(%rsp), %ymm1
vmovdqu 16(%rsp), %ymm2

addq $0x40, %rsp
