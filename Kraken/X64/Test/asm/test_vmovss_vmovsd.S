# Test: vmovss and vmovsd zero the rest of the register on a load, store the low scalar, and between
# registers take the low scalar from the first source and the rest from the second

subq $0x40, %rsp
movq $0x0123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movq $0x00ff00ff0f0f0f0f, %rax
movq %rax, 16(%rsp)
movq $0x1122334455667788, %rax
movq %rax, 24(%rsp)
vmovdqu 0(%rsp), %ymm0
vmovdqu 8(%rsp), %ymm1
vmovdqu 0(%rsp), %ymm2
vmovdqu 0(%rsp), %ymm3

vmovss 1(%rsp), %xmm2
vmovsd 3(%rsp), %xmm3
vmovsd %xmm0, 33(%rsp)
vmovss %xmm1, 45(%rsp)
vmovsd %xmm1, %xmm0, %xmm4
vmovss %xmm0, %xmm1, %xmm5
vmovdqu 0(%rsp), %ymm6
vmovss %xmm6, %xmm6, %xmm6
vmovdqu 32(%rsp), %ymm7

addq $0x40, %rsp
