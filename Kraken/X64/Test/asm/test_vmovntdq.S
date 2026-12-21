# Test: vmovntdq stores like vmovdqa, at 128 and 256 bits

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
vmovdqu 8(%rsp), %xmm1
movq %rsp, %r11

vmovntdq %ymm0, (%r11)
vmovntdq %xmm1, 32(%r11)
vmovdqu 0(%rsp), %ymm2
vmovdqu 32(%rsp), %ymm3

addq $0x40, %rsp
