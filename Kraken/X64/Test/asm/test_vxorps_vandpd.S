# Test: vxorps, vxorpd, vandps and vandpd are bitwise, at 128 and 256 bits (reg and unaligned mem)

subq $0x40, %rsp
movq $0x0123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movq $0x00ff00ff0f0f0f0f, %rax
movq %rax, 16(%rsp)
movq $0x7ff8000000000001, %rax
movq %rax, 24(%rsp)
movq $0xffc00000ff800000, %rax
movq %rax, 32(%rsp)
vmovdqu 0(%rsp), %ymm0
vmovdqu 8(%rsp), %ymm1

vxorps %xmm0, %xmm0, %xmm2
vxorps %ymm1, %ymm0, %ymm3
vxorpd %ymm1, %ymm0, %ymm4
vxorpd 3(%rsp), %xmm1, %xmm5
vandpd 5(%rsp), %xmm0, %xmm6
vandpd %ymm1, %ymm0, %ymm7
vandps %xmm1, %xmm0, %xmm8
vmovdqu %ymm0, %ymm9
vandpd 1(%rsp), %xmm9, %xmm9

addq $0x40, %rsp
