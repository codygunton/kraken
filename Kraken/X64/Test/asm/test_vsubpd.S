# Test: vsubpd subtracts packed doubles, propagating and quieting NaNs, and a VEX.128 form zeroes the bits above

subq $0x80, %rsp
movq $0x3ff8000000000000, %rax  # 1.5
movq %rax, 0(%rsp)
movq $0x7ff0000000000011, %rax  # SNaN
movq %rax, 8(%rsp)
movq $0x7ff0000000000000, %rax  # +inf
movq %rax, 16(%rsp)
movq $0xc010000000000000, %rax  # -4.0
movq %rax, 24(%rsp)
movq $0x4002000000000000, %rax  # 2.25
movq %rax, 32(%rsp)
movq $0x3ff0000000000000, %rax  # 1.0
movq %rax, 40(%rsp)
movq $0x7ff0000000000000, %rax  # +inf
movq %rax, 48(%rsp)
movq $0x7ff8000000000022, %rax  # QNaN
movq %rax, 56(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vsubpd %ymm1, %ymm0, %ymm2
vsubpd 33(%rsp), %ymm0, %ymm3
vmovdqu %ymm0, %ymm4
vsubpd %xmm1, %xmm0, %xmm4

addq $0x80, %rsp
