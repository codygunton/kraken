# Test: vblendvpd takes each quadword from the second source where the top bit of the mask's is set, zeroing the bits above

subq $0x60, %rsp
movq $0x1716151413121110, %rax
movq %rax, 0(%rsp)
movq $0x9f1e1d1c8b1a1918, %rax
movq %rax, 8(%rsp)
movq $0x2726252423222120, %rax
movq %rax, 16(%rsp)
movq $0xaf2e2d2c2b2a2928, %rax
movq %rax, 24(%rsp)
movq $0x8786858483828180, %rax
movq %rax, 32(%rsp)
movq $0x0f8e8d8cfb8a8988, %rax
movq %rax, 40(%rsp)
movq $0x9796959413929190, %rax
movq %rax, 48(%rsp)
movq $0x1f9e9d9c9b9a9998, %rax
movq %rax, 56(%rsp)
movq $0xc7c6c5c4c3c2c1c0, %rax
movq %rax, 64(%rsp)
movq $0xcfcecdcccbcac9c8, %rax
movq %rax, 72(%rsp)
movq $0xd7d6d5d4d3d2d1d0, %rax
movq %rax, 80(%rsp)
movq $0xdfdedddcdbdad9d8, %rax
movq %rax, 88(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 64(%rsp), %ymm15
vblendvpd %ymm1, %ymm15, %ymm0, %ymm2
vblendvpd %ymm0, 33(%rsp), %ymm1, %ymm3
vmovdqu %ymm15, %ymm4
vblendvpd %xmm0, %xmm1, %xmm15, %xmm4
vblendvps %ymm1, %ymm15, %ymm0, %ymm5

addq $0x60, %rsp
