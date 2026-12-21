# Test: vpermpd on zmm registers permutes the qwords of each 256-bit half by the same immediate
# Requires: avx512f

subq $0x80, %rsp
movq $0x0706050403020100, %rax
movq %rax, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rax
movq %rax, 8(%rsp)
movq $0x1716151413121110, %rax
movq %rax, 16(%rsp)
movq $0x1f1e1d1c1b1a1918, %rax
movq %rax, 24(%rsp)
movq $0x2726252423222120, %rax
movq %rax, 32(%rsp)
movq $0x2f2e2d2c2b2a2928, %rax
movq %rax, 40(%rsp)
movq $0x3736353433323130, %rax
movq %rax, 48(%rsp)
movq $0x3f3e3d3c3b3a3938, %rax
movq %rax, 56(%rsp)

vmovdqu32 0(%rsp), %zmm0
vpermpd $0x1b, %zmm0, %zmm1
vpermpd $0x4e, 0(%rsp), %zmm2

addq $0x80, %rsp
