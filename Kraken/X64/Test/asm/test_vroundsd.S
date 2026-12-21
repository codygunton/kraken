# Test: vroundsd rounds the low double of the second source to an integer by the immediate's mode, copying the high double of the first source and zeroing the bits above

subq $0x80, %rsp
movq $0x4004000000000000, %rax  # 2.5
movq %rax, 0(%rsp)
movq $0xdeadbeefcafebabe, %rax  # upper lane sentinel
movq %rax, 8(%rsp)
movq $0xc004000000000000, %rax  # -2.5
movq %rax, 16(%rsp)
movq $0xbfd0000000000000, %rax  # -0.25
movq %rax, 24(%rsp)
movq $0x7ff0000000000001, %rax  # SNaN
movq %rax, 32(%rsp)
movq $0x4330000000000001, %rax  # 2^52 + 1, already integral
movq %rax, 40(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 48(%rsp)
movq %rax, 56(%rsp)
movq %rax, 64(%rsp)
movq %rax, 72(%rsp)

vmovdqu 0(%rsp), %xmm0
vmovdqu 48(%rsp), %ymm1
vmovdqu 48(%rsp), %ymm2
vmovdqu 48(%rsp), %ymm3
vmovdqu 48(%rsp), %ymm4
vroundsd $0, %xmm0, %xmm0, %xmm1
vroundsd $1, 16(%rsp), %xmm0, %xmm2
vroundsd $2, 16(%rsp), %xmm0, %xmm3
vroundsd $3, 16(%rsp), %xmm0, %xmm4
vroundsd $4, 16(%rsp), %xmm0, %xmm5
vroundsd $10, 24(%rsp), %xmm0, %xmm6
vroundsd $9, 32(%rsp), %xmm0, %xmm7
vroundsd $0, 40(%rsp), %xmm0, %xmm8
vroundsd $13, 0(%rsp), %xmm0, %xmm9

addq $0x80, %rsp
