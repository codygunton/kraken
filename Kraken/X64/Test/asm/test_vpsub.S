# Test: vpsub{b,w,d,q} subtract lanes with wrap-around, at 128 and 256 bits (reg and unaligned mem)

subq $0x60, %rsp
movq $0x80ff7f0001fe8000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movq $0x7fff8000ffff0001, %rax
movq %rax, 16(%rsp)
movq $0x800000007fffffff, %rax
movq %rax, 24(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 32(%rsp)
movq $0x00ff00ff0f0f0f0f, %rax
movq %rax, 40(%rsp)
movq $0xffffffff00000001, %rax
movq %rax, 48(%rsp)
movq $0x8000000000000000, %rax
movq %rax, 56(%rsp)
vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1

vpsubb %ymm1, %ymm0, %ymm2
vpsubw %xmm1, %xmm0, %xmm3
vpsubd 3(%rsp), %ymm0, %ymm4
vpsubq %ymm1, %ymm0, %ymm5
vpsubq %ymm0, %ymm1, %ymm6
vpsubq 32(%rsp), %xmm0, %xmm7

addq $0x60, %rsp
