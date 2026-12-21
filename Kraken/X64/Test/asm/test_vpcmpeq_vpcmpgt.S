# Test: vpcmpeq{b,w,d,q} and the signed vpcmpgt{b,w,d,q} set each lane to all ones or zero, at 128
# and 256 bits (reg and unaligned mem)

subq $0x60, %rsp
movq $0x0123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0x80ff7f0001fe8000, %rax
movq %rax, 8(%rsp)
movq $0x8000000000000000, %rax
movq %rax, 16(%rsp)
movq $0x7fffffffffffffff, %rax
movq %rax, 24(%rsp)
movq $0x0123456789abcdee, %rax
movq %rax, 32(%rsp)
movq $0x7fff80000100fe80, %rax
movq %rax, 40(%rsp)
movq $0x8000000000000000, %rax
movq %rax, 48(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 56(%rsp)
vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1

vpcmpeqb %ymm1, %ymm0, %ymm2
vpcmpeqw %xmm1, %xmm0, %xmm3
vpcmpeqd 33(%rsp), %ymm0, %ymm4
vpcmpeqq %ymm1, %ymm0, %ymm5
vpcmpgtb %ymm1, %ymm0, %ymm6
vpcmpgtw %ymm0, %ymm1, %ymm7
vpcmpgtd %xmm1, %xmm0, %xmm8
vpcmpgtq %ymm1, %ymm0, %ymm9
vpcmpgtq 32(%rsp), %ymm0, %ymm10
vpcmpgtq %ymm0, %ymm1, %ymm11

addq $0x60, %rsp
