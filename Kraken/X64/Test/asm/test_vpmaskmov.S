# Test: vpmaskmovd and vpmaskmovq load and store only the lanes whose mask lane has its top bit set;
# a load gives zero in the other lanes, and a store leaves their memory unchanged (128 and 256 bits)

subq $0x80, %rsp
movq $0x0123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movq $0x00ff00ff0f0f0f0f, %rax
movq %rax, 16(%rsp)
movq $0x1122334455667788, %rax
movq %rax, 24(%rsp)
movq $0x8000000000000000, %rax
movq %rax, 32(%rsp)
movq $0x7fffffffffffffff, %rax
movq %rax, 40(%rsp)
movq $0x80000000ffffffff, %rax
movq %rax, 48(%rsp)
movq $0x000000017fffffff, %rax
movq %rax, 56(%rsp)

vmovdqu 32(%rsp), %ymm5
vmovdqu 32(%rsp), %ymm9
vmovdqu 0(%rsp), %ymm10
vmovdqu 32(%rsp), %ymm11
movq %rsp, %r10
movq $1, %r14
movq $64, %rdx

vpmaskmovq (%r10,%r14,1), %ymm5, %ymm5
vpmaskmovd (%r10), %ymm9, %ymm6
vpmaskmovq 8(%rsp), %xmm11, %xmm7
vpmaskmovd 3(%rsp), %xmm9, %xmm8

movq %rsp, %r14
vpmaskmovd %ymm10, %ymm9, (%r14,%rdx,1)
vpmaskmovq %xmm10, %xmm11, 96(%rsp)
vpmaskmovq %ymm10, %ymm11, 104(%rsp)
vmovdqu 64(%rsp), %ymm12
vmovdqu 96(%rsp), %ymm13

addq $0x80, %rsp
