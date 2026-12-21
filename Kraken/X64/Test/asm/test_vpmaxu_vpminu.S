# Test: vpmaxu{b,w,d} and vpminu{b,w,d} pick unsigned maxima and minima, at 128 and 256 bits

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

vpmaxub %ymm1, %ymm0, %ymm2
vpminub %ymm1, %ymm0, %ymm3
vpmaxuw %xmm1, %xmm0, %xmm4
vpminuw 5(%rsp), %ymm0, %ymm5
vpmaxud %ymm1, %ymm0, %ymm6
vpminud %ymm1, %ymm0, %ymm7
vpmaxud 1(%rsp), %xmm1, %xmm8

addq $0x60, %rsp
