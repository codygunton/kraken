# Test: vpmovzx and vpmovsx widen the low lanes of the source with zero or sign extension, at 128 and
# 256 bits (reg and unaligned mem)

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

vpmovzxbw %xmm0, %ymm2
vpmovzxbw %xmm0, %xmm3
vpmovsxbw %xmm0, %ymm4
vpmovzxbd %xmm0, %ymm5
vpmovsxbd 1(%rsp), %ymm6
vpmovzxbq 3(%rsp), %ymm7
vpmovsxbq %xmm0, %xmm8
vpmovzxwd %xmm1, %ymm9
vpmovsxwd 17(%rsp), %xmm10
vpmovzxwq %xmm0, %ymm11
vpmovsxwq 2(%rsp), %ymm12
vpmovzxdq 20(%rsp), %ymm13
vpmovsxdq %xmm0, %ymm14
vpmovsxdq 24(%rsp), %xmm15

addq $0x60, %rsp
