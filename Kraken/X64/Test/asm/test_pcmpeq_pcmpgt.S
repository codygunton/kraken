# Test: legacy SSE pcmpeq{b,w,d,q} and pcmpgt{b,w,d,q} set each lane to all ones where the comparison
# holds and to zero elsewhere, and keep the bits of the ymm register above the xmm one

subq $0x40, %rsp
movq $0x80ff7f0001fe8000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movq $0x7fff800001fe8000, %rax
movq %rax, 16(%rsp)
movq $0x0123456789abcd00, %rax
movq %rax, 24(%rsp)
movq $-1, %rax
movq %rax, 32(%rsp)
movq %rax, 40(%rsp)
movq %rax, 48(%rsp)
movq %rax, 56(%rsp)
vmovdqu 0(%rsp), %ymm0
vmovdqu 16(%rsp), %xmm1
vmovdqu 32(%rsp), %ymm8

vmovdqa %ymm8, %ymm2
movdqa %xmm0, %xmm2
pcmpeqb %xmm1, %xmm2
vmovdqa %ymm8, %ymm3
movdqa %xmm0, %xmm3
pcmpeqw (%rsp), %xmm3
movdqa %xmm0, %xmm4
pcmpeqd %xmm1, %xmm4
movdqa %xmm0, %xmm5
pcmpeqq %xmm0, %xmm5
vmovdqa %ymm8, %ymm6
movdqa %xmm0, %xmm6
pcmpgtb %xmm1, %xmm6
movdqa %xmm1, %xmm7
pcmpgtw %xmm0, %xmm7
movdqa %xmm0, %xmm9
pcmpgtd 16(%rsp), %xmm9
movdqa %xmm1, %xmm10
pcmpgtq %xmm0, %xmm10

addq $0x40, %rsp
