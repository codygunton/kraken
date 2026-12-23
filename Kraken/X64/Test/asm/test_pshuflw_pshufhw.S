# Test: pshuflw and pshufhw shuffle the words of the low or high quadword of the source, keep the
# other quadword, and keep the bits of the ymm register above the xmm one

subq $0x40, %rsp
movq $0x0706050403020100, %rax
movq %rax, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rax
movq %rax, 8(%rsp)
movq $-1, %rax
movq %rax, 32(%rsp)
movq %rax, 40(%rsp)
movq %rax, 48(%rsp)
movq %rax, 56(%rsp)
movdqu 0(%rsp), %xmm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 32(%rsp), %ymm2

pshuflw $0x1b, %xmm0, %xmm1
pshufhw $0x1b, %xmm0, %xmm2
pshuflw $0x00, (%rsp), %xmm3
pshufhw $0xe4, (%rsp), %xmm4
pshufhw $0x72, %xmm0, %xmm5

addq $0x40, %rsp
