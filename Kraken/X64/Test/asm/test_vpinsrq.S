# Test: vpinsrq replaces the qword that bit 0 of the immediate picks with a GPR or memory, clearing bits 128 and up

# The stack is filled with 0xff, so this load sets every bit of ymm1.
subq $0x40, %rsp
vmovdqu (%rsp), %ymm1
movq $0x0706050403020100, %rax
movq %rax, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rax
movq %rax, 8(%rsp)
vmovdqu 0(%rsp), %xmm0
movq $0x8786858483828180, %rax
movq %rax, 24(%rsp)

vpinsrq $0, %rax, %xmm0, %xmm2
vpinsrq $1, %rax, %xmm0, %xmm3
vpinsrq $3, 25(%rsp), %xmm0, %xmm4
vpinsrq $1, %rax, %xmm1, %xmm1

addq $0x40, %rsp
