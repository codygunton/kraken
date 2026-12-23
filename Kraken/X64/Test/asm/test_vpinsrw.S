# Test: vpinsrw replaces the word that the low three bits of the immediate pick with the low word of a GPR or a word of memory, clearing bits 128 and up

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

vpinsrw $0, %eax, %xmm0, %xmm2
vpinsrw $6, %eax, %xmm0, %xmm3
vpinsrw $0xf, 25(%rsp), %xmm0, %xmm4
vpinsrw $3, %eax, %xmm1, %xmm1

addq $0x40, %rsp
