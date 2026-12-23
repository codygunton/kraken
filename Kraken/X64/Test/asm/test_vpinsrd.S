# Test: vpinsrd replaces the dword that the low two bits of the immediate pick with a GPR or memory, clearing bits 128 and up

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

vpinsrd $0, %eax, %xmm0, %xmm2
vpinsrd $2, %eax, %xmm0, %xmm3
vpinsrd $7, 25(%rsp), %xmm0, %xmm4
vpinsrd $1, %eax, %xmm1, %xmm1

addq $0x40, %rsp
