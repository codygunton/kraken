# Test: vpextrd moves the dword that the low two bits of the immediate pick to a GPR, zero-extended, or to memory

subq $0x40, %rsp
movq $0x0706050403020100, %rax
movq %rax, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rax
movq %rax, 8(%rsp)
vmovdqu 0(%rsp), %xmm0
movq $-1, %rax
movq $-1, %rbx
movq $-1, %rcx

vpextrd $0, %xmm0, %eax
vpextrd $2, %xmm0, %r10d
vpextrd $7, %xmm0, %ecx
vpextrd $1, %xmm0, 17(%rsp)
movq 16(%rsp), %rdx

addq $0x40, %rsp
