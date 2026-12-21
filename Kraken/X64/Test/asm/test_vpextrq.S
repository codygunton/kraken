# Test: vpextrq moves the qword that bit 0 of the immediate picks to a GPR or to memory

subq $0x40, %rsp
movq $0x0706050403020100, %rax
movq %rax, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rax
movq %rax, 8(%rsp)
vmovdqu 0(%rsp), %xmm0
movq $-1, %rax
movq $-1, %rbx
movq $-1, %rcx

vpextrq $0, %xmm0, %rax
vpextrq $1, %xmm0, %r10
vpextrq $3, %xmm0, %rcx
vpextrq $1, %xmm0, 17(%rsp)
movq 17(%rsp), %rdx

addq $0x40, %rsp
