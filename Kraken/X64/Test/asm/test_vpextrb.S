# Test: vpextrb moves the byte that the low four bits of the immediate pick to a GPR, zero-extended, or to memory

subq $0x40, %rsp
movq $0x0706050403020100, %rax
movq %rax, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rax
movq %rax, 8(%rsp)
vmovdqu 0(%rsp), %xmm0
movq $-1, %rax
movq $-1, %rbx
movq $-1, %rcx

vpextrb $0, %xmm0, %eax
vpextrb $13, %xmm0, %ebx
vpextrb $0x1f, %xmm0, %ecx
vpextrb $5, %xmm0, 17(%rsp)
movq 16(%rsp), %rdx

addq $0x40, %rsp
