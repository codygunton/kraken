# Test: legacy SSE pmovmskb, movmskps and movmskpd gather the top bit of each lane into a 32-bit
# register, zeroing the rest of it

subq $0x40, %rsp
movq $0x80ff7f0001fe8000, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movdqu 0(%rsp), %xmm0
movq $-1, %rax
movq $-1, %rcx
movq $-1, %rdx

pmovmskb %xmm0, %eax
movmskps %xmm0, %ecx
movmskpd %xmm0, %edx

addq $0x40, %rsp
