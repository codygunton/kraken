# Test: vpmovmskb, vmovmskps and vmovmskpd gather the top bit of each lane into a 32-bit register,
# zeroing the rest of it

subq $0x40, %rsp
movq $0x80ff7f0001fe8000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 16(%rsp)
movq $0x8000000000000000, %rax
movq %rax, 24(%rsp)
vmovdqu 0(%rsp), %ymm0
movq $-1, %rax
movq $-1, %rcx
movq $-1, %rdx

vpmovmskb %ymm0, %eax
vpmovmskb %xmm0, %ecx
vmovmskps %ymm0, %edx
vmovmskps %xmm0, %esi
vmovmskpd %ymm0, %edi
vmovmskpd %xmm0, %r8d

addq $0x40, %rsp
