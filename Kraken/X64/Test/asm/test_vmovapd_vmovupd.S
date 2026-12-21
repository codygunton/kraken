# Test: vmovapd and vmovupd move like vmovdqa and vmovdqu, at 128 and 256 bits

subq $0x80, %rsp
movq $0x0123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movq $0x00ff00ff0f0f0f0f, %rax
movq %rax, 16(%rsp)
movq $0x1122334455667788, %rax
movq %rax, 24(%rsp)
vmovdqu 0(%rsp), %ymm0

vmovapd %xmm0, 32(%rsp)
vmovapd %ymm0, 64(%rsp)
vmovupd %xmm0, 41(%rsp)
movq %rsp, %rax
movq $3, %rdx
vmovupd %xmm0, (%rax,%rdx,1)
vmovupd 1(%rsp), %ymm1
vmovapd 32(%rsp), %xmm2
vmovapd 64(%rsp), %ymm3
vmovupd 40(%rsp), %ymm4
vmovapd %ymm0, %ymm5
vmovupd %xmm0, %xmm6

addq $0x80, %rsp
