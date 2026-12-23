# Test: vbroadcastsd copies the low quadword of an xmm register or of memory to every lane, zeroing the bits above

subq $0x40, %rsp
movq $0x8786858483828180, %rax
movq %rax, 0(%rsp)
movq $0x8f8e8d8c8b8a8988, %rax
movq %rax, 8(%rsp)
movq $-1, %rax
movq %rax, 16(%rsp)
movq %rax, 24(%rsp)
movq %rax, 32(%rsp)
movq %rax, 40(%rsp)

vmovdqu 0(%rsp), %xmm0
vmovdqu 16(%rsp), %ymm1
vmovdqu 16(%rsp), %ymm2
vmovdqu 16(%rsp), %ymm3
vmovdqu 16(%rsp), %ymm4

vbroadcastsd %xmm0, %ymm1
vbroadcastsd 3(%rsp), %ymm2

addq $0x40, %rsp
