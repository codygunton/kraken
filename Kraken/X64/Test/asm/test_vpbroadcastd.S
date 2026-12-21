# Test: vpbroadcastd copies the low doubleword of an xmm register or of memory to every lane, zeroing the bits above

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

vpbroadcastd %xmm0, %xmm1
vpbroadcastd %xmm0, %ymm2
vpbroadcastd 3(%rsp), %xmm3
vpbroadcastd 5(%rsp), %ymm4

addq $0x40, %rsp
