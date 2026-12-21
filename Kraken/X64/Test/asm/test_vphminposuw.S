# Test: vphminposuw gives the least unsigned word and its least index, zeroing the bits above

subq $0x40, %rsp
movq $0x0003000900030005, %rax
movq %rax, 0(%rsp)
movq $0x0004ffff00080007, %rax
movq %rax, 8(%rsp)
movq $0x8000800080008000, %rax
movq %rax, 16(%rsp)
movq %rax, 24(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 32(%rsp)
movq %rax, 40(%rsp)
movq %rax, 48(%rsp)
movq %rax, 56(%rsp)

vmovdqu 0(%rsp), %xmm0
vmovdqu 32(%rsp), %ymm1
vmovdqu 32(%rsp), %ymm2
vmovdqu 32(%rsp), %ymm3
vphminposuw %xmm0, %xmm1
vphminposuw 16(%rsp), %xmm2
vphminposuw 33(%rsp), %xmm3

addq $0x40, %rsp
