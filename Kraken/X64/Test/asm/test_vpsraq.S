# Test: vpsraq shifts each quadword right arithmetic, and a count above 63 fills it with its sign bit
# Requires: avx512f

subq $0x100, %rsp
movq $0x0123456789abcdef, %rax
movq $0xfedcba9876543210, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq $0x8000000000000000, %rcx
movq %rcx, 16(%rsp)
movq $0x7fffffffffffffff, %rcx
movq %rcx, 24(%rsp)
movq $70, %rcx
movq %rcx, 32(%rsp)
movq $0, %rcx
movq %rcx, 40(%rsp)

vmovdqu 0(%rsp), %ymm0
vpsraq $3, %ymm0, %ymm1
vpsraq $63, %ymm0, %ymm2
vpsraq $64, %ymm0, %ymm3
vpsraq 32(%rsp), %ymm0, %ymm4
vpsraq $5, %xmm0, %xmm5
vpsraq $1, %zmm0, %zmm6

addq $0x100, %rsp
