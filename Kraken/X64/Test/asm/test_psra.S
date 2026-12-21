# Test: psraw/psrad shift each lane of the destination right arithmetic by an immediate or an xmm count, keeping the bits above

subq $0x100, %rsp
movq $0x0123456789abcdef, %rax
movq $0xfedcba9876543210, %rbx
movq %rax, 0(%rsp)
movq %rbx, 8(%rsp)
movq $0x00000001ffffffff, %rcx
movq %rcx, 16(%rsp)
movq $0x7fffffff80000000, %rcx
movq %rcx, 24(%rsp)
movq %rbx, 32(%rsp)
movq %rax, 40(%rsp)
movq $0x8000000080000000, %rcx
movq %rcx, 48(%rsp)
movq $0x0000000100000003, %rcx
movq %rcx, 56(%rsp)
movq $5, %rcx
movq %rcx, 64(%rsp)
movq $-1, %rcx
movq %rcx, 72(%rsp)
movq $0x100, %rcx
movq %rcx, 80(%rsp)
movq $0, %rcx
movq %rcx, 88(%rsp)

vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm15
vmovdqu 64(%rsp), %xmm10
vmovdqu 80(%rsp), %xmm11
vmovdqu %ymm15, %ymm1
psrad $3, %xmm1
vmovdqu %ymm15, %ymm2
psrad $40, %xmm2
vmovdqu %ymm15, %ymm3
psraw %xmm10, %xmm3
vmovdqu %ymm15, %ymm4
psraw 64(%rsp), %xmm4
vmovdqu %ymm15, %ymm5
psrad %xmm11, %xmm5

addq $0x100, %rsp
