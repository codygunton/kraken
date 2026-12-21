# Test: vpsrad shifts each dword right arithmetic by an immediate, and a count above 31 fills it with its sign bit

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
vpsrad $3, %ymm0, %ymm1
vpsrad $10, 32(%rsp), %ymm2
vpsrad $31, %ymm0, %ymm3
vpsrad $32, %ymm0, %ymm4
vpsrad $200, %ymm0, %ymm5
vpsrad $0, %ymm0, %ymm6
vmovdqu %ymm15, %ymm7
vpsrad $7, %xmm0, %xmm7

addq $0x100, %rsp
