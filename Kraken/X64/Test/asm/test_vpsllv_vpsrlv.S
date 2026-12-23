# Test: vpsllv and vpsrlv shift each lane by the same lane of the counts, giving zero for a count
# beyond the lane width, at 128 and 256 bits (reg and unaligned mem counts)

subq $0x60, %rsp
movq $0x8123456789abcdef, %rax
movq %rax, 0(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 8(%rsp)
movq $0x00ff00ff0f0f0f0f, %rax
movq %rax, 16(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 24(%rsp)
movq $0, %rax
movq %rax, 32(%rsp)
movq $63, %rax
movq %rax, 40(%rsp)
movq $64, %rax
movq %rax, 48(%rsp)
movq $0x0000000500000001, %rax
movq %rax, 56(%rsp)
movq $0x000000200000001f, %rax
movq %rax, 64(%rsp)
movq $0xffffffff00000000, %rax
movq %rax, 72(%rsp)
movq $0x0000004000000003, %rax
movq %rax, 80(%rsp)
movq $0x0000000c00000010, %rax
movq %rax, 88(%rsp)

vmovdqu 0(%rsp), %ymm1
vmovdqu 32(%rsp), %ymm0
vmovdqu 1(%rsp), %ymm2
vmovdqu 56(%rsp), %xmm3
vmovdqu 56(%rsp), %ymm5

vpsrlvq %ymm0, %ymm1, %ymm1
vpsllvq %xmm3, %xmm2, %xmm4
vpsllvq %ymm0, %ymm2, %ymm6
vpsrlvq 40(%rsp), %ymm2, %ymm7
vpsllvd %ymm5, %ymm2, %ymm8
vpsrlvd %ymm5, %ymm2, %ymm9
vpsllvd 57(%rsp), %xmm2, %xmm10
vpsrlvd %xmm3, %xmm2, %xmm11

addq $0x60, %rsp
