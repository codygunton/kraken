# Test: vpacksswb, vpackssdw, vpackuswb and vpackusdw narrow with saturation, within each 16-byte block

subq $0x60, %rsp
movq $0x80ff7f0001fe8000, %rax
movq %rax, 0(%rsp)
movq $0x0123456789abcdef, %rax
movq %rax, 8(%rsp)
movq $0x7fff8000ffff0001, %rax
movq %rax, 16(%rsp)
movq $0x800000007fffffff, %rax
movq %rax, 24(%rsp)
movq $0xfedcba9876543210, %rax
movq %rax, 32(%rsp)
movq $0x00ff00ff0f0f0f0f, %rax
movq %rax, 40(%rsp)
movq $0xffffffff00000001, %rax
movq %rax, 48(%rsp)
movq $0x8000000000000000, %rax
movq %rax, 56(%rsp)
vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1

vpacksswb %ymm1, %ymm0, %ymm2
vpackssdw %ymm1, %ymm0, %ymm3
vpackuswb %ymm1, %ymm0, %ymm4
vpackusdw %ymm1, %ymm0, %ymm5
vpacksswb %xmm0, %xmm1, %xmm6
vpackusdw 9(%rsp), %xmm1, %xmm7
vpackssdw 32(%rsp), %ymm0, %ymm8

addq $0x60, %rsp
