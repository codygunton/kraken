# Test: vptest sets ZF when the AND of its operands is zero and CF when the AND of the source with the
# complement of the destination is, and clears the other flags (128 and 256 bits)

subq $0x40, %rsp
movq $0x00ff00ff00ff00ff, %rax
movq %rax, 0(%rsp)
movq %rax, 8(%rsp)
movq %rax, 16(%rsp)
movq %rax, 24(%rsp)
movq $0xff00ff00ff00ff00, %rax
movq %rax, 32(%rsp)
movq %rax, 40(%rsp)
movq %rax, 48(%rsp)
movq %rax, 56(%rsp)
vmovdqu 0(%rsp), %ymm0
vmovdqu 32(%rsp), %ymm1
movq $-1, %rax
addq $1, %rax

vptest %ymm1, %ymm0
setz %al
setc %bl
sets %cl
seto %dl
vptest %ymm0, %ymm0
setz %sil
setc %dil
vptest %xmm1, %xmm0
setz %r8b
vptest 1(%rsp), %ymm0
setz %r9b
setc %r10b
vptest %ymm0, %ymm1

leaq 0x40(%rsp), %rsp
