# Test: vpermpd picks each qword of its result from the four qwords of its source by two bits of the immediate

subq $0x40, %rsp
movq $0x0706050403020100, %rax
movq %rax, 0(%rsp)
movq $0x0f0e0d0c0b0a0908, %rax
movq %rax, 8(%rsp)
movq $0x1716151413121110, %rax
movq %rax, 16(%rsp)
movq $0x1f1e1d1c1b1a1918, %rax
movq %rax, 24(%rsp)
movq $0xffffffffffffffff, %rax
movq %rax, 32(%rsp)

vmovdqu 0(%rsp), %ymm0
vpermpd $0x1b, %ymm0, %ymm1
vpermpd $0x4e, %ymm0, %ymm2
vpermpd $0xd8, %ymm0, %ymm3
vpermpd $0x00, %ymm0, %ymm4
vpermpd $0xff, %ymm0, %ymm5
vpermpd $0x93, 1(%rsp), %ymm6
vmovdqu %ymm0, %ymm7
vpermpd $0x39, %ymm7, %ymm7

addq $0x40, %rsp
