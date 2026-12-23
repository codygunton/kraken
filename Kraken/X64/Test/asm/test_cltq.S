# Test: cbtw, cwtl, and cltq sign-extend the low half of ax, eax, and rax into it; cwtl zeroes the upper half of rax

movabsq $0x1234567880000000, %rax
cltq
movq %rax, %rbx
movabsq $0x123456787fffffff, %rax
cltq
movq %rax, %rcx
movabsq $0xaaaaaaaa12348001, %rax
cwtl
movq %rax, %rdx
movabsq $0xaaaaaaaabbbbcc7f, %rax
cbtw
movq %rax, %rsi
movabsq $0xaaaaaaaabbbb0080, %rax
cbtw
