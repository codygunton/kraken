# Test: vcvttsd2si{l,q} truncates toward zero, zero-extends a 32-bit result, and gives the integer indefinite out of range or for a NaN

subq $0x100, %rsp
movq $0xc00e000000000000, %rax  # -3.75 -> -3
movq %rax, 48(%rsp)
movq $0x41dfffffffc00000, %rax  # 2^31 - 1 (exact i32 max)
movq %rax, 56(%rsp)
movq $0x41e0000000000000, %rax  # 2^31 (i32 overflow -> 0x80000000)
movq %rax, 64(%rsp)
movq $0xc3e0000000000000, %rax  # -2^63 (exact i64 min)
movq %rax, 72(%rsp)
movq $0x43dfffffffffffff, %rax  # 2^63 - 1024 (max representable < 2^63)
movq %rax, 80(%rsp)
movq $0x43e0000000000000, %rax  # 2^63 (i64 overflow -> intMin)
movq %rax, 88(%rsp)
movq $0x7ff8000000000001, %rax  # QNaN -> intMin
movq %rax, 96(%rsp)
movq $0x8000000000000000, %rax  # -0.0 -> 0
movq %rax, 104(%rsp)

movq $0xffffffffffffffff, %r8
vmovq 48(%rsp), %xmm6
vcvttsd2si %xmm6, %r8d
movq $0xffffffffffffffff, %r9
vcvttsd2sil 56(%rsp), %r9d
movq $0xffffffffffffffff, %r10
vcvttsd2sil 64(%rsp), %r10d
vcvttsd2siq 72(%rsp), %r11
vcvttsd2siq 80(%rsp), %r12
vcvttsd2siq 88(%rsp), %r13
vcvttsd2siq 96(%rsp), %r14
vmovq 104(%rsp), %xmm7
vcvttsd2si %xmm7, %r15
vcvttsd2si %xmm6, %rax

addq $0x100, %rsp
