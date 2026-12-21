# lock-prefixed read-modify-writes of memory: registers, flags and memory as
# without lock.

# lock xadd: the source takes the old value, memory the sum.
movq $5, %r9
movq $-5, -8(%rsp)
leaq -16(%rsp), %r8
movq $8, %rax
lock xaddq %r9, (%r8,%rax,1)    # r9 = -5, mem = 0, ZF = 1, CF = 1
movq -8(%rsp), %rbx
movl $0x7fffffff, -16(%rsp)
movl $1, %esi
lock xaddl %esi, -16(%rsp)      # esi = 0x7fffffff, mem = 0x80000000, OF = 1
movl -16(%rsp), %ecx

# lock cmpxchg success: memory takes the source, rax keeps its value.
movq $-1, %rax
movl $-1, -24(%rsp)
movl $3, %ecx
leaq -24(%rsp), %r13
lock cmpxchgl %ecx, (%r13)      # mem = 3, ZF = 1
movl -24(%rsp), %edx

# lock cmpxchg failure: rax takes memory, memory is unchanged.
movq $6, %rax
movq $9, -32(%rsp)
movq $11, %r15
lock cmpxchgq %r15, -32(%rsp)   # rax = 9, mem = 9, ZF = 0
movq -32(%rsp), %rdi

# 8-bit failure: only al changes.
movq $-1, %rax
movb $0x40, -33(%rsp)
movb $1, %r14b
lock cmpxchgb %r14b, -33(%rsp)  # al = 0x40, upper bytes of rax stay
movb -33(%rsp), %r10b

# lock inc and dec keep CF.
leaq -48(%rsp), %r11
movq $-1, (%r11)
movl $0, %ecx
subl $1, %ecx                   # CF = 1
lock incq (%r11)                # mem = 0, ZF = 1, CF stays 1
movq (%r11), %r12
leaq -56(%rsp), %r12
movq $0, (%r12)
addl $0, %ecx                   # CF = 0
lock decq (%r12)                # mem = -1, SF = 1, CF stays 0
movq (%r12), %rsi
leaq -65(%rsp), %rbx
movl $0x7fffffff, 1(%rbx)
lock incl 1(%rbx)               # mem = 0x80000000, OF = 1
movl 1(%rbx), %r8d
movl $0x80000000, 1(%rbx)
movq %rbx, %r12
lock decl 1(%r12)               # mem = 0x7fffffff, OF = 1
movl 1(%r12), %r9d
