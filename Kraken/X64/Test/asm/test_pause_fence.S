# pause and the fences change no register, flag or memory.
std
movq $7, %rax
movq $-1, -8(%rsp)
subq $2, %rax

pause
lfence
sfence
mfence
movq -8(%rsp), %rbx
