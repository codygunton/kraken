# Test ud2, which raises an invalid-opcode exception; the test jumps over it

movq $1, %rax
jmp skip
ud2
skip:
movq $2, %rbx
