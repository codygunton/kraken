module

public import Kraken.X64.Semantics
import Kraken.X64.Parser

/-! The baseline example programs that the `Program.wp` examples prove (upstream #288 split
`Kraken/X64/Examples/Examples.lean`, where they lived, into feature-named modules). -/

@[expose] public section

open Kraken.X64.Parser

def p1 := ⸨prog| start: mov $1, %rax ⸩

def swap : Program := ⸨prog|
  xor %rbx, %rax
  xor %rax, %rbx
  xor %rbx, %rax⸩

def p2 : Program := ⸨prog|
start:
  mov $1, %rax
  xor %rax, %rax
  jnz start
  mov $2, %rax⸩

def p3 : Program := ⸨prog|
init:
  mov $2, %rdx
start:
  sub $0, %rbx
  jz _end
  mulx %rdx, %rdx, %rax
  sub $1, %rbx
  jmp start
_end:
  nop⸩

def p3_spec (s : MachineData) : Nat := 2^(2^s.regs.rbx.toNat)

def p4 := ⸨prog|start: mov $2, %rax
dec %rax⸩

def p5 := ⸨prog|start: mov $2, %rax
dec %rax
start2:
dec %rax⸩

def alu_mem_example := ⸨prog|
    movq $42, %rax
    movq %rax, 136(%rdx)
    movq $100, %rcx
    addq 136(%rdx), %rcx⸩
