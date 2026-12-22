module

/-
  Parser Tests - Extracted from Parser.lean
  Uses #guard_msgs to verify parser output against expected results.
-/

public import Lean
public meta import Lean
public import Kraken.X64.Parser
public meta import Kraken.X64.Parser
import Kraken.X64.PrintATT
meta import Kraken.X64.PrintATT

section Tests
open Lean Meta Kraken.X64.Parser
open Kraken.X64 (Operation)

open Instr Operand Reg Kraken

-- Test: Simple instruction
/--
info: ⸨prog|
  addq %rax, %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| addq %rax, %rbx ⸩

-- Test: Immediate operand
/--
info: ⸨prog|
  movq $42, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $42, %rax ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .mov (.Reg (.low .rax .W64)) (.imm 42) }]

/--
info: ⸨prog|
  movq $0, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $0, %rax ⸩

/--
info: ⸨prog|
  pushq $0⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pushq $0x0 ⸩

/--
info: ⸨prog|
  pushq $0⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pushq $0 ⸩

-- Test: unsuffixed push and pop take their width from a register, else 64 bits
/--
info: ⸨prog|
  pushw %ax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| push %ax ⸩

/--
info: ⸨prog|
  pushq $1⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| push $1 ⸩

/--
info: ⸨prog|
  pushq (%rax)⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| push (%rax) ⸩

/--
info: ⸨prog|
  popw %ax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pop %ax ⸩

/--
info: ⸨prog|
  popq (%rax)⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| pop (%rax) ⸩

-- Test: Memory operand with displacement
/--
info: ⸨prog|
  movq 8(%rsp), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 8(%rsp), %rax ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .mov (.Reg (.low .rax .W64)) (.mem .rsp .none 1 8) }]

-- Test: Memory operand with index and scale
/--
info: ⸨prog|
  movq (%rsi, %r15, 8), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq (%rsi, %r15, 8), %rax ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .mov (.Reg (.low .rax .W64)) (.mem .rsi (some .r15) 8 0) }]

-- Test: a leading 0 marks an octal number, as in GNU as
/--
info: ⸨prog|
  movq $27, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $033, %rax ⸩

/--
info: ⸨prog|
  movq -8(%rsi, %r15, 8), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq -010(%rsi, %r15, 010), %rax ⸩

-- Test: movsx/movzx with a memory source, movslq and movsxd
/--
info: ⸨prog|
  movsbw (%rax), %bx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsbw (%rax), %bx ⸩

/--
info: ⸨prog|
  movsbl (%rax), %ebx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsbl (%rax), %ebx ⸩

/--
info: ⸨prog|
  movslq (%rax), %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movslq (%rax), %rbx ⸩

/--
info: ⸨prog|
  movsx %eax, %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movslq %eax, %rbx ⸩

/--
info: ⸨prog|
  movslq (%rax), %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsxd (%rax), %rbx ⸩

/--
info: ⸨prog|
  movsx %eax, %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movsxd %eax, %rbx ⸩

/--
info: ⸨prog|
  movzbl (%rax), %ebx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movzbl (%rax), %ebx ⸩

-- Test: Labeled instruction
/--
info: ⸨prog|
  loop:
  addq $1, %rcx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| loop: addq $1, %rcx ⸩
-- Expected: [.Label "loop", .Instr { address_size := .W64, operation_size := .W64, operation := .add (.Reg (.low .rcx .W64)) (.imm 1) }]

-- Test: Conditional jump
/--
info: ⸨prog|
  jnz loop⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jnz loop ⸩
-- Expected: [.Instr { address_size := .W64, operation_size := .W64, operation := .jcc .nz "loop" }]

-- Symbol operands, as in GNU as: a bare symbol is a memory operand at that
-- absolute address (a load, not the address), `$sym` is the symbol's address
-- as an immediate, and `sym(%rip)` / `sym(%reg)` are memory operands with a
-- symbolic displacement.
/--
info: ⸨prog|
  movq sym, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym, %rax ⸩

/--
info: ⸨prog|
  movq $sym, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $sym, %rax ⸩

/--
info: ⸨prog|
  movq $sym+8, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $sym+8, %rax ⸩

-- A relocation modifier on a symbolic immediate is part of the label, as in a memory operand.
/--
info: ⸨prog|
  movq $x@TPOFF, %rax
  addq $x@TPOFF+8, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $x@TPOFF, %rax; addq $x@TPOFF+8, %rax ⸩

example : ⸨instr| movq $x@TPOFF, %rax ⸩ = ⸨instr| movq $❰.label "x@TPOFF"❱, %rax ⸩ := rfl
example : ⸨instr| subq $x@TPOFF-8, %rax ⸩ =
    ⸨instr| subq $❰.sub (.label "x@TPOFF") (.int64 8)❱, %rax ⸩ := rfl

/--
info: ⸨prog|
  movq sym(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym(%rip), %rax ⸩

/--
info: ⸨prog|
  movq sym+8(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym+8(%rip), %rax ⸩

/--
info: ⸨prog|
  movq sym(%rax), %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym(%rax), %rbx ⸩

/--
info: ⸨prog|
  movq sym-8(%rax, %rcx, 4), %rbx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq sym-8(%rax,%rcx,4), %rbx ⸩

/--
info: ⸨prog|
  addq %rax, sym⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| addq %rax, sym ⸩

/--
info: ⸨prog|
  movups sym(%rip), %xmm0⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movups sym(%rip), %xmm0 ⸩

-- Neighbouring forms: lea, branch targets, numeric
-- RIP-relative offsets.
/--
info: ⸨prog|
  lea sym(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq sym(%rip), %rax ⸩

/--
info: ⸨prog|
  lea sym(%rax), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq sym(%rax), %rax ⸩

/--
info: ⸨prog|
  jmp sym⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jmp sym ⸩

/--
info: ⸨prog|
  call sym⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| call sym ⸩

/--
info: ⸨prog|
  movq f@GOTPCREL(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq f@GOTPCREL(%rip), %rax ⸩

example : ⸨instr| movq f@GOTPCREL(%rip), %rax ⸩ = ⸨instr| movq ❰.label "f@GOTPCREL"❱(%rip), %rax ⸩ := rfl

/--
info: ⸨prog|
  call f@PLT⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| call f@PLT ⸩

-- TLS offsets (`x@DTPOFF`, the offset of `x` in its module's TLS block, and `x@TPOFF`, its offset from the
-- thread pointer) are labels too.
/--
info: ⸨prog|
  call __tls_get_addr@PLT
  lea x@DTPOFF(%r12), %rax
  cmpb $1, x@DTPOFF(%rax)
  movq $1, x@DTPOFF(%rax)
  movzbl x@DTPOFF+1(%rax), %eax
  decq x@DTPOFF(%rax)
  movq x@TPOFF(%rax), %rcx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  callq __tls_get_addr@PLT
  leaq x@DTPOFF(%r12), %rax
  cmpb $1, x@DTPOFF(%rax)
  movq $1, x@DTPOFF(%rax)
  movzbl x@DTPOFF+1(%rax), %eax
  decq x@DTPOFF(%rax)
  movq x@TPOFF(%rax), %rcx
⸩

example : ⸨instr| movzbl x@DTPOFF+1(%rax), %eax ⸩ =
    ⸨instr| movzbl ❰.add (.label "x@DTPOFF") (.int64 1)❱(%rax), %eax ⸩ := rfl

/--
info: ⸨prog|
  movq 8(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 8(%rip), %rax ⸩

-- Like a bare symbol, a bare number is a memory operand at that absolute
-- address (`as`: `mov 0x1,%rax`, `xor %rax,0x1`).
/--
info: ⸨prog|
  movq 1, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 1, %rax ⸩

/--
info: ⸨prog|
  xorq %rax, 1⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| xorq %rax, 1 ⸩

-- Test: Multi-line program
/--
info: ⸨prog|
  movq $0, %rax
  loop:
  addq $1, %rax
  cmpq $10, %rax
  jnz loop⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  movq $0, %rax
loop:
  addq $1, %rax
  cmpq $10, %rax
  jne loop
⸩

-- Test: Negative immediate
/--
info: ⸨prog|
  addq $-1, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| addq $-1, %rax ⸩

-- Test: Hex immediate
/--
info: ⸨prog|
  movq $255, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $0xff, %rax ⸩

-- Test: mulx instruction
/--
info: ⸨prog|
  mulx %r8, %r9, %r10⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| mulxq %r8, %r9, %r10 ⸩

-- Test: xor for zeroing
/--
info: ⸨prog|
  xorq %rax, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| xorq %rax, %rax ⸩

-- Test: lea with complex addressing
/--
info: ⸨prog|
  lea 16(%rbp, %rcx, 4), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq 16(%rbp, %rcx, 4), %rax ⸩

-- Test: an index register with no base register
/--
info: ⸨prog|
  lea (, %rax, 8), %rdx⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq (, %rax, 8), %rdx ⸩

/--
info: ⸨prog|
  movq 16(, %rcx, 4), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq 16(,%rcx,4), %rax ⸩

-- Test: with no base, an index that is not a literal `none` must not be dropped
/--
info: regular Width.W64 Width.W64 (Operation.lea (⸨reg| %rdx ⸩) { base := none, idx := i, disp := ⸨const| 5 ⸩ }) : Instr
-/
#guard_msgs in
variable (i : Option AddrIndex) in
#check (Instr.regular .W64 .W64 (.lea (.low .rdx .W64) ⟨none, i, .int64 5⟩) : Instr)

/--
info: ⸨prog|
  lea 16(%ebp, %ecx, 4), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| leaq 16(%ebp, %ecx, 4), %rax ⸩

section data_words

/--
info: ⸨prog|
  .long end-start⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .long end - start ⸩

/--
info: ⸨prog|
  .quad sym⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .quad sym ⸩

/--
info: ⸨prog|
  .short 7⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .short 7 ⸩

/--
info: ⸨prog|
  .long sym+8⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .long sym+8 ⸩

/--
info: ⸨prog|
  .quad -1⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| .quad -1 ⸩

/--
info: ⸨prog|
  movq $b-a, %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| movq $b-a, %rax ⸩

-- A label that begins with a directive word is still a label.
/--
info: ⸨prog|
  .longest:
  nop⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
.longest:
  nop
⸩

-- The jump table of clang's `sel` (as in `PrintATTTests.jumpTable`) elaborates to the same words as
-- the combinator parser produces.
#guard (⸨prog|
sel:
  cmpl $2, %edi
  ja .Ldefault
  movl %edi, %eax
  leaq .LJTI0_0(%rip), %rcx
  movslq (%rcx,%rax,4), %rax
  addq %rcx, %rax
  jmp %rax
.Lcase0:
  movl $10, %eax
  ret
.Lcase1:
  movl $20, %eax
  ret
.Lcase2:
  movl $30, %eax
  ret
.Ldefault:
  xorl %eax, %eax
  ret
  .align 4
.LJTI0_0:
  .long .Lcase0 - .LJTI0_0
  .long .Lcase1 - .LJTI0_0
  .long .Lcase2 - .LJTI0_0
⸩ : Program).drop 22 ==
  [0, 1, 2].map (fun k => .word 4 (.sub (.label s!".Lcase{k}") (.label ".LJTI0_0")))

/-- Printing `p` in AT&T syntax and reading it back with the combinator parser gives `p`. -/
def agreesWithCombinatorParser (p : Program) : MetaM Bool := do
  return (← Kraken.X64.Parser.Meta.parse (Kraken.X64.toATT p)) == p

run_meta do
  assert! ← [⸨prog| .long end - start ⸩, ⸨prog| .quad sym ⸩, ⸨prog| .short 7 ⸩, ⸨prog| .long sym+8 ⸩,
    ⸨prog| .quad -1 ⸩, ⸨prog| movq $b-a, %rax ⸩, ⸨prog|
.longest:
  nop
⸩].allM agreesWithCombinatorParser

end data_words

section error_reporting

local elab "elabX64% " s:str : term => elabX64 s.getString

/-- error: <input>:1:5: unexpected end of input -/
#guard_msgs in
#check elabX64% ".long"

/-- error: <input>:1:12: expected x64_reg_name -/
#guard_msgs in
#check elabX64% "xorq %rax, %unlikely"

/-- error: type error: w64 != w32 -/
#guard_msgs in
#check ⸨prog| mov (%rax, %ebx), %rax ⸩

/-- error: can't have two memory operands -/
#guard_msgs in
#check ⸨prog| mov (%rax), (%rax) ⸩

/-- error: high byte register cannot be used for an addrexpr -/
#guard_msgs in
#check ⸨prog| mov $2, (%ah) ⸩

/-- error: <input>:1:9: unexpected end of input; expected ',' -/
#guard_msgs in
#check elabX64% "addq %rax"

/-- error: expected register or memory operand, got $ -/
#guard_msgs in
#check ⸨prog| xorq %rax, $1 ⸩

/-- error: can't have two memory operands -/
#guard_msgs in
#check ⸨prog| movq sym, sym2 ⸩

/-- error: absolute branch targets are not supported -/
#guard_msgs in
#check ⸨prog| jmp 0x10 ⸩

/-- error: <input>:1:4: unexpected end of input -/
#guard_msgs in
#check elabX64% "addq"

/-- error: <input>:3:2: expected ',' -/
#guard_msgs in
#check elabX64% "
  addq %rax
  cmpq $10, %rax
"

/-- error: type error: w64 != w32 -/
#guard_msgs in
#check ⸨prog| movq %eax, %rbx ⸩

/-- error: invalid scale 3, must be 1, 2, 4, or 8 -/
#guard_msgs in
#check ⸨prog| movq (%rax, %rcx, 3), %rbx ⸩

/-- error: <input>:1:16: unexpected element; expected ';' -/
#guard_msgs in
#check elabX64% "movq %rax, %rbx garbage"

/-- error: <input>:1:9: unexpected element; expected ';' -/
#guard_msgs in
#check elabX64% "shlq %rcx, %rax"

/-- error: <input>:1:0: expected end of input -/
#guard_msgs in
#check elabX64% "foo\n:"

end error_reporting

section syntax_cat_and_include

/--
info: ⸨prog|
  loop:
  addq $1, %rax
  jnz loop⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  loop:
    addq $1, %rax
    jnz loop
⸩

/--
info: ⸨prog|
  nop⸩ : List _root_.Directive
-/
#guard_msgs in
#check include_x64 "Kraken/X64/Test/asm/test_nop.S"

local elab "elabX64% " s:str : term => elabX64 s.getString

-- Tabs, as in compiler output, are whitespace: before a mnemonic, after it, and after a label.
theorem test_x64_tabs :
    elabX64% "\tmovq\t%rax,\t%rbx\nfoo:\tnop\t# comment" = ⸨prog|
      movq %rax, %rbx
    foo:
      nop
    ⸩ := rfl

-- Tabs in the literals of antiquotations are kept.
theorem test_x64_tabs_antiquot :
    elabX64% "❰Kraken.Directive.label \"a\tb\"❱\n\tnop" =
      [Kraken.Directive.label "a\tb", ⸨dir| nop ⸩] := rfl

/--
info: ⸨prog|
  aa.1.aa.1:
  jmp .L.str.1.llvm.12345⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  aa.1.aa.1:
    jmp .L.str.1.llvm.12345
⸩

/-- info: ⸨dir| addq $1, %rax ⸩ : Kraken.Directive Instr ConstExpr -/
#guard_msgs in
#check ⸨dir| addq $1, %rax ⸩

/-- info: ⸨dir 1| addq $1, %rax ⸩ : Sized _root_.Directive -/
#guard_msgs (whitespace := lax) in
variable {p : Program} [l : Kraken.Layout p] in
#check ({directive := ⸨dir| addq $1, %rax ⸩, size := l.size 1} : Sized _root_.Directive)

/--
info: ⸨prog|
  tzcnt %rax, %rbx
  lzcnt %rax, %rcx
  bsf %eax, %ecx
  bsr %eax, %ecx
  popcnt %rax, %rbx
  btq $3, %rax
  btsq $3, %rax
  btrq $3, %rax
  btcq $3, %rax
  btb $3, %al
  btcb $3, %al
  xchgq %rax, (%rsp)
  xchgq %rax, (%rsp)
  xaddq %rax, (%rsp)
  xaddb %al, %bl
  cmpxchgl %eax, (%rsp)
  cmpxchgq %rbx, %rcx
  rorx $7, %rax, %rbx
  shlx %rcx, (%rsp), %rax
  shrx %ecx, %eax, %edx
  sarx %rcx, %rax, %rbx
  vmovaps %ymm0, %ymm1
  vmovdqa %ymm3, %ymm4
  vmovdqu (%rsp), %zmm6
  vzeroupper⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  tzcnt %rax, %rbx
  lzcnt %rax, %rcx
  bsf %eax, %ecx
  bsr %eax, %ecx
  popcnt %rax, %rbx
  btq $3, %rax
  btsq $3, %rax
  btrq $3, %rax
  btcq $3, %rax
  bt $3, %al
  btcb $3, %al
  xchgq %rax, (%rsp)
  xchgq (%rsp), %rax
  xaddq %rax, (%rsp)
  xaddb %al, %bl
  cmpxchgl %eax, (%rsp)
  cmpxchg %rbx, %rcx
  rorx $7, %rax, %rbx
  shlx %rcx, (%rsp), %rax
  shrx %ecx, %eax, %edx
  sarx %rcx, %rax, %rbx
  vmovaps %ymm0, %ymm1
  vmovdqa %ymm3, %ymm4
  vmovdqu (%rsp), %zmm6
  vzeroupper
⸩

/--
info: ⸨prog|
  andn %r10, %r8, %r8
  andn (%rsp), %eax, %ecx
  bzhi %r10, %r8, %r8
  bzhi %ecx, (%rsp), %eax
  pdep %r11, %r8, %rdx
  pext (%rsp), %eax, %ecx
  blsr %ebp, %ebp
  blsr %r10, %r10
  tzcnt %eax, %eax
  lzcnt (%rsp), %rax⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
  andnq %r10, %r8, %r8
  andnl (%rsp), %eax, %ecx
  bzhiq %r10, %r8, %r8
  bzhil %ecx, (%rsp), %eax
  pdepq %r11, %r8, %rdx
  pextl (%rsp), %eax, %ecx
  blsrl %ebp, %ebp
  blsrq %r10, %r10
  rep bsfl %eax, %eax
  rep bsrq (%rsp), %rax
⸩

-- `rep bsf` and `rep bsr` are the encodings of `tzcnt` and `lzcnt`.
example : ⸨instr| rep bsfl %eax, %eax ⸩ = ⸨instr| tzcntl %eax, %eax ⸩ := rfl
example : ⸨instr| rep bsr %rcx, %rdx ⸩ = ⸨instr| lzcnt %rcx, %rdx ⸩ := rfl

/-- error: invalid mnemonic 'popcnt' after rep -/
#guard_msgs in
#check ⸨prog| rep popcnt %rax, %rbx ⸩

end syntax_cat_and_include

section antiquotations

variable {w : Width} (r : Reg w) (q : Reg .W64) (r64 : Reg64) (v : AvxReg .W256)

-- Test: an antiquoted register decides the width of its instruction, which may be a variable
/--
info: ⸨prog|
  add $2, %❰r❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| add $2, %❰r❱ ⸩

-- Test: antiquoted and concrete registers unify
/--
info: ⸨prog|
  movq %rax, %❰q❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov %rax, %❰q❱ ⸩

-- Test: a width suffix must agree with the antiquoted register's width
/--
error: Type mismatch
  r
has type
  Reg w
but is expected to have type
  Reg Width.W64
-/
#guard_msgs in
#check ⸨prog| addq $1, %❰r❱ ⸩

/-- error: type error: w != w32 -/
#guard_msgs in
#check ⸨prog| add %❰r❱, %eax ⸩

-- Test: in address positions, antiquotations denote `Reg64`
/--
info: ⸨prog|
  movq 8(%❰r64❱, %rax, 4), %rcx⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov 8(%❰r64❱, %rax, 4), %rcx ⸩

-- Test: AVX registers
/--
info: ⸨prog|
  vmovups (%rax), %❰v❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| vmovups (%rax), %❰v❱ ⸩

-- Test: a width that no operand or suffix determines is an error
/-- error: could not infer operand width -/
#guard_msgs in
#check ⸨prog| add $1, (%rax) ⸩

-- Test: the source of a widening move must be narrower than its destination
/-- error: source width w64 must be narrower than destination width w16 -/
#guard_msgs in
#check ⸨prog| movsx %rax, %bx ⸩

-- Test: antiquotations for operands, instructions and directives
variable (o : Operand .W32) (rm : RegOrMem w) (av : AvxRegOrMem .W128) (rt : RelRegOrMem) (i : Instr) (d : Directive)

/--
info: ⸨prog|
  addl ❰o❱, %eax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| add ❰o❱, %eax ⸩

/--
info: ⸨prog|
  inc ❰rm❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| inc ❰rm❱ ⸩

/--
info: ⸨prog|
  movaps ❰av❱, %xmm1⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movaps ❰av❱, %xmm1 ⸩

/--
info: ⸨prog|
  jmp ❰rt❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| jmp ❰rt❱ ⸩

/--
info: ⸨prog|
  ❰Directive.instr i❱
  ❰d❱
  ret⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| ❰.instr i❱; ❰d❱; ret ⸩

/--
info: ⸨prog|
  foo:
  ret⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| ❰.label "foo"❱; ❰.instr <| .regular .W64 .W64 .ret❱ ⸩

-- Test: label antiquotations (`x64_ident`)
variable (lbl : Kraken.Label)

/--
info: ⸨prog|
  ❰lbl❱:
  ret⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| ❰lbl❱: ret ⸩

/--
info: ⸨prog|
  jz ❰lbl❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| jz ❰lbl❱ ⸩

/--
info: ⸨prog|
  movq $❰lbl❱, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq $❰lbl❱, %rax ⸩

/--
info: ⸨prog|
  movq $❰lbl❱+8, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq $❰lbl❱+8, %rax ⸩

/--
info: ⸨prog|
  movq $❰lbl❱-8, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq $❰lbl❱-8, %rax ⸩

/--
info: ⸨prog|
  lea ❰lbl❱(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| leaq ❰lbl❱(%rip), %rax ⸩

/--
info: ⸨prog|
  movq ❰lbl❱+8(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰lbl❱+8(%rip), %rax ⸩

/--
info: ⸨prog|
  movq ❰lbl❱-8(%rax, %rcx, 4), %rdx⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰lbl❱-8(%rax, %rcx, 4), %rdx ⸩

/--
info: ⸨prog|
  movq ❰lbl❱+8, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰lbl❱+8, %rax ⸩

/--
info: ⸨prog|
  .long ❰lbl❱-start⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| .long ❰lbl❱ - start ⸩

/--
error: Type mismatch
  r
has type
  Reg w
but is expected to have type
  Kraken.Label
-/
#guard_msgs in
#check ⸨prog| jz ❰r❱ ⸩

-- Test: `Int64` / `ConstExpr` antiquotations (`x64_const` and `x64_operand`)
variable (imm : Int64) (ce : ConstExpr)

/--
info: ⸨prog|
  movq $❰imm❱, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov $❰imm❱, %rax ⸩

/--
info: ⸨prog|
  movq $❰imm❱, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov ❰imm❱, %rax ⸩

/--
info: ⸨prog|
  movl $❰imm❱, %eax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov ❰imm❱, %eax ⸩

/--
info: ⸨prog|
  pushq $❰imm❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| push ❰imm❱ ⸩

/--
info: ⸨prog|
  movq ❰imm❱(%rsp), %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰imm❱(%rsp), %rax ⸩

/--
info: ⸨prog|
  movq ❰imm❱(%rip), %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| movq ❰imm❱(%rip), %rax ⸩

/--
info: ⸨prog|
  movq $❰ce❱, %rax⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog| mov $❰ce❱, %rax ⸩

end antiquotations

-- Test: flag control instructions (`cld`/`std`), string parser and `⸨prog| ⸩` syntax
/--
info: ⸨prog|
  cld
  std⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog|
cld
std
⸩

/--
info: ⸨prog|
  cld
  std⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| cld; std ⸩

/--
info: ⸨prog|
  ud2⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| ud2 ⸩

-- Test: `jrcxz`/`jecxz`/`jcxz` pick the address size from the mnemonic
/--
info: ⸨prog|
  jrcxz l
  jecxz l
  jcxz l⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jrcxz l; jecxz l; jcxz l ⸩

section
variable (lbl : Kraken.Label)

/--
info: ⸨prog|
  jrcxz ❰lbl❱
  jecxz ❰lbl❱
  jcxz ❰lbl❱⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| jrcxz ❰lbl❱; jecxz ❰lbl❱; jcxz ❰lbl❱ ⸩

-- Test: `loop*`/`loope*`/`loopne*` and 32-bit/16-bit address-size forms
/--
info: ⸨prog|
  loop l
  loope l
  loopne l
  loopl l
  loopel l
  loopnel l
  loopw l
  loopew l
  loopnew l⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| loop l; loope l; loopne l; loopl l; loopel l; loopnel l; loopw l; loopew l; loopnew l ⸩

/--
info: ⸨prog|
  loop ❰lbl❱
  loopl ❰lbl❱
  loopel ❰lbl❱
  loopnel ❰lbl❱
  loopw ❰lbl❱
  loopew ❰lbl❱
  loopnew ❰lbl❱⸩ : List _root_.Directive
-/
#guard_msgs (whitespace := lax) in
#check ⸨prog| loop ❰lbl❱; loopl ❰lbl❱; loopel ❰lbl❱; loopnel ❰lbl❱; loopw ❰lbl❱; loopew ❰lbl❱; loopnew ❰lbl❱ ⸩
end

#guard ⸨instr| loopq l ⸩ = ⸨instr| loop l ⸩
#guard ⸨instr| loopz l ⸩ = ⸨instr| loope l ⸩
#guard ⸨instr| loopnz l ⸩ = ⸨instr| loopne l ⸩
#guard ⸨instr| loopzq l ⸩ = ⸨instr| loope l ⸩
#guard ⸨instr| loopnzq l ⸩ = ⸨instr| loopne l ⸩
#guard ⸨instr| loopzl l ⸩ = ⸨instr| loopel l ⸩
#guard ⸨instr| loopnzl l ⸩ = ⸨instr| loopnel l ⸩
#guard ⸨instr| loopzw l ⸩ = ⸨instr| loopew l ⸩
#guard ⸨instr| loopnzw l ⸩ = ⸨instr| loopnew l ⸩
#guard ⸨instr| addr32 loop l ⸩ = ⸨instr| loopl l ⸩
#guard ⸨instr| addr32 loope l ⸩ = ⸨instr| loopel l ⸩
#guard ⸨instr| addr32 loopne l ⸩ = ⸨instr| loopnel l ⸩

/-- error: cannot combine addr32 with 'l' suffix -/
#guard_msgs in
#check ⸨prog| addr32 loopl l ⸩

section string_instructions

run_meta do
  assert! ← [
    ⸨prog|
movsb
movsq
rep movsb
rep movsl
stosw
rep stosb
rep stosq
⸩,
    ⸨prog|
addr32 movsb
addr32 rep movsq
addr32 stosl
addr32 rep stosw
⸩
  ].allM agreesWithCombinatorParser

#guard ⸨instr| addr32 rep movsb ⸩ = Instr.regular .W32 .W8 (.movs true)
#guard ⸨instr| stosq ⸩ = Instr.regular .W64 .W64 (.stos false)

/--
info: ⸨prog|
  rep movsb
  movsq
  addr32 rep stosl
  addr32 stosw⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  rep movsb
  movsq
  addr32 rep stosl
  addr32 stosw
⸩

end string_instructions

section sse_and_vex

run_meta do
  assert! ← [
    ⸨prog|
movdqu (%rsp), %xmm0
movdqa %xmm1, 16(%rsp)
paddd (%rax), %xmm2
pshufb %xmm3, %xmm4
⸩,
    ⸨prog|
pshufd $0x1b, %xmm5, %xmm6
palignr $8, (%rsp), %xmm7
pblendw $0xf0, %xmm8, %xmm9
⸩,
    ⸨prog|
vmovdqu (%rsp), %ymm0
vmovd %eax, %xmm0
vmovd %xmm1, 16(%rsp)
vmovq %rax, %xmm0
vmovq %xmm3, %xmm2
vmovq %xmm1, 24(%rsp)
vzeroupper
⸩,
    ⸨prog|
seto %al
setno %bl
sets %cl
setns %dl
setp %sil
setnp %dil
setge %r8b
setg %r9b
⸩,
    ⸨prog|
sha256rnds2 %xmm0, %xmm2, %xmm1
sha256rnds2 (%rax), %xmm3
sha256rnds2 %xmm0, %xmm4
sha256msg1 %xmm4, %xmm5
sha256msg2 16(%rsp), %xmm6
⸩,
    ⸨prog|
vmovdqu32 (%rsp), %zmm0
vmovdqa32 %zmm1, 64(%rsp)
vpaddd %zmm2, %zmm3, %zmm4
vpaddd (%rax), %ymm5, %ymm6
vprord $7, %zmm7, %zmm8
vpsrld $3, %xmm9, %xmm10
vpternlogd $0xca, %zmm11, %zmm12, %zmm13
vpternlogd $0x96, 64(%rsp), %zmm14, %zmm31
⸩,
    ⸨prog|
vpshufb %zmm0, %zmm1, %zmm2
vpshufb (%rax), %ymm3, %ymm4
vshufps $0x44, %zmm5, %zmm6, %zmm7
vshufps $0xdd, 64(%rsp), %xmm8, %xmm9
vpermi2q %zmm10, %zmm11, %zmm12
vpermi2d (%rsp), %zmm13, %zmm24
vinserti64x4 $1, %ymm14, %zmm15, %zmm16
vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18
⸩,
    ⸨prog|
vpslld $3, %xmm1, %xmm2
vpslld $10, (%rsp), %ymm3
vpslld $31, %zmm4, %zmm5
vpsllw $3, %xmm1, %xmm2
vpsllq $63, (%rsp), %zmm3
vpslld %xmm1, %ymm2, %ymm3
vpsllq (%rax), %zmm4, %zmm5
vpsrlw $3, %xmm1, %xmm2
vpsrlq $63, (%rsp), %zmm3
vpsrld %xmm1, %ymm2, %ymm3
vpsrlq (%rax), %zmm4, %zmm5
vprorq $7, %zmm7, %zmm8
vprorq $63, (%rsp), %ymm9
paddb (%rax), %xmm2
paddw %xmm3, %xmm4
paddq %xmm5, %xmm6
vpaddb %ymm1, %ymm2, %ymm3
vpaddw (%rax), %zmm4, %zmm5
vpaddq %xmm6, %xmm7, %xmm8
vpermi2w %zmm1, %zmm2, %zmm3
vpermi2b (%rax), %ymm4, %ymm5
pand (%rax), %xmm2
pandn %xmm3, %xmm4
por 16(%rsp), %xmm5
pxor %xmm0, %xmm1
pslld $3, %xmm1
psllq %xmm2, %xmm3
psllw (%rax), %xmm4
psrld $31, %xmm5
psrlw %xmm6, %xmm7
psrlq 16(%rsp), %xmm8
vmovdqa (%rsp), %xmm0
vmovdqa %ymm1, 32(%rsp)
vmovdqa %ymm2, %ymm3
vpand %xmm0, %xmm1, %xmm2
vpandn (%rax), %ymm3, %ymm4
vpor %ymm5, %ymm6, %ymm7
vpxor 32(%rsp), %xmm8, %xmm15
punpcklbw %xmm1, %xmm2
punpcklwd (%rax), %xmm3
punpckldq %xmm4, %xmm5
punpcklqdq 16(%rsp), %xmm6
punpckhbw (%rax), %xmm7
punpckhwd %xmm8, %xmm9
punpckhdq 16(%rsp), %xmm10
punpckhqdq %xmm11, %xmm12
vpunpcklbw %xmm1, %xmm2, %xmm3
vpunpcklwd (%rax), %ymm4, %ymm5
vpunpckldq %zmm6, %zmm7, %zmm8
vpunpcklqdq 32(%rsp), %ymm9, %ymm10
vpunpckhbw %zmm1, %zmm2, %zmm3
vpunpckhwd %ymm4, %ymm5, %ymm6
vpunpckhdq (%rax), %xmm7, %xmm8
vpunpckhqdq %ymm9, %ymm10, %ymm11
vperm2i128 $0x20, %ymm1, %ymm2, %ymm3
vperm2i128 $0x31, (%rax), %ymm4, %ymm5
pclmulqdq $0x00, %xmm1, %xmm2
pclmulqdq $0x11, 16(%rsp), %xmm3
vpclmulqdq $0x01, %xmm1, %xmm2, %xmm3
vpclmulqdq $0x10, (%rax), %ymm4, %ymm5
vpclmulqdq $0x11, %zmm6, %zmm7, %zmm31
vpsrlvq %ymm0, %ymm1, %ymm1
vpsllvq %xmm1, %xmm2, %xmm4
vpsllvd (%rax), %ymm3, %ymm4
vpsrlvd 32(%rsp), %xmm5, %xmm6
vpsllvw %zmm1, %zmm2, %zmm3
vpmaskmovq (%r10,%r14,1), %ymm5, %ymm5
vpmaskmovd %ymm10, %ymm9, (%r14,%rdx,1)
vpmaskmovd 16(%rsp), %xmm1, %xmm2
vpmaskmovq %xmm3, %xmm4, (%eax)
vmovntdq %ymm0, (%r11)
vmovntdq %xmm1, 16(%rsp)
vxorps %xmm0, %xmm0, %xmm0
vxorpd (%rax), %ymm1, %ymm2
vandpd sym(%rip), %xmm0, %xmm0
vandps %ymm3, %ymm4, %ymm5
vmovapd %xmm0, 16(%rsp)
vmovapd (%rax), %ymm1
vmovupd %xmm0, (%rax,%rdx,1)
vmovupd 1(%rsp), %ymm2
vmovsd %xmm0, 1(%rsp)
vmovss sym(%rip), %xmm0
vmovsd (%rax), %xmm1
vmovss %xmm2, 4(%rsp)
vmovsd %xmm1, %xmm2, %xmm3
vmovss %xmm4, %xmm5, %xmm6
vmovlps %xmm0, 1(%r14,%r15)
vpcmpeqb %ymm1, %ymm2, %ymm3
vpcmpeqw (%rax), %xmm4, %xmm5
vpcmpeqq 32(%rsp), %ymm6, %ymm7
vpcmpgtb %xmm1, %xmm2, %xmm3
vpcmpgtd (%rax), %ymm4, %ymm5
vpcmpgtq %ymm6, %ymm7, %ymm8
vpmovmskb %ymm0, %eax
vmovmskps %xmm1, %r8d
vmovmskpd %ymm2, %ecx
vptest %ymm1, %ymm0
vptest (%rax), %xmm2
vpsubq %ymm1, %ymm2, %ymm3
vpsubb (%rax), %xmm4, %xmm5
vpmaxud %ymm1, %ymm2, %ymm3
vpminub 32(%rsp), %ymm4, %ymm5
vpsadbw %ymm1, %ymm2, %ymm3
vpacksswb %ymm1, %ymm2, %ymm3
vpackusdw (%rax), %xmm4, %xmm5
vpackssdw %xmm6, %xmm7, %xmm8
vpackuswb 32(%rsp), %ymm9, %ymm10
vpmovzxbw %xmm0, %ymm1
vpmovzxbw (%rax), %xmm2
vpmovsxbq 4(%rsp), %ymm3
vpmovzxdq %xmm4, %ymm5
vpmovsxwd (%rax,%rdx,2), %ymm6
vpextrb $1, %xmm0, %eax
vpextrb $15, %xmm1, -1(%rbp)
vpextrw $7, %xmm2, %ecx
vpextrd $3, %xmm3, %r10d
vpextrq $1, %xmm15, %rax
vpextrq $1, %xmm4, 8(%rsp)
vextractps $2, %xmm0, %r10d
vextractps $1, %xmm5, 4(%rsp)
vpinsrb $9, %eax, %xmm1, %xmm2
vpinsrw $2, (%rax), %xmm1, %xmm2
vpinsrd $1, %ebx, %xmm0, %xmm0
vpinsrq $1, %r10, %xmm9, %xmm10
vpinsrq $1, -8(%rbx,%rax), %xmm3, %xmm3
vperm2f128 $0x20, %ymm1, %ymm2, %ymm3
vperm2f128 $0x31, (%rax), %ymm4, %ymm5
vpermq $0x4e, %ymm1, %ymm2
vpermq $0xd8, -32(%r10,%r14), %ymm3
vpermpd $0x1b, %ymm4, %ymm5
vpermpd $0x4e, (%rax), %ymm6
vinserti128 $1, %xmm1, %ymm2, %ymm3
vinserti128 $1, 16(%rsp), %ymm4, %ymm5
vinsertf128 $0, %xmm1, %ymm2, %ymm3
vinsertf128 $1, -16(%rax), %ymm4, %ymm5
vextracti128 $1, %ymm1, %xmm2
vextracti128 $1, %ymm3, 16(%rsp)
vextractf128 $0, %ymm1, %xmm2
vextractf128 $1, %ymm3, (%rax)
⸩
  ].allM agreesWithCombinatorParser

/-- error: vmovd takes no two xmm operands -/
#guard_msgs in
#check ⸨prog| vmovd %xmm0, %xmm1 ⸩

/-- error: the implicit operand of sha256rnds2 is %xmm0 -/
#guard_msgs in
#check ⸨prog| sha256rnds2 %xmm1, %xmm2, %xmm3 ⸩

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| sha256msg1 %ymm1, %ymm2 ⸩

-- An operation width other than the SHA operands' 128 bits is not canonical and prints as a term.
/--
info: ⸨prog|
  ❰Directive.instr
      (avx Width.W64 AvxWidth.W256
        (AvxOperation.sha256msg1 ↑(⸨reg| %xmm1 ⸩) ↑(⸨reg| %xmm2 ⸩)))❱⸩ : List _root_.Directive
-/
#guard_msgs in
#check ([.instr (.avx .W64 .W256 (.sha256msg1 (.avx (.xmm .mm1)) (.avx (.xmm .mm2))))] : Program)

/-- error: type error: w256 != w512 -/
#guard_msgs in
#check ⸨prog| vinserti64x4 $1, %zmm14, %zmm15, %zmm16 ⸩

/--
info: ⸨prog|
  vmovd %eax, %xmm0
  vmovq %xmm0, 24(%rsp)
  pshufd $27, %xmm5, %xmm6
  vzeroupper
  sha256rnds2 %xmm0, %xmm2, %xmm1
  sha256msg1 %xmm4, %xmm5
  sha256msg2 16(%rsp), %xmm6
  vmovdqu32 (%rsp), %zmm0
  vmovdqa32 %zmm1, 64(%rsp)
  vpaddd %zmm2, %zmm3, %zmm4
  vprord $7, %zmm7, %zmm8
  vpsrld $3, %xmm9, %xmm10
  vpternlogd $202, %zmm11, %zmm12, %zmm13
  vpermi2q %zmm10, %zmm11, %zmm12
  vinserti64x4 $1, 32(%rsp), %zmm15, %zmm16⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vmovd %eax, %xmm0
  vmovq %xmm0, 24(%rsp)
  pshufd $0x1b, %xmm5, %xmm6
  vzeroupper
  sha256rnds2 %xmm0, %xmm2, %xmm1
  sha256msg1 %xmm4, %xmm5
  sha256msg2 16(%rsp), %xmm6
  vmovdqu32 (%rsp), %zmm0
  vmovdqa32 %zmm1, 64(%rsp)
  vpaddd %zmm2, %zmm3, %zmm4
  vprord $7, %zmm7, %zmm8
  vpsrld $3, %xmm9, %xmm10
  vpternlogd $0xca, %zmm11, %zmm12, %zmm13
  vpermi2q %zmm10, %zmm11, %zmm12
  vinserti64x4 $1, 32(%rsp), %zmm15, %zmm16
⸩

variable (rest : List _root_.Directive) in
/--
info: ⸨prog|
    addq $1, %rax⸩ ++
  rest : List (Kraken.Directive Instr ConstExpr)
-/
#guard_msgs in
#check (⸨dir| addq $1, %rax ⸩ :: rest)

/--
info: ⸨prog|
  movd %eax, %xmm0
  movd 4(%rsp), %xmm1
  movd %xmm1, %r8d
  movq %rax, %xmm2
  movq %xmm2, 24(%rsp)
  pcmpeqd %xmm7, %xmm8
  pcmpeqd 16(%rsp), %xmm9
  vpcmpeqd %ymm7, %ymm8, %ymm9
  vpcmpeqd (%rax), %xmm1, %xmm2
  vpermd %ymm10, %ymm11, %ymm12
  vpermd (%rsi), %ymm2, %ymm3⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  movd %eax, %xmm0
  movd 4(%rsp), %xmm1
  movd %xmm1, %r8d
  movq %rax, %xmm2
  movq %xmm2, 24(%rsp)
  pcmpeqd %xmm7, %xmm8
  pcmpeqd 16(%rsp), %xmm9
  vpcmpeqd %ymm7, %ymm8, %ymm9
  vpcmpeqd (%rax), %xmm1, %xmm2
  vpermd %ymm10, %ymm11, %ymm12
  vpermd (%rsi), %ymm2, %ymm3
⸩

end sse_and_vex

section lock_prefix

#guard ⸨prog|
    lock cmpxchgl %ecx, (%r13)
    lock cmpxchgq %r15, sym(%rip)
    lock cmpxchgb %r14b, sym(%rip)
    lock xaddq %r9, (%r8,%rax,1)
    lock xaddl %esi, sym(%rip)
    lock incq (%r11)
    lock decq (%r12)
    lock incl 1(%rbx)
    lock decl 1(%r12)
    lock xadd %r9, (%r8)
  ⸩ = [
    .instr (.regular .W64 .W32 (.lock (.cmpxchg (.low .rcx .W32)) ⟨some (.reg .r13), none, .int64 0⟩)),
    .instr (.regular .W64 .W64 (.lock (.cmpxchg (.low .r15 .W64))
      ⟨some .rip, none, .sub (.label "sym") .after_current_instruction⟩)),
    .instr (.regular .W64 .W8 (.lock (.cmpxchg (.low .r14 .W8))
      ⟨some .rip, none, .sub (.label "sym") .after_current_instruction⟩)),
    .instr (.regular .W64 .W64 (.lock (.xadd (.low .r9 .W64)) ⟨some (.reg .r8), some ⟨.rax, .W8⟩, .int64 0⟩)),
    .instr (.regular .W64 .W32 (.lock (.xadd (.low .rsi .W32))
      ⟨some .rip, none, .sub (.label "sym") .after_current_instruction⟩)),
    .instr (.regular .W64 .W64 (.lock .inc ⟨some (.reg .r11), none, .int64 0⟩)),
    .instr (.regular .W64 .W64 (.lock .dec ⟨some (.reg .r12), none, .int64 0⟩)),
    .instr (.regular .W64 .W32 (.lock .inc ⟨some (.reg .rbx), none, .int64 1⟩)),
    .instr (.regular .W64 .W32 (.lock .dec ⟨some (.reg .r12), none, .int64 1⟩)),
    .instr (.regular .W64 .W64 (.lock (.xadd (.low .r9 .W64)) ⟨some (.reg .r8), none, .int64 0⟩))
  ]

run_meta do
  let p : Program := ⸨prog|
    lock cmpxchgl %ecx, (%r13)
    lock cmpxchgb %r14b, sym(%rip)
    lock xaddq %r9, (%r8,%rax,1)
    lock incq (%r11)
    lock decl 1(%r12)
  ⸩
  assert! ← agreesWithCombinatorParser p
  let printed := (← PrettyPrinter.ppExpr (toExpr p)).pretty
  assert! printed == "⸨prog|\n  lock cmpxchgl %ecx, (%r13)\n  lock cmpxchgb %r14b, sym(%rip)\n  lock xaddq %r9, (%r8, %rax)\n  lock incq (%r11)\n  lock decl 1(%r12)⸩"

end lock_prefix

section prefetch_instructions

#guard ⸨prog|
    prefetcht0 (%rax)
    prefetcht1 64(%rsi, %rcx, 4)
    prefetcht2 (%eax)
    prefetchnta sym(%rip)
    prefetcht0 16(, %rdx, 8)
    prefetchnta 4096
  ⸩ = [
    .instr (.regular .W64 .W64 (.prefetch .t0 ⟨some (.reg .rax), none, .int64 0⟩)),
    .instr (.regular .W64 .W64 (.prefetch .t1 ⟨some (.reg .rsi), some ⟨.rcx, .W32⟩, .int64 64⟩)),
    .instr (.regular .W32 .W64 (.prefetch .t2 ⟨some (.reg .rax), none, .int64 0⟩)),
    .instr (.regular .W64 .W64
      (.prefetch .nta ⟨some .rip, none, .sub (.label "sym") .after_current_instruction⟩)),
    .instr (.regular .W64 .W64 (.prefetch .t0 ⟨none, some ⟨.rdx, .W64⟩, .int64 16⟩)),
    .instr (.regular .W64 .W64 (.prefetch .nta ⟨none, none, .int64 4096⟩))
  ]

run_meta do
  let p : Program := ⸨prog|
    prefetcht0 (%rax)
    prefetcht1 64(%rsi, %rcx, 4)
    prefetcht2 (%eax)
    prefetchnta sym(%rip)
    prefetcht0 16(, %rdx, 8)
    prefetchnta 4096
  ⸩
  assert! ← agreesWithCombinatorParser p
  let printed := (← PrettyPrinter.ppExpr (toExpr p)).pretty
  assert! printed == "⸨prog|\n  prefetcht0 (%rax)\n  prefetcht1 64(%rsi, %rcx, 4)\n  prefetcht2 (%eax)\n  prefetchnta sym(%rip)\n  prefetcht0 16(, %rdx, 8)\n  prefetchnta 4096⸩"

end prefetch_instructions

section pause_and_fences

#guard ⸨prog|
    pause
    lfence
    sfence
    mfence
  ⸩ = [Operation.pause, .fence .l, .fence .s, .fence .m].map (.instr ∘ .regular .W64 .W64)

run_meta do
  let p : Program := ⸨prog|
    pause
    lfence
    sfence
    mfence
  ⸩
  assert! ← agreesWithCombinatorParser p
  let printed := (← PrettyPrinter.ppExpr (toExpr p)).pretty
  assert! printed == "⸨prog|\n  pause\n  lfence\n  sfence\n  mfence⸩"

end pause_and_fences

#guard ⸨instr| divq %rcx ⸩ = Instr.regular .W64 .W64 (.div (.reg (.low .rcx .W64)))
#guard ⸨instr| idivb 8(%rsp) ⸩ = Instr.regular .W64 .W8 (.idiv (.mem { base := some (.reg .rsp), idx := none, disp := .int64 8 }))
#guard ⸨instr| idiv %r9w ⸩ = Instr.regular .W64 .W16 (.idiv (.reg (.low .r9 .W16)))

run_meta do
  let checkDelab (stx : TSyntax `term) (expected : String) : Elab.Term.TermElabM Unit := do
    let e ← Elab.Term.elabTerm stx none
    assert! (← PrettyPrinter.ppExpr e).pretty == expected
  Elab.Term.TermElabM.run' do
    checkDelab (← `(⸨prog| divq %rcx ⸩)) "⸨prog|\n  divq %rcx⸩"
    checkDelab (← `(⸨prog| idivb 8(%rsp) ⸩)) "⸨prog|\n  idivb 8(%rsp)⸩"
    checkDelab (← `(⸨prog| idiv %r9w ⸩)) "⸨prog|\n  idivw %r9w⸩"
  assert! ← [⸨prog|
    divq %rcx
    divl %eax
    divw 8(%rsp)
    divb %ah
    idivq (%rsp)
    idiv %r9w
    idivb 8(%rsp)
  ⸩].allM agreesWithCombinatorParser
  for text in ["divq %esi", "divl %rsi", "idivq %esi", "idivw %al"] do
    let accepted ← try
      let _ ← Kraken.X64.Parser.Meta.parse text
      pure true
    catch _ => pure false
    assert! !accepted

section avx2_bitwise

#guard ⸨instr| vpsllw $3, %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.vpsll .W16 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.imm8 (.int64 3)))
#guard ⸨instr| vpslld %xmm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpsll .W32 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.regOrMem (.avx (.xmm .mm1))))
#guard ⸨instr| vpsllq (%rax), %zmm4, %zmm5 ⸩ =
  Instr.avx .W64 .W512 (.vpsll .W64 (.avx (.zmm .mm5)) (.avx (.zmm .mm4))
    (.regOrMem (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 })))
#guard ⸨instr| vpsrlw %xmm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpsrl .W16 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.regOrMem (.avx (.xmm .mm1))))
#guard ⸨instr| vpsrlvq %ymm0, %ymm1, %ymm1 ⸩ =
  Instr.avx .W64 .W256 (.vpsrlv .W64 (.avx (.ymm .mm1)) (.avx (.ymm .mm1)) (.avx (.ymm .mm0)))
#guard ⸨instr| vpsllvd (%rax), %xmm2, %xmm4 ⸩ =
  Instr.avx .W64 .W128 (.vpsllv .W32 (.avx (.xmm .mm4)) (.avx (.xmm .mm2))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }))
#guard ⸨instr| vpsrad $1, %xmm2, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.vpsra .W32 (.avx (.xmm .mm2)) (.avx (.xmm .mm2)) (.imm8 (.int64 1)))
#guard ⸨instr| vpsraw %xmm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpsra .W16 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.regOrMem (.avx (.xmm .mm1))))
#guard ⸨instr| vpsraq $63, (%rsp), %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vpsra .W64 (.avx (.zmm .mm3))
    (.mem { base := some (.reg .rsp), idx := none, disp := .int64 0 }) (.imm8 (.int64 63)))
#guard ⸨instr| psrad $3, %xmm1 ⸩ =
  Instr.avx .W64 .W128 (.psra .W32 (.avx (.xmm .mm1)) (.imm8 (.int64 3)))

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vpslld %ymm1, %ymm2, %ymm3 ⸩

/--
info: ⸨prog|
  vpslld $10, (%rsp), %ymm3
  vpsllw %xmm1, %ymm2, %ymm3
  vpsllq (%rax), %zmm4, %zmm5
  vpsrlq $1, %xmm6, %xmm7
  vmovdqa %ymm1, 32(%rsp)
  vpandn (%rax), %ymm3, %ymm4
  vpxor %xmm0, %xmm1, %xmm2
  vpsllvq %xmm1, %xmm2, %xmm4
  vpsrlvd 32(%rsp), %ymm5, %ymm6⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vpslld $10, (%rsp), %ymm3
  vpsllw %xmm1, %ymm2, %ymm3
  vpsllq (%rax), %zmm4, %zmm5
  vpsrlq $1, %xmm6, %xmm7
  vmovdqa %ymm1, 32(%rsp)
  vpandn (%rax), %ymm3, %ymm4
  vpxor %xmm0, %xmm1, %xmm2
  vpsllvq %xmm1, %xmm2, %xmm4
  vpsrlvd 32(%rsp), %ymm5, %ymm6
⸩

end avx2_bitwise

section packed_lanes

#guard ⸨instr| vprorq $7, %zmm7, %zmm8 ⸩ =
  Instr.avx .W64 .W512 (.vpror .W64 (.avx (.zmm .mm8)) (.avx (.zmm .mm7)) (.int64 7))
#guard ⸨instr| paddq %xmm5, %xmm6 ⸩ =
  Instr.avx .W64 .W128 (.padd .W64 (.avx (.xmm .mm6)) (.avx (.xmm .mm5)))
#guard ⸨instr| vpaddb %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpadd .W8 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| pslld $3, %xmm1 ⸩ =
  Instr.avx .W64 .W128 (.psll .W32 (.avx (.xmm .mm1)) (.imm8 (.int64 3)))
#guard ⸨instr| psrlq %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.psrl .W64 (.avx (.xmm .mm3)) (.regOrMem (.avx (.xmm .mm2))))
#guard ⸨instr| vpermi2w %zmm1, %zmm2, %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vpermi2 .W16 (.avx (.zmm .mm3)) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)))

/--
info: ⸨prog|
  vprord $7, %zmm7, %zmm8
  vprorq $63, (%rsp), %ymm9
  paddw %xmm3, %xmm4
  vpaddb %ymm1, %ymm2, %ymm3
  vpermi2b (%rax), %ymm4, %ymm5
  pandn %xmm3, %xmm4
  pxor (%rax), %xmm1
  psllw (%rax), %xmm4
  psrld $31, %xmm5⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vprord $7, %zmm7, %zmm8
  vprorq $63, (%rsp), %ymm9
  paddw %xmm3, %xmm4
  vpaddb %ymm1, %ymm2, %ymm3
  vpermi2b (%rax), %ymm4, %ymm5
  pandn %xmm3, %xmm4
  pxor (%rax), %xmm1
  psllw (%rax), %xmm4
  psrld $31, %xmm5
⸩

end packed_lanes

section unpack

#guard ⸨instr| punpcklbw %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.punpckl .W8 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| punpckhqdq (%rax), %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.punpckh .W64 (.avx (.xmm .mm3))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }))
#guard ⸨instr| vpunpcklwd %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpunpckl .W16 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| vpunpckhdq %zmm1, %zmm2, %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vpunpckh .W32 (.avx (.zmm .mm3)) (.avx (.zmm .mm2)) (.avx (.zmm .mm1)))
#guard ⸨instr| vperm2i128 $0x20, (%rax), %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vperm2i128 (.avx (.ymm .mm3)) (.avx (.ymm .mm2))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }) (.int64 0x20))

/-- error: type error: w256 != w128 -/
#guard_msgs in
#check ⸨prog| vperm2i128 $0x20, %xmm1, %xmm2, %xmm3 ⸩

/--
info: ⸨prog|
  punpcklbw %xmm1, %xmm2
  punpckldq (%rax), %xmm3
  punpckhwd %xmm4, %xmm5
  punpckhqdq 16(%rsp), %xmm6
  vpunpcklwd (%rax), %ymm4, %ymm5
  vpunpcklqdq %zmm6, %zmm7, %zmm8
  vpunpckhbw %xmm1, %xmm2, %xmm3
  vpunpckhdq 32(%rsp), %ymm9, %ymm10
  vperm2i128 $49, (%rax), %ymm4, %ymm5⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  punpcklbw %xmm1, %xmm2
  punpckldq (%rax), %xmm3
  punpckhwd %xmm4, %xmm5
  punpckhqdq 16(%rsp), %xmm6
  vpunpcklwd (%rax), %ymm4, %ymm5
  vpunpcklqdq %zmm6, %zmm7, %zmm8
  vpunpckhbw %xmm1, %xmm2, %xmm3
  vpunpckhdq 32(%rsp), %ymm9, %ymm10
  vperm2i128 $0x31, (%rax), %ymm4, %ymm5
⸩

end unpack

section clmul

#guard ⸨instr| pclmulqdq $0x10, (%rax), %xmm1 ⸩ =
  Instr.avx .W64 .W128 (.pclmulqdq (.avx (.xmm .mm1))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }) (.int64 0x10))
#guard ⸨instr| vpclmulqdq $0x01, %xmm1, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vpclmulqdq (.avx (.xmm .mm3)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.int64 0x01))
#guard ⸨instr| vpclmulqdq $0x11, (%rax), %zmm2, %zmm3 ⸩ =
  Instr.avx .W64 .W512 (.vpclmulqdq (.avx (.zmm .mm3)) (.avx (.zmm .mm2))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }) (.int64 0x11))

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vpclmulqdq $0x00, %xmm1, %xmm2, %ymm3 ⸩

/--
info: ⸨prog|
  pclmulqdq $0, %xmm1, %xmm2
  pclmulqdq $17, 16(%rsp), %xmm3
  vpclmulqdq $1, %xmm4, %xmm5, %xmm6
  vpclmulqdq $16, (%rax), %ymm7, %ymm8
  vpclmulqdq $17, %zmm9, %zmm10, %zmm31⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  pclmulqdq $0x00, %xmm1, %xmm2
  pclmulqdq $0x11, 16(%rsp), %xmm3
  vpclmulqdq $0x01, %xmm4, %xmm5, %xmm6
  vpclmulqdq $0x10, (%rax), %ymm7, %ymm8
  vpclmulqdq $0x11, %zmm9, %zmm10, %zmm31
⸩

end clmul

section masked_moves

#guard ⸨instr| vpmaskmovq (%r10,%r14,1), %ymm5, %ymm5 ⸩ =
  Instr.avx .W64 .W256 (.vpmaskmovLoad .W64 (.ymm .mm5) (.ymm .mm5)
    { base := some (.reg .r10), idx := some ⟨.r14, .W8⟩, disp := .int64 0 })
#guard ⸨instr| vpmaskmovd %xmm10, %xmm9, 8(%r14) ⸩ =
  Instr.avx .W64 .W128 (.vpmaskmovStore .W32
    { base := some (.reg .r14), idx := none, disp := .int64 8 } (.xmm .mm9) (.xmm .mm10))
#guard ⸨instr| vmovntdq %ymm0, (%r11) ⸩ =
  Instr.avx .W64 .W256 (.vmovntdq (.mem { base := some (.reg .r11), idx := none, disp := .int64 0 })
    (.avx (.ymm .mm0)))

/-- error: type error: w256 != w128 -/
#guard_msgs in
#check ⸨prog| vpmaskmovd (%rax), %ymm1, %xmm2 ⸩

/--
info: ⸨prog|
  vpmaskmovq (%r10, %r14), %ymm5, %ymm5
  vpmaskmovd %ymm10, %ymm9, (%r14, %rdx)
  vpmaskmovd 16(%rsp), %xmm1, %xmm2
  vmovntdq %ymm0, (%r11)⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vpmaskmovq (%r10,%r14,1), %ymm5, %ymm5
  vpmaskmovd %ymm10, %ymm9, (%r14,%rdx,1)
  vpmaskmovd 16(%rsp), %xmm1, %xmm2
  vmovntdq %ymm0, (%r11)
⸩

end masked_moves

section fp_moves

#guard ⸨instr| vxorps %xmm0, %xmm0, %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vxorp .W32 (.avx (.xmm .mm0)) (.avx (.xmm .mm0)) (.avx (.xmm .mm0)))
#guard ⸨instr| vandpd (%rax), %ymm1, %ymm2 ⸩ =
  Instr.avx .W64 .W256 (.vandp .W64 (.avx (.ymm .mm2)) (.avx (.ymm .mm1))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }))
#guard ⸨instr| vmovss 4(%rsp), %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vmovsLoad .W32 (.xmm .mm0) { base := some (.reg .rsp), idx := none, disp := .int64 4 })
#guard ⸨instr| vmovsd %xmm0, 1(%rsp) ⸩ =
  Instr.avx .W64 .W128 (.vmovsStore .W64 { base := some (.reg .rsp), idx := none, disp := .int64 1 } (.xmm .mm0))
#guard ⸨instr| vmovsd %xmm1, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vmovsMerge .W64 (.xmm .mm3) (.xmm .mm2) (.xmm .mm1))
#guard ⸨instr| vmovlps %xmm0, 1(%r14,%r15) ⸩ =
  Instr.avx .W64 .W128 (.vmovlpsStore { base := some (.reg .r14), idx := some ⟨.r15, .W8⟩, disp := .int64 1 }
    (.xmm .mm0))

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vmovss (%rax), %ymm0 ⸩

/--
info: ⸨prog|
  vxorps %xmm0, %xmm0, %xmm0
  vandpd sym(%rip), %xmm0, %xmm0
  vmovapd %xmm0, 16(%rsp)
  vmovupd %xmm0, (%rax, %rdx)
  vmovsd %xmm0, 1(%rsp)
  vmovss sym(%rip), %xmm0
  vmovss %xmm4, %xmm5, %xmm6
  vmovlps %xmm0, 1(%r14, %r15)⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vxorps %xmm0, %xmm0, %xmm0
  vandpd sym(%rip), %xmm0, %xmm0
  vmovapd %xmm0, 16(%rsp)
  vmovupd %xmm0, (%rax,%rdx,1)
  vmovsd %xmm0, 1(%rsp)
  vmovss sym(%rip), %xmm0
  vmovss %xmm4, %xmm5, %xmm6
  vmovlps %xmm0, 1(%r14,%r15)
⸩

end fp_moves

section compare_and_mask

#guard ⸨instr| vpcmpeqb %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpcmpeq .W8 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| vpcmpgtq (%rax), %xmm4, %xmm5 ⸩ =
  Instr.avx .W64 .W128 (.vpcmpgt .W64 (.avx (.xmm .mm5)) (.avx (.xmm .mm4))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }))
#guard ⸨instr| vpmovmskb %ymm0, %eax ⸩ =
  Instr.avx .W64 .W256 (.vmovmsk .W8 (.low .rax .W32) (.ymm .mm0))
#guard ⸨instr| vptest %ymm1, %ymm0 ⸩ =
  Instr.avx .W64 .W256 (.vptest (.avx (.ymm .mm0)) (.avx (.ymm .mm1)))

/-- error: type error: w32 != w64 -/
#guard_msgs in
#check ⸨prog| vpmovmskb %ymm0, %rax ⸩

/--
info: ⸨prog|
  vpcmpeqb %ymm1, %ymm2, %ymm3
  vpcmpgtq 32(%rsp), %xmm4, %xmm5
  vpmovmskb %xmm0, %eax
  vmovmskpd %ymm2, %r9d
  vptest (%rax), %ymm0⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vpcmpeqb %ymm1, %ymm2, %ymm3
  vpcmpgtq 32(%rsp), %xmm4, %xmm5
  vpmovmskb %xmm0, %eax
  vmovmskpd %ymm2, %r9d
  vptest (%rax), %ymm0
⸩

end compare_and_mask

section int_misc

#guard ⸨instr| vpsubq %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpsub .W64 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| vpacksswb %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpackss .W8 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)))
#guard ⸨instr| vpackusdw %xmm1, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vpackus .W16 (.avx (.xmm .mm3)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| vpmovzxbw %xmm0, %ymm1 ⸩ =
  Instr.avx .W64 .W256 (.vpmovzx .W8 .W16 (.ymm .mm1) (.avx (.xmm .mm0)))
#guard ⸨instr| vpmovsxbq 4(%rsp), %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpmovsx .W8 .W64 (sw := .W128) (.ymm .mm3)
    (.mem { base := some (.reg .rsp), idx := none, disp := .int64 4 }))

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vpmovzxbw %ymm0, %ymm1 ⸩

/--
info: ⸨prog|
  vpsubq %ymm1, %ymm2, %ymm3
  vpmaxud 32(%rsp), %ymm4, %ymm5
  vpsadbw %xmm1, %xmm2, %xmm3
  vpacksswb %ymm1, %ymm2, %ymm3
  vpackusdw (%rax), %xmm4, %xmm5
  vpmovzxbw %xmm0, %ymm1
  vpmovsxdq (%rax), %xmm2⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vpsubq %ymm1, %ymm2, %ymm3
  vpmaxud 32(%rsp), %ymm4, %ymm5
  vpsadbw %xmm1, %xmm2, %xmm3
  vpacksswb %ymm1, %ymm2, %ymm3
  vpackusdw (%rax), %xmm4, %xmm5
  vpmovzxbw %xmm0, %ymm1
  vpmovsxdq (%rax), %xmm2
⸩

end int_misc

section gp_lanes

-- A general-purpose register keeps its own width; memory is as wide as a lane.
#guard ⸨instr| vpextrb $1, %xmm0, %eax ⸩ =
  Instr.avx .W64 .W128 (.vpextr .W8 (.reg (.low .rax .W32)) (.xmm .mm0) (.int64 1))
#guard ⸨instr| vpextrb $1, %xmm0, -1(%rbp) ⸩ =
  Instr.avx .W64 .W128 (.vpextr .W8 (dw := .W8)
    (.mem { base := some (.reg .rbp), idx := none, disp := .int64 (-1) }) (.xmm .mm0) (.int64 1))
#guard ⸨instr| vpextrq $1, %xmm15, %rax ⸩ =
  Instr.avx .W64 .W128 (.vpextr .W64 (.reg (.low .rax .W64)) (.xmm .mm15) (.int64 1))
#guard ⸨instr| vextractps $1, %xmm0, %r10d ⸩ =
  Instr.avx .W64 .W128 (.vextractps (.reg (.low .r10 .W32)) (.xmm .mm0) (.int64 1))
#guard ⸨instr| vextractps $1, %xmm0, 4(%rsp) ⸩ =
  Instr.avx .W64 .W128 (.vextractps (dw := .W32)
    (.mem { base := some (.reg .rsp), idx := none, disp := .int64 4 }) (.xmm .mm0) (.int64 1))
#guard ⸨instr| vpinsrd $1, %ebx, %xmm0, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.vpinsr .W32 (.xmm .mm2) (.xmm .mm0) (.reg (.low .rbx .W32)) (.int64 1))
#guard ⸨instr| vpinsrq $1, 8(%rsp), %xmm3, %xmm4 ⸩ =
  Instr.avx .W64 .W128 (.vpinsr .W64 (sw := .W64) (.xmm .mm4) (.xmm .mm3)
    (.mem { base := some (.reg .rsp), idx := none, disp := .int64 8 }) (.int64 1))

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vpextrq $1, %ymm0, %rax ⸩

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vpinsrq $1, %rax, %ymm0, %ymm1 ⸩

/--
info: ⸨prog|
  vpextrb $15, %xmm1, -1(%rbp)
  vpextrw $7, %xmm2, %ecx
  vpextrd $3, %xmm3, %r10d
  vpextrq $1, %xmm4, 8(%rsp)
  vextractps $2, %xmm0, %r10d
  vpinsrb $9, %eax, %xmm1, %xmm2
  vpinsrq $1, -8(%rbx, %rax), %xmm3, %xmm3⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vpextrb $15, %xmm1, -1(%rbp)
  vpextrw $7, %xmm2, %ecx
  vpextrd $3, %xmm3, %r10d
  vpextrq $1, %xmm4, 8(%rsp)
  vextractps $2, %xmm0, %r10d
  vpinsrb $9, %eax, %xmm1, %xmm2
  vpinsrq $1, -8(%rbx,%rax), %xmm3, %xmm3
⸩

end gp_lanes

section broadcast

#guard ⸨instr| vpbroadcastb %xmm1, %ymm2 ⸩ =
  Instr.avx .W64 .W256 (.vpbroadcast .W8 (.avx (.ymm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| vpbroadcastw sym(%rip), %ymm9 ⸩ =
  Instr.avx .W64 .W256 (.vpbroadcast .W16 (.avx (.ymm .mm9))
    (.mem { base := some .rip, idx := none, disp := .sub (.label "sym") .after_current_instruction }))
#guard ⸨instr| vpbroadcastd %xmm1, %xmm1 ⸩ =
  Instr.avx .W64 .W128 (.vpbroadcast .W32 (.avx (.xmm .mm1)) (.avx (.xmm .mm1)))
#guard ⸨instr| vpbroadcastq -8(%rsi,%r11), %ymm4 ⸩ =
  Instr.avx .W64 .W256 (.vpbroadcast .W64 (.avx (.ymm .mm4))
    (.mem { base := some (.reg .rsi), idx := some ⟨.r11, .W8⟩, disp := .int64 (-8) }))
#guard ⸨instr| vbroadcastsd %xmm4, %ymm7 ⸩ =
  Instr.avx .W64 .W256 (.vbroadcastsd (.avx (.ymm .mm7)) (.avx (.xmm .mm4)))
#guard ⸨instr| vbroadcastsd 8(%rax,%rcx), %ymm1 ⸩ =
  Instr.avx .W64 .W256 (.vbroadcastsd (.avx (.ymm .mm1))
    (.mem { base := some (.reg .rax), idx := some ⟨.rcx, .W8⟩, disp := .int64 8 }))
#guard ⸨instr| vbroadcasti128 -16(%r9), %ymm10 ⸩ =
  Instr.avx .W64 .W256 (.vbroadcasti128 (.avx (.ymm .mm10))
    (.mem { base := some (.reg .r9), idx := none, disp := .int64 (-16) }))
#guard ⸨instr| vmovddup %xmm3, %xmm6 ⸩ =
  Instr.avx .W64 .W128 (.vmovddup (.avx (.xmm .mm6)) (.avx (.xmm .mm3)))
#guard ⸨instr| vmovddup 8(%rdi), %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vmovddup (.avx (.xmm .mm0))
    (.mem { base := some (.reg .rdi), idx := none, disp := .int64 8 }))

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vpbroadcastq %ymm0, %ymm1 ⸩

/-- error: type error: w256 != w128 -/
#guard_msgs in
#check ⸨prog| vbroadcasti128 (%rax), %xmm1 ⸩

/--
info: ⸨prog|
  vpbroadcastb %xmm0, %xmm1
  vpbroadcastw (%rax), %ymm2
  vpbroadcastd 4(%rsp), %zmm3
  vpbroadcastq %xmm4, %ymm5
  vbroadcastsd (%rax), %ymm6
  vbroadcasti128 16(%rsp), %ymm7
  vmovddup (%rdi), %xmm8⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vpbroadcastb %xmm0, %xmm1
  vpbroadcastw (%rax), %ymm2
  vpbroadcastd 4(%rsp), %zmm3
  vpbroadcastq %xmm4, %ymm5
  vbroadcastsd (%rax), %ymm6
  vbroadcasti128 16(%rsp), %ymm7
  vmovddup (%rdi), %xmm8
⸩

end broadcast

section lane_permute

#guard ⸨instr| vperm2f128 $0x20, (%rax), %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vperm2f128 (.avx (.ymm .mm3)) (.avx (.ymm .mm2))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }) (.int64 0x20))
#guard ⸨instr| vpermq $0x4e, %ymm1, %ymm2 ⸩ =
  Instr.avx .W64 .W256 (.vpermq (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (.int64 0x4e))
#guard ⸨instr| vpermpd $0x1b, 32(%rsp), %ymm2 ⸩ =
  Instr.avx .W64 .W256 (.vpermpd (.avx (.ymm .mm2))
    (.mem { base := some (.reg .rsp), idx := none, disp := .int64 32 }) (.int64 0x1b))
#guard ⸨instr| vpermq $0x4e, %zmm1, %zmm2 ⸩ =
  Instr.avx .W64 .W512 (.vpermq (.avx (.zmm .mm2)) (.avx (.zmm .mm1)) (.int64 0x4e))

/-- error: type error: w256 != w128 -/
#guard_msgs in
#check ⸨prog| vperm2f128 $0x20, %xmm1, %xmm2, %xmm3 ⸩

/--
info: ⸨prog|
  vperm2f128 $49, (%rax), %ymm4, %ymm5
  vpermq $78, %ymm1, %ymm2
  vpermpd $27, -32(%r10, %r14), %ymm3⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vperm2f128 $0x31, (%rax), %ymm4, %ymm5
  vpermq $0x4e, %ymm1, %ymm2
  vpermpd $0x1b, -32(%r10,%r14), %ymm3
⸩

end lane_permute

section lane_insert_extract

#guard ⸨instr| vinserti128 $1, %xmm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vinserti128 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.xmm .mm1)) (.int64 1))
#guard ⸨instr| vinserti128 $0, 16(%rsp), %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vinserti128 (.avx (.ymm .mm3)) (.avx (.ymm .mm2))
    (.mem { base := some (.reg .rsp), idx := none, disp := .int64 16 }) (.int64 0))
#guard ⸨instr| vinsertf128 $1, %xmm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vinsertf128 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.xmm .mm1)) (.int64 1))
#guard ⸨instr| vextracti128 $1, %ymm2, %xmm3 ⸩ =
  Instr.avx .W64 .W256 (.vextracti128 (.avx (.xmm .mm3)) (.avx (.ymm .mm2)) (.int64 1))
#guard ⸨instr| vextracti128 $1, %ymm2, 16(%rsp) ⸩ =
  Instr.avx .W64 .W256 (.vextracti128
    (.mem { base := some (.reg .rsp), idx := none, disp := .int64 16 }) (.avx (.ymm .mm2)) (.int64 1))
#guard ⸨instr| vextractf128 $0, %ymm2, %xmm3 ⸩ =
  Instr.avx .W64 .W256 (.vextractf128 (.avx (.xmm .mm3)) (.avx (.ymm .mm2)) (.int64 0))

/--
info: ⸨prog|
  vinserti128 $1, 16(%rsp), %ymm2, %ymm3
  vinsertf128 $1, %xmm1, %ymm2, %ymm3
  vextracti128 $1, %ymm2, 16(%rsp)
  vextractf128 $1, %ymm2, %xmm3⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vinserti128 $1, 16(%rsp), %ymm2, %ymm3
  vinsertf128 $1, %xmm1, %ymm2, %ymm3
  vextracti128 $1, %ymm2, 16(%rsp)
  vextractf128 $1, %ymm2, %xmm3
⸩

end lane_insert_extract

section shuffle_blend

#guard ⸨instr| vpshufd $0x1b, %ymm1, %ymm2 ⸩ =
  Instr.avx .W64 .W256 (.vpshufd (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (.int64 0x1b))
#guard ⸨instr| vpshufd $78, (%rax), %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.vpshufd (.avx (.xmm .mm2))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }) (.int64 78))
#guard ⸨instr| vpalignr $8, %xmm1, %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vpalignr (.avx (.xmm .mm3)) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.int64 8))
#guard ⸨instr| vpsrldq $8, %ymm1, %ymm2 ⸩ =
  Instr.avx .W64 .W256 (.vpsrldq (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (.int64 8))
#guard ⸨instr| vpblendd $0xf0, %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vpblend .W32 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (.int64 0xf0))
#guard ⸨instr| vpblendw $0xf0, (%rax), %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vpblend .W16 (.avx (.xmm .mm3)) (.avx (.xmm .mm2))
    (.mem { base := some (.reg .rax), idx := none, disp := .int64 0 }) (.int64 0xf0))
#guard ⸨instr| vblendps $3, 16(%rsp), %xmm2, %xmm3 ⸩ =
  Instr.avx .W64 .W128 (.vblendp .W32 (.avx (.xmm .mm3)) (.avx (.xmm .mm2))
    (.mem { base := some (.reg .rsp), idx := none, disp := .int64 16 }) (.int64 3))
#guard ⸨instr| vblendpd $5, %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vblendp .W64 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (.int64 5))
#guard ⸨instr| vshufps $0x44, %ymm1, %ymm2, %ymm3 ⸩ =
  Instr.avx .W64 .W256 (.vshufp .W32 (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (.int64 0x44))
#guard ⸨instr| vshufpd $1, %xmm1, %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.vshufp .W64 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.avx (.xmm .mm1)) (.int64 1))
#guard ⸨instr| vunpcklpd (%rsi), %xmm1, %xmm1 ⸩ =
  Instr.avx .W64 .W128 (.vunpcklp .W64 (.avx (.xmm .mm1)) (.avx (.xmm .mm1))
    (.mem { base := some (.reg .rsi), idx := none, disp := .int64 0 }))
#guard ⸨instr| vunpckhpd %ymm0, %ymm1, %ymm2 ⸩ =
  Instr.avx .W64 .W256 (.vunpckhp .W64 (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (.avx (.ymm .mm0)))
#guard ⸨instr| vunpcklps %xmm2, %xmm0, %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vunpcklp .W32 (.avx (.xmm .mm0)) (.avx (.xmm .mm0)) (.avx (.xmm .mm2)))
#guard ⸨instr| vmovlhps %xmm0, %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.vmovlhps (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.avx (.xmm .mm0)))

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨prog| vmovlhps %ymm0, %ymm1, %ymm2 ⸩

/--
info: ⸨prog|
  vpshufd $27, 32(%rsp), %ymm2
  vpalignr $8, (%rax), %ymm2, %ymm3
  vpsrldq $4, %xmm1, %xmm2
  vpblendd $240, sym(%rip), %ymm2, %ymm3
  vpblendw $15, %xmm1, %xmm2, %xmm3
  vblendps $1, %ymm1, %ymm2, %ymm3
  vblendpd $2, (%rax), %xmm2, %xmm3
  vshufps $68, %zmm5, %zmm6, %zmm7
  vshufpd $1, 16(%rsp), %ymm2, %ymm3
  vunpcklps %xmm1, %xmm2, %xmm3
  vunpcklpd (%rsi), %xmm1, %xmm1
  vunpckhps %ymm1, %ymm2, %ymm3
  vunpckhpd %ymm0, %ymm1, %ymm2
  vmovlhps %xmm0, %xmm1, %xmm2⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vpshufd $0x1b, 32(%rsp), %ymm2
  vpalignr $8, (%rax), %ymm2, %ymm3
  vpsrldq $4, %xmm1, %xmm2
  vpblendd $0xf0, sym(%rip), %ymm2, %ymm3
  vpblendw $0x0f, %xmm1, %xmm2, %xmm3
  vblendps $1, %ymm1, %ymm2, %ymm3
  vblendpd $2, (%rax), %xmm2, %xmm3
  vshufps $0x44, %zmm5, %zmm6, %zmm7
  vshufpd $1, 16(%rsp), %ymm2, %ymm3
  vunpcklps %xmm1, %xmm2, %xmm3
  vunpcklpd (%rsi), %xmm1, %xmm1
  vunpckhps %ymm1, %ymm2, %ymm3
  vunpckhpd %ymm0, %ymm1, %ymm2
  vmovlhps %xmm0, %xmm1, %xmm2
⸩

end shuffle_blend

section scalar_f64_and_integer_multiply

#guard ⸨instr| vaddsd %xmm2, %xmm1, %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vaddsd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2)))
#guard ⸨instr| vsubsd 8(%rsp), %xmm1, %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vsubsd (.xmm .mm0) (.xmm .mm1)
    (.mem { base := some (.reg .rsp), idx := none, disp := .int64 8 }))
#guard ⸨instr| vroundsd $9, %xmm2, %xmm1, %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vroundsd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2)) (.int64 9))
#guard ⸨instr| vucomisd (%rax), %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vucomisd (.xmm .mm0) (.mem { base := some (.reg .rax), idx := none }))
#guard ⸨instr| vcvttsd2si %xmm0, %eax ⸩ =
  Instr.avx .W64 .W128 (.vcvttsd2si .W32 (.low .rax .W32) (.avx (.xmm .mm0)))
#guard ⸨instr| vcvttsd2siq (%rax), %rbx ⸩ =
  Instr.avx .W64 .W128 (.vcvttsd2si .W64 (.low .rbx .W64) (.mem { base := some (.reg .rax), idx := none }))
#guard ⸨instr| vsubpd %ymm2, %ymm1, %ymm0 ⸩ =
  Instr.avx .W64 .W256 (.vsubpd (.avx (.ymm .mm0)) (.avx (.ymm .mm1)) (.avx (.ymm .mm2)))
#guard ⸨instr| vpmuludq %ymm2, %ymm1, %ymm0 ⸩ =
  Instr.avx .W64 .W256 (.vpmuludq (.avx (.ymm .mm0)) (.avx (.ymm .mm1)) (.avx (.ymm .mm2)))
#guard ⸨instr| vpmulld (%rax), %xmm1, %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vpmull .W32 (.avx (.xmm .mm0)) (.avx (.xmm .mm1))
    (.mem { base := some (.reg .rax), idx := none }))
#guard ⸨instr| vblendvpd %ymm3, %ymm2, %ymm1, %ymm0 ⸩ =
  Instr.avx .W64 .W256 (.vblendvp .W64 (.avx (.ymm .mm0)) (.avx (.ymm .mm1)) (.avx (.ymm .mm2)) (.ymm .mm3))
#guard ⸨instr| vphminposuw %xmm1, %xmm0 ⸩ =
  Instr.avx .W64 .W128 (.vphminposuw (.avx (.xmm .mm0)) (.avx (.xmm .mm1)))
#guard ⸨instr| cltq ⸩ = Instr.regular .W64 .W64 .cbw
#guard ⸨instr| cwtl ⸩ = Instr.regular .W64 .W32 .cbw
#guard ⸨instr| cbtw ⸩ = Instr.regular .W64 .W16 .cbw

/-- error: type error: w128 != w256 -/
#guard_msgs in
#check ⸨instr| vaddsd %ymm2, %ymm1, %ymm0 ⸩

/-- error: type error: w64 != w32 -/
#guard_msgs in
#check ⸨instr| vcvttsd2siq %xmm0, %eax ⸩

/--
info: ⸨prog|
  vmulsd sym(%rip), %xmm0, %xmm0
  vdivsd %xmm2, %xmm1, %xmm0
  vroundsd $1, %xmm0, %xmm0, %xmm0
  vucomisd sym(%rip), %xmm0
  vcvttsd2si %xmm1, %rdx
  vsubpd (%rax), %xmm1, %xmm0
  vpmuludq %ymm2, %ymm1, %ymm0
  vpmulld %xmm2, %xmm1, %xmm0
  vblendvpd %xmm3, (%rax), %xmm1, %xmm0
  vphminposuw (%rax), %xmm0
  cltq
  cwtl
  cbtw⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  vmulsd sym(%rip), %xmm0, %xmm0
  vdivsd %xmm2, %xmm1, %xmm0
  vroundsd $1, %xmm0, %xmm0, %xmm0
  vucomisd sym(%rip), %xmm0
  vcvttsd2si %xmm1, %rdx
  vsubpd (%rax), %xmm1, %xmm0
  vpmuludq %ymm2, %ymm1, %ymm0
  vpmulld %xmm2, %xmm1, %xmm0
  vblendvpd %xmm3, (%rax), %xmm1, %xmm0
  vphminposuw (%rax), %xmm0
  cltq
  cwtl
  cbtw
⸩

end scalar_f64_and_integer_multiply

section sse_legacy_int

#guard ⸨instr| pcmpeqb %xmm1, %xmm2 ⸩ =
  Instr.avx .W64 .W128 (.pcmpeq .W8 (.avx (.xmm .mm2)) (.avx (.xmm .mm1)))
#guard ⸨instr| pmovmskb %xmm0, %eax ⸩ =
  Instr.avx .W64 .W128 (.movmsk .W8 (.low .rax .W32) (.xmm .mm0))
#guard ⸨instr| vtestpd %ymm1, %ymm0 ⸩ =
  Instr.avx .W64 .W256 (.vtestp .W64 (.avx (.ymm .mm0)) (.avx (.ymm .mm1)))

/--
info: ⸨prog|
  pcmpeqb %xmm1, %xmm2
  pcmpeqd (%rax), %xmm3
  pcmpgtq %xmm4, %xmm5
  pmovmskb %xmm0, %eax
  movmskps %xmm1, %ecx
  movmskpd %xmm2, %edx
  pshuflw $27, %xmm1, %xmm2
  pshufhw $0, (%rax), %xmm3
  vtestps %ymm1, %ymm0
  vtestpd (%rax), %xmm2⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  pcmpeqb %xmm1, %xmm2
  pcmpeqd (%rax), %xmm3
  pcmpgtq %xmm4, %xmm5
  pmovmskb %xmm0, %eax
  movmskps %xmm1, %ecx
  movmskpd %xmm2, %edx
  pshuflw $0x1b, %xmm1, %xmm2
  pshufhw $0, (%rax), %xmm3
  vtestps %ymm1, %ymm0
  vtestpd (%rax), %xmm2
⸩

end sse_legacy_int

section nop_and_align

#guard ⸨prog|
    nop
    nop 5
    nop (%rax)
    nopl (%rax)
    nopw 0(%rax, %rax, 1)
    nop %eax
    nopq %rax
    .align 16
    .align 16, 0x90
    .nop
    .nop 4
    .nops 5
    .nops 0
  ⸩ = [
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .instr (.regular .W64 .W64 .nop),
    .align 16 none,
    .align 16 (some 0x90),
    .nop none,
    .nop (some 4),
    .nops 5,
    .nops 0
  ]

#guard ⸨instr| nop ⸩ = Instr.regular .W64 .W64 .nop
#guard ⸨instr| nopl (%rax) ⸩ = Instr.regular .W64 .W64 .nop
#guard ⸨dir| .align 16 ⸩ = .align 16 none
#guard ⸨dir| .align 16, 0x90 ⸩ = .align 16 (some 0x90)
#guard ⸨dir| .nop ⸩ = .nop none
#guard ⸨dir| .nop 4 ⸩ = .nop (some 4)
#guard ⸨dir| .nops 5 ⸩ = .nops 5

/--
info: ⸨prog|
  nop
  nop
  .align 16
  .align 16, 144
  .nop
  .nop 4
  .nops 5
  .align_lbl:
  .nop_lbl:
  .nops_lbl:
  ret⸩ : List _root_.Directive
-/
#guard_msgs in
#check ⸨prog|
  nop
  nopl 0(%rax, %rax, 1)
  .align 16
  .align 16, 0x90
  .nop
  .nop 4
  .nops 5
.align_lbl:
.nop_lbl:
.nops_lbl:
  ret
⸩

run_meta do
  assert! ← [⸨prog|
    nop
    .align 16
    .align 16, 0x90
    .nop
    .nop 4
    .nops 5
    .nops 0
  ⸩].allM agreesWithCombinatorParser

local elab "elabX64Nop% " s:str : term => elabX64 s.getString

/-- error: <input>:1:5: unexpected element; expected ';' or numeral -/
#guard_msgs in
#check elabX64Nop% ".nop foo"

/-- error: <input>:1:5: unexpected end of input; expected numeral -/
#guard_msgs in
#check elabX64Nop% ".nops"

/-- error: <input>:1:6: unexpected end of input; expected numeral -/
#guard_msgs in
#check elabX64Nop% ".align"

/-- error: <input>:1:4: unexpected end of input -/
#guard_msgs in
#check elabX64Nop% "nopw"

/-- error: <input>:1:4: unexpected element; expected ';' -/
#guard_msgs in
#check elabX64Nop% "nop $1"

end nop_and_align

section starred_indirect_targets

example : ⸨prog|
  call *%rax
  callq *(%rsp)
  call *foo(%rip)
  jmp *%r11
  jmpq *8(%rax)
  jmp *-8(%rsp)
  jmp *(, %rax, 8)
  jmp *(%eax)
  jmp *4096
  jmp *sym ⸩ =
  [.instr (.regular .W64 .W64 (.call (.reg .rax))),
   .instr (.regular .W64 .W64 (.call (.mem ⟨some (.reg .rsp), none, .int64 0⟩))),
   .instr (.regular .W64 .W64 (.call (.mem ⟨some .rip, none, .sub (.label "foo") .after_current_instruction⟩))),
   .instr (.regular .W64 .W64 (.jmp (.reg .r11))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨some (.reg .rax), none, .int64 8⟩))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨some (.reg .rsp), none, .int64 (-8)⟩))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨none, some ⟨.rax, .W64⟩, .int64 0⟩))),
   .instr (.regular .W32 .W64 (.jmp (.mem ⟨some (.reg .rax), none, .int64 0⟩))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨none, none, .int64 4096⟩))),
   .instr (.regular .W64 .W64 (.jmp (.mem ⟨none, none, .label "sym"⟩)))] := rfl

example : ⸨prog|
  call %rax
  callq (%rsp)
  call foo(%rip)
  jmp %r11
  jmpq 8(%rax)
  jmp -8(%rsp)
  jmp (, %rax, 8) ⸩ = ⸨prog|
  call *%rax
  call *(%rsp)
  call *foo(%rip)
  jmp *%r11
  jmp *8(%rax)
  jmp *-8(%rsp)
  jmp *(, %rax, 8) ⸩ := rfl

run_meta do
  let e ← (elabX64 "
    call %rax
    callq (%rsp)
    call foo(%rip)
    jmp %r11
    jmpq 8(%rax)
    jmp *-8(%rsp)
    jmp (, %rax, 8)
    jmp *(%eax)
    jmp *4096
    jmp *sym
    call sym
    jmp sym
  ").run'
  let actual := (← PrettyPrinter.ppExpr e).pretty
  let expected := "⸨prog|\n  call *%rax\n  call *(%rsp)\n  call *foo(%rip)\n  jmp *%r11\n  jmp *8(%rax)\n  jmp *-8(%rsp)\n  jmp *(, %rax, 8)\n  jmp *(%eax)\n  jmp *4096\n  jmp *sym\n  call sym\n  jmp sym⸩"
  unless actual == expected do
    throwError s!"unexpected delaboration:\n{actual}"

run_meta do
  for (src, expected) in [
    ("call 0x10", "absolute branch targets are not supported"),
    ("jmp 0x10", "absolute branch targets are not supported"),
    ("jmp *%eax", "expected a 64-bit register in relative addressing position")
  ] do
    let err? ← try
      let _ ← (elabX64 src).run'
      pure none
    catch e =>
      pure (some (← e.toMessageData.toString))
    unless err? == some expected do
      throwError s!"{src}: expected {repr expected}, got {repr err?}"

run_meta do
  assert! ← [⸨prog|
    call *%rax
    call *(%rsp)
    call *foo(%rip)
    jmp *%r11
    jmp *8(%rax)
    jmp *-8(%rsp)
    jmp *(, %rax, 8)
    jmp *(%eax)
    jmp *4096
    jmp *sym
  ⸩].allM agreesWithCombinatorParser

-- A jump table: a label displacement on an index without a base.
/-- info: ⸨instr| jmp *sym(, %rax, 8) ⸩ : Instr -/
#guard_msgs in
#check ⸨instr| jmpq *sym(,%rax,8) ⸩

-- `*` marks a branch target only.
run_meta do
  for source in ["movq *%rax, %rbx", "movq *(%rax), %rbx", "pushq *%rax", "addq *sym, %rax"] do
    let rejected ← try
      let _ ← Kraken.X64.Parser.Meta.parse source
      pure false
    catch _ => pure true
    unless rejected do throwError "accepted '*' outside a branch target: {source}"

end starred_indirect_targets

end Tests
