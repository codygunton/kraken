module

public import Kraken.StateCfg
import Kraken.X64.Parser

open Kraken.X64.Parser
open Std.WP
open Lean.Order
open scoped Program.WP

set_option experimental.vcgen true

namespace State.BitLength

/-- leanVM's `native_vm::field::bit_length` (pinned `vm-x86_64.s`), without its `retq`. -/
def bitLengthProg : Program := ⸨prog|
  xorl %eax, %eax
  movq %rdi, %rcx
  shrq $32, %rcx
  setne %al
  cmove %rdi, %rcx
  shll $5, %eax
  xorl %edx, %edx
  movq %rcx, %rsi
  shrq $16, %rsi
  cmove %rcx, %rsi
  setne %dl
  shll $4, %edx
  orl %eax, %edx
  xorl %eax, %eax
  movq %rsi, %rcx
  shrq $8, %rcx
  setne %al
  leal (%rdx,%rax,8), %eax
  cmove %rsi, %rcx
  xorl %edx, %edx
  movq %rcx, %rsi
  shrq $4, %rsi
  setne %dl
  cmove %rcx, %rsi
  leal (%rax,%rdx,4), %eax
  xorl %ecx, %ecx
  movq %rsi, %rdx
  shrq $2, %rdx
  setne %cl
  leal (%rax,%rcx,2), %ecx
  cmove %rsi, %rdx
  xorl %eax, %eax
  cmpq $2, %rdx
  setae %al
  orq %rcx, %rax
  cmpq $1, %rdx
  sbbq $-1, %rax
⸩

/-! ## The instruction forms `bit_length` needs beyond `Program.WP.Spec` -/

namespace Spec

variable [Host] [FunDecls] {Q : Unit → MachineData → Prop} {E : Int64 → MachineData → Prop}

local macro "run_step" : tactic =>
  `(tactic| simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp,
      RegOrMem.interp, RelRegOrMem.interp, ConstExpr.interp, MachineData.set, MachineData.setReg,
      Reg64s.get_low_W64, Reg64s.set_low_W64, Reg64s.get_low_W32, Reg64s.set_low_W32,
      Effects.All, Effects.All_require_read_access, Effects.All_require_write_access, ite_true])

/-- `shrq $i, %r`, the count nonzero: CF, OF and AF left open. -/
@[spec] theorem shr_reg_imm (asz : Width) (r : Reg64) (i : Int64) :
    ⦃ fun s =>
        i.toBitVec.toNat % 64 ≠ 0 ∧ ∀ cf af of : Bool, Q () { s with
          regs := s.regs.set64 r ((s.regs.get64 r).ushiftRight (i.toBitVec.toNat % 64))
          status := StatusFlags.from_result ((s.regs.get64 r).ushiftRight (i.toBitVec.toNat % 64)) ⟨cf, af, of⟩ } ⦄
      ((@Kraken.Directive.instr Instr ConstExpr) (.regular asz .W64 (.shr (.reg (.low r .W64)) (.imm8 (.int64 i)))))
    ⦃ Q; E ⦄ := by
  refine Triple.intro fun s ⟨hz, hq⟩ => Program.wp_single fun _ _ _ _ hn _ => ?_
  have hc : ∀ (L : Labels) rng,
      @ShiftCountExpr.interpMasked L (.imm8 (.int64 i)) s rng Width.W64
        = i.toBitVec.toNat % 64 := fun _ _ => by
    show (i.toBitVec.take 8).toNat &&& (2 ^ 6 - 1) = _
    rw [BitVec.take, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, Reg64s.get_low_W64, Reg64s.set_low_W64, hc, hz,
    beq_iff_eq, ite_false, Effects.All, Effects.All_require_read_access, Effects.All_require_write_access]
  repeat (first | exact hn _ (hq _ _ _) | intro _ | split | simp only [Effects.All, Effects.All_require_read_access, Effects.All_require_write_access])

/-- `set<cc> %r8`. -/
@[spec] theorem setcc_reg8 (asz : Width) (cc : CondCode) (r : Reg64) :
    ⦃ fun s => Q () { s with regs := s.regs.set64 r ((s.regs.get64 r).replaceLow (BitVec.ofNat 8 (cc.interp s.status).toNat)) } ⦄
      ((@Kraken.Directive.instr Instr ConstExpr) (.regular asz .W8 (.setcc cc (.reg (.low r .W8)))))
    ⦃ Q; E ⦄ :=
  Triple.intro fun _ hq => Program.wp_single fun _ _ _ _ hn _ => by
    run_step; simp only [Reg64s.set_low_W8]; exact hn _ hq

/-- `cmov<cc> %rs, %rd`. -/
@[spec] theorem cmovcc_reg_reg (asz : Width) (cc : CondCode) (rd rs : Reg64) :
    ⦃ fun s => Q () { s with regs := s.regs.set64 rd (if cc.interp s.status then s.regs.get64 rs else s.regs.get64 rd) } ⦄
      ((@Kraken.Directive.instr Instr ConstExpr) (.regular asz .W64 (.cmovcc cc (.low rd .W64) (.reg (.low rs .W64)))))
    ⦃ Q; E ⦄ :=
  Triple.intro fun _ hq => Program.wp_single fun _ _ _ _ hn _ => by run_step; exact hn _ hq

/-- `orl %rs32, %rd32`. -/
@[spec] theorem or_reg32_reg32 (asz : Width) (rd rs : Reg64) :
    ⦃ fun s =>
        ∀ af : Bool,
          Q () { s with regs := s.regs.set64 rd (((s.regs.get64 rd).take 32 ||| (s.regs.get64 rs).take 32).zeroExtend 64), status := StatusFlags.ofLogic ((s.regs.get64 rd).take 32 ||| (s.regs.get64 rs).take 32) af } ⦄
      ((@Kraken.Directive.instr Instr ConstExpr) (.regular asz .W32
          (.or (.reg (.low rd .W32)) (.regOrMem (.reg (.low rs .W32))))))
    ⦃ Q; E ⦄ :=
  Triple.intro fun _ hq => Program.wp_single fun _ _ _ _ hn _ => by
    run_step; exact fun af => hn _ (hq af)

/-- `orq %rs, %rd`. -/
@[spec] theorem or_reg_reg (asz : Width) (rd rs : Reg64) :
    ⦃ fun s =>
        ∀ af : Bool, Q () { s with regs := s.regs.set64 rd (s.regs.get64 rd ||| s.regs.get64 rs), status := StatusFlags.ofLogic (s.regs.get64 rd ||| s.regs.get64 rs) af } ⦄
      ((@Kraken.Directive.instr Instr ConstExpr) (.regular asz .W64
          (.or (.reg (.low rd .W64)) (.regOrMem (.reg (.low rs .W64))))))
    ⦃ Q; E ⦄ :=
  Triple.intro fun _ hq => Program.wp_single fun _ _ _ _ hn _ => by
    run_step; exact fun af => hn _ (hq af)

omit [Host] [FunDecls] in
/-- The address of `(b, i, scale)`, at 64-bit address size. -/
theorem AddrExpr.interp_bi [L : Labels] (b i : Reg64) (sc : Width) (regs : Reg64s)
    (rng : Std.Rco Int64) :
    AddrExpr.interp (address_size := .mk .W64) (a := ⟨some (.reg b), some ⟨i, sc⟩, .int64 0⟩) regs rng
      = regs.get64 b + regs.get64 i * BitVec.ofNat 64 sc.bytes := by
  simp only [AddrExpr.interp, ConstExpr.interp, BitVec.toAddressSize, Reg64s.get64]
  have htake : ∀ x : BitVec 64, x.take Width.W64.bits = x := by
    intro x
    simp [BitVec.take, BitVec.extractLsb']
  rw [htake, htake]
  have hsigned : ∀ x : BitVec 64, x.signed = x.toInt := fun _ => rfl
  rw [hsigned, hsigned, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt,
    BitVec.ofInt_toInt]
  simp

/-- `leal (%b, %i, scale), %rd32`. -/
@[spec] theorem lea_reg32_bi (rd b i : Reg64) (sc : Width) :
    ⦃ fun s => Q () { s with regs := s.regs.set64 rd (((s.regs.get64 b + s.regs.get64 i * BitVec.ofNat 64 sc.bytes).setWidth 32).zeroExtend 64) } ⦄
      ((@Kraken.Directive.instr Instr ConstExpr) (.regular .W64 .W32
          (.lea (.low rd .W32) ⟨some (.reg b), some ⟨i, sc⟩, .int64 0⟩)))
    ⦃ Q; E ⦄ :=
  Triple.intro fun _ hq => Program.wp_single fun _ _ _ _ hn _ => by
    run_step
    rw [AddrExpr.interp_bi]
    exact hn _ hq

/-- `sbbq $i, %r`. -/
@[spec] theorem sbb_reg_imm (asz : Width) (r : Reg64) (i : Int64) :
    ⦃ fun s =>
        ∀ st : StatusFlags, Q () { s with regs := s.regs.set64 r (s.regs.get64 r - BitVec.setWidth 64 i.toBitVec - BitVec.ofNat 64 s.status.cf.toNat), status := st } ⦄
      ((@Kraken.Directive.instr Instr ConstExpr) (.regular asz .W64 (.sbb (.reg (.low r .W64)) (.imm (.int64 i)))))
    ⦃ Q; E ⦄ :=
  Triple.intro fun _ hq => Program.wp_single fun _ _ _ _ hn _ => by
    run_step
    exact hn _ (hq _)

end Spec

/-- The Rust transcription (leanVM `NativeRustcVm.Field.bitLengthStep`). -/
def step (s : Nat) (p : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  if p.2 >>> s ≠ 0 then (p.1 + BitVec.ofNat 64 s, p.2 >>> s) else p

theorem step_fst (s : Nat) (p : BitVec 64 × BitVec 64) :
    (step s p).1 = if p.2 >>> s = 0 then p.1 else p.1 + BitVec.ofNat 64 s := by
  unfold step; split <;> simp_all

theorem step_snd (s : Nat) (p : BitVec 64 × BitVec 64) :
    (step s p).2 = if p.2 >>> s = 0 then p.2 else p.2 >>> s := by
  unfold step; split <;> simp_all

/-- The Rust transcription (leanVM `NativeRustcVm.Field.bitLength`). -/
def bitLength (v : BitVec 64) : BitVec 64 :=
  let p := step 1 (step 2 (step 4 (step 8 (step 16 (step 32 (0#64, v))))))
  p.1 + if p.2 ≠ 0 then 1#64 else 0#64

/-- What `bit_length` leaves at its fall-through: the transcription's value in RAX, the stack pointer,
the callee-saved registers and memory unchanged. -/
abbrev Post (s : MachineData) (s' : MachineState) : Prop :=
  s'.data.regs.get64 .rax = bitLength (s.regs.get64 .rdi)
  ∧ s'.data.regs.get64 .rsp = s.regs.get64 .rsp ∧ s'.data.regs.get64 .rbx = s.regs.get64 .rbx
  ∧ s'.data.regs.get64 .rbp = s.regs.get64 .rbp ∧ s'.data.regs.get64 .r12 = s.regs.get64 .r12
  ∧ s'.data.regs.get64 .r13 = s.regs.get64 .r13 ∧ s'.data.regs.get64 .r14 = s.regs.get64 .r14
  ∧ s'.data.regs.get64 .r15 = s.regs.get64 .r15 ∧ s'.data.dmem = s.dmem

/-- `bitLength_correct` with the verification condition closed by `bv_decide`, whose proof
rests on `Lean.ofReduceBool` (the compiler's evaluation of the LRAT checker). -/
theorem bitLength_correct_native [Host] (hp : bitLengthProg.IsInfix Host.prog) (s : MachineData) :
    Eventually (step1 Host.exe) (Post s) ⟨s, startAddr hp⟩ := by
  apply Program.WP.step1_of_wp hp
  vcgen [bitLengthProg]
  all_goals
    simp +zetaDelta only [CondCode.interp, StatusFlags.zf_from_result, StatusFlags.cf_ofSub,
      BitVec.replaceLow, BitVec.drop, BitVec.take, bitLength, step_fst, step_snd]
    bv_decide

theorem ush (v : BitVec 64) (s : Nat) : v.ushiftRight s = v >>> s := rfl

theorem bv_beq (a b : BitVec 64) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem usub2 (v : BitVec 64) : v.usubOverflow 2#64 = decide (v >>> 1 = 0#64) := by
  simp only [BitVec.usubOverflow, Bool.decide_eq_true]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← BitVec.toNat_inj,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp <;> omega

theorem usub1 (v : BitVec 64) : v.usubOverflow 1#64 = decide (v = 0#64) := by
  simp only [BitVec.usubOverflow]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp <;> omega

/-- **`bit_length` computes the transcription's bit length**, checked by the kernel alone. -/
theorem bitLength_correct [Host] (hp : bitLengthProg.IsInfix Host.prog) (s : MachineData) :
    Eventually (step1 Host.exe) (Post s) ⟨s, startAddr hp⟩ := by
  apply Program.WP.step1_of_wp hp
  vcgen [bitLengthProg]
  all_goals
    simp +zetaDelta only [CondCode.interp, StatusFlags.zf_from_result, StatusFlags.cf_ofSub,
      BitVec.replaceLow, BitVec.drop, BitVec.take, bitLength, step_fst, step_snd, ush,
      beq_iff_eq, BitVec.zero_eq]
    generalize s.regs.rdi.toBitVec = x
    simp only [bv_beq, usub2, usub1, BitVec.ofNat_eq_ofNat]
    generalize (if x >>> 32 = 0#64 then x else x >>> 32) = v1
    generalize (if v1 >>> 16 = 0#64 then v1 else v1 >>> 16) = v2
    generalize (if v2 >>> 8 = 0#64 then v2 else v2 >>> 8) = v3
    generalize (if v3 >>> 4 = 0#64 then v3 else v3 >>> 4) = v4
    generalize (if v4 >>> 2 = 0#64 then v4 else v4 >>> 2) = v5
    by_cases h1 : x >>> 32 = 0#64 <;> by_cases h2 : v1 >>> 16 = 0#64 <;> by_cases h3 : v2 >>> 8 = 0#64 <;>
      by_cases h4 : v3 >>> 4 = 0#64 <;> by_cases h5 : v4 >>> 2 = 0#64 <;> by_cases h6 : v5 >>> 1 = 0#64 <;>
      by_cases h7 : v5 = 0#64 <;> simp_all <;> decide

end State.BitLength

#print axioms State.BitLength.bitLength_correct
