module

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
meta import Kraken.X64.Parser
import Kraken.Tactics

open Kraken (Labels)
open Kraken.X64 (Operation)

/-! Concrete-evaluation tests of semantics that the native asm tests can't observe. -/

private partial def accessChecks :
    Effects → Option (List (Nat × Nat) × List (Nat × Nat))
  | .done _ => some ([], [])
  | .require_read_access p ok => (accessChecks (ok ())).map fun (rs, ws) => ((p.lower.val, p.upper.val) :: rs, ws)
  | .require_write_access p ok => (accessChecks (ok ())).map fun (rs, ws) => (rs, (p.lower.val, p.upper.val) :: ws)
  | .require_exec_access _ ok => accessChecks (ok ())
  | @Kraken.Effects.undefined _ _ t cont => accessChecks (cont (t.from_hash 0))
  | _ => none

/-- 64 bytes of data memory at `0x1000`. -/
private def s : MachineData := { dmem := (List.replicate 64 0).At 0x1000 }

#guard accessChecks (s.loadAvx 0x1000 .W128 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0x1000, 0x1010)], [])
#guard accessChecks (s.loadAvx 0x1000 .W256 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0x1000, 0x1020)], [])
#guard accessChecks (s.loadAvx 0x1000 .W512 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0x1000, 0x1040)], [])
#guard accessChecks (s.storeAvx (w := .W128) 0x1000 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0x1000, 0x1010)])
#guard accessChecks (s.storeAvx (w := .W256) 0x1000 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0x1000, 0x1020)])
#guard accessChecks (s.storeAvx (w := .W512) 0x1000 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0x1000, 0x1040)])

#guard ([Width.W8, .W16, .W32, .W64].all fun w =>
  accessChecks (s.load 0x1000 w fun _ s => .done ⟨s, 0⟩) ==
    some ([(0x1000, 0x1000 + w.bytes)], []) &&
  accessChecks (s.store (w := w) 0x1000 0 fun s => .done ⟨s, 0⟩) ==
    some ([], [(0x1000, 0x1000 + w.bytes)]))

#guard accessChecks (s.loadAvx 0x1001 .W128 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0x1001, 0x1011)], [])
#guard match s.loadAvx 0x1001 .W128 (fun _ s => .done ⟨s, 0⟩) (checkAlign := true) with
  | .gp_unaligned addr bytes => addr == 0x1001 && bytes == 16
  | _ => false
#guard match s.storeAvx (w := .W128) 0x1001 0 (fun s => .done ⟨s, 0⟩) (checkAlign := true) with
  | .gp_unaligned addr bytes => addr == 0x1001 && bytes == 16
  | _ => false

private def wrapping : MachineData :=
  { dmem := (List.replicate 64 0).At 0xfffffffffffffff8 }

#guard accessChecks (wrapping.load 0xffffffffffffffff .W8 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0xffffffffffffffff, UInt64.size)], [])
#guard accessChecks (wrapping.loadAvx 0xfffffffffffffff8 .W128 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0xfffffffffffffff8, UInt64.size), (0, 8)], [])
#guard accessChecks (wrapping.storeAvx (w := .W128) 0xfffffffffffffff8 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0xfffffffffffffff8, UInt64.size), (0, 8)])

/-! `cld`/`std` write only the direction flag. -/

private def runOp (op : Operation .W64) (s : MachineData) : Option MachineData :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ s (fun s => .done ⟨s, 1⟩) (fun _ _ => .unimplemented "jump") with
  | .done st => some st.data
  | _ => none

/-- A state with every status flag set and some register and memory contents. -/
private def busy : MachineData :=
  { s with regs := { rax := 7 }, status := .mk true true true true true true }

#guard runOp .std busy == some { busy with df := true }
#guard runOp .cld { busy with df := true } == some busy
#guard runOp .cld busy == some busy
#guard (runOp .std busy >>= runOp .std) == some { busy with df := true }
#guard (runOp .std busy >>= runOp .cld) == some busy

#guard ([PrefetchLevel.t0, .t1, .t2, .nta].all fun h =>
  runOp (.prefetch h ⟨none, none, .int64 0⟩) busy == some busy &&
  letI : Labels := ⟨fun _ => none⟩
  letI : AddressSize := ⟨.W64⟩
  accessChecks (Operation.interp (w := .W64) (.prefetch h ⟨none, none, .int64 0⟩) ⟨0, 1⟩ busy
    (fun s => .done ⟨s, 1⟩) (fun _ _ => .unimplemented "jump")) == some ([], []))

#guard ([Operation.pause, .fence .l, .fence .s, .fence .m].all fun op => runOp op busy == some busy)

/-! `interp!` and `jcc` resolve labels through the `Labels` instance. -/

@[instance_reducible] private def known : Labels := ⟨fun l => if l == "known" then some 16 else none⟩

#guard (letI := known; ConstExpr.interp! (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == 20

#guard match (letI := known; letI : AddressSize := ⟨.W64⟩
    Operation.interp (w := .W64) (.jcc .z "known") ⟨0, 2⟩ { s with status := { s.status with zf := true } } (fun st => .done ⟨st, 2⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.pc == 16
  | _ => false

/-! An indirect `call` or `jmp` reads its 64-bit target before `call` pushes the address of the next
instruction. -/

/-- `rax = 0x8000` and `rsp = 0x1020`; the quadwords at `0x1000`, `0x1018` and `0x1020` hold
`0x5000`, `0x6000` and `0x9000`. -/
private def branchState : MachineData :=
  { s with
    dmem := Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem 0x1000 8 0x5000) 0x1018 8 0x6000)
      0x1020 8 0x9000
    regs := { rax := 0x8000, rsp := 0x1020 } }

/-- Runs `i` at `[0x20, 0x26)` from `branchState`, returning the state it jumps to. -/
private def runBranch (i : Instr) : Option MachineState :=
  let : Labels := ⟨fun _ => none⟩
  ((i.interp branchState ⟨0x20, 0x26⟩ (fun _ => .unimplemented "fall through")
    (fun a s => .done ⟨s, a⟩)).run 0).toOption

/-- `i` jumps to `target` with the return address `0x26` pushed below `rsp`. -/
private def callsTo (i : Instr) (target : Int64) : Bool :=
  (runBranch i).any fun st =>
    st.pc == target && st.data.regs.rsp == 0x1018 && Mem.loadInt st.data.dmem 0x1018 8 == some 0x26

#guard (runBranch ⸨instr| jmp *%rax ⸩).any fun st => st.pc == 0x8000 && st.data == branchState
#guard (runBranch ⸨instr| jmp *(%rsp) ⸩).any fun st => st.pc == 0x9000 && st.data == branchState
#guard callsTo ⸨instr| call *%rax ⸩ 0x8000
-- The target is the old `rsp`, or memory read before the return address overwrites it.
#guard callsTo ⸨instr| call *%rsp ⸩ 0x1020
#guard callsTo ⸨instr| call *(%rsp) ⸩ 0x9000
#guard callsTo ⸨instr| call *-8(%rsp) ⸩ 0x6000
-- A 32-bit address still loads a 64-bit target.
#guard callsTo ⸨instr| call *(%esp) ⸩ 0x9000
-- `%rip` is the address of the next instruction: `0x26 + 0xfda = 0x1000`.
#guard callsTo ⸨instr| call *0xfda(%rip) ⸩ 0x5000

/-! `toBitVec32x4` and `ofBitVec32x4` order the dwords from the lowest up. -/

#guard (0x33333333_22222222_11111111_00000000#128).toBitVec32x4 ==
  (0x00000000#32, 0x11111111#32, 0x22222222#32, 0x33333333#32)
#guard BitVec.ofBitVec32x4 (0x00000000#32, 0x11111111#32, 0x22222222#32, 0x33333333#32) ==
  0x33333333_22222222_11111111_00000000#128

/-! `toLanes` and `Lanes.toBitVec` order the lanes from the lowest up, at other widths too. -/

#guard (0x33333333_33333333_22222222_22222222_11111111_11111111_00000000_00000000#256).toLanes .W64 ==
  (0x00000000_00000000#64, 0x11111111_11111111#64, 0x22222222_22222222#64, 0x33333333_33333333#64)
#guard Lanes.toBitVec (laneW := .W128) (simdW := .W256) (1#128, 2#128) == (2#256 <<< 128 ||| 1#256)

/-! A vector has no lanes as wide as itself. -/

-- The substring stops at `grind`: Lean v4.36 reports "`grind` failed" and its goal, v4.37 "`grind`
-- has failed".
/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: `grind`
-/
#guard_msgs (substring := true) in
example (x : BitVec 128) := x.toLanes .W128 (simdW := .W128)

private def runDiv (prog : Program) : Option String :=
  let exe := Program.fakeLayout ([.label "start"] ++ prog ++ [.label "end"])
  let r : Except String Unit := do
    let some start := exe.labels.label? "start" | throw "missing start"
    let stop := exe.labels.label? "end"
    let _ ← exe.eval ⟨{}, start⟩ (fun s => some s.pc == stop)
  match r with | .ok () => none | .error e => some e

private def divideError : Option String := some "#DE: Divide error"

#guard runDiv ⸨prog| movq $5, %rax; divq %rcx ⸩ == divideError
#guard runDiv ⸨prog| movabsq $0x3333333300000000, %rcx; movl $5, %eax; divl %ecx ⸩ == divideError
#guard runDiv ⸨prog| movq $5, %rax; idivb %cl ⸩ == divideError
#guard runDiv ⸨prog| movq $1, %rdx; movq $1, %rcx; divq %rcx ⸩ == divideError
#guard runDiv ⸨prog| movl $1, %edx; movl $0, %eax; movl $1, %ecx; divl %ecx ⸩ == divideError
#guard runDiv ⸨prog| movw $1, %dx; movw $0, %ax; movw $1, %cx; divw %cx ⸩ == divideError
#guard runDiv ⸨prog| movw $0x100, %ax; movb $1, %cl; divb %cl ⸩ == divideError
#guard runDiv ⸨prog| movq $1, %rdx; divq %rdx ⸩ == divideError
#guard runDiv ⸨prog| movq $-1, %rdx; movabsq $0x8000000000000000, %rax; movq $-1, %rcx; idivq %rcx ⸩ ==
  divideError
#guard runDiv ⸨prog| movl $-1, %edx; movl $0x80000000, %eax; movl $-1, %ecx; idivl %ecx ⸩ ==
  divideError
#guard runDiv ⸨prog| movw $-1, %dx; movw $-32768, %ax; movw $-1, %cx; idivw %cx ⸩ == divideError
#guard runDiv ⸨prog| movw $-128, %ax; movb $-1, %cl; idivb %cl ⸩ == divideError
#guard runDiv ⸨prog| movl $0x80000000, %eax; movl $1, %ecx; idivl %ecx ⸩ == divideError
#guard runDiv ⸨prog| movw $-258, %ax; movb $2, %cl; idivb %cl ⸩ == divideError
#guard runDiv ⸨prog| movq $-1, %rax; movq $-1, %rdx; movq $-1, %rcx; divq %rcx ⸩ == divideError

-- `ud2` raises an invalid-opcode exception.
#guard runDiv ⸨prog| movq $1, %rax; ud2 ⸩ == some "#UD: Invalid opcode"

#guard match (letI : Labels := ⟨fun _ => none⟩; letI : AddressSize := ⟨.W64⟩
    Operation.interp (w := .W64) (.div (.reg (.low .rcx .W64))) ⟨0, 3⟩ {}
      (fun st => .done ⟨st, 3⟩) (fun a st => .done ⟨st, a⟩)) with
  | .divide_error => true
  | _ => false

example (s : MachineData) (hrcx : s.regs.rcx = 0) :
    ¬ (letI : Labels := ⟨fun _ => none⟩; letI : AddressSize := ⟨.W64⟩
      Operation.interp (w := .W64) (.div (.reg (.low .rcx .W64))) ⟨0, 3⟩ s
        (fun st => .done ⟨st, 3⟩) (fun a st => .done ⟨st, a⟩)).All (fun _ => True) := by
  simp only [Operation.interp, RegOrMem.interp, Reg64s.get, Reg64s.get64, Reg.base, Reg.offset,
    hrcx, UInt64.toBitVec_zero]
  rw [show (((0#64).drop 0).take Width.W64.bits == 0) = true from rfl]
  simp [Kraken.Effects.All]

private def divqStepProg : Program := ⸨prog| divq %rcx ⸩

example [layout : Kraken.WellFormedLayout divqStepProg] (s : MachineData)
    (hrdx : s.regs.rdx = 0) (hrcx : s.regs.rcx ≠ 0) :
    Eventually (step1 divqStepProg.toExecutable)
      (fun st =>
        st.pc = divqStepProg.toExecutable.addrOf divqStepProg.length ∧
        st.data.regs.rax = s.regs.rax / s.regs.rcx ∧
        st.data.regs.rdx = s.regs.rax % s.regs.rcx ∧
        st.data.regs.rbx = s.regs.rbx ∧
        st.data.df = s.df ∧
        st.data.dmem = s.dmem)
      ⟨s, layout.start⟩ := by
  kprologue divqStepProg with s
  sym => kstep; tactic =>
  split
  · exfalso
    have hlt : rax.toNat / rcx.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) rax.toNat_lt_size
    have hne : rcx.toBitVec ≠ 0#64 := fun h => hrcx (UInt64.eq_of_toBitVec_eq h)
    grind
  · intro _
    refine Eventually.done _ ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; grind [BitVec.toNat_udiv]
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; grind [BitVec.toNat_umod]

-- A TLS offset such as `x@DTPOFF` is the value its label resolves to.
#guard match (letI : Labels := ⟨fun l => if l == "x@DTPOFF" then some 16 else none⟩
    letI : AddressSize := ⟨.W64⟩
    Operation.interp (w := .W64) (.lea (.low .rax .W64) ⸨mem| x@DTPOFF+1(%r12) ⸩) ⟨0, 3⟩
      { regs := { r12 := 0x1000 } } (fun st => .done ⟨st, 3⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.data.regs.rax == 0x1011
  | _ => false

/-! `vmovdqa` faults on a memory operand not aligned to its width, and `vmovdqu` does not. -/

private def runAvx {w} (op : AvxOperation w) : Effects :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  op.interp ⟨0, 1⟩ s (fun s => .done ⟨s, 1⟩)

private def at0x1010 {w} : AvxRegOrMem w := .mem { base := none, idx := none, disp := .int64 0x1010 }

#guard match runAvx (w := .W256) (.vmovdqa (.avx (.ymm .mm0)) at0x1010) with
  | .gp_unaligned addr bytes => addr == 0x1010 && bytes == 32
  | _ => false
#guard match runAvx (w := .W256) (.vmovdqa at0x1010 (.avx (.ymm .mm0))) with
  | .gp_unaligned addr bytes => addr == 0x1010 && bytes == 32
  | _ => false
#guard match runAvx (w := .W128) (.vmovdqa (.avx (.xmm .mm0)) at0x1010) with
  | .require_read_access .. => true
  | _ => false
#guard match runAvx (w := .W256) (.vmovdqu (.avx (.ymm .mm0)) at0x1010) with
  | .require_read_access .. => true
  | _ => false

/-! An arithmetic right shift fills each lane with its sign bit, also for a count of the lane width or more. -/

private def shiftResult {w} (st : MachineData) (op : AvxOperation w) (r : AvxReg .W512) : Option (BitVec 512) :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ st (fun s => .done ⟨s, 1⟩) with
  | .done st => some (st.data.zmms.get r)
  | _ => none

#guard
  let st : MachineData := { zmms := ({} : RegZmms).set (.xmm .mm1) 0x80000000_7fffffff_f0000000_00000010#128 }
  let run (c : Int64) := shiftResult st (w := .W128)
    (.vpsra .W32 (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.imm8 (.int64 c))) (.zmm .mm0)
  run 4 == some ((0xf8000000_07ffffff_ff000000_00000001#128).zeroExtend 512) &&
  run 32 == some ((0xffffffff_00000000_ffffffff_00000000#128).zeroExtend 512) &&
  run 200 == some ((0xffffffff_00000000_ffffffff_00000000#128).zeroExtend 512)

/-! A shift count in memory is 128 bits wide whatever the operation width. -/

#guard accessChecks (runAvx (w := .W512)
    (.vpsll .W32 (.avx (.zmm .mm0)) (.avx (.zmm .mm1)) (.regOrMem at0x1010))) ==
  some ([(0x1010, 0x1020)], [])

/-! `vpermi2b` picks bytes by the low bits of each index byte, and the table by the next bit up. -/

#guard
  let a := 0x0f0e0d0c0b0a09080706050403020100#128
  let b := 0x1f1e1d1c1b1a19181716151413121110#128
  let idx := 0xff_e0_9f_80_7f_60_5f_40_3f_20_1f_10_0f_05_11_00#128
  BitVec.permute2 (w := .W128) .W8 idx a b == 0x1f_00_1f_00_1f_00_1f_00_1f_00_1f_10_0f_05_11_00#128

/-! A legacy SSE shift faults on a count in memory that is not 16-byte aligned, and the VEX form does not. -/

private def at0x1008 {w} : AvxRegOrMem w := .mem { base := none, idx := none, disp := .int64 0x1008 }

#guard match runAvx (w := .W128) (.psll .W32 (.avx (.xmm .mm0)) (.regOrMem at0x1008)) with
  | .gp_unaligned addr bytes => addr == 0x1008 && bytes == 16
  | _ => false
#guard match runAvx (w := .W128) (.vpsll .W32 (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.regOrMem at0x1008)) with
  | .require_read_access .. => true
  | _ => false

/-! An unpack interleaves the lanes of the low or the high half of each 16-byte block. -/

#guard
  let a := 0x0f0e0d0c0b0a09080706050403020100#128
  let b := 0x1f1e1d1c1b1a19181716151413121110#128
  BitVec.unpack (w := .W128) .W8 (high := false) a b == 0x17_07_16_06_15_05_14_04_13_03_12_02_11_01_10_00#128
#guard
  let a := 0x33333333_22222222_11111111_00000000_77777777_66666666_55555555_44444444#256
  let b := 0xbbbbbbbb_aaaaaaaa_99999999_88888888_ffffffff_eeeeeeee_dddddddd_cccccccc#256
  BitVec.unpack (w := .W256) .W32 (high := true) a b ==
    0xbbbbbbbb_33333333_aaaaaaaa_22222222_ffffffff_77777777_eeeeeeee_66666666#256

/-! `vperm2i128` picks each half of its result by two bits of the immediate, and zeroes it by a third. -/

#guard
  let a := 0x11111111111111111111111111111111_00000000000000000000000000000000#256
  let b := 0x33333333333333333333333333333333_22222222222222222222222222222222#256
  a.permute2Halves b 0x21#8 ==
    0x22222222222222222222222222222222_11111111111111111111111111111111#256 &&
  a.permute2Halves b 0x83#8 ==
    0x00000000000000000000000000000000_33333333333333333333333333333333#256

/-! `vpermq` and `vpermpd` pick each qword of a 32-byte block by two bits of the immediate. -/

#guard
  let a := 0x3333333333333333_2222222222222222_1111111111111111_0000000000000000#256
  a.permuteQwords (w := .W256) 0x1b#8 ==
    0x0000000000000000_1111111111111111_2222222222222222_3333333333333333#256 &&
  a.permuteQwords (w := .W256) 0xd8#8 ==
    0x3333333333333333_1111111111111111_2222222222222222_0000000000000000#256
#guard
  let lo := 0x3333333333333333_2222222222222222_1111111111111111_0000000000000000#256
  let hi := 0x7777777777777777_6666666666666666_5555555555555555_4444444444444444#256
  (hi ++ lo).permuteQwords (w := .W512) 0x4e#8 ==
    0x5555555555555555_4444444444444444_7777777777777777_6666666666666666#256 ++
    0x1111111111111111_0000000000000000_3333333333333333_2222222222222222#256

/-! `vinserti128` and `vextracti128` (like `vinsertf128` and `vextractf128`) select a 128-bit half
    by bit 0 of the immediate, and zero the destination's bits above the operation width. -/

private def runAvxState {w} (st : MachineData) (op : AvxOperation w) : Option MachineData :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ st (fun s => .done ⟨s, 1⟩) with
  | .done ⟨s', _⟩ => some s'
  | _ => none

#guard
  let lo := 0x0102030405060708_1112131415161718#128
  let hi := 0x2122232425262728_3132333435363738#128
  let ins := 0xa1a2a3a4a5a6a7a8_b1b2b3b4b5b6b7b8#128
  let st : MachineData :=
    { zmms := ((({} : RegZmms).set (.ymm .mm0) (hi ++ lo)).set (.xmm .mm1) ins).set (.zmm .mm3)
        (BitVec.allOnes 512) }
  let ins0 := runAvxState st (w := .W256)
    (.vinserti128 (.avx (.ymm .mm2)) (.avx (.ymm .mm0)) (.avx (.xmm .mm1)) (.int64 2))
  let ins1 := runAvxState st (w := .W256)
    (.vinsertf128 (.avx (.ymm .mm2)) (.avx (.ymm .mm0)) (.avx (.xmm .mm1)) (.int64 3))
  let ext0 := runAvxState st (w := .W256) (.vextracti128 (.avx (.xmm .mm3)) (.avx (.ymm .mm0)) (.int64 2))
  let ext1 := runAvxState st (w := .W256) (.vextractf128 (.avx (.xmm .mm3)) (.avx (.ymm .mm0)) (.int64 1))
  ins0.map (·.zmms.get (.zmm .mm2)) == some ((hi ++ ins).zeroExtend 512) &&
  ins1.map (·.zmms.get (.zmm .mm2)) == some ((ins ++ lo).zeroExtend 512) &&
  ext0.map (·.zmms.get (.zmm .mm3)) == some (lo.zeroExtend 512) &&
  ext1.map (·.zmms.get (.zmm .mm3)) == some (hi.zeroExtend 512)

/-! The memory operand of a 128-bit insert or extract is 16 bytes wide. -/

#guard accessChecks (runAvx (w := .W256)
    (.vextracti128 at0x1010 (.avx (.ymm .mm0)) (.int64 1))) ==
  some ([], [(0x1010, 0x1020)])
#guard accessChecks (runAvx (w := .W256)
    (.vinserti128 (.avx (.ymm .mm0)) (.avx (.ymm .mm1)) at0x1010 (.int64 1))) ==
  some ([(0x1010, 0x1020)], [])

/-! A legacy SSE unpack faults on a memory operand that is not 16-byte aligned, and the VEX form does not. -/

#guard match runAvx (w := .W128) (.punpckl .W8 (.avx (.xmm .mm0)) at0x1008) with
  | .gp_unaligned addr bytes => addr == 0x1008 && bytes == 16
  | _ => false
#guard match runAvx (w := .W128) (.vpunpckl .W8 (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) at0x1008) with
  | .require_read_access .. => true
  | _ => false

/-! A carry-less product drops the carries: `(x + 1) ^ 2 = x ^ 2 + 1`, and `x ^ 63 * x ^ 63 = x ^ 126`. -/

#guard BitVec.clmul 0b11#64 0b11#64 == 0b101#128 &&
  BitVec.clmul (1#64 <<< 63) (1#64 <<< 63) == 1#128 <<< 126

/-! In each 16-byte block, bit 0 of the immediate picks the quadword of the first factor, and bit 4 that of
the second. -/

#guard
  let a := 0x0000000000000003_0000000000000002_0000000000000001_0000000000000008#256
  let b := 0x0000000000000007_0000000000000006_0000000000000005_0000000000000004#256
  BitVec.clmulQwords (w := .W256) a b 0x01#8 == 0x0000000000000000000000000000000a_00000000000000000000000000000004#256 &&
  BitVec.clmulQwords (w := .W256) a b 0x10#8 == 0x0000000000000000000000000000000e_00000000000000000000000000000028#256

/-! A legacy `pclmulqdq` faults on a memory operand that is not 16-byte aligned, and the VEX form does not. -/

#guard match runAvx (w := .W128) (.pclmulqdq (.avx (.xmm .mm0)) at0x1008 (.int64 0)) with
  | .gp_unaligned addr bytes => addr == 0x1008 && bytes == 16
  | _ => false
#guard match runAvx (w := .W128) (.vpclmulqdq (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) at0x1008 (.int64 0)) with
  | .require_read_access .. => true
  | _ => false

/-! Legacy `pcmpeqd` faults on unaligned memory, whereas `vpcmpeqd` does not. -/

#guard match runAvx (w := .W128) (.pcmpeq .W32 (.avx (.xmm .mm0)) at0x1008) with
  | .gp_unaligned addr bytes => addr == 0x1008 && bytes == 16
  | _ => false
#guard match runAvx (w := .W128) (.vpcmpeq .W32 (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) at0x1008) with
  | .require_read_access .. => true
  | _ => false

/-! A masked load or store accesses only the memory of the lanes whose mask lane has its top bit
set, so the other lanes cannot fault. -/

/-- `ymm1` holds the dword mask `[0x80000000, 0, 0xffffffff, 0x7fffffff, 0, 0, 0, 0]`. -/
private def masked : MachineData :=
  { s with zmms := { zmm1 := (0x7fffffff_ffffffff_00000000_80000000#128).zeroExtend 512 } }

private def runMasked {w} (op : AvxOperation w) : Effects :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  op.interp ⟨0, 1⟩ masked (fun s => .done ⟨s, 1⟩)

#guard accessChecks (runMasked (w := .W256)
    (.vpmaskmovLoad .W32 (.ymm .mm0) (.ymm .mm1) { base := none, idx := none, disp := .int64 0x1000 })) ==
  some ([(0x1000, 0x1004), (0x1008, 0x100c)], [])
#guard accessChecks (runMasked (w := .W256)
    (.vpmaskmovStore .W32 { base := none, idx := none, disp := .int64 0x1000 } (.ymm .mm1) (.ymm .mm0))) ==
  some ([], [(0x1000, 0x1004), (0x1008, 0x100c)])
-- With an all-zero mask, nothing is accessed, even outside data memory.
#guard accessChecks (runMasked (w := .W256)
    (.vpmaskmovLoad .W64 (.ymm .mm0) (.ymm .mm2) { base := none, idx := none, disp := .int64 0x9000 })) ==
  some ([], [])

/-! `vmovntdq` faults on a memory operand not aligned to its width, like `vmovdqa`. -/

#guard match runAvx (w := .W256) (.vmovntdq at0x1010 (.avx (.ymm .mm0))) with
  | .gp_unaligned addr bytes => addr == 0x1010 && bytes == 32
  | _ => false

/-! `vmovapd` faults on a memory operand not aligned to its width, and `vmovupd` does not. -/

#guard match runAvx (w := .W256) (.vmovapd (.avx (.ymm .mm0)) at0x1010) with
  | .gp_unaligned addr bytes => addr == 0x1010 && bytes == 32
  | _ => false
#guard match runAvx (w := .W256) (.vmovupd (.avx (.ymm .mm0)) at0x1010) with
  | .require_read_access .. => true
  | _ => false

/-! A widening move reads only the lanes it widens from memory. -/

#guard accessChecks (runAvx (w := .W256) (.vpmovzx .W8 .W64 (sw := .W128) (.ymm .mm0) at0x1010)) ==
  some ([(0x1010, 0x1014)], [])
#guard accessChecks (runAvx (w := .W128) (.vpmovsx .W16 .W32 (sw := .W128) (.xmm .mm0) at0x1010)) ==
  some ([(0x1010, 0x1018)], [])

/-! A lane moved to or from a general-purpose operand is picked by the low bits of the immediate.
    Writing a 32-bit register clears its upper half, and `vpinsr` clears the bits from 128 up. -/

private def runAvxFrom {w} (st : MachineData) (op : AvxOperation w) : Option MachineData :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ st (fun s => .done ⟨s, 1⟩) with
  | .done ⟨s', _⟩ => some s'
  | _ => none

/-- `rax` all ones, and the bytes of `xmm0` numbered from 0 up, under all-ones upper bits. -/
private def lanes : MachineData :=
  { s with
    regs := { rax := 0xffffffffffffffff }
    zmms := ({} : RegZmms).set (.zmm .mm0)
      (BitVec.allOnes 384 ++ 0x0f0e0d0c0b0a09080706050403020100#128) }

#guard (runAvxFrom lanes (w := .W128)
    (.vpextr .W8 (.reg (.low .rax .W32)) (.xmm .mm0) (.int64 17))).map (·.regs.rax) == some 0x01
#guard (runAvxFrom lanes (w := .W128)
    (.vpextr .W64 (.reg (.low .rax .W64)) (.xmm .mm0) (.int64 3))).map (·.regs.rax) ==
  some 0x0f0e0d0c0b0a0908
#guard (runAvxFrom lanes (w := .W128)
    (.vextractps (.reg (.low .rax .W32)) (.xmm .mm0) (.int64 6))).map (·.regs.rax) == some 0x0b0a0908
#guard (runAvxFrom lanes (w := .W128)
    (.vpinsr .W32 (.xmm .mm0) (.xmm .mm0) (.reg (.low .rax .W32)) (.int64 5))).map
      (·.zmms.get (.zmm .mm0)) ==
  some ((0x0f0e0d0c0b0a0908ffffffff03020100#128).zeroExtend 512)
#guard (runAvxFrom lanes (w := .W128)
    (.vpinsr .W8 (.xmm .mm1) (.xmm .mm0) (.reg (.low .rax .W32)) (.int64 16))).map
      (·.zmms.get (.zmm .mm1)) ==
  some ((0x0f0e0d0c0b0a090807060504030201ff#128).zeroExtend 512)

-- In memory, the general-purpose operand is as wide as a lane.
private def gp0x1010 : AddrExpr := { base := none, idx := none, disp := .int64 0x1010 }

#guard accessChecks (runAvx (w := .W128) (.vpextr .W8 (dw := .W8) (.mem gp0x1010) (.xmm .mm0) (.int64 1))) ==
  some ([], [(0x1010, 0x1011)])
#guard accessChecks (runAvx (w := .W128) (.vextractps (dw := .W32) (.mem gp0x1010) (.xmm .mm0) (.int64 1))) ==
  some ([], [(0x1010, 0x1014)])
#guard accessChecks (runAvx (w := .W128)
    (.vpinsr .W64 (sw := .W64) (.xmm .mm0) (.xmm .mm0) (.mem gp0x1010) (.int64 1))) ==
  some ([(0x1010, 0x1018)], [])

section nop_and_align

private def nopAlignProg : Program := ⸨prog|
  .align 16
  .align 16, 0x90
  .nop
  .nop 4
  .nops 5
  .nops 0
  nop
  nopl (%rax)
⸩

example [l : Kraken.Layout nopAlignProg] :
    l.size 0 = l.alignSize 0 ∧
    l.size 1 = l.alignSize 1 ∧
    l.size 2 = l.instrSize 2 ∧
    l.size 3 = l.instrSize 3 ∧
    l.size 4 = 5 ∧
    l.size 5 = 0 ∧
    l.size 6 = l.instrSize 6 ∧
    l.size 7 = l.instrSize 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 16 none) s ⟨0, 0⟩ (fun st => .done ⟨st, 0⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 0 none) s ⟨0, 8⟩ (fun st => .done ⟨st, 8⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 16 none) s ⟨0, 8⟩ (fun st => .done ⟨st, 8⟩) (fun _ _ => .unimplemented "jmp")) with
  | .unimplemented _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 16 (some 0x90)) s ⟨0, 8⟩ (fun st => .done ⟨st, 8⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 8⟩ && match ok () with | .done _ => true | _ => false
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 16 (some 0)) s ⟨0, 0⟩ (fun st => .done ⟨st, 0⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 16 (some 0)) s ⟨0, 8⟩ (fun st => .done ⟨st, 8⟩) (fun _ _ => .unimplemented "jmp")) with
  | .unimplemented _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nop none) s ⟨0, 1⟩ (fun st => .done ⟨st, 1⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 1⟩ && match ok () with | .done _ => true | _ => false
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nop (some 4)) s ⟨0, 4⟩ (fun st => .done ⟨st, 4⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 4⟩ && match ok () with | .done _ => true | _ => false
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nops 0) s ⟨0, 0⟩ (fun st => .done ⟨st, 0⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nops 5) s ⟨0, 5⟩ (fun st => .done ⟨st, 5⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 5⟩ && match ok () with | .done _ => true | _ => false
  | _ => false

private def nopExecProg : Program := ⸨prog|
  .align 0
  .align 16, 0x90
  .nop
  .nop 4
  .nops 5
  .nops 0
  nop
  nopl (%rax)
⸩

example [Kraken.WellFormedLayout nopExecProg] :
    FragmentSpec nopExecProg (fun _ => True) (fun s s' => s' = s) := by
  intro s _
  kprologue nopExecProg with s
  sym => kstep; tactic =>
  exact Eventually.done _ ⟨rfl, rfl⟩

end nop_and_align

#eval repr <$> Kraken.X64.Parser.Meta.parse "
  jmp b
a:
  .long 0
b:
  leaq b - a(%rip), %rax
"

/-! Bit-test (`bt`, `bts`, `btr`, `btc`) accesses, flags, and MMIO ordering. -/

private def runInstr (i : Instr) (st : MachineData := s) (p : Std.Rco Int64 := ⟨0, 1⟩) : Effects :=
  let : Labels := ⟨fun _ => none⟩
  i.interp st p (fun st => .done ⟨st, p.upper⟩) (fun _ _ => .unimplemented "jump")

private def accesses (i : Instr) (st : MachineData := s) (p : Std.Rco Int64 := ⟨0, 1⟩) :=
  accessChecks (runInstr i st p)

#guard accesses ⸨instr| btl $37, 0x1008 ⸩ == some ([(0x1008, 0x100c)], [])
#guard accesses ⸨instr| btw %cx, 0x1008 ⸩ { s with regs.rcx := 0xffff } ==
  some ([(0x1006, 0x1008)], [])
#guard accesses ⸨instr| btl %ecx, 0x1008 ⸩ { s with regs.rcx := 0xffffffff } ==
  some ([(0x1004, 0x1008)], [])
#guard accesses ⸨instr| btq %rcx, 0x1008 ⸩ { s with regs.rcx := 0xffffffffffffffff } ==
  some ([(0x1000, 0x1008)], [])
#guard accesses ⸨instr| btl %ecx, 0x1001 ⸩ { s with regs.rcx := 32 } ==
  some ([(0x1005, 0x1009)], [])
#guard accesses ⸨instr| btsl $0, 0x1008 ⸩ { dmem := (List.replicate 64 0xff).At 0x1000 } ==
  some ([(0x1008, 0x100c)], [(0x1008, 0x100c)])
#guard accesses ⸨instr| btrl $0, 0x1008 ⸩ == some ([(0x1008, 0x100c)], [(0x1008, 0x100c)])
#guard accesses ⸨instr| btsl %ecx, 0x1008 ⸩ { s with regs.rcx := 32 } ==
  some ([(0x100c, 0x1010)], [(0x100c, 0x1010)])
#guard accesses ⸨instr| btrl %ecx, 0x1008 ⸩ { s with regs.rcx := 32 } ==
  some ([(0x100c, 0x1010)], [(0x100c, 0x1010)])
#guard accesses ⸨instr| btcl %ecx, 0x1008 ⸩ { s with regs.rcx := 32 } ==
  some ([(0x100c, 0x1010)], [(0x100c, 0x1010)])

#guard accesses ⸨instr| btq %rcx, (%rax) ⸩
    { s with regs := { rax := 0x1000000000001000, rcx := 0x8000000000000000 } } ==
  some ([(0x1000, 0x1008)], [])
#guard accesses ⸨instr| btl %ecx, (%eax) ⸩
    { wrapping with regs := { rax := 0x12340000fffffffc, rcx := 32 } } == some ([(0, 4)], [])
#guard accesses ⸨instr| btl %ecx, (%eax) ⸩
    { dmem := (List.replicate 4 0).At 0xfffffffc, regs := { rax := 0, rcx := 0xffffffff } } ==
  some ([(0xfffffffc, 0x100000000)], [])
#guard accesses ⸨instr| btq %rcx, (%eax) ⸩
    { dmem := (List.replicate 8 0).At 0x20001000, regs := { rax := 0x1000, rcx := 0x900000000 } } ==
  some ([(0x20001000, 0x20001008)], [])
#guard accesses ⸨instr| btl %ecx, 4(%rip) ⸩ { s with regs.rcx := 32 } ⟨0x1000, 0x1004⟩ ==
  some ([(0x100c, 0x1010)], [])
#guard
  let e := runInstr ⸨instr| btl $-1, 0x1008 ⸩ { dmem := ([0, 0, 0, 0x80] : List UInt8).At 0x1008 }
  accessChecks e == some ([(0x1008, 0x100c)], []) &&
  match e.run 0 with | .ok st => st.data.status.cf | .error _ => false

private def hasBitTestFlags (i : Instr) (st : MachineData) (cf zf : Bool) : Bool :=
  let st0 := { st with
    status := { cf := !cf, pf := false, af := false, zf, sf := false, of := false }, df := true }
  let e := runInstr i st0
  match e.run 0, e.run 0xffffffffffffffff with
  | .ok lo, .ok hi =>
    lo.data.status == { cf, pf := false, af := false, zf, sf := false, of := false } &&
    hi.data.status == { cf, pf := true, af := true, zf, sf := true, of := true } &&
    lo.data.df && hi.data.df
  | _, _ => false

#guard hasBitTestFlags ⸨instr| btq $3, %rax ⸩ { regs.rax := 8 } (cf := true) (zf := false)
#guard hasBitTestFlags ⸨instr| btq $0, %rax ⸩ { regs.rax := 8 } (cf := false) (zf := true)
#guard hasBitTestFlags ⸨instr| btsq $3, %rax ⸩ { regs.rax := 8 } (cf := true) (zf := true)
#guard hasBitTestFlags ⸨instr| btq $3, 0x1000 ⸩ { dmem := (8 : UInt64).At 0x1000 }
  (cf := true) (zf := false)
#guard hasBitTestFlags ⸨instr| btsq $3, 0x1000 ⸩ { dmem := (8 : UInt64).At 0x1000 }
  (cf := true) (zf := true)
#guard
  let st : MachineData := { dmem := ([0x80] : List UInt8).At 0x1007, regs.rcx := 0x12ff }
  accesses ⸨instr| btb %cl, 0x1008 ⸩ st == some ([(0x1007, 0x1008)], []) &&
  hasBitTestFlags ⸨instr| btb %cl, 0x1008 ⸩ st (cf := true) (zf := false)
#guard
  let st : MachineData := { regs.rax := 0x123456789abcde00 }
  hasBitTestFlags ⸨instr| btsb $3, %al ⸩ st (cf := false) (zf := false) &&
  match (runInstr ⸨instr| btsb $3, %al ⸩ st).run 0 with
  | .ok st' => st'.data.regs.rax == 0x123456789abcde08
  | .error _ => false

#guard Id.run do
  let .require_exec_access _ okE := runInstr ⸨instr| btl %ecx, 0x2000 ⸩ { regs.rcx := 32 }
    | return false
  let .require_read_access _ ok := okE () | return false
  let .nonmem_load _ addr 32 ret := ok () | return false
  let .ok st := (ret 1#32 s.dmem).run 0 | return false
  return addr == 0x2004 && st.data.dmem == s.dmem && st.data.status.cf
#guard Id.run do
  let .require_exec_access _ okE := runInstr ⸨instr| btsl %ecx, 0x2000 ⸩ { regs.rcx := 32 }
    | return false
  let .require_read_access _ okR := okE () | return false
  let .nonmem_load _ rAddr 32 retR := okR () | return false
  let .require_write_access _ okW := retR 0#32 s.dmem | return false
  let .nonmem_store (bits := 32) dmem' wAddr v retW := okW () | return false
  let .ok st := (retW wrapping.dmem).run 0 | return false
  return rAddr == 0x2004 && dmem' == s.dmem && wAddr == 0x2004 && v == 1#32 &&
    st.data.dmem == wrapping.dmem && !st.data.status.cf

/-! A broadcast from memory reads only the lane it copies. -/

#guard accessChecks (runAvx (w := .W256) (.vpbroadcast .W8 (.avx (.ymm .mm0)) at0x1010)) ==
  some ([(0x1010, 0x1011)], [])
#guard accessChecks (runAvx (w := .W128) (.vpbroadcast .W16 (.avx (.xmm .mm0)) at0x1010)) ==
  some ([(0x1010, 0x1012)], [])
#guard accessChecks (runAvx (w := .W512) (.vpbroadcast .W32 (.avx (.zmm .mm0)) at0x1010)) ==
  some ([(0x1010, 0x1014)], [])
#guard accessChecks (runAvx (w := .W256) (.vpbroadcast .W64 (.avx (.ymm .mm0)) at0x1010)) ==
  some ([(0x1010, 0x1018)], [])
#guard accessChecks (runAvx (w := .W256) (.vbroadcastsd (.avx (.ymm .mm0)) at0x1010)) ==
  some ([(0x1010, 0x1018)], [])
#guard accessChecks (runAvx (w := .W256) (.vbroadcasti128 (.avx (.ymm .mm0)) at0x1010)) ==
  some ([(0x1010, 0x1020)], [])
#guard accessChecks (runAvx (w := .W128) (.vmovddup (.avx (.xmm .mm0)) at0x1010)) ==
  some ([(0x1010, 0x1018)], [])

/-! A blend takes lane `i` from the second source where bit `i mod 8` of the immediate is set. -/

#guard
  let a := 0x77777777_66666666_55555555_44444444_33333333_22222222_11111111_00000000#256
  let b := 0xffffffff_eeeeeeee_dddddddd_cccccccc_bbbbbbbb_aaaaaaaa_99999999_88888888#256
  BitVec.blend (w := .W256) .W32 a b 0xa5#8 ==
    0xffffffff_66666666_dddddddd_44444444_33333333_aaaaaaaa_11111111_88888888#256
#guard BitVec.blend (w := .W256) .W16 (0#256) (BitVec.allOnes 256) 0x01#8 ==
  0x00000000_00000000_00000000_0000ffff_00000000_00000000_00000000_0000ffff#256

/-! `vshufps` picks every 16-byte block's dwords by the same bits of the immediate, and `vshufpd`
    each block's quadwords by the next two bits. -/

#guard
  let a := 0x77777777_66666666_55555555_44444444_33333333_22222222_11111111_00000000#256
  let b := 0xffffffff_eeeeeeee_dddddddd_cccccccc_bbbbbbbb_aaaaaaaa_99999999_88888888#256
  BitVec.shufflePairs (w := .W256) .W32 a b 0x1b#8 ==
    0xcccccccc_dddddddd_66666666_77777777_88888888_99999999_22222222_33333333#256 &&
  BitVec.shufflePairs (w := .W256) .W64 a b 0x06#8 ==
    0xdddddddd_cccccccc_77777777_66666666_bbbbbbbb_aaaaaaaa_11111111_00000000#256

/-! `vpsrldq` shifts each 16-byte block right by bytes, and zeroes it from 16 bytes up. -/

#guard
  let a := 0x77777777_66666666_55555555_44444444_33333333_22222222_11111111_00000000#256
  (0#256).alignBytes a 4#8 ==
    0x00000000_77777777_66666666_55555555_00000000_33333333_22222222_11111111#256 &&
  (0#256).alignBytes a 16#8 == 0#256

/-! The VEX forms of `pshufd` and `palignr` do not fault on a memory operand that is not 16-byte aligned. -/

#guard match runAvx (w := .W128) (.vpshufd (.avx (.xmm .mm0)) at0x1008 (.int64 0)) with
  | .require_read_access .. => true
  | _ => false
#guard match runAvx (w := .W128) (.vpalignr (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) at0x1008 (.int64 0)) with
  | .require_read_access .. => true
  | _ => false

/-! `cbtw`, `cwtl`, and `cltq` sign-extend the low half of `ax`, `eax`, or `rax` into it; `cwtl`
    clears the upper half of `rax`, and `cbtw` keeps the bits above `ax`. -/

private def runCbw (w : Width) (rax : UInt64) : Option UInt64 :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match (Operation.cbw (w := w)).interp ⟨0, 1⟩ { s with regs := { rax } } (fun s => .done ⟨s, 1⟩)
      (fun _ _ => .unimplemented "jump") with
  | .done st => some st.data.regs.rax
  | _ => none

#guard runCbw .W64 0x12345678_80000000 == some 0xffffffff_80000000
#guard runCbw .W32 0xaaaaaaaa_12348001 == some 0x00000000_ffff8001
#guard runCbw .W16 0xaaaaaaaa_bbbbcc7f == some 0xaaaaaaaa_bbbb007f

/-! Scalar binary64 memory operands load 8 unaligned bytes (`m64`), not 16. -/

#guard accessChecks (runAvx (w := .W128) (.vaddsd (.xmm .mm0) (.xmm .mm1) at0x1010)) ==
  some ([(0x1010, 0x1018)], [])
#guard accessChecks (runAvx (w := .W128) (.vroundsd (.xmm .mm0) (.xmm .mm1) at0x1010 (.int64 0))) ==
  some ([(0x1010, 0x1018)], [])
#guard accessChecks (runAvx (w := .W128) (.vucomisd (.xmm .mm0) at0x1010)) ==
  some ([(0x1010, 0x1018)], [])
#guard accessChecks (runAvx (w := .W128) (.vcvttsd2si .W64 (.low .rax .W64) at0x1010)) ==
  some ([(0x1010, 0x1018)], [])

/-! `vroundsd` rounds to nearest even, down, up, or toward zero, keeps the sign of a zero result, and
    quiets a NaN. -/

#guard [0, 1, 2, 3].map (sseRoundSd · 0x4004000000000000#64) ==  -- 2.5
  [0x4000000000000000#64, 0x4000000000000000#64, 0x4008000000000000#64, 0x4000000000000000#64]
#guard [0, 1, 2, 3].map (sseRoundSd · 0xc004000000000000#64) ==  -- -2.5
  [0xc000000000000000#64, 0xc008000000000000#64, 0xc000000000000000#64, 0xc000000000000000#64]
#guard sseRoundSd 0 0x400c000000000000#64 == 0x4010000000000000#64  -- 3.5 to 4.0
#guard sseRoundSd 2 0xbfd0000000000000#64 == 0x8000000000000000#64  -- -0.25 up to -0.0
#guard sseRoundSd 0 0x7ff0000000000001#64 == 0x7ff8000000000001#64

/-! `vcvttsd2si` truncates toward zero, and gives the integer indefinite for a NaN. `vucomisd` sets
    only `cf` for less than. -/

#guard sseCvtTsd2Si .W64 0xc00e000000000000#64 == 0xfffffffffffffffd#64  -- -3.75
#guard sseCvtTsd2Si .W32 0x7ff8000000000001#64 == 0x80000000#32
#guard sseUcomisdFlags 0x3ff0000000000000#64 0x4000000000000000#64 == ⟨true, false, false, false, false, false⟩

/-! `vphminposuw` gives the least word and the least index holding it, and `vblendvpd` picks each
    quadword by the top bit of the mask's. -/

#guard BitVec.minPosWords 0x0004_ffff_0008_0007_0003_0009_0003_0005#128 == 0x10003#128
#guard BitVec.blendVariable (w := .W128) .W64 0x1111111111111111_2222222222222222#128 0x3333333333333333_4444444444444444#128
    0x8000000000000000_7fffffffffffffff#128 == 0x3333333333333333_2222222222222222#128

/-! `vpmuludq` multiplies the low unsigned doubleword of each quadword, and a VEX.128 form zeroes the
    bits above. -/

private def avxResult {w} (st : MachineData) (op : AvxOperation w) (r : AvxReg .W512) : Option (BitVec 512) :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ st (fun s => .done ⟨s, 1⟩) with
  | .done st => some (st.data.zmms.get r)
  | _ => none

#guard
  let zmms := ((({} : RegZmms).set (.zmm .mm0) (BitVec.allOnes 512)).set (.xmm .mm1)
    0x00000005_ffffffff_00000007_80000000#128).set (.xmm .mm2) 0x00000000_00000003_00000000_00000002#128
  let st : MachineData := { zmms }
  avxResult st (w := .W128) (.vpmuludq (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.avx (.xmm .mm2))) (.zmm .mm0) ==
    some ((0x00000002_fffffffd_00000001_00000000#128).zeroExtend 512)
