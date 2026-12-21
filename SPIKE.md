# B0.10 spike: sgraf812's `Program.wp` and `vcgen` for the prover's machine proofs

Verdict: **reject for Phase 1.** Keep leanVM's `Sym` executor for the machine proofs. Look at
`vcgen` again when upstream merges a WP on a released toolchain that leanVM uses.

## The pull requests and the branch they lead to

| PR | state (2026-12-21) | toolchain | base | content |
|---|---|---|---|---|
| #161 `sepwp` | open draft, last update 2026-09-28 | nightly-2026-09-21 | 386 behind main | separation-logic WP, frame inference, `kvcgen64` |
| #166 `statewp` | open draft, last update 2026-10-20 | nightly-2026-10-20 | 303 behind | `vcgen` instance of `Program.wp`, `kvcgen64`, register folding |
| #195 `conj-wp` | open, last update 2026-11-05 | nightly-2026-09-21 | 287 behind | conjunctive `Program.wp` over `StepOver`; changes the trusted `Directives.interp` (a `jmp` continuation) |

- #166 and #195 conflict: the author says so on #195.
- Upstream merged #165, the WP foundation, then removed it as unused (#339, 2026-12-09:
  `Kraken/X64/WP*`, `Host`, `IsInfixAt`). No WP is on upstream `main` (afdb3e72e) today.
- The author's own integration branch is `sgraf812/kraken` `vcgen` (6c2f04813, 2026-11-12,
  nightly-2026-11-07). It is 357 commits ahead of and 227 behind `main`, and about 9k lines over its
  base. It contains #161, then removes #161's separation WP and frame inference
  (`bc85a6a5d Remove the separation wp and its frame inference`). It replaces #166 and #195 with
  `Program.WP.Spec`, `StateCfg` (control flow through block invariants), `FunSpec` (auto-framing
  call specs) and a benchmark package. That branch is the realistic candidate, so the spike uses it.
- `vcgen` is Lean core's `experimental.vcgen` (`Std.WP`). Its API differs between v4.36 (leanVM's
  toolchain) and v4.37: v4.37 adds `Std/WP/Automation.lean`, `VCGen/JoinPoint.lean` and
  `VCGen/RIntroAttr.lean`, and changes the other VCGen and `Std.WP` files.

### The merge onto the union (this branch)

`spike/vcgen` is `origin/leanvm/union-next` (21b3e543e) plus a merge of `sgraf812/vcgen`:

- The merge had 12 conflicts. The fix:
  - keep the union's AVX syntax, parser and semantics;
  - drop the branch's own `vfmadd231ps` and other float instructions, with its FFmpeg FMA3
    example;
  - restore `WP/Basic`, `WP/Host`, `Inert` and `IsInfixAt`, which upstream removed;
  - port `List.allSome` to `mapM id`;
  - add `labels` lemmas for the union's `align`/`nop`/`nops` directives;
  - move the example programs to `Kraken/X64/Examples/WP/Programs.lean`.
- With v4.37, it **does not build**. Thirteen modules fail directly and the rest fail with
  "bad import":
  - Upstream refactored `Effects` after the branch's base (#325, `8f4cd1e0f`, `b5cd67d1d`). It is
    now `Kraken.Effects Data`, with new constructors `divide_error`, `unaligned_sp` and
    `nonmem_rmw`, and `Labels` is now `Kraken.Labels`. The branch's `WP/Step.lean`,
    `Natural.lean` (the naturality proofs need cases for the new constructors), `Registers.lean`
    (`BitVec.cpop_`) and the 850-line `WP/Spec.lean` are written against the old API.
  - The baseline examples (`CallConv/*`, `Memcpy`, `Memory`, `Composition`, `BitTest`, AArch64
    `P256Beeu`, `AAPCS64Inc`) break on what the branch changes in shared files: the `jmp`
    continuation of `Directives.interp` and new `simp`/`grind` attributes on `Mem` lemmas.
  - Upstream now has its own composition layer (`FragmentSpec` #327, `Callspec` #355), which the
    branch's `FunSpec` would have to be reconciled with.
- Estimate (inference, not measured): several days of porting. It would be a fork of a moving,
  unmerged design, with no upstream owner for the result. leanVM would also have to move to Lean
  v4.37 or later first.

So the measurements below build the example against `sgraf812/kraken@6c2f04813` on its own toolchain
(nightly-2026-11-07). The host worktree is `pfv-b:~/prover-fv/kraken/.worktrees/vcgen-sg`. The same
file is on this branch as `Kraken/X64/Examples/WP/BitLength.lean`; it is not in `Kraken.lean`
because this branch does not build.

## The example

Function: leanVM's `native_vm::field::bit_length`, from the pinned
`formal/Bridge/rustc_vm/vm/asm/vm-x86_64.s`. It is 37 scalar instructions plus `retq`, using
`xor`, `mov`, `shr`, `setne`, `cmove`, `shl`, `or`, `lea` with a scaled index, `cmp`, `setae` and
`sbb`. It has an existing `Sym` proof, `formal/Proofs/lean_vm_asm/NativeRustcVmX64/Field/BitLength{,/Exec}.lean`.

Why not a prover function: B0.9's candidates in `cpu::hints` (for example `GPow::find`, 104
instructions) use `tzcnt`, `lzcnt`, `shrx` and `bt`. The `sgraf812/vcgen` Kraken does not parse
these; the union does, but the WP does not build on the union. `bit_length` is the same kind of
scalar code, and it allows an exact comparison with an existing `Sym` proof.

Contract (`State.BitLength.bitLength_correct`):

```lean
theorem bitLength_correct [Host] (hp : bitLengthProg.IsInfix Host.prog) (s : MachineData) :
    Eventually (step1 Host.exe) (Post s) ⟨s, startAddr hp⟩
```

`Post s` says:

- RAX is the transcription `bitLength` of RDI;
- RSP, RBX, RBP and R12–R15 are unchanged;
- memory is unchanged.

`#print axioms` gives `propext`, `Classical.choice` and `Quot.sound`. The transcription is copied
from leanVM's `NativeRustcVm.Field.bitLength`.

The proof:

1. `Program.WP.step1_of_wp`, then `vcgen [bitLengthProg]`. This leaves one verification condition,
   on RAX; `vcgen` closes the RSP, callee-saved and memory conjuncts.
2. `simp` and `generalize` on the five halving values.
3. A 2⁷-way case split, closed by `simp_all`/`decide`.

`bitLength_correct_native` closes the same condition with `bv_decide` in 9 lines, but that adds
`bitLength_correct._native.bv_decide.ax_1_9` (`Lean.ofReduceBool`), which leanVM's axiom pins
forbid.

Seven instruction forms had no `@[spec]` and are added in the file (104 lines, reusable):

- `shr reg, imm`
- `set<cc> r8`
- `cmov<cc> reg, reg`
- `or` at 32 and 64 bits
- `lea r32, (b, i, s)`
- `sbb reg, imm`

Without a spec for a form, `vcgen` stops with "No spec found".

## Measurements (pfv-b, EPYC 9454P)

| | `Sym` (leanVM) | `vcgen` (sgraf812/vcgen) |
|---|---|---|
| statement | `Spec` at the entry label, through `retq`: RAX, frame, callee-saved registers, memory confinement | `Eventually step1` to the fall-through (no `retq`): RAX, RSP, callee-saved registers, memory |
| proof lines, this function | 206 (`Exec` 67 + 139) | 35 kernel-only (16 helper lemmas + 19 proof); 9 with `bv_decide` |
| one-time lines this function needed | 0 (the executor covers the forms) | 104 (7 instruction specs) |
| transcription and post | in shared `NativeRustcVm` | 28 |
| build, wall | 10.6 s (1.3 s `Exec` + 9.3 s), from `lake-build.tsv` | 3.7 s for the whole file (specs, both theorems), median of 3; `lake env lean` |
| peak RSS | 1.18 GB | 1.01 GB (0.91 GB to import Kraken alone) |
| `vcgen` stepping, 37 instructions | n/a | 50–80 ms |
| elaboration of the theorem | n/a | 2.9 s kernel-only variant; 0.34 s `bv_decide` variant |
| kernel type checking, whole file | not separated in the `.tsv` | 0.16–0.22 s |

`Sym` across `lean_vm_asm` x86-64 (`lake-build.tsv`, 83 functions with an ingested symbol): 10,886
instructions, 126k proof lines, 2,198 s of serial module wall time. That is 11.6 lines and 0.20 s per
instruction, including the functional reasoning, loops, calls and memory.

`vcgen` scaling, from `sgraf812/vcgen`'s `bench/`, run on pfv-b:

| family | n | stepping | kernel |
|---|---|---|---|
| `adcchain` (straight line) | 40 / 160 / 640 | 29 / 79 / 329 ms | 22 / 92 / 535 ms |
| `manycalls` (calls, one fixed frame) | 8 / 16 / 32 | 1.4 / 2.3 / 4.4 s | 22 / 37 / 99 ms |
| `changingframes` (calls, a new frame each) | 32 | 11.0 s | 245 ms |

Straight-line stepping is about 0.5 ms per instruction. A call costs about 140 ms, and the cost grows
faster than linearly when each call touches a new frame.

## Verdict and reasons

**Reject for Phase 1. Revisit later as an option for one layer.**

1. **Upstream and maintenance.** None of the three PRs is merged. Upstream deleted the WP base as
   unused. The author withdrew #161's separation WP himself. The live code is a personal branch on
   a nightly toolchain, behind an `experimental` option whose core API changed between v4.36 and
   v4.37. Adopting it means maintaining a fork against the union and against upstream's Effects and
   composition refactors. That fork does not build today, and porting it would take several days
   (estimate). leanVM is on v4.36.
2. **Soundness.** It is sound. `Program.WP.step1_of_wp` reduces each triple to Kraken's `step1`, the
   kernel checks it, and it needs no extra axioms. But #195 changes the trusted
   `Directives.interp`. `Sym`'s story is equally sound and changes no Kraken definition: an
   untrusted executor, `exec_sound`, and a kernel `Eq.refl`.
3. **Instruction coverage.** It needs a hand-written `@[spec]` per operand form. About 45 exist;
   `bit_length` alone needed 7 more. The prover's x86v3 and clmul code uses far more forms (BMI,
   `bt`, `imul`, `movzx`, memory operands with every addressing shape). `Sym` decodes forms
   generically, so its per-form cost is paid once inside the executor.
4. **Vector registers.** There are a few float AVX specs. The FMA3 example only proves that memory
   is preserved; the vector values are left unconstrained. There is no integer lane support and no
   `pclmulqdq`/`vpclmulqdq` spec. A's vector work on `Sym` (C0a) is the plan's path.
5. **Framing.** The separation-logic frame rule (#161) is gone. Framing is now `Mem.Mapped`,
   `Frame.havoc` and `funspec … autoframes`, with the superlinear call cost above. The pool's
   footprint-disjointness contract would sit on a layer the author is still redesigning.
6. **Cost.** On straight-line scalar code `vcgen` is cheaper here: about 3× faster to build
   (3.7 s against 10.6 s) and about 6× fewer proof lines. Stepping is in milliseconds. The
   functional verification condition still needs the same case analysis as `Sym`'s `eval_blS`.
   `bv_decide` would shorten it, but its `ofReduceBool` axiom is ruled out for both approaches.

**Option for later, one layer.** If upstream merges a conjunctive `Program.wp` with `vcgen` on a
release toolchain, and leanVM moves to that toolchain, `vcgen` triples could take over as the
statement layer for straight-line scalar leaf fragments. A one-time library of instruction specs
would serve every tier's layer 3. `Sym` would stay for vector code and as the executor.
