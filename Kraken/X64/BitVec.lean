module

import Kraken.Attribute

@[expose] public section

namespace BitVec
@[kstep] def take {w} (x : BitVec w) (n : Nat) : BitVec n := x.extractLsb' 0 n
@[kstep] def drop {w} (x : BitVec w) (n : Nat) : BitVec (w - n) := x.extractLsb' n (w-n)

/-- Parallel bit deposit: the low bits of `src`, in order, go to the set bits of `mask`. -/
def pdep {w} (src mask : BitVec w) : BitVec w :=
  ((List.range w).foldl (fun (acc, k) m =>
    if mask.getLsbD m then (if src.getLsbD k then acc ||| twoPow w m else acc, k + 1) else (acc, k))
    (0#w, 0)).1

/-- Parallel bit extract: the bits of `src` at the set bits of `mask`, in order, go to the low bits. -/
def pext {w} (src mask : BitVec w) : BitVec w :=
  ((List.range w).foldl (fun (acc, k) m =>
    if mask.getLsbD m then (if src.getLsbD m then acc ||| twoPow w k else acc, k + 1) else (acc, k))
    (0#w, 0)).1
end BitVec
