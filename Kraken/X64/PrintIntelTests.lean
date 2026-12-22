module

import Kraken.X64.Parser
meta import Kraken.X64.Parser
import Kraken.X64.PrintIntel
meta import Kraken.X64.PrintIntel

open Lean Meta Kraken.X64.Parser
open Kraken.X64 (Operation)

#guard toString (ShiftCountExpr.cl) == "cl"
#guard toString (ShiftCountExpr.imm8 (.int64 3)) == "3"
#guard toString (ShiftCountExpr.imm8 (.int64 (-1))) == "-1"
#guard toString (ShiftCountExpr.imm8 (.label "L")) == "OFFSET L"
#guard toString (ShiftCountExpr.imm8 (.add (.label "L") (.int64 4))) == "OFFSET (L + 4)"
#guard toString (ShiftCountExpr.imm8 (.sub (.label "b") (.label "a"))) == "OFFSET (b - a)"

#guard (Operation.shl (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "shl rbx, OFFSET L"
#guard (Operation.shr (w := .W64) (.reg .rbx) (.imm8 (.sub (.label "b") (.label "a")))).toStr ==
  "shr rbx, OFFSET (b - a)"
#guard (Operation.sar (w := .W64) (.reg .rbx) (.imm8 (.int64 3))).toStr == "sar rbx, 3"
#guard (Operation.sar (w := .W64) (.reg .rbx) (.imm8 (.int64 (-1)))).toStr == "sar rbx, -1"
#guard (Operation.shld (w := .W64) (.reg .rbx) .rax (.imm8 (.label "L"))).toStr ==
  "shld rbx, rax, OFFSET L"
#guard (Operation.shrd (w := .W64) (.reg .rbx) .rax .cl).toStr == "shrd rbx, rax, cl"
#guard (Operation.rol (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "rol rbx, OFFSET L"
#guard (Operation.ror (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "ror rbx, OFFSET L"
#guard (Operation.rcl (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "rcl rbx, OFFSET L"
#guard (Operation.rcr (w := .W64) (.reg .rbx) (.imm8 (.label "L"))).toStr == "rcr rbx, OFFSET L"

#guard (Operation.rorx (w := .W64) .rbx (.reg .rax) (.label "L")).toStr ==
  "rorx rbx, rax, OFFSET L"
#guard (Operation.rorx (w := .W64) .rbx (.reg .rax) (.sub (.label "b") (.label "a"))).toStr ==
  "rorx rbx, rax, OFFSET (b - a)"
#guard (Operation.rorx (w := .W64) .rbx (.reg .rax) (.int64 7)).toStr == "rorx rbx, rax, 7"

#guard (AvxOperation.pshufd (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "pshufd xmm6, xmm5, OFFSET L"
#guard (AvxOperation.pshufd (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.int64 0x1b)).toStr ==
  "pshufd xmm6, xmm5, 27"
#guard (AvxOperation.palignr (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "palignr xmm6, xmm5, OFFSET L"
#guard (AvxOperation.pblendw (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "pblendw xmm6, xmm5, OFFSET L"
#guard (AvxOperation.pclmulqdq (w := .W128) (.avx (.xmm .mm6)) (.avx (.xmm .mm5)) (.label "L")).toStr ==
  "pclmulqdq xmm6, xmm5, OFFSET L"
#guard (AvxOperation.vpror .W32 (w := .W512) (.avx (.zmm .mm8)) (.avx (.zmm .mm7)) (.label "L")).toStr ==
  "vprord zmm8, zmm7, OFFSET L"
#guard (AvxOperation.vpsrl .W32 (w := .W128) (.avx (.xmm .mm10)) (.avx (.xmm .mm9)) (.imm8 (.label "L"))).toStr ==
  "vpsrld xmm10, xmm9, OFFSET L"
#guard (AvxOperation.vpsrl .W32 (w := .W128) (.avx (.xmm .mm10)) (.avx (.xmm .mm9)) (.imm8 (.int64 3))).toStr ==
  "vpsrld xmm10, xmm9, 3"
#guard (AvxOperation.vpsll .W64 (w := .W256) (.avx (.ymm .mm10)) (.avx (.ymm .mm9)) (.imm8 (.label "L"))).toStr ==
  "vpsllq ymm10, ymm9, OFFSET L"
#guard (AvxOperation.vpternlogd (w := .W512) (.avx (.zmm .mm13)) (.avx (.zmm .mm12)) (.avx (.zmm .mm11))
  (.label "L")).toStr == "vpternlogd zmm13, zmm12, zmm11, OFFSET L"
#guard (AvxOperation.vshufp .W32 (w := .W512) (.avx (.zmm .mm7)) (.avx (.zmm .mm6)) (.avx (.zmm .mm5))
  (.label "L")).toStr == "vshufps zmm7, zmm6, zmm5, OFFSET L"
#guard (AvxOperation.vshufp .W64 (w := .W128) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.avx (.xmm .mm0))
  (.int64 1)).toStr == "vshufpd xmm2, xmm1, xmm0, 1"
#guard (AvxOperation.vblendp .W32 (w := .W256) (.avx (.ymm .mm3)) (.avx (.ymm .mm2)) (.avx (.ymm .mm1))
  (.int64 1)).toStr == "vblendps ymm3, ymm2, ymm1, 1"
#guard (AvxOperation.vunpcklp .W64 (w := .W256) (.avx (.ymm .mm2)) (.avx (.ymm .mm1)) (.avx (.ymm .mm0))).toStr ==
  "vunpcklpd ymm2, ymm1, ymm0"
#guard (AvxOperation.vunpckhp .W32 (w := .W128) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.avx (.xmm .mm0))).toStr ==
  "vunpckhps xmm2, xmm1, xmm0"
#guard (AvxOperation.vmovlhps (w := .W128) (.avx (.xmm .mm2)) (.avx (.xmm .mm1)) (.avx (.xmm .mm0))).toStr ==
  "vmovlhps xmm2, xmm1, xmm0"
#guard (AvxOperation.vmulsd (w := .W128) (.xmm .mm0) (.xmm .mm1)
  (.mem { base := some (.reg .rax), idx := none })).toStr == "vmulsd xmm0, xmm1, QWORD PTR [rax+0]"
#guard (AvxOperation.vroundsd (w := .W128) (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))
  (.int64 9)).toStr == "vroundsd xmm0, xmm1, xmm2, 9"
#guard (AvxOperation.vblendvp .W64 (w := .W256) (.avx (.ymm .mm0)) (.avx (.ymm .mm1)) (.avx (.ymm .mm2))
  (.ymm .mm3)).toStr == "vblendvpd ymm0, ymm1, ymm2, ymm3"
#guard (Operation.cbw (w := .W64)).toStr == "cdqe"
#guard (AvxOperation.vinserti64x4 (w := .W512) (.avx (.zmm .mm16)) (.avx (.zmm .mm15)) (.avx (.ymm .mm14))
  (.label "L")).toStr == "vinserti64x4 zmm16, zmm15, ymm14, OFFSET L"
#guard (AvxOperation.vpclmulqdq (w := .W256) (.avx (.ymm .mm7)) (.avx (.ymm .mm6)) (.avx (.ymm .mm5))
  (.label "L")).toStr == "vpclmulqdq ymm7, ymm6, ymm5, OFFSET L"

private def toIntel (s : String) : MetaM String := do
  let p ← Meta.parse s
  return "\n".intercalate (p.map toString)

run_meta do
  let cases : List (String × String) := [
    ("movq $L, %rax", "mov rax, OFFSET L"),
    ("movq $3, %rax", "mov rax, 3"),
    ("shlq $L, %rbx", "shl rbx, OFFSET L"),
    ("shrq $3, %rbx", "shr rbx, 3"),
    ("sarq %cl, %rbx", "sar rbx, cl"),
    ("shldq $L, %rax, %rbx", "shld rbx, rax, OFFSET L"),
    ("rolq $L, %rbx", "rol rbx, OFFSET L"),
    ("rorxq $L, %rax, %rbx", "rorx rbx, rax, OFFSET L"),
    ("rorxq $b-a, %rax, %rbx", "rorx rbx, rax, OFFSET (b - a)"),
    ("pshufd $L, %xmm5, %xmm6", "pshufd xmm6, xmm5, OFFSET L"),
    ("palignr $L, %xmm5, %xmm6", "palignr xmm6, xmm5, OFFSET L"),
    ("pblendw $L, %xmm5, %xmm6", "pblendw xmm6, xmm5, OFFSET L"),
    ("pclmulqdq $L, %xmm5, %xmm6", "pclmulqdq xmm6, xmm5, OFFSET L"),
    ("vprord $L, %zmm7, %zmm8", "vprord zmm8, zmm7, OFFSET L"),
    ("vpsrld $L, %xmm9, %xmm10", "vpsrld xmm10, xmm9, OFFSET L"),
    ("vpsllq $L, %ymm9, %ymm10", "vpsllq ymm10, ymm9, OFFSET L"),
    ("vpternlogd $L, %zmm11, %zmm12, %zmm13", "vpternlogd zmm13, zmm12, zmm11, OFFSET L"),
    ("vshufps $L, %zmm5, %zmm6, %zmm7", "vshufps zmm7, zmm6, zmm5, OFFSET L"),
    ("vinserti64x4 $L, %ymm14, %zmm15, %zmm16", "vinserti64x4 zmm16, zmm15, ymm14, OFFSET L"),
    ("vpclmulqdq $L, %zmm5, %zmm6, %zmm7", "vpclmulqdq zmm7, zmm6, zmm5, OFFSET L"),
    ("vpextrb $1, %xmm0, %eax", "vpextrb eax, xmm0, 1"),
    ("vpextrq $L, %xmm4, 8(%rsp)", "vpextrq QWORD PTR [rsp+8], xmm4, OFFSET L"),
    ("vextractps $2, %xmm0, %r10d", "vextractps r10d, xmm0, 2"),
    ("vpinsrd $1, %ebx, %xmm0, %xmm2", "vpinsrd xmm2, xmm0, ebx, 1"),
    ("vpinsrb $9, 8(%rax), %xmm1, %xmm2", "vpinsrb xmm2, xmm1, BYTE PTR [rax+8], 9"),
    ("vpbroadcastb %xmm0, %ymm1", "vpbroadcastb ymm1, xmm0"),
    ("vpbroadcastb (%rax), %xmm1", "vpbroadcastb xmm1, BYTE PTR [rax+0]"),
    ("vpbroadcastw (%rax), %ymm1", "vpbroadcastw ymm1, WORD PTR [rax+0]"),
    ("vpbroadcastd (%rax), %ymm1", "vpbroadcastd ymm1, DWORD PTR [rax+0]"),
    ("vpbroadcastq 8(%rax), %ymm1", "vpbroadcastq ymm1, QWORD PTR [rax+8]"),
    ("vbroadcastsd (%rax), %ymm1", "vbroadcastsd ymm1, QWORD PTR [rax+0]"),
    ("vbroadcasti128 (%rax), %ymm1", "vbroadcasti128 ymm1, XMMWORD PTR [rax+0]"),
    ("vmovddup (%rax), %xmm1", "vmovddup xmm1, QWORD PTR [rax+0]"),
    ("vinserti128 $L, %xmm1, %ymm2, %ymm3", "vinserti128 ymm3, ymm2, xmm1, OFFSET L"),
    ("vinsertf128 $L, %xmm1, %ymm2, %ymm3", "vinsertf128 ymm3, ymm2, xmm1, OFFSET L"),
    ("vextracti128 $L, %ymm2, %xmm3", "vextracti128 xmm3, ymm2, OFFSET L"),
    ("vextractf128 $L, %ymm2, %xmm3", "vextractf128 xmm3, ymm2, OFFSET L"),
    ("vperm2f128 $L, %ymm1, %ymm2, %ymm3", "vperm2f128 ymm3, ymm2, ymm1, OFFSET L"),
    ("vpermq $L, %ymm1, %ymm2", "vpermq ymm2, ymm1, OFFSET L"),
    ("vpermpd $L, %ymm1, %ymm2", "vpermpd ymm2, ymm1, OFFSET L"),
    ("vshufpd $L, %xmm5, %xmm6, %xmm7", "vshufpd xmm7, xmm6, xmm5, OFFSET L"),
    ("vpblendd $L, %ymm5, %ymm6, %ymm7", "vpblendd ymm7, ymm6, ymm5, OFFSET L"),
    ("vpalignr $L, %xmm5, %xmm6, %xmm7", "vpalignr xmm7, xmm6, xmm5, OFFSET L"),
    ("vpsrldq $L, %ymm5, %ymm6", "vpsrldq ymm6, ymm5, OFFSET L")
  ]
  for (att, expected) in cases do
    let got ← toIntel att
    unless got == expected do
      throwError s!"{att}: expected '{expected}', got '{got}'"
