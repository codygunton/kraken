module

public import Kraken.X64.PrintIntel

public section
/-!
# AT&T printer
Prints Kraken x64 syntax in the AT&T dialect accepted by `Kraken.X64.Parser.parse`.
The intended property is `parse (toATT p) = .ok p` for every program `p` that `parse`
can produce (see `PrintATTTests.lean`). Values outside the parser's image (e.g. `ConstExpr`
arithmetic) are still printed, but won't round-trip.

Mnemonics carry a width suffix whenever the operands may not determine the width
(immediates, memory), and are unsuffixed when a register operand always does.
-/
namespace Kraken.X64.ATT

def suffix : Width → String | .W8 => "b" | .W16 => "w" | .W32 => "l" | .W64 => "q"

def reg {w} (r : Reg w) : String := "%" ++ r.toStr

def avxReg {w} (r : AvxReg w) : String := "%" ++ toString r

private def constAux (paren : Bool) : ConstExpr → String
  | .label l => l
  | .int64 i => toString i
  | .add a b => let s := s!"{constAux true a}+{constAux true b}"; if paren then s!"({s})" else s
  | .sub a b => let s := s!"{constAux true a}-{constAux true b}"; if paren then s!"({s})" else s
  | e => toString e

def const (e : ConstExpr) : String := constAux false e

def addr (aw : Width) (a : AddrExpr) : String :=
  let disp := match a.base, a.disp with
    | some .rip, .sub e .after_current_instruction => const e
    | _, .int64 0 => ""
    | _, d => const d
  let base := match a.base with
    | some (.reg r) => reg (.low r aw)
    | some .rip => "%rip"
    | none => ""
  let idx := match a.idx with
    | some ⟨r, s⟩ => s!",{reg (.low r aw)},{s.bytes}"
    | none => ""
  -- Without registers, the displacement alone is an absolute address.
  if a.base.isNone && a.idx.isNone then const a.disp else s!"{disp}({base}{idx})"

def rm {w} (aw : Width) : RegOrMem w → String
  | .reg r => reg r
  | .mem a => addr aw a

def avxRm {w} (aw : Width) : AvxRegOrMem w → String
  | .avx r => avxReg r
  | .mem a => addr aw a

def operand {w} (aw : Width) : Operand w → String
  | .regOrMem x => rm aw x
  | .imm e => "$" ++ const e

def count : ShiftCountExpr → String
  | .cl => "%cl"
  | .imm8 e => "$" ++ const e

def avxCount (aw : Width) : AvxShiftCount → String
  | .regOrMem x => avxRm aw x
  | .imm8 e => "$" ++ const e

def target (aw : Width) : RelRegOrMem → String
  | .rel (.sub e .after_current_instruction) => const e
  | .rel e => const e
  | .reg r => "*" ++ reg r
  | .mem a => "*" ++ addr aw a

def operation {w} (aw : Width) (op : Operation w) : String :=
  let s := suffix w
  let one (mn a : String) := s!"{mn}{s} {a}"
  let two (mn a b : String) := s!"{mn}{s} {a}, {b}"
  match op with
  | .mov d x => two "mov" (operand aw x) (rm aw d)
  -- A memory source needs the suffixed form (`movsbl`, `movzwq`, `movslq`, ...) for its width.
  | .movsx (w' := w') d x@(.mem _) => s!"movs{suffix w'}{s} {rm aw x}, {rm aw d}"
  | .movzx (w' := w') d x@(.mem _) => s!"movz{suffix w'}{s} {rm aw x}, {rm aw d}"
  | .movsx d x => s!"movsx {rm aw x}, {rm aw d}"
  | .movzx d x => s!"movzx {rm aw x}, {rm aw d}"
  | .push x => one "push" (operand aw x)
  | .pop d => one "pop" (rm aw d)
  | .movs rep => s!"{stringPrefix aw rep}movs{s}"
  | .stos rep => s!"{stringPrefix aw rep}stos{s}"
  | .setcc cc d => s!"set{cc} {rm aw d}"
  | .cmovcc cc d x => s!"cmov{cc} {rm aw x}, {reg d}"
  | .cbw => match w with | .W8 => "cntb" | .W16 => "cbtw" | .W32 => "cwtl" | .W64 => "cltq"
  | .lea d a => s!"lea {addr aw a}, {reg d}"
  | .add d x => two "add" (operand aw x) (rm aw d)
  | .adc d x => two "adc" (operand aw x) (rm aw d)
  | .adcx d x => s!"adcx {rm aw x}, {reg d}"
  | .adox d x => s!"adox {rm aw x}, {reg d}"
  | .inc d => one "inc" (rm aw d)
  | .dec d => one "dec" (rm aw d)
  | .neg d => one "neg" (rm aw d)
  | .sub d x => two "sub" (operand aw x) (rm aw d)
  | .sbb d x => two "sbb" (operand aw x) (rm aw d)
  | .cmp a b => two "cmp" (operand aw b) (rm aw a)
  | .mul x => one "mul" (rm aw x)
  | .mulx hi lo x => s!"mulx {rm aw x}, {reg lo}, {reg hi}"
  | .imul1 x => one "imul" (rm aw x)
  | .imul none a b => two "imul" (operand aw b) (rm aw a)
  | .imul (some d) a b => s!"imul{s} {operand aw b}, {rm aw a}, {rm aw d}"
  | .div x => one "div" (rm aw x)
  | .idiv x => one "idiv" (rm aw x)
  | .test a b => two "test" (operand aw b) (rm aw a)
  | .and d x => two "and" (operand aw x) (rm aw d)
  | .not d => one "not" (rm aw d)
  | .or d x => two "or" (operand aw x) (rm aw d)
  | .xor d x => two "xor" (operand aw x) (rm aw d)
  | .shl d c => two "shl" (count c) (rm aw d)
  | .shr d c => two "shr" (count c) (rm aw d)
  | .sar d c => two "sar" (count c) (rm aw d)
  | .shld d x c => s!"shld {count c}, {reg x}, {rm aw d}"
  | .shrd d x c => s!"shrd {count c}, {reg x}, {rm aw d}"
  | .rol d c => two "rol" (count c) (rm aw d)
  | .ror d c => two "ror" (count c) (rm aw d)
  | .rcl d c => two "rcl" (count c) (rm aw d)
  | .rcr d c => two "rcr" (count c) (rm aw d)
  | .bswap d => s!"bswap {reg d}"
  | .tzcnt d x => s!"tzcnt {rm aw x}, {reg d}"
  | .lzcnt d x => s!"lzcnt {rm aw x}, {reg d}"
  | .bsf d x => s!"bsf {rm aw x}, {reg d}"
  | .bsr d x => s!"bsr {rm aw x}, {reg d}"
  | .popcnt d x => s!"popcnt {rm aw x}, {reg d}"
  | .bt a b => two "bt" (operand aw b) (rm aw a)
  | .bts d x => two "bts" (operand aw x) (rm aw d)
  | .btr d x => two "btr" (operand aw x) (rm aw d)
  | .btc d x => two "btc" (operand aw x) (rm aw d)
  | .xchg d x => two "xchg" (reg x) (rm aw d)
  | .xadd d x => two "xadd" (reg x) (rm aw d)
  | .cmpxchg d x => two "cmpxchg" (reg x) (rm aw d)
  | .lock op a =>
    let dst := addr aw a
    match op with
    | .inc => "lock " ++ one "inc" dst
    | .dec => "lock " ++ one "dec" dst
    | .xadd x => "lock " ++ two "xadd" (reg x) dst
    | .cmpxchg x => "lock " ++ two "cmpxchg" (reg x) dst
  | .rorx d x imm => s!"rorx ${const imm}, {rm aw x}, {reg d}"
  | .shlx d x c => s!"shlx {reg c}, {rm aw x}, {reg d}"
  | .shrx d x c => s!"shrx {reg c}, {rm aw x}, {reg d}"
  | .sarx d x c => s!"sarx {reg c}, {rm aw x}, {reg d}"
  | .bzhi d x i => s!"bzhi {reg i}, {rm aw x}, {reg d}"
  | .andn d a b => s!"andn {rm aw b}, {reg a}, {reg d}"
  | .pdep d x m => s!"pdep {rm aw m}, {reg x}, {reg d}"
  | .pext d x m => s!"pext {rm aw m}, {reg x}, {reg d}"
  | .blsr d x => s!"blsr {rm aw x}, {reg d}"
  | .cld => "cld"
  | .std => "std"
  | .jcc cc l => s!"j{cc} {l}"
  | .jrcxz l => match aw with | .W16 => s!"jcxz {l}" | .W32 => s!"jecxz {l}" | _ => s!"jrcxz {l}"
  | .loop cond l =>
    let sfx := match aw with | .W16 => "w" | .W32 => "l" | _ => ""
    s!"loop{cond.elim "" toString}{sfx} {l}"
  | .jmp t => s!"jmp {target aw t}"
  | .call t => s!"call {target aw t}"
  | .ret => "ret"
  | .nop => "nop"
  | .ud2 => "ud2"
  | .prefetch h a => s!"prefetch{h} {addr aw a}"
  | .pause => "pause"
  | .fence k => s!"{k}fence"

def avxOperation {w} (aw : Width) (op : AvxOperation w) : String :=
  let two (mn : String) {w} (d x : AvxRegOrMem w) := s!"{mn} {avxRm aw x}, {avxRm aw d}"
  match op with
  | .movups d x => two "movups" d x
  | .vmovups d x => two "vmovups" d x
  | .movaps d x => two "movaps" d x
  | .vmovaps d x => two "vmovaps" d x
  | .vmovdqa d x => two "vmovdqa" d x
  | .subps d x => two "subps" d x
  | .addps d x => two "addps" d x
  | .movdqu d x => two "movdqu" d x
  | .movdqa d x => two "movdqa" d x
  | .movIn n d x => s!"{sseMovName n} {rm aw x}, {avxReg d}"
  | .movOut n d x => s!"{sseMovName n} {avxReg x}, {rm aw d}"
  | .vmovntdq d x => two "vmovntdq" d x
  | .padd n d x => two s!"padd{laneSuffix n}" d x
  | .pshufb d x => two "pshufb" d x
  | .pand d x => two "pand" d x
  | .pandn d x => two "pandn" d x
  | .por d x => two "por" d x
  | .pxor d x => two "pxor" d x
  | .psll n d c => s!"psll{laneSuffix n} {avxCount aw c}, {avxRm aw d}"
  | .psrl n d c => s!"psrl{laneSuffix n} {avxCount aw c}, {avxRm aw d}"
  | .psra n d c => s!"psra{laneSuffix n} {avxCount aw c}, {avxRm aw d}"
  | .punpckl n d x => two s!"punpckl{unpackSuffix n}" d x
  | .punpckh n d x => two s!"punpckh{unpackSuffix n}" d x
  | .pshufd d x i => s!"pshufd ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .pshuflw d x i => s!"pshuflw ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .pshufhw d x i => s!"pshufhw ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .pcmpeq n d x => two s!"pcmpeq{laneSuffix n}" d x
  | .pcmpgt n d x => two s!"pcmpgt{laneSuffix n}" d x
  | .movmsk n d x => s!"{movmskName n} {avxReg x}, {reg d}"
  | .palignr d x i => s!"palignr ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .pblendw d x i => s!"pblendw ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vmovdqu d x => two "vmovdqu" d x
  | .vmovIn n d x => s!"{vmovName n} {rm aw x}, {avxReg d}"
  | .vmovOut n d x => s!"{vmovName n} {avxReg x}, {rm aw d}"
  | .vmovq d x => s!"vmovq {avxReg x}, {avxReg d}"
  | .vzeroupper => "vzeroupper"
  | .sha256rnds2 d x => s!"sha256rnds2 %xmm0, {avxRm aw x}, {avxRm aw d}"
  | .sha256msg1 d x => two "sha256msg1" d x
  | .sha256msg2 d x => two "sha256msg2" d x
  | .vmovdqu32 d x => two "vmovdqu32" d x
  | .vmovdqa32 d x => two "vmovdqa32" d x
  | .vpadd n d a b => s!"vpadd{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpermd d a b => s!"vpermd {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpror n d x i => s!"vpror{laneSuffix n} ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpternlogd d b c i => s!"vpternlogd ${const i}, {avxRm aw c}, {avxRm aw b}, {avxRm aw d}"
  | .vpshufb d a b => s!"vpshufb {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vshufp n d a b i => s!"vshuf{floatSuffix n} ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpermi2 n d a b => s!"vpermi2{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vinserti64x4 d a b i => s!"vinserti64x4 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vinsertf128 d a b i => s!"vinsertf128 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vinserti128 d a b i => s!"vinserti128 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vextractf128 d x i => s!"vextractf128 ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vextracti128 d x i => s!"vextracti128 ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpsll n d x c => s!"vpsll{laneSuffix n} {avxCount aw c}, {avxRm aw x}, {avxRm aw d}"
  | .vpsrl n d x c => s!"vpsrl{laneSuffix n} {avxCount aw c}, {avxRm aw x}, {avxRm aw d}"
  | .vpsllv n d x c => s!"vpsllv{laneSuffix n} {avxRm aw c}, {avxRm aw x}, {avxRm aw d}"
  | .vpsrlv n d x c => s!"vpsrlv{laneSuffix n} {avxRm aw c}, {avxRm aw x}, {avxRm aw d}"
  | .vpsra n d x c => s!"vpsra{laneSuffix n} {avxCount aw c}, {avxRm aw x}, {avxRm aw d}"
  | .vpand d a b => s!"vpand {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpandn d a b => s!"vpandn {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpor d a b => s!"vpor {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpxor d a b => s!"vpxor {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpunpckl n d a b => s!"vpunpckl{unpackSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpunpckh n d a b => s!"vpunpckh{unpackSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vperm2i128 d a b i => s!"vperm2i128 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .pclmulqdq d x i => s!"pclmulqdq ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpclmulqdq d a b i => s!"vpclmulqdq ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmaskmovLoad n d m x => s!"vpmaskmov{laneSuffix n} {addr aw x}, {avxReg m}, {avxReg d}"
  | .vpmaskmovStore n d m x => s!"vpmaskmov{laneSuffix n} {avxReg x}, {avxReg m}, {addr aw d}"
  | .vmovupd d x => two "vmovupd" d x
  | .vmovapd d x => two "vmovapd" d x
  | .vmovsLoad n d x => s!"vmov{scalarFpSuffix n} {addr aw x}, {avxReg d}"
  | .vmovsStore n d x => s!"vmov{scalarFpSuffix n} {avxReg x}, {addr aw d}"
  | .vmovsMerge n d a b => s!"vmov{scalarFpSuffix n} {avxReg b}, {avxReg a}, {avxReg d}"
  | .vmovlpsStore d x => s!"vmovlps {avxReg x}, {addr aw d}"
  | .vandp n d a b => s!"vand{floatSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vxorp n d a b => s!"vxor{floatSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpcmpeq n d a b => s!"vpcmpeq{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpcmpgt n d a b => s!"vpcmpgt{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vmovmsk n d x => s!"{vmovmskName n} {avxReg x}, {reg d}"
  | .vptest d x => two "vptest" d x
  | .vpsub n d a b => s!"vpsub{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmaxu n d a b => s!"vpmaxu{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpminu n d a b => s!"vpminu{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpsadbw d a b => s!"vpsadbw {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpackss n d a b => s!"vpackss{packSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpackus n d a b => s!"vpackus{packSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmovzx n m d x => s!"vpmovzx{laneSuffix n}{laneSuffix m} {avxRm aw x}, {avxReg d}"
  | .vpmovsx n m d x => s!"vpmovsx{laneSuffix n}{laneSuffix m} {avxRm aw x}, {avxReg d}"
  | .vpextr n d x i => s!"vpextr{laneSuffix n} ${const i}, {avxReg x}, {rm aw d}"
  | .vextractps d x i => s!"vextractps ${const i}, {avxReg x}, {rm aw d}"
  | .vpinsr n d a b i => s!"vpinsr{laneSuffix n} ${const i}, {rm aw b}, {avxReg a}, {avxReg d}"
  | .vpbroadcast n d x => s!"vpbroadcast{laneSuffix n} {avxRm aw x}, {avxRm aw d}"
  | .vbroadcastsd d x => s!"vbroadcastsd {avxRm aw x}, {avxRm aw d}"
  | .vbroadcasti128 d x => s!"vbroadcasti128 {avxRm aw x}, {avxRm aw d}"
  | .vmovddup d x => two "vmovddup" d x
  | .vperm2f128 d a b i => s!"vperm2f128 ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpermq d x i => s!"vpermq ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpermpd d x i => s!"vpermpd ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpshufd d x i => s!"vpshufd ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpalignr d a b i => s!"vpalignr ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpsrldq d x i => s!"vpsrldq ${const i}, {avxRm aw x}, {avxRm aw d}"
  | .vpblend n d a b i => s!"vpblend{laneSuffix n} ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vblendp n d a b i => s!"vblend{floatSuffix n} ${const i}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vunpcklp n d a b => s!"vunpckl{floatSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vunpckhp n d a b => s!"vunpckh{floatSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vmovlhps d a b => s!"vmovlhps {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vaddsd d a b => s!"vaddsd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vsubsd d a b => s!"vsubsd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vmulsd d a b => s!"vmulsd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vdivsd d a b => s!"vdivsd {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vroundsd d a b i => s!"vroundsd ${const i}, {avxRm aw b}, {avxReg a}, {avxReg d}"
  | .vucomisd a b => s!"vucomisd {avxRm aw b}, {avxReg a}"
  | .vcvttsd2si _ d a => s!"vcvttsd2si {avxRm aw a}, {reg d}"
  | .vsubpd d a b => s!"vsubpd {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmuludq d a b => s!"vpmuludq {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vpmull n d a b => s!"vpmull{laneSuffix n} {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vblendvp n d a b m =>
    s!"vblendv{floatSuffix n} {avxReg m}, {avxRm aw b}, {avxRm aw a}, {avxRm aw d}"
  | .vphminposuw d x => two "vphminposuw" d x
  | .vtestp n d x => two s!"vtest{vtestSuffix n}" d x

def instr : Instr → String
  | .regular aw _ op => operation aw op
  | .avx aw _ op => avxOperation aw op

def directive : _root_.Directive → String
  | .instr i => instr i
  | .label l => s!"{l}:"
  | d@(.byteArray _) => toString d
  | .word n e => s!"{dataWordDirective n} {const e}"
  | .align a none => s!".align {a}"
  | .align a (some p) => s!".align {a}, {p}"
  | .nop none => ".nop"
  | .nop (some n) => s!".nop {n}"
  | .nops n => s!".nops {n}"

end Kraken.X64.ATT

/-- Print a program in AT&T syntax, one directive per line. -/
def Kraken.X64.toATT (p : _root_.Program) : String :=
  "\n".intercalate (p.map ATT.directive)
