module

/-
  Round-trip tests for the AT&T printer: `parse (toATT p) = .ok p` for programs
  `p` produced by `parse`.
-/

import Kraken.X64.Parser
meta import Kraken.X64.Parser
import Kraken.X64.PrintATT
meta import Kraken.X64.PrintATT
import Kraken.X64.Semantics
meta import Kraken.X64.Semantics

open Lean Meta Kraken.X64 Kraken.X64.Parser Kraken.Parser

/-- `s` parses, and printing the result then re-parsing gives the same program. -/
def roundtrips (s : String) : MetaM Bool := do
  let p ← Meta.parse s
  let p' ← Meta.parse (toATT p)
  return p' == p

/-- clang `-O2` output for `switch (x) { case 0: return 10; case 1: return 20; case 2: return 30;
default: return 0; }`, with its jump table behind the code. -/
def jumpTable : String :=
  "sel:\n  cmpl $2, %edi\n  ja .Ldefault\n  movl %edi, %eax\n  leaq .LJTI0_0(%rip), %rcx\n  movslq (%rcx,%rax,4), %rax\n  addq %rcx, %rax\n  jmp %rax\n.Lcase0:\n  movl $10, %eax\n  ret\n.Lcase1:\n  movl $20, %eax\n  ret\n.Lcase2:\n  movl $30, %eax\n  ret\n.Ldefault:\n  xorl %eax, %eax\n  ret\n  .align 4\n.LJTI0_0:\n  .long .Lcase0 - .LJTI0_0\n  .long .Lcase1 - .LJTI0_0\n  .long .Lcase2 - .LJTI0_0\n"

/-- One line per `Operation`/`AvxOperation` constructor and operand form. -/
def corpus : List String := [
  -- data movement, all widths and operand kinds
  "movq $42, %rax", "movl $-1, %r9d", "movw %ax, %r15w", "movb %ah, %sil",
  "movabsq $0xFFFFFFFFFFFFFFFF, %rdx", "movq $-9223372036854775808, %rdx",
  "movq sym, %rax", "movq $sym+8, %rax", "movq sym-4(%rax), %rcx", "addq 16, %rax", "pushq sym",
  "movq $x@TPOFF, %rax", "addq $x@TPOFF+8, %rax",
  "movq 8(%rsp), %rax", "movq %rax, -16(%rbp,%rcx,8)",
  "movb $1, (%eax)", "movl %eax, 4(%r8d,%r9d,2)", "movq (%rax,%rbx), %rcx",
  "movq 8(%rip), %rax", "movsx %al, %ecx", "movzx %bx, %rdx", "movsbq %al, %rax",
  "movzwl %cx, %edx", "movsbl (%rsp), %ecx", "movzwq 8(%rax), %rdx", "movslq (%rax), %rbx",
  "movsxd %eax, %rbx", "pushq %rbx", "pushq $7", "pushw (%rsp)", "popq %rax", "popq 8(%rsp)",
  "sete %al", "setnz 3(%rsp)", "setb %dh", "setae %bl", "seta %cl", "setbe %al",
  "setl %al", "setle %al", "seto %al", "setno %al", "sets %al", "setns %al",
  "setp %al", "setnp %al", "setge %al", "setg %al",
  "cmovz %rax, %rbx", "cmovl (%rsp), %ecx", "cmovge %rax, %rbx", "cmovg (%rsp), %ecx",
  "movsb", "movsq", "rep movsb", "rep movsl", "stosw", "rep stosb", "rep stosq",
  "addr32 movsb", "addr32 rep movsq", "addr32 stosl", "addr32 rep stosw",
  -- arithmetic
  "leaq 8(%rax,%rbx,4), %rcx", "leal (%eax), %ecx", "lea sym(%rip), %rax",
  "leaq (,%rax,8), %rdx", "movq 16(,%rcx,4), %rax", "leal sym(,%ebx,2), %ecx",
  "addq $1, %rax", "addb %al, (%rsp)", "adcl (%rsp), %eax", "adcx %rax, %rbx",
  "adox (%rsp), %ecx", "incq %rax", "incb (%rsp)", "decw %ax", "negl %eax",
  "subq %rax, %rbx", "sbbb $1, %al", "cmpq $0, (%rsp)", "cmpl %eax, %ebx",
  "mulq %rbx", "mulb (%rsp)", "mulx %rax, %rbx, %rcx", "mulxl (%rsp), %eax, %ebx",
  "imulq %rbx", "imulw %ax, %bx", "imulq (%rsp), %rbx", "imulq $3, %rax, %rbx",
  "imull $-3, (%rsp), %eax",
  "divq %rbx", "div %ecx", "divw 8(%rsp)", "divb %ah", "idivq (%rsp)", "idiv %r8b", "idivl %eax",
  "idivw %dx",
  -- bitwise
  "testq $1, %rax", "testb %al, (%rsp)", "andq %rax, %rbx", "notq %rax",
  "orw $5, %ax", "xorl %eax, %eax",
  "shlq %rax", "shlq $3, %rax", "shlb %cl, (%rsp)", "salq $1, %rax",
  "shrw $2, %ax", "sarl %cl, %eax", "shldq $4, %rax, %rbx", "shrd %cl, %ax, (%rsp)",
  "rolq $1, %rax", "rorb %cl, %al", "rclq $1, %rax", "rcrl %cl, (%rsp)",
  "bswap %eax", "bswapq %rax",
  "tzcnt %rax, %rbx", "tzcntl (%rsp), %eax", "lzcnt %rcx, %rdx", "bsf %eax, %ecx", "bsr %eax, %ecx",
  "popcnt %rax, %rbx", "btq $3, %rax", "btl $3, (%rsp)", "btsq $3, %rax",
  "btsw $3, (%rsp)", "btrq $3, %rax", "btrw $3, (%rsp)", "btcq $3, %rax", "btcl %eax, (%rsp)",
  "bt $3, %al", "btsb $3, %al", "btrb $3, %al", "btcb $3, %al", "xchgq %rax, (%rsp)",
  "xaddq %rax, (%rsp)", "xaddb %al, %bl", "cmpxchgl %eax, (%rsp)", "cmpxchgq %rbx, %rcx",
  "lock cmpxchgl %ecx, (%r13)", "lock cmpxchgq %r15, sym(%rip)", "lock cmpxchgb %r14b, sym(%rip)",
  "lock xaddq %r9, (%r8,%rax,1)", "lock xaddw %si, 8(%rsp)", "lock incq (%r11)", "lock decb (%r12)",
  "lock incl 1(%ebx)", "lock decw 1(%r12)",
  "rorx $7, %rax, %rbx", "shlx %rcx, (%rsp), %rax", "shrx %ecx, %eax, %edx", "sarx %rcx, %rax, %rbx",
  "bzhiq %r10, %r8, %r8", "bzhil %ecx, (%rsp), %eax", "andnq %r10, %r8, %r8", "andnl (%rsp), %eax, %ecx",
  "pdepq %r11, %r8, %rdx", "pextl (%rsp), %eax, %ecx", "blsrl %ebp, %ebp", "blsrq (%rsp), %r10",
  "rep bsfl %eax, %eax", "rep bsr (%rsp), %rax",
  -- flag control
  "cld", "std",
  -- control flow
  "foo:\n  jmp foo", "je foo", "jne .L1", "jb foo", "jae foo", "ja foo", "jbe foo",
  "jl foo", "jle foo", "jrcxz foo", "jecxz foo", "jcxz foo",
  "loop foo", "loope foo", "loopne foo", "loopl foo", "loopel foo", "loopnel foo",
  "loopw foo", "loopew foo", "loopnew foo",
  "call foo", "call %rax", "call f@PLT", "movq f@GOTPCREL(%rip), %rax", "call *%rax", "call *(%rsp)", "call *foo(%rip)",
  "callq __tls_get_addr@PLT", "leaq x@DTPOFF(%r12), %rax", "movzbl x@DTPOFF+1(%rax), %eax",
  "decq x@DTPOFF(%rax)", "movq x@TPOFF(%rax), %rcx",
  "jmp %rax", "jmp *%rax", "jmp *8(%rax)", "jmp *-8(%rsp)", "jmp *(,%rax,8)", "jmp *(%eax)", "jmp *4096", "jmp *sym",
  "jmp 8(%rax)", "call (%rsp)", "ret", "ud2", "nop", "nop 5", "nopl (%rax)", "nopw 0(%rax,%rax,1)",
  "nop %eax", ".align 16", ".align 16, 0x90", ".nop", ".nop 4", ".nops 5", ".nops 0",
  "a:\nb: ret\n\nc:",
  "prefetcht0 (%rax)", "prefetcht1 64(%rsi,%rcx,4)", "prefetcht2 (%eax)",
  "prefetchnta sym(%rip)", "prefetcht0 16(,%rdx,8)", "prefetchnta 4096",
  "pause", "lfence", "sfence", "mfence",
  -- AVX
  "movups %xmm0, %xmm1", "vmovups (%rsp), %ymm2", "vmovups %zmm31, 64(%rsp)",
  "movaps %xmm3, %xmm4", "vmovaps %ymm0, %ymm1",
  "vmovdqa %ymm3, %ymm4", "vmovdqu (%rsp), %zmm6",
  "addps (%rax), %xmm5", "subps %xmm6, %xmm7",
  "movdqu (%rsp), %xmm0", "movdqa %xmm1, 16(%rsp)", "movd %edx, %xmm1", "movd %xmm1, %edx",
  "movd 4(%rsp), %xmm2", "movd %xmm2, (%rsp)", "movq %rdi, %xmm0", "movq %xmm3, %rsi",
  "movq 8(%rsp), %xmm4", "movq %xmm4, (%rsp)",
  "paddd (%rax), %xmm2", "pcmpeqd %xmm1, %xmm13", "pcmpeqd 16(%rsp), %xmm2", "pshufb %xmm3, %xmm4",
  "pshufd $0x1b, %xmm5, %xmm6", "palignr $8, (%rsp), %xmm7", "pblendw $0xf0, %xmm8, %xmm9",
  "vmovdqu (%rsp), %xmm0", "vmovdqu %ymm1, 32(%rsp)", "vmovdqu %ymm2, %ymm3",
  "vmovd %eax, %xmm4", "vmovd 4(%rsp), %xmm5", "vmovd %xmm6, %r9d", "vmovd %xmm7, (%rsp)",
  "vmovq %rax, %xmm8", "vmovq 8(%rsp), %xmm9", "vmovq %xmm10, %rbx", "vmovq %xmm11, (%rsp)",
  "vmovq %xmm12, %xmm13", "vzeroupper",
  "sha256rnds2 %xmm0, %xmm2, %xmm1", "sha256rnds2 (%rax), %xmm3", "sha256rnds2 %xmm0, %xmm4", "sha256msg1 %xmm4, %xmm5",
  "sha256msg2 16(%rsp), %xmm6",
  "vmovdqu32 (%rsp), %zmm0", "vmovdqa32 %zmm1, 64(%rsp)", "vpaddd %zmm2, %zmm3, %zmm4",
  "vpaddd (%rax), %ymm5, %ymm6", "vpcmpeqd %ymm1, %ymm7, %ymm8", "vpcmpeqd (%rax), %xmm1, %xmm2",
  "vpermd %ymm1, %ymm2, %ymm3", "vpermd (%rsi), %ymm2, %ymm3", "vpermd %zmm1, %zmm2, %zmm3",
  "vprord $7, %zmm7, %zmm8", "vpsrld $3, %xmm9, %xmm10",
  "vpternlogd $0xca, %zmm11, %zmm12, %zmm13", "vpternlogd $0x96, 64(%rsp), %zmm14, %zmm31",
  "vpshufb %zmm0, %zmm1, %zmm2", "vpshufb (%rax), %ymm3, %ymm4", "vshufps $0x44, %zmm5, %zmm6, %zmm7",
  "vshufps $0xdd, 64(%rsp), %xmm8, %xmm9", "vpermi2q %zmm10, %zmm11, %zmm12", "vpermi2d (%rsp), %zmm13, %zmm24",
  "vinserti64x4 $1, %ymm14, %zmm15, %zmm16", "vinserti64x4 $0, 32(%rsp), %zmm17, %zmm18",
  "vpslld $3, %xmm1, %xmm2", "vpslld $10, (%rsp), %ymm3", "vpslld $31, %zmm4, %zmm5",
  "vpsllw $3, %xmm1, %xmm2", "vpsllq $63, (%rsp), %zmm3", "vpslld %xmm1, %ymm2, %ymm3",
  "vpsllq (%rax), %zmm4, %zmm5",
  "vpsrlw $3, %xmm1, %xmm2", "vpsrlq $63, (%rsp), %zmm3", "vpsrld %xmm1, %ymm2, %ymm3",
  "vpsrlq (%rax), %zmm4, %zmm5",
  "vprorq $7, %zmm7, %zmm8", "vprorq $63, (%rsp), %ymm9",
  "paddb (%rax), %xmm2", "paddw %xmm3, %xmm4", "paddq %xmm5, %xmm6",
  "vpaddb %ymm1, %ymm2, %ymm3", "vpaddw (%rax), %zmm4, %zmm5", "vpaddq %xmm6, %xmm7, %xmm8",
  "vpermi2w %zmm1, %zmm2, %zmm3", "vpermi2b (%rax), %ymm4, %ymm5",
  "pand (%rax), %xmm2", "pandn %xmm3, %xmm4", "por 16(%rsp), %xmm5", "pxor %xmm0, %xmm1",
  "pslld $3, %xmm1", "psllq %xmm2, %xmm3", "psllw (%rax), %xmm4", "psrld $31, %xmm5",
  "psrlw %xmm6, %xmm7", "psrlq 16(%rsp), %xmm8",
  "vpsrad $1, %xmm2, %xmm2", "vpsraw %xmm1, %ymm2, %ymm3", "vpsraq $63, (%rsp), %zmm3",
  "vpsrad (%rax), %ymm4, %ymm5", "psrad $3, %xmm1", "psraw %xmm2, %xmm3",
  "vmovdqa (%rsp), %xmm0", "vmovdqa %ymm1, 32(%rsp)", "vmovdqa %ymm2, %ymm3",
  "vpand %xmm0, %xmm1, %xmm2", "vpandn (%rax), %ymm3, %ymm4", "vpor %ymm5, %ymm6, %ymm7",
  "vpxor 32(%rsp), %xmm8, %xmm15",
  "punpcklbw %xmm1, %xmm2", "punpcklwd (%rax), %xmm3", "punpckldq %xmm4, %xmm5",
  "punpcklqdq 16(%rsp), %xmm6", "punpckhbw (%rax), %xmm7", "punpckhwd %xmm8, %xmm9",
  "punpckhdq 16(%rsp), %xmm10", "punpckhqdq %xmm11, %xmm12",
  "vpunpcklbw %xmm1, %xmm2, %xmm3", "vpunpcklwd (%rax), %ymm4, %ymm5", "vpunpckldq %zmm6, %zmm7, %zmm8",
  "vpunpcklqdq 32(%rsp), %ymm9, %ymm10", "vpunpckhbw %zmm1, %zmm2, %zmm3", "vpunpckhwd %ymm4, %ymm5, %ymm6",
  "vpunpckhdq (%rax), %xmm7, %xmm8", "vpunpckhqdq %ymm9, %ymm10, %ymm11",
  "vperm2i128 $0x20, %ymm1, %ymm2, %ymm3", "vperm2i128 $0x31, (%rax), %ymm4, %ymm5",
  "pclmulqdq $0x00, %xmm1, %xmm2", "pclmulqdq $0x11, 16(%rsp), %xmm3", "vpclmulqdq $0x01, %xmm1, %xmm2, %xmm3",
  "vpclmulqdq $0x10, (%rax), %ymm4, %ymm5", "vpclmulqdq $0x11, %zmm6, %zmm7, %zmm31",
  "vpsrlvq %ymm0, %ymm1, %ymm1", "vpsllvq %xmm1, %xmm2, %xmm4", "vpsllvd (%rax), %ymm3, %ymm4",
  "vpsrlvd 32(%rsp), %xmm5, %xmm6", "vpsllvw %zmm1, %zmm2, %zmm3",
  "vpmaskmovq (%r10,%r14,1), %ymm5, %ymm5", "vpmaskmovd %ymm10, %ymm9, (%r14,%rdx,1)",
  "vpmaskmovd 16(%rsp), %xmm1, %xmm2", "vpmaskmovq %xmm3, %xmm4, (%eax)",
  "vmovntdq %ymm0, (%r11)", "vmovntdq %xmm1, 16(%rsp)",
  "vxorps %xmm0, %xmm0, %xmm0", "vxorpd (%rax), %ymm1, %ymm2", "vandpd sym(%rip), %xmm0, %xmm0",
  "vandps %ymm3, %ymm4, %ymm5", "vmovapd %xmm0, 16(%rsp)", "vmovapd (%rax), %ymm1",
  "vmovupd %xmm0, (%rax,%rdx,1)", "vmovupd 1(%rsp), %ymm2", "vmovsd %xmm0, 1(%rsp)",
  "vmovss sym(%rip), %xmm0", "vmovss %xmm2, 4(%rsp)", "vmovsd %xmm1, %xmm2, %xmm3",
  "vmovlps %xmm0, 1(%r14,%r15)",
  "vpcmpeqb %ymm1, %ymm2, %ymm3", "vpcmpeqw (%rax), %xmm4, %xmm5", "vpcmpeqq 32(%rsp), %ymm6, %ymm7",
  "vpcmpgtb %xmm1, %xmm2, %xmm3", "vpcmpgtd (%rax), %ymm4, %ymm5", "vpcmpgtq %ymm6, %ymm7, %ymm8",
  "vpmovmskb %ymm0, %eax", "vmovmskps %xmm1, %r8d", "vmovmskpd %ymm2, %ecx",
  "vptest %ymm1, %ymm0", "vptest (%rax), %xmm2",
  "vpsubq %ymm1, %ymm2, %ymm3", "vpsubb (%rax), %xmm4, %xmm5", "vpmaxud %ymm1, %ymm2, %ymm3",
  "vpminub 32(%rsp), %ymm4, %ymm5", "vpsadbw %ymm1, %ymm2, %ymm3", "vpacksswb %ymm1, %ymm2, %ymm3",
  "vpackusdw (%rax), %xmm4, %xmm5", "vpackssdw %xmm6, %xmm7, %xmm8",
  "vpackuswb 32(%rsp), %ymm9, %ymm10", "vpmovzxbw %xmm0, %ymm1", "vpmovzxbw (%rax), %xmm2",
  "vpmovsxbq 4(%rsp), %ymm3", "vpmovzxdq %xmm4, %ymm5", "vpmovsxwd (%rax,%rdx,2), %ymm6",
  "vpextrb $1, %xmm0, %eax", "vpextrb $15, %xmm1, -1(%rbp)", "vpextrw $7, %xmm2, %ecx",
  "vpextrd $3, %xmm3, %r10d", "vpextrq $1, %xmm15, %rax", "vpextrq $1, %xmm4, 8(%rsp)",
  "vextractps $2, %xmm0, %r10d", "vextractps $1, %xmm5, 4(%rsp)",
  "vpinsrb $9, %eax, %xmm1, %xmm2", "vpinsrw $2, (%rax), %xmm1, %xmm2",
  "vpinsrd $1, %ebx, %xmm0, %xmm0", "vpinsrq $1, %r10, %xmm9, %xmm10",
  "vpinsrq $1, -8(%rbx,%rax), %xmm3, %xmm3",
  "vpbroadcastb %xmm0, %xmm1", "vpbroadcastw sym(%rip), %ymm2", "vpbroadcastd 4(%rsp), %zmm3",
  "vpbroadcastq -8(%rsi,%r11), %ymm4", "vbroadcastsd %xmm4, %ymm7", "vbroadcastsd 8(%rax,%rcx), %ymm1",
  "vbroadcasti128 -16(%r9), %ymm10", "vmovddup %xmm3, %xmm6", "vmovddup 8(%rdi), %xmm0",
  "vperm2f128 $0x20, %ymm1, %ymm2, %ymm3", "vperm2f128 $0x31, (%rax), %ymm4, %ymm5",
  "vpermq $0x4e, %ymm1, %ymm2", "vpermq $0xd8, -32(%r10,%r14), %ymm3",
  "vpermpd $0x1b, %ymm4, %ymm5", "vpermpd $0x4e, (%rax), %ymm6",
  "vinserti128 $1, %xmm1, %ymm2, %ymm3", "vinserti128 $0, 16(%rsp), %ymm4, %ymm5",
  "vinsertf128 $0, %xmm1, %ymm2, %ymm3", "vinsertf128 $1, 16(%rsp), %ymm2, %ymm3",
  "vextracti128 $1, %ymm2, %xmm3", "vextracti128 $0, %ymm2, 16(%rsp)",
  "vextractf128 $1, %ymm2, %xmm3", "vextractf128 $0, %ymm2, 16(%rsp)",
  "vpshufd $0x1b, %ymm1, %ymm2", "vpshufd $1, (%r15,%r14,1), %xmm4", "vpalignr $8, %xmm1, %xmm2, %xmm3",
  "vpalignr $4, (%rax), %ymm2, %ymm3", "vpsrldq $8, %ymm1, %ymm2", "vpsrldq $4, %xmm1, %xmm2",
  "vpblendd $0xf0, %ymm1, %ymm2, %ymm3", "vpblendd $3, sym(%rip), %ymm2, %ymm3",
  "vpblendw $0x0f, %xmm1, %xmm2, %xmm3", "vblendps $1, 16(%rsp), %xmm2, %xmm3",
  "vblendpd $5, %ymm1, %ymm2, %ymm3", "vshufpd $1, %xmm1, %xmm1, %xmm2", "vshufpd $0xa, (%rax), %ymm2, %ymm3",
  "vunpcklps %xmm2, %xmm0, %xmm0", "vunpckhps (%rax), %ymm1, %ymm2", "vunpcklpd -8(%r9), %xmm1, %xmm1",
  "vunpckhpd %ymm0, %ymm1, %ymm2", "vmovlhps %xmm0, %xmm1, %xmm2",
  "vaddsd %xmm2, %xmm1, %xmm0", "vsubsd 8(%rsp), %xmm1, %xmm0", "vmulsd sym(%rip), %xmm0, %xmm0",
  "vdivsd 16(%rsp), %xmm1, %xmm0", "vroundsd $9, %xmm2, %xmm1, %xmm0", "vroundsd $1, (%rax), %xmm1, %xmm0",
  "vucomisd (%rax), %xmm0", "vcvttsd2sil %xmm0, %eax", "vcvttsd2siq (%rax), %rbx",
  "vsubpd (%rax), %ymm1, %ymm0", "vpmuludq %ymm2, %ymm1, %ymm0", "vpmuludq 32(%rsp), %xmm1, %xmm0",
  "vpmulld %xmm2, %xmm1, %xmm0", "vpmullw (%rax), %ymm1, %ymm0", "vblendvpd %ymm3, %ymm2, %ymm1, %ymm0",
  "vblendvps %xmm3, (%rax), %xmm1, %xmm0", "vphminposuw %xmm1, %xmm0", "vphminposuw 16(%rsp), %xmm2",
  "cbtw", "cwtl", "cltq",
  "pcmpeqb %xmm1, %xmm2", "pcmpeqw (%rax), %xmm3", "pcmpeqd %xmm4, %xmm5", "pcmpeqq %xmm6, %xmm7",
  "pcmpgtb %xmm1, %xmm2", "pcmpgtq (%rax), %xmm3", "pmovmskb %xmm0, %eax", "movmskps %xmm1, %r8d",
  "movmskpd %xmm2, %ecx", "pshuflw $0x1b, %xmm1, %xmm2", "pshufhw $0xe4, (%rax), %xmm3",
  "vtestps %ymm1, %ymm0", "vtestps (%rax), %xmm2", "vtestpd %ymm3, %ymm4",
  -- data words: a label, a difference of labels, a literal
  ".short sym", "a:\nb:\n  .short b - a", ".short 7",
  ".long sym", "a:\nb:\n  .long b-a", ".long -1",
  ".quad sym", "a:\nb:\n  .quad b-a", ".quad 0xFFFFFFFFFFFFFFFF", ".quad sym+8",
  "movq $b-a, %rax",
  -- a jump table: clang -O2 output for a three-case switch
  jumpTable
]

/-- info: [] -/
#guard_msgs in
#eval corpus.filterM (fun s => (!·) <$> roundtrips s)

-- Data words keep their symbolic value.
run_meta do
  let p ← Meta.parse ".LJT:\n  .long .Lcase0 - .LJT\n  .quad 5"
  assert! p == [.label ".LJT", .word 4 (.sub (.label ".Lcase0") (.label ".LJT")),
      .word 8 (.int64 5)]


-- The jump-table entries are label differences, kept symbolic, so a jump table round-trips
-- without fixing the layout.
run_meta do
  let p ← Meta.parse jumpTable
  let table := p.drop (p.length - 3)
  assert! table == [0, 1, 2].map (fun k => .word 4 (.sub (.label s!".Lcase{k}") (.label ".LJTI0_0"))) &&
    (table.map (Directive.fakeSize 0 ·)).sum == 12

-- Data words print with the directive of their size.
#guard toATT [.word 1 (.label "a"), .word 2 (.label "a"), .word 4 (.int64 3),
    .word 8 (.sub (.label "b") (.label "a"))] == ".byte a\n.short a\n.long 3\n.quad b-a"

-- Nested sums and differences keep parentheses (#291).
#guard ATT.const (.sub (.label "L") (.sub (.label "M") (.int64 4))) == "L-(M-4)"
#guard ATT.const (.sub (.label "L") (.add (.label "M") (.int64 4))) == "L-(M+4)"
#guard ATT.const (.add (.label "L") (.sub (.label "M") (.label "N"))) == "L+(M-N)"
#guard ATT.const (.sub (.sub (.label "L") (.label "M")) (.int64 4)) == "(L-M)-4"
#guard ATT.const (.sub (.label "L") (.add (.sub (.label "M") (.label "N")) (.int64 4))) == "L-((M-N)+4)"
#guard ATT.instr (.regular .W64 .W64
    (.add (.reg (.low .rax .W64)) (.imm (.sub (.label "L") (.sub (.label "M") (.int64 4)))))) ==
  "addq $L-(M-4), %rax"
#guard toATT [.word 8 (.sub (.label "L") (.add (.label "M") (.int64 4)))] == ".quad L-(M+4)"

run_meta do
  assert! ← ["cmove %ax, %bx", "cmovzl %eax, %ebx", "cmovnew %ax, %bx", "cmovnel %eax, %ebx", "cmovneq %rax, %rbx"].allM roundtrips
  assert! ← ["loopz foo", "loopnz foo", "loopq foo", "loopeq foo", "loopneq foo", "loopzl foo", "loopnzl foo",
    "loopzw foo", "loopnzw foo", "addr32 loop foo", "addr32 loope foo", "addr32 loopne foo"].allM roundtrips

-- Printed form is canonical AT&T.
run_meta do
  let p ← Meta.parse "movq %rax, -16(%rbp,%rcx,8)\nfoo: imul $3, 8(%eax), %ebx\njne foo\ncall %rax\njmp 8(%rax)\njmp *sym\nnop"
  assert! toATT p == "movq %rax, -16(%rbp,%rcx,8)\nfoo:\nimull $3, 8(%eax), %ebx\njne foo\ncall *%rax\njmp *8(%rax)\njmp *sym\nnop"

-- Every program in the hardware test corpus round-trips.
set_option maxHeartbeats 400000 in
run_meta do
  for f in ← System.FilePath.readDir "Kraken/X64/Test/asm" do
    if f.path.extension == some "S" then
      unless ← roundtrips (stripDirectives (← IO.FS.readFile f.path)) do
        throwError s!"{f.path} does not round-trip"

#guard stripDirectives ".L0: retq" == ".L0: retq"
#guard stripDirectives ".ascii \"a:b\"" == ""
#guard stripDirectives ".size f, 8 # note:" == ""
