module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejNtt
public import VerifiedGarbage.Impl.MlKem.X86_64.Avx
public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34

/-!
# ML-DSA on x86-64: `vg_mldsa_rej_ntt_poly8`

`rej8 w(seeds = rdi, a = rsi, scratch = rdx) -> eax` samples `RejNTTPoly`
(FIPS 204, Algorithm 30) from the eight seeds of 34 bytes at `seeds` to the
eight polynomials at `a`. It returns 1 if each seed has 256 coefficients in
its first 1008 bytes of SHAKE128 output, and 0 otherwise.

With AVX2 or AVX-512 (`w`), it squeezes 840 bytes of each seed, of four or
eight at once (`shake34`), and reads the candidates of each eight at a time
(`parse`). A seed whose 840 bytes have fewer than 256 coefficients is
sampled again, by `vg_mldsa_rej_ntt_poly`, which the baseline implementation
calls for every seed.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Rej8

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb)
open VG.Impl.Sha3.X86_64.Shake34 (shake34)

/-- The constants of `parse`. -/
def consts : List (BitVec 64) :=
  [0x8005040380020100, 0x800b0a0980080706, 0x8009080780060504, 0x800f0e0d800c0b0a,
    0x007fffff007fffff, 0x007fffff007fffff, 0x007fffff007fffff, 0x007fffff007fffff,
    0x007fe001007fe001, 0x007fe001007fe001, 0x007fe001007fe001, 0x007fe001007fe001]

/-- Their name. -/
def tblName : String := "VG_MLDSA_PARSE_TBL"

/-- The constants, to `ymm2`, `ymm3` and `ymm4`. -/
def cst : List Instr :=
  [.leaSym .r11 tblName, .vmovdquTbl .xmm2 (at_ .r11 0) tblName consts,
    .vmovdquTbl .xmm3 (at_ .r11 32) tblName consts, .vmovdquTbl .xmm4 (at_ .r11 64) tblName consts]

/-- The eight candidates of the 24 bytes at `rsi` in `ymm0`, and ZF iff all are less than `q`. -/
def cand : List Instr :=
  [.vmovdquLoad .l256 .xmm0 (at_ .rsi 0), .vop (.vpermq .xmm0 .xmm0 0x94), vb .vpshufb .xmm0 .xmm0 .xmm2,
    vb .vpand .xmm0 .xmm0 .xmm3, vb .vpsubd .xmm1 .xmm0 .xmm4, .vpmovmskb .l256 .rax .xmm1,
    .alu32 .and .rax (.imm 0x88888888), .alu32 .cmp .rax (.imm 0x88888888)]

/-- `[rbp + 4 rdi]`: `a[j]`. -/
def aJ : MemOp := { base := .rbp, index := some .rdi, scale := 4 }

/-- All eight candidates stored. -/
def all8 : List Instr :=
  [.vmovdquStore .l256 aJ .xmm0, .alu .add .rdi (.imm 8), .alu .add .rsi (.imm 24)]

/-- Eight iterations of `vg_mldsa_rej_ntt_poly`'s loop. -/
def sca8 : Prog isa := .seq (.block [.mov32 .rcx (.imm 8)]) (.loop rnBody .ne)

/-- Eight candidates. -/
def grp : Prog isa :=
  .seq (.block cand) (.seq (.ite .e (.block all8) sca8) (.block [.alu .sub .r10 (.imm 1)]))

/-- `parse(x = rdi, a = rsi) -> eax`: the coefficients of the 840 bytes at `x`, to `a`, and whether there are 256. -/
def parse : Prog isa :=
  .seq (.block ([.mov .r9 (.reg .rbp), .mov .rbp (.reg .rsi), .mov .rsi (.reg .rdi), .mov32 .rdi (.imm 0),
      .mov32 .r10 (.imm 32)] ++ cst))
    (.seq (.loop grp .ne)
      (.seq (.block [.alu .cmp .rdi (.imm 256)])
        (.seq (.ite .e (.block []) (.seq (.block [.mov32 .rcx (.imm 24)]) (.loop rnBody .ne)))
          (.block [.mov .rax (.reg .rdi), .shift .shr .rax 8, .mov .rbp (.reg .r9), .vop .vzeroupper]))))

/-- The working space of the calls, after the 6720 bytes of output. -/
def oWork : Nat := 6720
/-- Where the registers are saved. -/
def oSave : Nat := 9088

/-- The callee-saved registers the function uses. -/
def saved : List Reg := [.rbx, .r12, .r13, .r14]

/-- `rbx`, `r12` and `r13` hold the arguments, and `r14` the result. -/
def pro : List Instr :=
  (List.range 4).map (fun k => .store (at_ .rdx (oSave + 8 * k)) (saved.getD k .rbx)) ++
    [.mov .rbx (.reg .rdx), .mov .r12 (.reg .rdi), .mov .r13 (.reg .rsi), .mov32 .r14 (.imm 1)]

/-- The result, and the registers restored. -/
def epi : List Instr :=
  .mov .rax (.reg .r14) :: .mov .rdx (.reg .rbx) ::
    (List.range 4).map (fun k => .mov (saved.getD k .rbx) (.mem (at_ .rdx (oSave + 8 * k))))

/-- 840 bytes of output of the seeds from `4 g` on: of eight of them if `w`, and of four otherwise. -/
def fill (w : Bool) (g : Nat) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (136 * g))), .mov .rsi (.reg .rbx),
    .alu .add .rsi (.imm (BitVec.ofNat 32 (3360 * g))), .mov .rdx (.reg .rbx), .alu .add .rdx (.imm (BitVec.ofNat 32 oWork))])
    (.call (bif w then "vg_shake128_34x8_avx512" else "vg_shake128_34x4_avx2") (shake34 w))

/-- The output of every seed, which the baseline implementation does not need. -/
def fills : Option Bool → Prog isa
  | none => .block []
  | some false => .seq (fill false 0) (fill false 1)
  | some true => fill true 0

/-- `vg_mldsa_rej_ntt_poly` on seed `k`. -/
def scalar (k : Nat) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (34 * k))),
      .mov .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (1024 * k))), .mov .rdx (.reg .rbx),
      .alu .add .rdx (.imm (BitVec.ofNat 32 oWork))])
    (.call "vg_mldsa_rej_ntt_poly" rejNTTShort)

/-- Polynomial `k`, from the output of seed `k`, or from the seed if that does not suffice. -/
def vector (k : Nat) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .rbx), .alu .add .rdi (.imm (BitVec.ofNat 32 (840 * k))),
      .mov .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (1024 * k)))])
    (.seq (.call "vg_mldsa_rej_ntt_parse" parse)
      (.seq (.block [.alu32 .cmp .rax (.imm 0)]) (.ite .e (scalar k) (.block []))))

/-- Polynomial `k`, and `r14 ← r14 ∧ result`. -/
def step (v : Bool) (k : Nat) : Prog isa :=
  .seq (bif v then vector k else scalar k) (.block [.alu32 .and .r14 (.reg .rax)])

/-- The first `n` polynomials. -/
def steps (v : Bool) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (steps v n) (step v n)

/-- `vg_mldsa_rej_ntt_poly8`: the baseline implementation for `none`, with AVX2 for `some false`
and with AVX-512 for `some true`. -/
def rej8 (w : Option Bool) : Prog isa :=
  .seq (.block pro) (.seq (fills w) (.seq (steps w.isSome 8) (.block epi)))

end VG.Impl.MlDsa.X86_64.Sample.Rej8
