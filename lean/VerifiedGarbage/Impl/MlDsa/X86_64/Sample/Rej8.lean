module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejNtt
public import VerifiedGarbage.Impl.MlKem.X86_64.Sample4
public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34
public import VerifiedGarbage.Impl.Sha3.X86_64.Stream

/-!
# ML-DSA on x86-64: `vg_mldsa_rej_ntt_poly8`, `vg_mldsa_rej_ntt_poly7_absorb` and `vg_mldsa_rej_ntt_poly3_absorb`

`rej8 w(seeds = rdi, a = rsi, scratch = rdx) -> eax` samples `RejNTTPoly`
(FIPS 204, Algorithm 30) from the eight seeds of 34 bytes at `seeds` to the
eight polynomials at `a`. It returns 1 if each seed has 256 coefficients in
its first 1008 bytes of SHAKE128 output, and 0 otherwise.

With AVX2 or AVX-512 (`w`), it squeezes 840 bytes of each seed, of four or
eight at once (`shake34`), and reads the candidates of each eight or sixteen
at a time (`parse`). A seed whose 840 bytes have fewer than 256 coefficients is
sampled again, by `vg_mldsa_rej_ntt_poly`, which the baseline implementation
calls for every seed.

`rejh w n(seeds = rdi, a = rsi, scratch = rdx, st = rcx, data = r8, idle = r9) -> eax`
does the same for the first four (`n = .four`) or eight seeds but the first,
whose polynomial it leaves as it is, and absorbs the `5 - idle` blocks (one to five) of 136 bytes at `data` into
the sponge at `st`. With AVX2 or AVX-512 it is the first of the states permuted
together that does, so that the hash costs no permutations of its own. The
baseline implementation calls `vg_keccak_absorb_scratch`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample.Rej8

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.MlKem.X86_64.Sample4 (permQ)
open VG.Impl.Sha3.X86_64.X4 (vb)
open VG.Impl.Sha3.X86_64.Shake34 (shake34)

/-- The constants of `parse false`. -/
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

/-- The constants of `parse true`: the indices of `vpermw`, which moves 12 bytes to each lane, and a
lane each of `vpshufb`'s indices, `2²³ - 1`, `q` and the comparison's `2¹⁶`. -/
def constsZ : List (BitVec 64) :=
  (List.range 8).map permQ ++ [0x8005040380020100, 0x800b0a0980080706, 0x007fffff007fffff, 0x007fffff007fffff,
    0x007fe001007fe001, 0x007fe001007fe001, 0x0001000000010000, 0x0001000000010000]

/-- Their name. -/
def tblZ : String := "VG_MLDSA_PARSE16_TBL"

/-- The constants, to `zmm5`, `zmm2`, `zmm3`, `zmm4` and `zmm6`. -/
def cstZ : List Instr :=
  [.leaSym .r11 tblZ, .vmovdqu32Tbl .xmm5 (at_ .r11 0) tblZ constsZ, .vmovdqu32Tbl .xmm6 (at_ .r11 64) tblZ constsZ,
    .zop (.vshufi32x4 .xmm2 .xmm6 .xmm6 0), .zop (.vshufi32x4 .xmm3 .xmm6 .xmm6 0x55),
    .zop (.vshufi32x4 .xmm4 .xmm6 .xmm6 0xaa), .zop (.vshufi32x4 .xmm6 .xmm6 .xmm6 0xff)]

/-- The sixteen candidates of the 48 bytes at `rsi` in `zmm0`, and ZF iff all are less than `q`: no word of
the candidates minus `q` is then less than the word of `zmm6`, 0 for a low half and 1 for a high one. -/
def candZ : List Instr :=
  [.vmovdqu32Load .xmm0 (at_ .rsi 0), .zop (.vpermw .xmm0 .xmm5 .xmm0), .zop (.zbin .vpshufb .xmm0 .xmm0 .xmm2),
    .zop (.zbin .vpandq .xmm0 .xmm0 .xmm3), .zop (.zbin .vpsubd .xmm1 .xmm0 .xmm4), .vpcmpltuw .rax .xmm1 .xmm6,
    .alu32 .cmp .rax (.imm 0)]

/-- The candidates of a group. -/
def gz (z : Bool) : Nat := bif z then 16 else 8

/-- The groups. -/
def gn (z : Bool) : Nat := bif z then 16 else 32

/-- `[r15 + 4 rdi]`: `a[j]`. -/
def aJ : MemOp := { base := .r15, index := some .rdi, scale := 4 }

/-- All eight candidates stored. -/
def all8 : List Instr :=
  [.vmovdquStore .l256 aJ .xmm0, .alu .add .rdi (.imm 8), .alu .add .rsi (.imm 24)]

/-- All sixteen candidates stored. -/
def all16 : List Instr :=
  [.vmovdqu32Store aJ .xmm0, .alu .add .rdi (.imm 16), .alu .add .rsi (.imm 48)]

/-- A group's iterations of `vg_mldsa_rej_ntt_poly`'s loop. -/
def scaG (z : Bool) : Prog isa := .seq (.block [.mov32 .rcx (.imm (BitVec.ofNat 32 (gz z)))]) (.loop rnBody .ne)

/-- A group: eight candidates, or sixteen if `z`. -/
def grp (z : Bool) : Prog isa :=
  .seq (.block (bif z then candZ else cand))
    (.seq (.ite .e (.block (bif z then all16 else all8)) (scaG z)) (.block [.alu .sub .r10 (.imm 1)]))

/-- `parse(x = rdi, a = rsi) -> eax`: the coefficients of the 840 bytes at `x`, to `a`, and whether there are 256,
with AVX-512 if `z` and AVX2 otherwise. -/
def parse (z : Bool) : Prog isa :=
  .seq (.block ([.mov .r9 (.reg .r15), .mov .r15 (.reg .rsi), .mov .rsi (.reg .rdi), .mov32 .rdi (.imm 0),
      .mov32 .r10 (.imm (BitVec.ofNat 32 (gn z)))] ++ bif z then cstZ else cst))
    (.seq (.loop (grp z) .ne)
      (.seq (.block [.alu .cmp .rdi (.imm 256)])
        (.seq (.ite .e (.block []) (.seq (.block [.mov32 .rcx (.imm 24)]) (.loop rnBody .ne)))
          (.block [.mov .rax (.reg .rdi), .shift .shr .rax 8, .mov .r15 (.reg .r9), .vop .vzeroupper]))))

/-- How many seeds a call takes. -/
inductive Count where
  | four | eight
  deriving DecidableEq

/-- Their number. -/
def Count.num : Count → Nat
  | .four => 4
  | .eight => 8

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

/-- 840 bytes of output of the seeds from `4 g` on: of eight of them if `w`, and of four otherwise, with
AVX-512VL's permutation if `fast`. If `h`, the first state absorbs the data instead, with the last three arguments of `shake34` as they are. -/
def fill (w h : Bool) (g : Nat) (fast : Bool := false) : Prog isa :=
  .seq (.block ([.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (136 * g))), .mov .rsi (.reg .rbx),
    .alu .add .rsi (.imm (BitVec.ofNat 32 (3360 * g))), .mov .rdx (.reg .rbx), .alu .add .rdx (.imm (BitVec.ofNat 32 oWork))] ++
    bif h then [] else [.mov .rcx (.reg .rbx), .mov .r8 (.reg .rbx), .mov32 .r9 (.imm 5)]))
    (.call (bif w then "vg_shake128_34x8_avx512" else bif fast then "vg_shake128_34x4_avx512vl" else "vg_shake128_34x4_avx2")
      (shake34 w fast))

/-- The arguments of `vg_keccak_absorb_scratch`: `r8` is 136 times the number of blocks. -/
def absArgs : List Instr :=
  [.mov .rdi (.reg .rcx), .mov .rcx (.reg .r8), .mov32 .r8 (.imm 5), .alu .sub .r8 (.reg .r9), .shift .shl .r8 3,
    .mov .rax (.reg .r8), .shift .shl .rax 4, .alu .add .r8 (.reg .rax), .mov32 .rsi (.imm 136), .mov32 .rdx (.imm 0),
    .mov .r9 (.reg .rbx), .alu .add .r9 (.imm (BitVec.ofNat 32 oWork))]

/-- The data absorbed on its own. -/
def absorbs : Prog isa := .seq (.block absArgs) (.call "vg_keccak_absorb_scratch" Impl.Sha3.X86_64.Stream.absorb)

/-- The output of the first `n` seeds, which the baseline implementation does not need, and the data
absorbed if `h`. -/
def fills (h : Bool) (n : Count) : Option Bool → Prog isa
  | none => bif h then absorbs else .block []
  | some false => match n with
    | .four => fill false h 0
    | .eight => .seq (fill false h 0) (fill false false 1)
  | some true => match n with
    | .four => fill false h 0 true
    | .eight => fill true h 0

/-- `vg_mldsa_rej_ntt_poly` on seed `k`. -/
def scalar (k : Nat) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .r12), .alu .add .rdi (.imm (BitVec.ofNat 32 (34 * k))),
      .mov .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (1024 * k))), .mov .rdx (.reg .rbx),
      .alu .add .rdx (.imm (BitVec.ofNat 32 oWork))])
    (.call "vg_mldsa_rej_ntt_poly" rejNTTShort)

/-- Polynomial `k`, from the output of seed `k`, or from the seed if that does not suffice. -/
def vector (z : Bool) (k : Nat) : Prog isa :=
  .seq (.block [.mov .rdi (.reg .rbx), .alu .add .rdi (.imm (BitVec.ofNat 32 (840 * k))),
      .mov .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (1024 * k)))])
    (.seq (.call (bif z then "vg_mldsa_rej_ntt_parse_avx512" else "vg_mldsa_rej_ntt_parse") (parse z))
      (.seq (.block [.alu32 .cmp .rax (.imm 0)]) (.ite .e (scalar k) (.block []))))

/-- Polynomial `k`, and `r14 ← r14 ∧ result`. -/
def step (w : Option Bool) (k : Nat) : Prog isa :=
  .seq (w.elim (scalar k) (vector · k)) (.block [.alu32 .and .r14 (.reg .rax)])

/-- The first polynomial: not that of the first seed if `h`. -/
def lo (h : Bool) : Nat := bif h then 1 else 0

/-- The first `n` polynomials, but those before `lo h`. -/
def steps (w : Option Bool) (h : Bool) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => if n < lo h then steps w h n else .seq (steps w h n) (step w n)

/-- `rej8`, or `rejh` if `h`, for `n` seeds. -/
def rejs (w : Option Bool) (h : Bool) (n : Count) : Prog isa :=
  .seq (.block pro) (.seq (fills h n w) (.seq (steps w h n.num) (.block epi)))

/-- `vg_mldsa_rej_ntt_poly8`: the baseline implementation for `none`, with AVX2 for `some false`
and with AVX-512 for `some true`. -/
def rej8 (w : Option Bool) : Prog isa := rejs w false .eight

/-- `vg_mldsa_rej_ntt_poly3_absorb` (`n = .four`) and `vg_mldsa_rej_ntt_poly7_absorb`, for the same variants. -/
def rejh (w : Option Bool) (n : Count) : Prog isa := rejs w true n

end VG.Impl.MlDsa.X86_64.Sample.Rej8
