module

import VerifiedGarbage.Proof.Ecdsa.X86.Inv
public import VerifiedGarbage.Proof.Ecdsa.X86.Stages
import VerifiedGarbage.Proof.Weierstrass.X86.Rep
import VerifiedGarbage.Proof.Ecdsa.Sign
import VerifiedGarbage.Proof.Ecdsa.X86.Finish
import VerifiedGarbage.Proof.Ecdsa.X86.PtLays
import VerifiedGarbage.Proof.Ecdsa.X86.Scalar
import VerifiedGarbage.Proof.Ecdsa.X86.Middle
public import VerifiedGarbage.Proof.Ecdsa.X86.Lays
import VerifiedGarbage.Proof.Ecdsa.X86.Setup
import VerifiedGarbage.Proof.Weierstrass.X86.Bits
import VerifiedGarbage.Proof.Weierstrass.X86.Copy
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Mont.X86.Instr
public import VerifiedGarbage.Proof.Weierstrass.X86.LadderPCall
public import VerifiedGarbage.Proof.Ecdsa.X86.Fixed
public import VerifiedGarbage.Proof.Weierstrass.X86.Ladder
public import VerifiedGarbage.Proof.Weierstrass.X86.LadderP
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.Contract

/-! ### `Ecdsa.X86.QMul`, which this module and modules that import it used -/

section

/-! ### `Ecdsa.X86.MulFn`, which only this module used -/

section

/-!
# `vg_<curve>_mul` on x86 (32-bit): the body

`mulBody` (`Impl/Ecdsa/X86.lean`) makes the table of the bits of the
number at `K`'s slot, copies `Q` from `R`'s first two slots to `ACC` and
`PT`, sets `R = O` from zero and one, and runs the ladder from the point at
`ACC`, `PT`, `ONEP` (`c.mulLadder`, `ladAt c ACC PT`). For any invariant `Q`
of the ladder from the point at `RX`, `RY`, `ONEP` (`Step` of `ladAt c RX
RY`, which the copies carry to the ladder's point) that accepts `O`, `Q 0`
accepts what `R` holds at the end, and the body writes only what the ladder
writes, `ACC`, `PT` and the table of bits (`mulBody_ok`). As on PPC64LE
(`Proof/Ecdsa/PPC64LE/LadPow.lean`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg}

/-- `[o] = [a]`, on numbered slots. -/
theorem copySl_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base size c.dep) {o a : Nat}
    (ho : o < 45) (ha : a < 45) (hoa : o ≠ a) :
    WP isa (.block (copy (2 * c.n) (c.sl o) (c.sl a))) s fun s' =>
      sv c base s' o = sv c base s a ∧ Keeps [.eax] s s' ∧
      Outside base (c.sl o) (8 * c.n) s.mem s'.mem := by
  have := sl_apart c hoa
  have := sl_le c hc.n10 ho
  have := sl_le c hc.n10 ha
  refine WP.mono (copy_ok (2 * c.n) hs (by omega_arith) (by omega_using [this]) (by omega_arith)) fun s' ⟨e, k, O⟩ => ⟨?_, k, ?_⟩
  · show wordsVal _ _ _ _ = wordsVal _ _ _ _
    rw [wordsVal_eq_val32, wordsVal_eq_val32, e]
  · rw [show 8 * c.n = 4 * (2 * c.n) by omega_using []]; exact O

end VG.Proof.Ecdsa.X86

end

end

/-!
# `[k]P` on x86 (32-bit): the call of `vg_<curve>_mul`, or the ladder inline

`qMul_ok`: `R = [k]P` for the point at `gx`, `gy`, `ONEP` (`Cfg.qMul`), by a
call of `vg_<curve>_mul` if the curve has it (`Cfg.mul`), from `k` at `K`'s
slot, else by the signature's ladder inline (`ladderP`), from the table of
`k`'s bits. For any invariant `Q` of the ladder from that point that accepts
both `R` and `O` (as zero and one hold it), `Q 0` accepts what `R` holds at
the end; only `powClob`, what `ladderP` writes and `genX` change, and the
caller's argument holding the working space (`Point.LadArg`), which the call
reloads `edi` from as `ladderP`'s calls do, is kept. As on PPC64LE
(`Proof/Ecdsa/PPC64LE/LadPow.lean`).
-/

@[expose] public section

end

end

/-!
# ECDSA on x86 (32-bit): the whole function

`sign_ok`: `Cfg.sign` computes the specification's signature of the hash
with `d` and `k`, for any curve the proof of the code supports (`CfgOk`)
whose group law the proofs support (`Law`), restores the callee-saved
registers and changes memory only in the working space and `out`. Four
stages, each a lemma, as on AArch64 (`Proof/Ecdsa/AArch64/Main.lean`): the
setup and the tables of bits (`stage₁`, in `Stages.lean`), `[k]G` and
`Z^(p-2)` (`stage₂`), `x`, `r`, the checks and `k^(n-2)` (`stage₃`), and
`s`, its check and the result (`stage₄`); `signWith_eq` connects what they
compute to the specification.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : Cfg} {A : Args}

/-- The ranges of numbered slots and of the accumulator. -/
abbrev slWk (c : Cfg) (l : List Nat) : List (Nat × Nat) := slW c l ++ wkW c

theorem apart_slWk {l : List Nat} {i : Nat} (hi : i < 45) (hl : i ∉ l) (hn : c.n < 10 := by n10) :
    ∀ w ∈ slWk c l, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
  apart_append (apart_slW hl) (apart_wk hi)

theorem tbl_apart_slWk {l : List Nat} (hl : ∀ i ∈ l, i < 45) {j t : Nat} (hj : j < 3) (ht : t < 64 * c.n)
    (hn : c.n < 10 := by n10) :
    ∀ w ∈ slWk c l, bitsAt c.n j + t + 1 ≤ w.1 ∨ w.1 + w.2 ≤ bitsAt c.n j + t :=
  apart_append (tbl_apart_slW hl j t) (tbl_apart_wk hj ht)

theorem fixedOk_slWk {l : List Nat} (hl : ∀ i ∈ l, i = TMP ∨ 12 ≤ i) (hn : c.n < 10 := by n10) :
    FixedOk c (slWk c l) :=
  (fixedOk_slW hl).append fixedOk_wk

/-- After `[k]G` and `Z^(p-2)`. -/
structure St₂ (c : Cfg) (A : Args) (s₀ : State) (base : Addr) (s : State) : Prop extends Keep c s₀ base s where
  k : sv c base s K = kv c A s₀
  d : sv c base s D = dv c A s₀
  e : sv c base s E = ev c A s₀
  flag : flagW c base s = BitVec.allOnes 32
  t₂ : c.tab₂ A = true → ∀ t < 64 * c.n, s.mem (off base (bitsAt c.n 2 + t)) = if (c.C.n - 2).testBit t then 1 else 0
  rep : Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
    (tmv c.C c.n base s (c.sl RZ)) (mul (kv c A s₀) (G c.C))
  acc_lt : sv c base s ACC < c.C.p
  acc : toM c.C.p (2 ^ (64 * c.n)) (sv c base s ACC) = tmv c.C c.n base s (c.sl RZ) ^ (c.C.p - 2)
  rz_lt : sv c base s RZ < c.C.p

/-- After `x`, `r`, the checks and `k^(n-2)`. -/
structure St₃ (c : Cfg) (A : Args) (s₀ : State) (base : Addr) (s : State) : Prop extends Keep c s₀ base s where
  d : sv c base s D = dv c A s₀
  e : sv c base s E = ev c A s₀
  rep : Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
    (tmv c.C c.n base s (c.sl RZ)) (mul (kv c A s₀) (G c.C))
  x_lt : sv c base s X < c.C.p
  x : Fin.ofNat c.C.p (sv c base s X) =
    tmv c.C c.n base s (c.sl RX) * tmv c.C c.n base s (c.sl RZ) ^ (c.C.p - 2)
  rr : sv c base s RR = sv c base s X % c.C.n
  flag : flagW c base s = BitVec.allOnes 32 &&&
    mask32 (0 < dv c A s₀ ∧ dv c A s₀ < c.C.n) &&& mask32 (0 < kv c A s₀ ∧ kv c A s₀ < c.C.n) &&&
    mask32 (sv c base s X % c.C.n ≠ 0)
  acc : toM c.C.n (2 ^ (64 * c.n)) (sv c base s ACC) = Fin.ofNat c.C.n (kv c A s₀) ^ (c.C.n - 2)

/-- `x`, `r`, `k R mod n` and the checks, then `k^(n-2)`. -/
theorem stage₃ (hc : CfgOk c) {s₀ : State} {base : Addr} {s : State} (hS : St₂ c A s₀ base s) (hA : A.t₂ = true)
    (hst : ∀ r ∈ s₀.wr, Region.Disjoint (below (s₀.gpr .esp) c.stk) r)
    (hsp₁ : SpOk c.middle c.stk) (hsp₂ : SpOk c.nPow c.stk) {rest : Prog isa} {Q : State → Prop} (h : ∀ s', St₃ c A s₀ base s' → WP isa rest s' Q) :
    WP isa (.seq c.middle (.seq c.nPow rest)) s Q := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hS.scr.nowrap
  obtain hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have F := hS.fixed
  refine WP.seq (hS.withSp hsp₁ ?_)
  rw [middle_eq]
  refine midOps_ok hc hS.scr (modP_of hc F.mp) (modN_of hc F.mn) hS.acc_lt F.one F.zero F.r2n
    fun s₇ Mp => ?_
  obtain F₇ := F.unch h7 hn (fixedOk_slWk (l := [XM, X, RR, KM, TMP]) (by decide)) Mp.unch
  obtain esp₇ : s₇.gpr .esp = s.gpr .esp := Mp.gpr _ (by decide)
  refine WP.mono (checks_ok hc Mp.scr F₇.mn (by rw [Mp.wr, esp₇]; exact hS.stack24 hst)
    (by rw [esp₇]; exact hS.sp24)) fun s₈ ⟨f₈, k₈, O₈⟩ w₈ => ?_
  obtain hs₈ := Mp.scr.of_keeps k₈ (by decide)
  obtain F₈ := F₇.unch h7 hn (fixedOk_flag.append (fixedOk_wk h7)) O₈
  obtain e₈ : ∀ {i}, i < 45 → i ≠ FLAG → sv c base s₈ i = sv c base s₇ i := fun hi hf =>
    sv_unch O₈ h7 hn hi (apart_append (apart_flag h0 hf) (apart_wk hi h7))
  obtain e₇ : ∀ {i}, i < 45 → i ∉ [XM, X, RR, KM, TMP] → sv c base s₇ i = sv c base s i := fun hi hl =>
    sv_unch Mp.unch h7 hn hi (apart_slWk hi hl)
  obtain K₈ : Keep c s₀ base s₈ := ⟨hs₈, by rw [k₈.1 _ (by decide), Mp.gpr _ (by decide), hS.esp],
    by rw [k₈.2.1, Mp.rd, hS.rd], by rw [k₈.2.2, Mp.wr, hS.wr], F₈, w₈, hS.sp_lo⟩
  refine WP.seq (K₈.withSp hsp₂ (WP.mono (nPow_ok hc hs₈ (K₈.stack24 hst) K₈.sp24 hsp₂.1
    (modN_of hc F₈.mn) (lt_of_eq_of_lt (e₈ (i := KM) (by decide) (by decide)) Mp.km_lt) F₈.onen
    (fun hr t ht => by
      show s₈.mem (off base (bitsAt c.n 2 + t)) = _
      rw [tbl_unch O₈ h7 (j := 2) (by decide) ht
        (apart_append (tbl_apart_flag h0 2 t) (tbl_apart_wk (by decide) ht h7)),
        tbl_unch Mp.unch h7 (j := 2) (by decide) ht (tbl_apart_slWk (by decide) (by decide) ht)]
      exact hS.t₂ (tab₂_of hA hr) t ht)
    (show c.C.n - 2 < 2 ^ (64 * c.n) by have := hc.n_lt; omega_arith)) fun s₉ ⟨K₉, U₉, lt₉, v₉⟩ w₉ => h s₉ ?_))
  obtain e₉ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP] → sv c base s₉ i = sv c base s₈ i := fun hi hl =>
    sv_unch U₉ h7 hn hi (apart_pwW hi hl)
  -- The slots `middle` and the power do not write.
  obtain a₉ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP] → i ≠ FLAG → i ∉ [XM, X, RR, KM, TMP] →
      sv c base s₉ i = sv c base s i := fun hi h₁ h₂ h₃ =>
    ((e₉ hi h₁).trans (e₈ hi h₂)).trans (e₇ hi h₃)
  obtain x₉ : sv c base s₉ X = sv c base s₇ X :=
    (e₉ (i := X) (by decide) (by decide)).trans (e₈ (by decide) (by decide))
  obtain rr₉ : sv c base s₉ RR = sv c base s₇ RR :=
    (e₉ (i := RR) (by decide) (by decide)).trans (e₈ (by decide) (by decide))
  obtain tR : ∀ i ∈ [RX, RY, RZ], tmv c.C c.n base s₉ (c.sl i) = tmv c.C c.n base s (c.sl i) := by
    intro i hi
    show toM _ _ (sv c base s₉ i) = toM _ _ (sv c base s i)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rw [a₉ (by decide) (by decide) (by decide) (by decide)]
  refine ⟨⟨hs₈.of_keeps K₉ (by decide), by rw [K₉.1 _ (by decide), K₈.esp], by rw [K₉.2.1, K₈.rd],
    by rw [K₉.2.2, K₈.wr], F₈.unch h7 hn fixedOk_pwW U₉, w₉, hS.sp_lo⟩,
    by rw [a₉ (i := D) (by decide) (by decide) (by decide) (by decide), hS.d],
    by rw [a₉ (i := E) (by decide) (by decide) (by decide) (by decide), hS.e],
    by rw [tR RX (by simp), tR RY (by simp), tR RZ (by simp)]; exact hS.rep,
    by rw [x₉]; exact Mp.x_lt,
    by rw [x₉, Mp.x, tR RX (by simp), tR RZ (by simp), hS.acc],
    by rw [rr₉, x₉]; exact Mp.rr, ?_, ?_⟩
  · rw [flagW, flag_unch_pwW U₉ h7 h0 hn, ← flagW, f₈, flagW, flag_unch Mp.unch h7 h0 hn (by decide),
      ← flagW, hS.flag, e₇ (i := D) (by decide) (by decide), e₇ (i := K) (by decide) (by decide), hS.d, hS.k,
      Mp.rr, x₉]
  · refine v₉.trans ?_
    show toM c.C.n (2 ^ (64 * c.n)) (sv c base s₈ KM) ^ _ = _
    rw [e₈ (i := KM) (by decide) (by decide), Mp.km, hS.k]

/-- The result the contract asks for: the specification's signature of the
hash with `d` and `k`, big-endian, and `1`, or zeros and `0`. -/
def SignPost (c : Cfg) (s₀ s' : State) : Prop :=
  match Spec.Ecdsa.signWith c.C (ofBytes (Spec.Ecdsa.bytesAt s₀.mem (ptr s₀ 1) c.C.len))
      (Spec.Ecdsa.hashToInt c.C (Spec.Ecdsa.bytesAt s₀.mem (ptr s₀ 2) c.C.len))
      (ofBytes (Spec.Ecdsa.bytesAt s₀.mem (ptr s₀ 3) c.C.len)) with
  | some rs => s'.gpr .eax = 1 ∧
      Spec.Ecdsa.bytesAt s'.mem (ptr s₀ 0) (2 * c.C.len) = Spec.Ecdsa.encode c.C rs
  | none => s'.gpr .eax = 0 ∧
      Spec.Ecdsa.bytesAt s'.mem (ptr s₀ 0) (2 * c.C.len) = List.replicate (2 * c.C.len) 0

/-- What the ABI asks for, but the return address: the callee-saved
registers restored, `esp` kept; and memory changed only in the writable
regions and the stack below `esp` that the calls use. -/
structure SignKeep (c : Cfg) (s₀ s' : State) : Prop where
  saved : ∀ rd ∈ Cfg.saved, s'.gpr rd.1 = s₀.gpr rd.1
  esp : s'.gpr .esp = s₀.gpr .esp
  frame : Frame (s₀.wr ++ [below (s₀.gpr .esp) c.stk]) s₀.mem s'.mem

/-- Memory the code does not write: a region apart from the writable regions
and the stack the calls use. -/
theorem Pre.frame_readW {s₀ : State} {extra : List Region} (hp : Pre c s₀ extra) {m : Mem}
    (hf : Frame (s₀.wr ++ [below (s₀.gpr .esp) c.stk]) s₀.mem m) {a : Addr} (hb : (⟨a, 4⟩ : Region).Disjoint (outR c s₀))
    (hs : (⟨a, 4⟩ : Region).Disjoint (scR s₀)) (hl : (⟨a, 4⟩ : Region).Disjoint (below (s₀.gpr .esp) c.stk)) :
    m.readW a 32 = s₀.mem.readW a 32 := by
  refine hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
  rw [hp.wr] at hr
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hb
  · exact hs
  · exact hl

/-- The return address is kept. -/
theorem SignKeep.ret {s₀ s' : State} {extra : List Region} (hp : Pre c s₀ extra) (K : SignKeep c s₀ s') :
    s'.mem.readW ((s₀.gpr .esp).setWidth 64) 32 = s₀.mem.readW ((s₀.gpr .esp).setWidth 64) 32 :=
  hp.frame_readW K.frame hp.ret_out hp.ret_sc (below_disjoint_ret hp.sp_lo).symm

/-- The calls of `scalar`, before its checks. -/
abbrev scalarOps (c : Cfg) : Prog isa :=
  [Mont.mulCall c.SN (c.sl RM) (c.sl RR) (c.sl R2N), Mont.mulCall c.SN (c.sl DM) (c.sl D) (c.sl R2N),
    Mont.mulCall c.SN (c.sl EM) (c.sl E) (c.sl R2N), Mont.mulCall c.SN (c.sl TT) (c.sl RM) (c.sl DM),
    Mont.addCall c.SN (c.sl TT) (c.sl TT) (c.sl EM), Mont.mulCall c.SN (c.sl SM) (c.sl ACC) (c.sl TT)].foldr
    .seq (Mont.mulCall c.SN (c.sl SS) (c.sl SM) (c.sl ONE))

theorem scalar_split (c : Cfg) : c.scalar =
    [Mont.mulCall c.SN (c.sl RM) (c.sl RR) (c.sl R2N), Mont.mulCall c.SN (c.sl DM) (c.sl D) (c.sl R2N),
    Mont.mulCall c.SN (c.sl EM) (c.sl E) (c.sl R2N), Mont.mulCall c.SN (c.sl TT) (c.sl RM) (c.sl DM),
    Mont.addCall c.SN (c.sl TT) (c.sl TT) (c.sl EM), Mont.mulCall c.SN (c.sl SM) (c.sl ACC) (c.sl TT)].foldr
    .seq (.seq (Mont.mulCall c.SN (c.sl SS) (c.sl SM) (c.sl ONE))
      (.block (c.checkNonzero (c.sl SS) ++ c.finish))) := rfl

/-- `s`, its check, and the result. -/
theorem stage₄ (hc : CfgOk c) (hC : Law c.C) {s₀ : State} {extra : List Region} (hp : Pre c s₀ extra) {base : Addr} (hb : base = ptr s₀ 4)
    {s : State} (hS : St₃ c .sign s₀ base s) (hsp : SpOk (scalarOps c) c.stk) :
    WP isa c.scalar s fun s' => SignKeep c s₀ s' ∧ SignPost c s₀ s' := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hS.scr.nowrap
  obtain hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have F := hS.fixed
  rw [scalar_split, WP.split]
  refine WP.seq (hS.withSp hsp ?_)
  rw [← WP.seq_nil, ← WP.split]
  refine scalarIn_ok hc hS.scr (modN_of hc F.mn) F.r2n
    fun s₁₀ hs₁₀ hM₁₀ g₁₀ rd₁₀ wr₁₀ U₁₀ _ dm em trm tdm tem => ?_
  obtain F₁₀ := F.unch h7 hn (fixedOk_slWk (l := [RM, DM, EM, TT, SM, SS, TMP]) (by decide)) U₁₀
  refine scalarOut_ok hc hs₁₀ hM₁₀ F₁₀.one dm em
    fun s₁₁ hs₁₁ g₁₁ rd₁₁ wr₁₁ U₁₁ ss_lt ss => WP.block_nil fun w₁₁ => ?_
  obtain hF := sl_le c h7 (i := FLAG) (by decide)
  refine WP.block_append (WP.mono (checkNonzero_ok c hs₁₁ h0 (sl_le c h7 (i := SS) (by decide)) (by omega_arith))
    fun s₁₂ ⟨f₁₂, k₁₂, O₁₂⟩ => ?_)
  obtain hs₁₂ := hs₁₁.of_keeps k₁₂ (by decide)
  obtain F₁₂ := (F₁₀.unch h7 hn (fixedOk_slWk (l := [RM, DM, EM, TT, SM, SS, TMP]) (by decide)) U₁₁).unch
    h7 hn fixedOk_flag O₁₂.unch
  obtain hsc : (⟨base, size⟩ : Region) ∈ s₀.wr ++ [below (s₀.gpr .esp) c.stk] :=
    List.mem_append_left _ (by rw [hp.wr, hb]; simp)
  obtain W₁₂ : Frame (s₀.wr ++ [below (s₀.gpr .esp) c.stk]) s₀.mem s₁₂.mem :=
    w₁₁.trans (frame_of_unch O₁₂.unch (fun w hw => by
      rw [List.mem_singleton.mp hw]; dsimp only; omega_arith) hsc)
  obtain acc₁₀ : sv c base s₁₀ ACC = sv c base s ACC :=
    sv_unch U₁₀ h7 hn (by decide) (apart_slWk (by decide) (by decide))
  obtain rr₁₂ : sv c base s₁₂ RR = sv c base s RR :=
    ((sv_flag O₁₂ h0 h7 hn (i := RR) (by decide) (by decide)).trans
      (sv_unch U₁₁ h7 hn (by decide) (apart_slWk (by decide) (by decide)))).trans
      (sv_unch U₁₀ h7 hn (by decide) (apart_slWk (by decide) (by decide)))
  obtain ss₁₂ : sv c base s₁₂ SS = sv c base s₁₁ SS := sv_flag O₁₂ h0 h7 hn (by decide) (by decide)
  -- The flag.
  obtain hflag : flagW c base s₁₂ =
      mask32 (decide ((((0 < dv c .sign s₀ ∧ dv c .sign s₀ < c.C.n) ∧ (0 < kv c .sign s₀ ∧ kv c .sign s₀ < c.C.n)) ∧
        sv c base s X % c.C.n ≠ 0) ∧ wordsVal s₁₁.mem base (c.sl SS) c.n ≠ 0) = true) := by
    rw [f₁₂, flagW, flag_unch U₁₁ h7 h0 hn (by decide), flag_unch U₁₀ h7 h0 hn (by decide), ← flagW, hS.flag,
      BitVec.allOnes_and, mask32_and, mask32_and, mask32_and]
    simp only [mask32, decide_eq_true_eq]
  obtain hesp : s₁₂.gpr .esp = s₀.gpr .esp := by
    rw [k₁₂.1 _ (by decide), g₁₁ _ (by decide), g₁₀ _ (by decide), hS.esp]
  obtain hrw : s₁₂.rd ++ s₁₂.wr = s₀.rd ++ s₀.wr := by
    rw [k₁₂.2.1, k₁₂.2.2, rd₁₁, wr₁₁, rd₁₀, wr₁₀, hS.rd, hS.wr]
  obtain hout := argLoad_frame (i := 0) ⟨argsR s₀, by rw [hp.rd]; simp, arg_contains hp.sp_fit (by decide)⟩
    (by
      rw [hp.wr]
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl | rfl)
      · exact hp.args_out.sub_left (arg_sub hp.sp_fit (by decide))
      · exact hp.args_sc.sub_left (arg_sub hp.sp_fit (by decide))
      · exact (below_disjoint_args hp.sp_lo (by have := hp.sp_fit; omega_arith) (by decide)).symm)
    hesp hrw W₁₂
  obtain hw : (⟨(arg s₀ 0).setWidth 64, 2 * c.C.len⟩ : Region) ∈ s₁₂.wr := by
    rw [k₁₂.2.2, wr₁₁, wr₁₀, hS.wr, hp.wr]; simp
  refine WP.mono (finish_ok hc hs₁₂ hout hp.out_fit hw (hb ▸ hp.out_sc) F₁₂.saved _ hflag)
    fun s' ⟨bytes, ret, saved, others, Oout⟩ => ⟨⟨saved, by rw [others _ (by decide), hesp],
      W₁₂.trans (frame_of_outside Oout (List.mem_append_left _ (by rw [hp.wr]; simp)))⟩, ?_⟩
  -- The specification.
  obtain hsig := signWith_eq hC (C := c.C) (d := dv c .sign s₀) (e := ev c .sign s₀) (k := kv c .sign s₀) hS.rep hS.x_lt hS.x
    (s := wordsVal s₁₁.mem base (c.sl SS) c.n) ss_lt (by
      rw [ss, trm, tdm, tem, acc₁₀, hS.acc, hS.rr, hS.d, hS.e, Lean.Grind.AddCommMonoid.add_comm])
  unfold SignPost
  obtain he : ofBytes (Spec.Ecdsa.bytesAt s₀.mem (ptr s₀ 2) c.C.len) >>> c.sh = ev c .sign s₀ :=
    congrArg (_ >>> ·) (shAt_self c E).symm
  rw [← dv_eq (A := .sign) (shAt_E_D c), ← kv_eq (A := .sign) (shAt_E_K c), hashToInt_eq c, he, hsig]
  rw [ss₁₂, rr₁₂, hS.rr] at bytes
  by_cases hP : 1 ≤ dv c .sign s₀ ∧ dv c .sign s₀ < c.C.n ∧ 1 ≤ kv c .sign s₀ ∧ kv c .sign s₀ < c.C.n ∧
      sv c base s X % c.C.n ≠ 0 ∧ wordsVal s₁₁.mem base (c.sl SS) c.n ≠ 0
  · have hd : decide ((((0 < dv c .sign s₀ ∧ dv c .sign s₀ < c.C.n) ∧ (0 < kv c .sign s₀ ∧ kv c .sign s₀ < c.C.n)) ∧
        sv c base s X % c.C.n ≠ 0) ∧ wordsVal s₁₁.mem base (c.sl SS) c.n ≠ 0) = true := by
      simp only [decide_eq_true_eq]; omega_arith
    rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
    refine ⟨by rw [ret, hd]; rfl, ?_⟩
    rw [bytes, hd, ite_eq_left_of_eq_true _ _ (eq_true rfl), Spec.Ecdsa.encode]
  · have hd : decide ((((0 < dv c .sign s₀ ∧ dv c .sign s₀ < c.C.n) ∧ (0 < kv c .sign s₀ ∧ kv c .sign s₀ < c.C.n)) ∧
        sv c base s X % c.C.n ≠ 0) ∧ wordsVal s₁₁.mem base (c.sl SS) c.n ≠ 0) = false := by
      simp only [decide_eq_false_iff_not]; omega_arith
    rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
    refine ⟨by rw [ret, hd]; rfl, ?_⟩
    rw [bytes, hd]; rfl

theorem sign_eq (c : Cfg) : c.sign = .seq (.block c.setup) (.seq (bits (c.sl K) (bitsAt c.n 0) (8 * c.n))
    (.seq (bits (c.sl EXPP) (bitsAt c.n 1) (8 * c.n)) (.seq (bits (c.sl EXPN) (bitsAt c.n 2) (8 * c.n))
    (.seq (c.gen Args.sign.ao) (.seq c.pPow (.seq c.middle
      (.seq c.nPow c.scalar))))))) := rfl

/-- The stack the parts of `sign` use: no write of `esp`, and at most
`c.stk` bytes below it. -/
structure SignSp (c : Cfg) : Prop where
  ladder : SpOk (c.gen Args.sign.ao) c.stk
  pPow : SpOk c.pPow c.stk
  middle : SpOk c.middle c.stk
  nPow : SpOk c.nPow c.stk
  scalar : SpOk (scalarOps c) c.stk

/-- `SignSp` from the whole code's. -/
theorem SignSp.of (h : SpOk c.sign c.stk) : SignSp c := by
  rw [sign_eq] at h
  have h₁ := h.right.right.right.right
  have h₂ := h₁.right.right.right
  refine ⟨h₁.left, h₁.right.left, h₁.right.right.left, h₂.left, ?_⟩
  have h₃ := h₂.right
  rw [scalar_split] at h₃
  exact (SpOk.split _ _ _ h₃).1

end VG.Proof.Ecdsa.X86
