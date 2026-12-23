module

public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Round.RowPack
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Contracts
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.RowPack
import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
public import VerifiedGarbage.Proof.MlDsa.Round.Decompose
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.LazyNtt
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLanes
import VerifiedGarbage.Proof.MlKem.X86_64.Cbd
import VerifiedGarbage.Proof.MlKem.X86_64.VPack
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
public import VerifiedGarbage.Proof.MlDsa.Round.Mem
public import VerifiedGarbage.Proof.MlDsa.W1Contract
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.W1
import VerifiedGarbage.Proof.Framework.X86_64.Steps
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.SimpleBitPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.PackY
import VerifiedGarbage.Proof.MlKem.X86_64.Encode12Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncodeAvx2
import VerifiedGarbage.Proof.MlKem.X86_64.S4Vec
import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
public import VerifiedGarbage.Proof.MlKem.X86_64.VLanes
public import VerifiedGarbage.Proof.MlDsa.RowPackContract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Contracts
import VerifiedGarbage.Proof.MlDsa.Arith.Zq
import VerifiedGarbage.Proof.MlKem.Bits

/-!
# ML-DSA on x86-64: `vg_mldsa_row_pack`

Untrusted: everything here is checked by Lean. With `u = (t + s mod q) + 2¹² - 1`
(`uF`), `Power2Round` gives `⌊u / 2¹³⌋` (`hiF`) and `t₀` with `2¹² - t₀` the low
13 bits of `¬u` (`loF`). One lane computes them for eight coefficients and joins
them in pairs (`fieldsX_ok`); the pairs are written as `SimpleBitPack` and
`BitPack` write them (`put_ok`). The AVX2 version (`y`) does in each lane what
the SSE2 one does, and writes with `vg_mldsa_bit_pack_avx2`'s code.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Round.RowPack

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Round.RowPack
open VG.Spec.MlDsa (q)
open VG.Impl.MlKem.X86_64 (xb xmov toY at_)
open VG.Proof.MlKem.X86_64 (XOnly Keep)
open VG.Proof.MlDsa.X86_64.Arith.AddWindows (sseOnly EOnly Ln em_ok EOnly.refl)
open VG.Proof.MlDsa.X86_64.Round.W1 (dd dword_dd two8 word_pack)
open VG.Proof.MlDsa.X86_64.Pack.PackY (pmadd_pair)
open VG.Proof.MlDsa.X86_64.Arith (qV csubV caddV csubL caddL dword_caddV dword_psubd dword_qV csubL_toNat)

/-! ## A coefficient -/

/-- `(x mod q) + 2¹² - 1`. -/
def uF (x : Nat) : Nat := x % q + 4095
/-- The high bits `Power2Round` gives. -/
def hiF (x : Nat) : Nat := uF x / 8192
/-- `2¹² - t₀`, of the low bits `t₀` `Power2Round` gives. -/
def loF (x : Nat) : Nat := 8191 - uF x % 8192

theorem hiF_lt (x : Nat) : hiF x < 2 ^ 10 := by
  unfold hiF uF; have := Nat.mod_lt x (show 0 < q by decide); rw [VG.Proof.MlDsa.Round.q_eq] at *; omega_arith

theorem loF_lt (x : Nat) : loF x < 2 ^ 13 := by unfold loF; omega_arith

theorem not_and_toNat (v : BitVec 32) : (~~~v &&& 8191#32).toNat = 8191 - v.toNat % 8192 := by
  rw [BitVec.toNat_and, BitVec.toNat_not, show (8191#32).toNat = 2 ^ 13 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := v.isLt; omega_arith

theorem dword_pandn (a b : BitVec 128) {i : Nat} (hi : i < 4) : dword (XBinOp.eval .pandn a b) i = ~~~dword a i &&& dword b i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [XBinOp.eval, dword, hj, show 32 * i + j < 128 by omega_using [hi, hj]]

/-! ## A lane -/

theorem qV_eq : qV = dd 8380417#32 := by decide

/-- A lane of the constants. -/
structure Lc (t : State) : Prop where
  c15 : t.xmm .xmm15 = qV
  c14 : t.xmm .xmm14 = dd 4095#32
  c12 : t.xmm .xmm12 = dd 8191#32
  c11 : t.xmm .xmm11 = dd (BitVec.ofNat 32 (1024 * 65536 + 1))
  c10 : t.xmm .xmm10 = dd (BitVec.ofNat 32 (8192 * 65536 + 1))

theorem Lc.keep {t t' : State} (h : Lc t) (hk : ∀ r ∈ [XReg.xmm10, .xmm11, .xmm12, .xmm14, .xmm15], t'.xmm r = t.xmm r) : Lc t' :=
  ⟨(hk _ (by simp)).trans h.c15, (hk _ (by simp)).trans h.c14, (hk _ (by simp)).trans h.c12, (hk _ (by simp)).trans h.c11,
    (hk _ (by simp)).trans h.c10⟩

/-- `red` on a register. -/
def redV (y : Bool) (x : BitVec 128) : BitVec 128 := bif y then Arith.Lazy.csubVS x else csubV x

theorem dword_redV (y : Bool) {x : BitVec 128} {i : Nat} (hi : i < 4) (h : (dword x i).toNat < 2 * q) :
    (dword (redV y x) i).toNat = (dword x i).toNat % q := by
  cases y
  · rw [redV, Bool.cond_false, csubV, dword_caddV _ hi, dword_psubd _ _ hi, dword_qV hi, ← csubL, csubL_toNat h,
      Arith.condSub_eq h]
  · rw [redV, Bool.cond_true, Arith.Lazy.dword_csubVS _ hi]; exact Arith.Lazy.csubS_toNat h

theorem red_ok (y : Bool) {t : State} (hc : t.xmm .xmm15 = qV) {r : XReg} (hr : r = .xmm0 ∨ r = .xmm1) :
    WP isa (.block (red y r)) t fun t' => t'.xmm r = redV y (t.xmm r) ∧ XOnly [r, .xmm2] t t' := by
  have e : ∀ r, red y r = bif y then Impl.MlDsa.X86_64.Arith.vcsubS r .xmm2 else Impl.MlDsa.X86_64.Arith.vcsub r .xmm2 := fun _ => rfl
  rw [e]
  cases y
  · rcases hr with rfl | rfl <;>
      simp only [Bool.cond_false, Impl.MlDsa.X86_64.Arith.vcsub, Impl.MlDsa.X86_64.Arith.vcadd, xmov, xb] <;>
      vrun [eval_movdqa] <;> exact ⟨by rw [hc]; rfl, by xonly⟩
  · rcases hr with rfl | rfl <;> simp only [Bool.cond_true, Impl.MlDsa.X86_64.Arith.vcsubS, xmov, xb] <;>
      vrun [eval_movdqa] <;> exact ⟨by rw [hc]; rfl, by xonly⟩

theorem word_pair (i : Nat) (hi : i < 4) : ∀ d ∈ [10, 13],
    word (dd (BitVec.ofNat 32 (2 ^ d * 65536 + 1))) (2 * i) = 1 ∧ word (dd (BitVec.ofNat 32 (2 ^ d * 65536 + 1))) (2 * i + 1) = BitVec.ofNat 16 (2 ^ d) := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide

theorem dword_u {x : BitVec 32} (h : x.toNat < q) : (x + 4095#32).toNat = x.toNat + 4095 := by
  rw [BitVec.toNat_add, show (4095#32).toNat = 4095 from rfl]; rw [VG.Proof.MlDsa.Round.q_eq] at h; exact Nat.mod_eq_of_lt (by omega_using [h])

/-- Pairs of fields of `d` bits, the `W k` of the words of `packssdw a b`, joined by `pmaddwd`. -/
theorem pairs_ok {a b : BitVec 128} {d : Nat} (hd : d ∈ [10, 13]) {W : Nat → Nat} (hw : ∀ k < 8, (two8 a b k).toNat = W k)
    (hl : ∀ k < 8, W k < 2 ^ d) {i : Nat} (hi : i < 4) :
    (dword (XBinOp.eval .pmaddwd (XBinOp.eval .packssdw a b) (dd (BitVec.ofNat 32 (2 ^ d * 65536 + 1)))) i).toNat =
      W (2 * i) + 2 ^ d * W (2 * i + 1) := by
  have d13 : d ≤ 13 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega_using [hd]
  have p13 : 2 ^ d ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) d13
  have small : ∀ k < 8, (word (XBinOp.eval .packssdw a b) k).toNat = W k := fun k hk => by
    rw [MlKem.X86_64.word_packssdw_small _ _ hk (fun j hj => ?_) fun j hj => ?_, ← hw k hk, two8]
    · split <;> rfl
    · have := hl j (by omega_using [hj]); rw [← hw j (by omega_using [hj]), two8, ite_eq_left hj] at this; omega_arith
    · have := hl (j + 4) (by omega_using [hj]); rw [← hw _ (by omega_using [hj]), two8, ite_eq_right (by omega_using []),
        Nat.add_sub_cancel] at this; omega_arith
  obtain ⟨w0, w1⟩ := word_pair i hi d hd
  rw [pmadd_pair d13 w0 w1 hi (by rw [small _ (by omega_using [hi])]; exact hl _ (by omega_using [hi]))
    (by rw [small _ (by omega_using [hi])]; exact hl _ (by omega_using [hi])), small _ (by omega_using [hi]), small _ (by omega_using [hi])]

/-- Coefficient `k` of the sums in a lane. -/
abbrev cc (t : State) (k : Nat) : Nat := (two8 (t.xmm .xmm0) (t.xmm .xmm1) k).toNat

theorem two8_dword {a b : BitVec 128} {F : BitVec 32 → BitVec 32} {f : BitVec 128 → BitVec 128} (hf : ∀ x, ∀ i < 4, dword (f x) i = F (dword x i))
    {k : Nat} (hk : k < 8) : two8 (f a) (f b) k = F (two8 a b k) := by
  unfold two8; split
  · rename_i h; exact hf a k h
  · exact hf b _ (by omega_using [hk])

theorem fieldsX_ok (y : Bool) {t : State} (hc : Lc t) (h : ∀ k < 8, cc t k < 2 * q) :
    WP isa (.block (fieldsX y)) t fun t' =>
      (∀ i < 4, (dword (t'.xmm .xmm0) i).toNat = hiF (cc t (2 * i)) + 2 ^ 10 * hiF (cc t (2 * i + 1))) ∧
      (∀ i < 4, (dword (t'.xmm .xmm5) i).toNat = loF (cc t (2 * i)) + 2 ^ 13 * loF (cc t (2 * i + 1))) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm5] t t' := by
  rw [fieldsX, WP.block_append_iff]
  refine WP.mono (red_ok y hc.c15 (.inl rfl)) fun s1 ⟨v1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (red_ok y (by rw [o1.xmm _ (by decide)]; exact hc.c15) (.inr rfl)) fun s2 ⟨v2, o2⟩ => ?_
  have hc2 : Lc s2 := hc.keep fun r hr => by rw [o2.xmm r (by revert r; decide), o1.xmm r (by revert r; decide)]
  have r : ∀ k < 8, (two8 (s2.xmm .xmm0) (s2.xmm .xmm1) k).toNat = cc t k % q := fun k hk => by
    rw [v2, o2.xmm _ (by decide), v1, o1.xmm _ (by decide)]
    have hk' := h k hk
    by_cases h' : k < 4
    · simp only [cc, two8, h', ↓reduceIte] at hk' ⊢; exact dword_redV y h' hk'
    · simp only [cc, two8, h', ↓reduceIte] at hk' ⊢; exact dword_redV y (by omega_using [hk, h']) hk'
  have rq : ∀ k < 8, (two8 (s2.xmm .xmm0) (s2.xmm .xmm1) k).toNat < q := fun k hk => by
    rw [r k hk]; exact Nat.mod_lt _ (by decide)
  obtain ⟨e15, e14, e12, e11, e10⟩ := hc2
  simp only [xmov, xb]
  vrun [eval_movdqa]
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [e14, e11]
    refine pairs_ok (W := fun k => hiF (cc t k)) (by simp) (fun k hk => ?_) (fun k _ => hiF_lt _) hi
    rw [two8_dword (F := fun v => (v + 4095#32) >>> 13) (f := fun x => XShiftOp.eval .psrld (XBinOp.eval .paddd x (dd 4095#32)) 13) (fun x i hi => by rw [dword_psrld _ _ (by decide) hi, dword_paddd _ _ hi, dword_dd _ hi]; rfl) hk,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, dword_u (rq k hk), r k hk]; rfl
  · rw [e14, e12, e10]
    refine pairs_ok (W := fun k => loF (cc t k)) (by simp) (fun k hk => ?_) (fun k _ => loF_lt _) hi
    rw [two8_dword (F := fun v => ~~~(v + 4095#32) &&& 8191#32) (f := fun x => XBinOp.eval .pandn (XBinOp.eval .paddd x (dd 4095#32)) (dd 8191#32)) (fun x i hi => by rw [dword_pandn _ _ hi, dword_paddd _ _ hi, dword_dd _ hi, dword_dd _ hi]) hk,
      not_and_toNat, dword_u (rq k hk), r k hk]; rfl
  · exact ((o1.trans o2).trans (by xonly : XOnly [.xmm0, .xmm1, .xmm2, .xmm5] s2 _)).mono (by decide)

/-! ## Eight coefficients of each lane -/

variable {y : Bool}

open VG.Proof.MlDsa.Arith (coeffAddr coeffAddr_add)
open VG.Proof.MlDsa (coeffAt)
open VG.Proof.MlDsa.X86_64.Round.W1 (ld_ok dword_coeff pR_c EOnly.gpr)
open VG.Proof.MlDsa.X86_64.Arith.AddWindows (opM_ok wid_eq)

/-- The constants, in each lane. -/
def Cs (y : Bool) (s : State) : Prop := ∀ l < Ln y, Lc (s.proj l)

theorem Cs.keep {rs : List XReg} {s s' : State} (h : Cs y s) (o : EOnly y rs s s')
    (hr : ∀ r ∈ [XReg.xmm10, .xmm11, .xmm12, .xmm14, .xmm15], r ∉ rs) : Cs y s' := fun l hl =>
  (h l hl).keep fun r hm => o.lane r (hr r hm) l hl

/-- Coefficient `c` of `t + s`. -/
def sv (m : Mem) (T S : Addr) (c : Nat) : Nat := (coeffAt m T c).toNat + (coeffAt m S c).toNat

/-- Coefficient `k` of lane `l`. -/
def ix (y : Bool) (l k : Nat) : Nat := 4 * l + k + (if k < 4 then 0 else 4 * Ln y - 4)

/-- What `fields` needs of memory. -/
structure InP (m : Mem) (T S : Addr) (s : State) : Prop where
  mem : s.mem = m
  pt : Arith.pR T ∈ s.rd ++ s.wr
  ps : Arith.pR S ∈ s.rd ++ s.wr
  rt : ∀ c < 256, (coeffAt m T c).toNat < q
  rs : ∀ c < 256, (coeffAt m S c).toNat < q

theorem InP.keep {m : Mem} {T S : Addr} {rs : List XReg} {s s' : State} (hi : InP m T S s) (o : EOnly y rs s s') : InP m T S s' :=
  ⟨o.mem.trans hi.mem, by rw [o.rd, o.wr]; exact hi.pt, by rw [o.rd, o.wr]; exact hi.ps, hi.rt, hi.rs⟩

theorem laneSse_fields : ∀ y, laneSseBlock (toY (fieldsX y)) = some (fieldsX y) ∧ sseOnly (fieldsX y) = true := by decide +kernel

theorem fields_ok {m : Mem} {T S : Addr} {j : Nat} (hj : j + 8 * Ln y ≤ 256) {s : State} (hc : Cs y s) (hi : InP m T S s)
    (ht : s.gpr .rdi = coeffAddr T j) (hs : s.gpr .rsi = coeffAddr S j) :
    WP isa (.block (fields y)) s fun s' => (∀ l < Ln y, ∀ i < 4,
      (dword (s'.lane .xmm0 l) i).toNat = hiF (sv m T S (j + ix y l (2 * i))) + 2 ^ 10 * hiF (sv m T S (j + ix y l (2 * i + 1))) ∧
      (dword (s'.lane .xmm5 l) i).toNat = loF (sv m T S (j + ix y l (2 * i))) + 2 ^ 13 * loF (sv m T S (j + ix y l (2 * i + 1)))) ∧
      EOnly y [.xmm0, .xmm1, .xmm2, .xmm5, .xmm13] s s' := by
  have hw : ∀ p : Addr, coeffAddr p j + BitVec.ofNat 64 (Impl.MlDsa.X86_64.Arith.Small.wid y) = coeffAddr p (j + 4 * Ln y) := fun p => by
    rw [wid_eq, show 16 * Ln y = 4 * (4 * Ln y) by omega_using [], coeffAddr_add]
  have z : ∀ p : Addr, coeffAddr p j + BitVec.ofNat 64 0 = coeffAddr p j := fun p => MlKem.X86_64.add_ofNat_zero _
  rw [fields, WP.block_append_iff]
  refine WP.mono (ld_ok (y := y) ⟨_, hi.pt, by rw [ht, z]; exact pR_c T (by omega_using [hj])⟩) fun s1 ⟨v1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (opM_ok (y := y) (op := .paddd) (vop := .vpaddd) rfl (d := .xmm0) (by decide) ⟨_, by rw [o1.rd, o1.wr]; exact hi.ps,
    by rw [o1.gpr, hs, z, wid_eq]; exact pR_c S (by omega_using [hj])⟩) fun s2 ⟨v2, o2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (ld_ok (y := y) ⟨_, by rw [o2.rd, o2.wr, o1.rd, o1.wr]; exact hi.pt,
    by rw [o2.gpr, o1.gpr, ht, hw]; exact pR_c T (by omega_using [hj])⟩) fun s3 ⟨v3, o3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (opM_ok (y := y) (op := .paddd) (vop := .vpaddd) rfl (d := .xmm1) (by decide) ⟨_, by rw [o3.rd, o3.wr, o2.rd, o2.wr, o1.rd, o1.wr]; exact hi.ps,
    by rw [o3.gpr, o2.gpr, o1.gpr, hs, hw, wid_eq]; exact pR_c S (by omega_using [hj])⟩) fun s4 ⟨v4, o4⟩ => ?_
  have o14 := ((o1.trans o2).trans o3).trans o4
  have hc4 : Cs y s4 := hc.keep o14 (by decide)
  have m4 : s4.mem = m := by rw [o4.mem, o3.mem, o2.mem, o1.mem, hi.mem]
  have sum : ∀ {c : Nat}, c < 256 → ∀ {a b : BitVec 32}, a = coeffAt m T c → b = coeffAt m S c → (a + b).toNat = sv m T S c := by
    rintro c hc a b rfl rfl
    have := hi.rt c hc; have := hi.rs c hc
    rw [BitVec.toNat_add, sv]; rw [VG.Proof.MlDsa.Round.q_eq] at *; exact Nat.mod_eq_of_lt (by omega_arith)
  have L : ∀ l < Ln y, ∀ k < 8, cc (s4.proj l) k = sv m T S (j + ix y l k) := fun l hl k hk => by
    have hl2 := Nat.lt_of_lt_of_le hl (Arith.AddWindows.Ln_le y)
    unfold cc two8 ix
    by_cases h4 : k < 4
    · simp only [h4, ↓reduceIte, Nat.add_zero]
      show (dword (s4.lane .xmm0 l) k).toNat = _
      rw [o4.lane _ (by decide) l hl, o3.lane _ (by decide) l hl, v2 l hl, dword_paddd _ _ h4, v1 l hl, o1.gpr, ht, hs, z, z, o1.mem, hi.mem,
        dword_coeff _ _ _ _ h4, dword_coeff _ _ _ _ h4]
      exact sum (by omega_using [hj, hl, h4]) (congrArg _ (by omega_using [])) (congrArg _ (by omega_using []))
    · simp only [h4, ↓reduceIte]
      show (dword (s4.lane .xmm1 l) (k - 4)).toNat = _
      rw [v4 l hl, dword_paddd _ _ (by omega_using [hk]), v3 l hl, o3.gpr, o2.gpr, o1.gpr, ht, hw, o3.mem, o2.mem, o1.mem, hi.mem, hs, hw,
        dword_coeff _ _ _ _ (by omega_using [hk]), dword_coeff _ _ _ _ (by omega_using [hk])]
      exact sum (by omega_using [hj, hl, hk, h4]) (congrArg _ (by omega_using [h4, hl])) (congrArg _ (by omega_using [h4, hl]))
  have P : ∀ l < Ln y, WP isa (.block (fieldsX y)) (s4.proj l) fun t' => (∀ i < 4,
      (dword (t'.xmm .xmm0) i).toNat = hiF (sv m T S (j + ix y l (2 * i))) + 2 ^ 10 * hiF (sv m T S (j + ix y l (2 * i + 1))) ∧
      (dword (t'.xmm .xmm5) i).toNat = loF (sv m T S (j + ix y l (2 * i))) + 2 ^ 13 * loF (sv m T S (j + ix y l (2 * i + 1)))) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm5] (s4.proj l) t' := fun l hl => by
    refine WP.mono (fieldsX_ok y (hc4 l hl) fun k hk => ?_) fun t' ⟨a, b, o⟩ => ⟨fun i h4 => ⟨?_, ?_⟩, o⟩
    · have hl2 := Nat.lt_of_lt_of_le hl (Arith.AddWindows.Ln_le y)
      rw [L l hl k hk, sv]
      have := hi.rt (j + ix y l k) (by unfold ix; split <;> omega_using [hj, hl, hk])
      have := hi.rs (j + ix y l k) (by unfold ix; split <;> omega_using [hj, hl, hk])
      omega_arith
    · rw [a i h4, L l hl _ (by omega_using [h4]), L l hl _ (by omega_using [h4])]
    · rw [b i h4, L l hl _ (by omega_using [h4]), L l hl _ (by omega_using [h4])]
  exact WP.mono (em_ok (laneSse_fields y).1 (laneSse_fields y).2 P) fun s5 ⟨v5, o5⟩ => ⟨v5, (o14.trans o5).mono (by decide)⟩


/-! ## Writing the fields -/

open VG.Proof.MlKem.X86_64 (Written WP.keep Keep.refl Keep.trans Keep.mono Keep.gpr)
open VG.Proof.MlDsa.X86_64.Pack.PackY (or_toNat)
open VG.Proof.MlDsa.X86_64.Pack (bytesOf written_writeW)

/-- Two doublewords of `2d` bits, joined in a quadword. -/
theorem join_q {x : BitVec 128} {d : Nat} (hd : d = 10 ∨ d = 13) {i : Nat} (hi : i < 2)
    (h0 : (dword x (2 * i)).toNat < 2 ^ (2 * d)) (h1 : (dword x (2 * i + 1)).toNat < 2 ^ (2 * d)) :
    (qword (XBinOp.eval .por (XShiftOp.eval .psrlq (XShiftOp.eval .psllq x 32) 32)
      (XShiftOp.eval .psllq (XShiftOp.eval .psrlq x 32) (BitVec.ofNat 8 (2 * d)))) i).toNat =
      (dword x (2 * i)).toNat + 2 ^ (2 * d) * (dword x (2 * i + 1)).toNat := by
  have q : (qword x i).toNat = (dword x (2 * i)).toNat + 2 ^ 32 * (dword x (2 * i + 1)).toNat := by
    rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl
    · exact MlKem.X86_64.CEY.toNat_qword0 x
    · exact MlKem.X86_64.CEY.toNat_qword1 x
  have e : (BitVec.ofNat 8 (2 * d)).toNat = 2 * d := by rcases hd with rfl | rfl <;> rfl
  have e32 : (32 : BitVec 8).toNat = 32 := rfl
  rw [show ∀ a b : BitVec 128, XBinOp.eval .por a b = a ||| b from fun _ _ => rfl, StraightY.qword_or,
    StraightY.qword_psrlq _ (by decide) hi, StraightY.qword_psllq _ (by decide) hi, StraightY.qword_psllq _ (by rw [e]; rcases hd with rfl | rfl <;> decide) hi,
    StraightY.qword_psrlq _ (by decide) hi, e, e32]
  have a := (dword x (2 * i)).isLt
  have b := (dword x (2 * i + 1)).isLt
  have A : ((qword x i <<< 32) >>> 32).toNat = (dword x (2 * i)).toNat := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, q]; omega_arith
  have B : ((qword x i >>> 32) <<< (2 * d)).toNat = 2 ^ (2 * d) * (dword x (2 * i + 1)).toNat := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, q]
    rcases hd with rfl | rfl <;> simp only [Nat.reduceMul, Nat.reducePow] at h1 ⊢ <;> omega_arith
  rw [or_toNat (by rw [A]; exact h0) B, A, B]

/-- `n` bytes of `N` written at `r8`. -/
structure Put (y : Bool) (rs : List XReg) (n N : Nat) (s s' : State) : Prop where
  wr : Written s.mem s'.mem (s.gpr .r8) n (bytesOf N)
  keep : Keep [.rax, .r10, .r11] s s'
  lane : ∀ r ∉ rs, ∀ l < Ln y, s'.lane r l = s.lane r l

theorem Put.mono {y : Bool} {rs rs' : List XReg} {n N : Nat} {s s' : State} (p : Put y rs n N s s') (h : ∀ r ∈ rs, r ∈ rs') :
    Put y rs' n N s s' := ⟨p.wr, p.keep, fun r hr => p.lane r fun e => hr (h r e)⟩

/-- Four doublewords of `2d` bits. -/
def n4 (d : Nat) (D : Nat → Nat) : Nat := D 0 + 2 ^ (2 * d) * D 1 + 2 ^ (4 * d) * (D 2 + 2 ^ (2 * d) * D 3)

theorem put_ok {r : XReg} (hr : r = .xmm0 ∨ r = .xmm5) {d : Nat} (hd : d = 10 ∨ d = 13) {s : State}
    (hv : ∀ k < 4, (dword (s.xmm r) k).toNat < 2 ^ (2 * d))
    (hw : ∀ u k, u + k ≤ d → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (put r d)) s (Put false [.xmm1, r] d (n4 d fun k => (dword (s.xmm r) k).toNat) s) := by
  have J := fun i hi => join_q (x := s.xmm r) hd (i := i) hi (hv _ (by omega_using [hi])) (hv _ (by omega_using [hi]))
  rw [put, WP.block_append_iff]
  refine WP.mono (Q := fun s' : State => ((s'.gpr .r10).toNat = (dword (s.xmm r) 0).toNat + 2 ^ (2 * d) * (dword (s.xmm r) 1).toNat ∧
    (s'.gpr .rax).toNat = (dword (s.xmm r) 2).toNat + 2 ^ (2 * d) * (dword (s.xmm r) 3).toNat ∧ s'.mem = s.mem ∧
    (∀ x, x ≠ r → x ≠ .xmm1 → s'.xmm x = s.xmm x)) ∧ Keep [.rax, .r10] s s') (WP.keep _ ?_ (by rfl)) fun s1 ⟨⟨a1, b1, m1, x1⟩, k1⟩ => ?_
  · rcases hr with rfl | rfl <;> simp only [xb, xmov] <;> vrund [eval_movdqa] <;>
      exact ⟨J 0 (by decide), (congrArg BitVec.toNat (Pack.qword_punpckhqdq0 _ _)).trans (J 1 (by decide)),
        fun x h0 h1 => by simp only [h0, h1, ite_false]⟩
  · have d13 : 2 ≤ d ∧ d ≤ 6 ∨ 10 ≤ d ∧ d ≤ 13 := by omega_using [hd]
    refine WP.mono (Pack.packJoin_ok d13 s1 (by rw [a1]; exact Pack.add_mul_lt (hv 0 (by decide)) (hv 1 (by decide)) (by omega_using []))
      (by rw [b1]; exact Pack.add_mul_lt (hv 2 (by decide)) (hv 3 (by decide)) (by omega_using [])) fun u k h => by
        rw [k1.2.2, k1.gpr (by decide)]; exact hw u k h) fun s2 ⟨⟨w2, x2, _⟩, k2⟩ => ⟨?_, (k1.trans k2).mono (by decide), fun x hx l hl => ?_⟩
    · rw [a1, b1, m1, k1.gpr (by decide)] at w2
      exact w2
    · rw [show l = 0 from Nat.lt_one_iff.mp hl]
      exact (congrFun x2 x).trans (x1 x (fun e => hx (by simp [e])) fun e => hx (by simp [e]))


open VG.Proof.MlKem.X86_64.S4 (LUpd wp_vvar)
open VG.Proof.MlDsa.X86_64.Pack.PackY (cA cB sh pair_ok packHi_ok Pairs num)

/-- The counts of `putY`, and 0. -/
structure Cy (s : State) : Prop where
  c9 : ∀ l < 2, s.lane .xmm9 l = cA 20
  c8 : ∀ l < 2, s.lane .xmm8 l = cA 26
  c7 : ∀ l < 2, s.lane .xmm7 l = cB 26
  z : ∀ l < 2, s.lane .xmm4 l = 0

theorem Cy.keep {s s' : State} (h : Cy s) (hk : ∀ r ∈ [XReg.xmm4, .xmm7, .xmm8, .xmm9], ∀ l < 2, s'.lane r l = s.lane r l) : Cy s' :=
  ⟨fun l hl => (hk _ (by simp) l hl).trans (h.c9 l hl), fun l hl => (hk _ (by simp) l hl).trans (h.c8 l hl),
    fun l hl => (hk _ (by simp) l hl).trans (h.c7 l hl), fun l hl => (hk _ (by simp) l hl).trans (h.z l hl)⟩

theorem cnts_ok {s : State} (hc : Cy s) {d : Nat} (hd : d = 20 ∨ d = 26) {l : Nat} (hl : l < 2) :
    s.lane (cnts d).1 l = cA d ∧ s.lane (cnts d).2 l = cB d := by
  rcases hd with rfl | rfl <;> simp only [cnts, ↓reduceIte, Nat.reduceEqDiff]
  · exact ⟨hc.c9 l hl, (hc.c9 l hl).trans (by decide)⟩
  · exact ⟨hc.c8 l hl, hc.c7 l hl⟩

/-- The pairs `putY` joins: in lane `l`, doublewords `2l` and `2l + 1` of lane `i`. -/
def pY (d : Nat) (D : Nat → Nat → Nat) (l i : Nat) : Nat := D i (2 * l) + 2 ^ d * D i (2 * l + 1)

/-- What `putY` writes. -/
def vY (d : Nat) (D : Nat → Nat → Nat) : Nat := num d (pY d D) 0 + 2 ^ (4 * d) * num d (pY d D) 1

theorem putY_ok {r : XReg} {d : Nat} (hd : d = 20 ∨ d = 26) {s : State} (hc : Cy s)
    (hv : ∀ l < 2, ∀ k < 4, (dword (s.lane r l) k).toNat < 2 ^ d)
    (hw : ∀ u k, u + k ≤ d → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (putY r d)) s (Put true [.xmm0, .xmm1] d (vY d fun l k => (dword (s.lane r l) k).toNat) s) := by
  have ne : (cnts d).1 ≠ .xmm0 ∧ (cnts d).2 ≠ .xmm0 := by rcases hd with rfl | rfl <;> decide
  unfold putY
  refine MlKem.X86_64.E12Y.wp_vpermqD8 fun s1 u1 => wp_vvar fun s2 u2 => wp_vvar fun s3 u3 => ?_
  have L : ∀ l < 2, ∀ k < 4, dword (s1.lane .xmm0 l) k = dword (s.lane r (k / 2)) (2 * l + k % 2) := fun l hl k hk => by
    rw [u1.val l hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl
    · simp only [↓reduceIte]; rw [MlKem.X86_64.Cbd.dword_punpcklqdq _ _ hk]
      rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    · simp only [Nat.one_ne_zero, ↓reduceIte]; rw [MlKem.X86_64.Cbd.dword_punpckhqdq _ _ hk]
      rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have P : Pairs d (pY d fun l k => (dword (s.lane r l) k).toNat) s3 := fun l hl => by
    have q := pair_ok (d := d) (by rcases hd with rfl | rfl <;> decide) (a := s1.lane .xmm0 l) fun e he => by
      rw [L l hl e he]; exact hv _ (by omega_using [he]) _ (by omega_using [hl, he])
    rw [L l hl 0 (by decide), L l hl 1 (by decide), L l hl 2 (by decide), L l hl 3 (by decide)] at q
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.add_zero] at q
    have c := cnts_ok hc hd hl
    rw [u3.val l hl, u2.val l hl, u2.other _ ne.2 l hl, u1.other _ ne.2 l hl, u1.other _ ne.1 l hl, c.1, c.2]
    exact q
  have hp : ∀ l < 2, ∀ i < 2, pY d (fun l k => (dword (s.lane r l) k).toNat) l i < 2 ^ (2 * d) := fun l hl i hi =>
    Pack.add_mul_lt (hv i hi _ (by omega_using [hl])) (hv i hi _ (by omega_using [hl])) (Nat.le_refl _)
  have g3 : s3.gpr = s.gpr := by rw [u3.gpr, u2.gpr, u1.gpr]
  have m3 : s3.mem = s.mem := by rw [u3.mem, u2.mem, u1.mem]
  have r3 : s3.rd = s.rd := by rw [u3.rd, u2.rd, u1.rd]
  have w3 : s3.wr = s.wr := by rw [u3.wr, u2.wr, u1.wr]
  refine WP.mono (packHi_ok (by omega_using [hd]) hp P (fun l hl => by
      rw [u3.other _ (by decide) l hl, u2.other _ (by decide) l hl, u1.other _ (by decide) l hl]; exact hc.z l hl)
    fun u k h => by rw [w3, g3]; exact hw u k h) fun s4 ⟨⟨w4, k4⟩, g4⟩ => ⟨?_, ⟨fun x hx => ?_, ?_, ?_⟩, fun x hx l hl => ?_⟩
  · rw [m3, g3] at w4; exact w4
  · rw [g4.gpr hx, g3]
  · rw [g4.2.1, r3]
  · rw [g4.2.2, w3]
  · have h0 : x ≠ .xmm0 := fun e => hx (by simp [e])
    rw [k4 x h0 (fun e => hx (by simp [e])) l hl, u3.other _ h0 l hl, u2.other _ h0 l hl, u1.other _ h0 l hl]


/-! ## A group of coefficients -/

open VG.Proof.MlDsa.X86_64.Round.W1 (nE nE_congr)

/-- Two outputs, each written a group further. -/
theorem two_step {m₀ m m₁ m₂ : Mem} {P S : Addr} {lP lS a b c e : Nat} {vP vS : Nat → Byte}
    (hf : Frame [⟨P, lP⟩, ⟨S, lS⟩] m₀ m) (hd : Region.Disjoint ⟨S, lS⟩ ⟨P, lP⟩)
    (hp : ∀ k < a, m (P + BitVec.ofNat 64 k) = vP k) (hs : ∀ k < b, m (S + BitVec.ofNat 64 k) = vS k)
    (w₁ : Written m m₁ (P + BitVec.ofNat 64 a) c fun j => vP (a + j)) (w₂ : Written m₁ m₂ (S + BitVec.ofNat 64 b) e fun j => vS (b + j))
    (hac : a + c ≤ lP) (hbe : b + e ≤ lS) (hlP : lP < 2 ^ 64) (hlS : lS < 2 ^ 64) :
    Frame [⟨P, lP⟩, ⟨S, lS⟩] m₀ m₂ ∧ (∀ k < a + c, m₂ (P + BitVec.ofNat 64 k) = vP k) ∧
      ∀ k < b + e, m₂ (S + BitVec.ofNat 64 k) = vS k := by
  obtain ⟨f₁, p₁⟩ := MlKem.X86_64.Written.step (Frame.refl _ m) hp w₁ hac hlP
  have s₁ : ∀ k < b, m₁ (S + BitVec.ofNat 64 k) = vS k := fun k hk =>
    (f₁.bytes (R := ⟨S, lS⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) (Nat.le_of_lt hlS)
      (show k < lS by omega_using [hk, hbe])).trans (hs k hk)
  obtain ⟨f₂, s₂⟩ := MlKem.X86_64.Written.step (Frame.refl _ m₁) s₁ w₂ hbe hlS
  refine ⟨hf.trans ((f₁.mono (by simp)).trans (f₂.mono (by simp))), fun k hk => ?_, s₂⟩
  exact (f₂.bytes (R := ⟨P, lP⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd.symm) (Nat.le_of_lt hlP)
    (show k < lP by omega_using [hk, hac])).trans (p₁ k hk)

/-- The bytes of two numbers, one after the other. -/
theorem bytesOf_split {A B w j : Nat} (hA : A < 2 ^ (8 * w)) :
    bytesOf (A + 2 ^ (8 * w) * B) j = if j < w then bytesOf A j else bytesOf B (j - w) := by
  apply BitVec.eq_of_toNat_eq
  split
  · rename_i h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 2 ^ (8 * w) * B = 2 ^ (8 * j) * (2 ^ 8 * (2 ^ (8 * w - 8 * j - 8) * B)) by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega_using [h],
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
  · rename_i h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 8 * j = 8 * w + 8 * (j - w) by omega_using [h], Nat.pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hA, Nat.zero_add]

/-- The widths. -/
abbrev W (w : Nat) : Prop := w = 10 ∨ w = 13

theorem nE_lt {w : Nat} (hw : W w) {E : Nat → Nat} (h : ∀ c < 8, E c < 2 ^ w) : nE w E < 2 ^ (8 * w) := by
  have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide)
  have := h 4 (by decide); have := h 5 (by decide); have := h 6 (by decide); have := h 7 (by decide)
  rcases hw with rfl | rfl <;> simp only [nE, Nat.reducePow, Nat.reduceMul] at * <;> omega_arith

/-- What `put` writes, in coefficients. -/
theorem n4_nE {w : Nat} (hw : W w) (F : Nat → Nat) : n4 w (fun k => F (2 * k) + 2 ^ w * F (2 * k + 1)) = nE w F := by
  rcases hw with rfl | rfl <;> simp only [n4, nE, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] <;> omega_arith

/-- What `putY` writes, in coefficients. -/
theorem vY_nE {w : Nat} (hw : W w) (F : Nat → Nat) :
    vY (2 * w) (fun l k => F (ix true l (2 * k)) + 2 ^ w * F (ix true l (2 * k + 1))) = nE w F + 2 ^ (8 * w) * nE w fun c => F (8 + c) := by
  rcases hw with rfl | rfl <;>
    simp only [vY, num, pY, nE, ix, Ln, Bool.cond_true, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte] <;>
    omega_arith

/-- Byte `k` of the encoding of the fields `F` of `w` bits, in groups of eight. -/
def outB (w : Nat) (F : Nat → Nat) (k : Nat) : Byte := bytesOf (nE w fun c => F (8 * (k / w) + c)) (k % w)

/-- The bytes of a group. -/
theorem outB_one {w : Nat} (hw : W w) {F : Nat → Nat} {g j : Nat} (hj : j < w) :
    outB w F (w * g + j) = bytesOf (nE w fun c => F (8 * g + c)) j := by
  have p : 0 < w := by omega_using [hw]
  rw [outB, Nat.mul_add_div p, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- The bytes of two groups. -/
theorem outB_two {w : Nat} (hw : W w) {F : Nat → Nat} (hF : ∀ c, F c < 2 ^ w) {g j : Nat} (hj : j < 2 * w) :
    outB w F (2 * w * g + j) = bytesOf ((nE w fun c => F (16 * g + c)) + 2 ^ (8 * w) * nE w fun c => F (16 * g + 8 + c)) j := by
  rw [bytesOf_split (nE_lt hw fun c _ => hF _)]
  split
  · rename_i h
    rw [show 2 * w * g + j = w * (2 * g) + j by rw [Nat.mul_comm 2 w, Nat.mul_assoc], outB_one hw h, show 8 * (2 * g) = 16 * g by omega_using []]
  · rename_i h
    rw [show 2 * w * g + j = w * (2 * g + 1) + (j - w) by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 w, Nat.mul_assoc]; omega_using [h, hj],
      outB_one hw (by omega_using [h, hj])]
    exact congrArg (fun N => bytesOf N (j - w)) (congrArg (nE w) (funext fun c => congrArg F (by omega_using [])))


theorem n4_congr {d : Nat} {D D' : Nat → Nat} (h : ∀ k < 4, D k = D' k) : n4 d D = n4 d D' := by
  unfold n4; rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem vY_congr {d : Nat} {D D' : Nat → Nat → Nat} (h : ∀ l < 2, ∀ k < 4, D l k = D' l k) : vY d D = vY d D' := by
  unfold vY num pY
  simp only [h 0 (by decide) 0 (by decide), h 0 (by decide) 1 (by decide), h 0 (by decide) 2 (by decide), h 0 (by decide) 3 (by decide),
    h 1 (by decide) 0 (by decide), h 1 (by decide) 1 (by decide), h 1 (by decide) 2 (by decide), h 1 (by decide) 3 (by decide), Nat.mul_zero,
    Nat.mul_one, Nat.zero_add, Nat.reduceAdd]

/-- What a step writes to an output of fields of `w` bits, from coefficient `j`. -/
def gv (y : Bool) (w : Nat) (F : Nat → Nat) (j : Nat) : Nat :=
  bif y then (nE w fun c => F (j + c)) + 2 ^ (8 * w) * nE w fun c => F (j + (8 + c)) else nE w fun c => F (j + c)

/-- One of the encodings of a step. -/
theorem put1_ok {r : XReg} (hr : r = .xmm0 ∨ r = .xmm5) {w : Nat} (hw : W w) {F : Nat → Nat} (hF : ∀ c, F c < 2 ^ w) {j : Nat} {s : State}
    (hv : ∀ l < Ln y, ∀ i < 4, (dword (s.lane r l) i).toNat = F (j + ix y l (2 * i)) + 2 ^ w * F (j + ix y l (2 * i + 1)))
    (hc : y = true → Cy s) (ho : ∀ u k, u + k ≤ w * Ln y → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (bif y then putY r (2 * w) else put r w)) s (Put y [.xmm0, .xmm1, r] (w * Ln y) (gv y w F j) s) := by
  have lt : ∀ a b, F a + 2 ^ w * F b < 2 ^ (2 * w) := fun a b => Pack.add_mul_lt (hF a) (hF b) (Nat.le_refl _)
  cases y
  · have hv0 : ∀ i < 4, (dword (s.xmm r) i).toNat = F (j + 2 * i) + 2 ^ w * F (j + (2 * i + 1)) := fun i hi => by
      have := hv 0 (by decide) i hi
      simp only [ix, Ln, Bool.cond_false, Nat.mul_zero, Nat.zero_add, Nat.sub_self, ite_self, Nat.add_zero] at this
      exact this
    refine WP.mono (put_ok hr hw (fun k hk => by rw [hv0 k hk]; exact lt _ _) fun u k h => ho u k (by simpa [Ln] using h)) fun s' p => ?_
    have e : n4 w (fun k => (dword (s.xmm r) k).toNat) = gv false w F j := by
      exact (n4_congr (D' := fun k => (fun c => F (j + c)) (2 * k) + 2 ^ w * (fun c => F (j + c)) (2 * k + 1)) hv0).trans (n4_nE hw (fun c => F (j + c)))
    rw [e] at p
    exact ⟨by rw [Ln, Bool.cond_false, Nat.mul_one]; exact p.wr, p.keep, (p.mono (by simp)).lane⟩
  · have hd : 2 * w = 20 ∨ 2 * w = 26 := by omega_using [hw]
    refine WP.mono (putY_ok hd (hc rfl) (fun l hl k hk => by rw [hv l hl k hk]; exact lt _ _) fun u k h => ho u k (by simpa [Ln, Nat.mul_comm] using h))
      fun s' p => ?_
    have e : vY (2 * w) (fun l k => (dword (s.lane r l) k).toNat) = gv true w F j := by
      exact (vY_congr (D' := fun l k => (fun c => F (j + c)) (ix true l (2 * k)) + 2 ^ w * (fun c => F (j + c)) (ix true l (2 * k + 1))) hv).trans
        (vY_nE hw (fun c => F (j + c)))
    rw [e] at p
    exact ⟨by rw [Ln, Bool.cond_true, Nat.mul_comm]; exact p.wr, p.keep, (p.mono (by simp)).lane⟩


/-- The fields of a step, as `fields` leaves them. -/
def Fl (y : Bool) (F G : Nat → Nat) (j : Nat) (s : State) : Prop := ∀ l < Ln y, ∀ i < 4,
  (dword (s.lane .xmm0 l) i).toNat = F (j + ix y l (2 * i)) + 2 ^ 10 * F (j + ix y l (2 * i + 1)) ∧
  (dword (s.lane .xmm5 l) i).toNat = G (j + ix y l (2 * i)) + 2 ^ 13 * G (j + ix y l (2 * i + 1))

theorem keep_setReg (s : State) (d : Reg) (v : BitVec 64) : Keep [d] s (s.setReg d v) :=
  ⟨fun r hr => RegUpd.gpr_setReg_of_ne _ _ fun e => hr (by simp [e]), rfl, rfl⟩

/-- Both encodings of a step. -/
theorem puts_ok {F G : Nat → Nat} (hF : ∀ c, F c < 2 ^ 10) (hG : ∀ c, G c < 2 ^ 13) {j : Nat} {s : State} (hv : Fl y F G j s)
    (hc : y = true → Cy s)
    (hp : ∀ u k, u + k ≤ 10 * Ln y → InRegions s.wr (s.gpr .rdx + BitVec.ofNat 64 u) k)
    (hs : ∀ u k, u + k ≤ 13 * Ln y → InRegions s.wr (s.gpr .r9 + BitVec.ofNat 64 u) k) :
    WP isa (.block (puts y)) s fun s' => ∃ m₁, Written s.mem m₁ (s.gpr .rdx) (10 * Ln y) (bytesOf (gv y 10 F j)) ∧
      Written m₁ s'.mem (s.gpr .r9) (13 * Ln y) (bytesOf (gv y 13 G j)) ∧ Keep [.rax, .r10, .r11, .r8] s s' ∧
      ∀ r ∉ [XReg.xmm0, .xmm1, .xmm5], ∀ l < Ln y, s'.lane r l = s.lane r l := by
  rw [puts, WP.block_append_iff]
  refine VG.X86_64.Steps.WP.cons (s' := s.setReg .r8 (s.gpr .rdx)) rfl (WP.block_nil ?_)
  rw [WP.block_append_iff]
  have k1 := keep_setReg s .r8 (s.gpr .rdx)
  refine WP.mono (put1_ok (y := y) (.inl rfl) (w := 10) (.inl rfl) hF (fun l hl i hi => (hv l hl i hi).1) (fun e => (hc e).keep fun _ _ _ _ => rfl) fun u k h => ?_) fun s2 p2 => ?_
  · rw [RegUpd.gpr_setReg_self]; exact hp u k h
  rw [WP.block_append_iff]
  refine VG.X86_64.Steps.WP.cons (s' := s2.setReg .r8 (s2.gpr .r9)) rfl (WP.block_nil ?_)
  have k3 := keep_setReg s2 .r8 (s2.gpr .r9)
  have l2 : ∀ r ∉ [XReg.xmm0, .xmm1], ∀ l < Ln y, s2.lane r l = s.lane r l := fun r hr l hl =>
    p2.lane r (fun e => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at e ⊢; rcases e with h | h | h <;> simp [h])) l hl
  have r9 : s2.gpr .r9 = s.gpr .r9 := by rw [p2.keep.gpr (by decide), k1.gpr (by decide)]
  refine WP.mono (put1_ok (y := y) (.inr rfl) (w := 13) (.inr rfl) hG (j := j) (fun l hl i hi => ?_) (fun e => (hc e).keep fun r hr l hl => ?_)
    fun u k h => ?_) fun s4 p4 => ⟨s2.mem, ?_, ?_, ?_, fun r hr l hl => ?_⟩
  · show (dword (s2.lane .xmm5 l) i).toNat = _
    rw [l2 _ (by decide) l hl]; exact (hv l hl i hi).2
  · show s2.lane r l = s.lane r l
    exact l2 r (by revert hr; revert r; decide) l (by rw [Ln, e]; exact hl)
  · rw [RegUpd.gpr_setReg_self, r9]; rw [RegUpd.wr_setReg, p2.keep.2.2, k1.2.2]; exact hs u k h
  · have w := p2.wr; rw [RegUpd.gpr_setReg_self] at w; exact w
  · have w := p4.wr; rw [RegUpd.gpr_setReg_self, r9] at w; exact w
  · exact (((k1.trans p2.keep).trans k3).trans p4.keep).mono (by decide)
  · rw [p4.lane r hr l hl]
    exact l2 r (fun e => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at e ⊢; rcases e with h | h <;> simp [h])) l hl


/-- The bytes of a step's encoding. -/
theorem gv_out {w : Nat} (hw : W w) {F F' : Nat → Nat} (hF' : ∀ c, F' c < 2 ^ w) {i : Nat} (hi : 8 * Ln y * i + 8 * Ln y ≤ 256)
    (e : ∀ c < 256, F c = F' c) {j' : Nat} (hj : j' < w * Ln y) :
    bytesOf (gv y w F (8 * Ln y * i)) j' = outB w F' (w * Ln y * i + j') := by
  cases y
  · simp only [Ln, Bool.cond_false, Nat.mul_one] at hi hj ⊢
    rw [outB_one hw hj, gv, Bool.cond_false]
    exact congrArg (fun N => bytesOf N j') (nE_congr fun c hc => e _ (by omega_using [hi, hc]))
  · simp only [Ln, Bool.cond_true] at hi hj ⊢
    rw [show w * 2 * i + j' = 2 * w * i + j' by rw [Nat.mul_comm w 2], outB_two hw hF' (by omega_using [hj]), gv, Bool.cond_true]
    refine congrArg (fun N => bytesOf N j') ?_
    rw [nE_congr (E' := fun c => F' (16 * i + c)) fun c hc => (e _ (by omega_using [hi, hc])).trans (congrArg F' (by omega_using [])),
      nE_congr (E' := fun c => F' (16 * i + 8 + c)) fun c hc => (e _ (by omega_using [hi, hc])).trans (congrArg F' (by omega_using []))]

/-- The pointers and the count. -/
theorem tail_ok (y : Bool) (s : State) :
    WP isa (.block ([.alu .add .rdi (.imm (BitVec.ofNat 32 (2 * Impl.MlDsa.X86_64.Arith.Small.wid y))),
      .alu .add .rsi (.imm (BitVec.ofNat 32 (2 * Impl.MlDsa.X86_64.Arith.Small.wid y))),
      .alu .add .rdx (.imm (bif y then 20 else 10)), .alu .add .r9 (.imm (bif y then 26 else 13)), .alu .sub .rcx (.imm 1)] : List Instr)) s
      fun s' => s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 (4 * (8 * Ln y)) ∧ s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 (4 * (8 * Ln y)) ∧
        s'.gpr .rdx = s.gpr .rdx + BitVec.ofNat 64 (10 * Ln y) ∧ s'.gpr .r9 = s.gpr .r9 + BitVec.ofNat 64 (13 * Ln y) ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
        ∀ r l, s'.lane r l = s.lane r l := by
  cases y <;> simp only [Impl.MlDsa.X86_64.Arith.Small.wid, Ln, Bool.cond_false, Bool.cond_true, Nat.reduceMul] <;> vrund [MlKem.X86_64.sx32] <;>
    exact ⟨congrArg _ (by decide), congrArg _ (by decide), congrArg _ (by decide), congrArg _ (by decide), fun _ _ => rfl⟩


/-! ## The loop -/

/-- What the loop is given. -/
structure Env (m : Mem) (T S pk sk : Addr) (rd wr : List Region) : Prop where
  rt : Arith.pR T ∈ rd
  rs : Arith.pR S ∈ rd
  rp : (⟨pk, 320⟩ : Region) ∈ wr
  rk : (⟨sk, 416⟩ : Region) ∈ wr
  dt : ∀ r ∈ [(⟨pk, 320⟩ : Region), ⟨sk, 416⟩], (Arith.pR T).Disjoint r
  ds : ∀ r ∈ [(⟨pk, 320⟩ : Region), ⟨sk, 416⟩], (Arith.pR S).Disjoint r
  dk : Region.Disjoint ⟨sk, 416⟩ ⟨pk, 320⟩
  ct : ∀ c < 256, (coeffAt m T c).toNat < q
  cs : ∀ c < 256, (coeffAt m S c).toNat < q

/-- The high bits of coefficient `c`. -/
abbrev hiO (m : Mem) (T S : Addr) (c : Nat) : Nat := hiF (sv m T S c)
/-- The field of the low bits of coefficient `c`. -/
abbrev loO (m : Mem) (T S : Addr) (c : Nat) : Nat := loF (sv m T S c)

/-- After `i` steps. -/
structure J (y : Bool) (m : Mem) (T S pk sk : Addr) (rd wr : List Region) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = coeffAddr T (8 * Ln y * i)
  rsi : s.gpr .rsi = coeffAddr S (8 * Ln y * i)
  rdx : s.gpr .rdx = pk + BitVec.ofNat 64 (10 * Ln y * i)
  r9 : s.gpr .r9 = sk + BitVec.ofNat 64 (13 * Ln y * i)
  rd : s.rd = rd
  wr : s.wr = wr
  cs : Cs y s
  cy : y = true → Cy s
  fr : Frame [⟨pk, 320⟩, ⟨sk, 416⟩] m s.mem
  bp : ∀ k < 10 * Ln y * i, s.mem (pk + BitVec.ofNat 64 k) = outB 10 (hiO m T S) k
  bs : ∀ k < 13 * Ln y * i, s.mem (sk + BitVec.ofNat 64 k) = outB 13 (loO m T S) k

theorem Cs.keep' {s s' : State} (h : Cs y s)
    (hk : ∀ r ∈ [XReg.xmm10, .xmm11, .xmm12, .xmm14, .xmm15], ∀ l < Ln y, s'.lane r l = s.lane r l) : Cs y s' := fun l hl =>
  (h l hl).keep fun r hm => hk r hm l hl

theorem step_ok {m : Mem} {T S pk sk : Addr} {rd wr : List Region} (E : Env m T S pk sk rd wr) {i : Nat}
    (hi : 8 * Ln y * (i + 1) ≤ 256) {s : State} (hI : J y m T S pk sk rd wr i s) :
    WP isa (.block (step y)) s fun s' => J y m T S pk sk rd wr (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧
      s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have hi' : 8 * Ln y * i + 8 * Ln y ≤ 256 := by rw [← Nat.mul_succ]; exact hi
  have hX : 8 * (Ln y * i) + 8 * Ln y ≤ 256 := by rw [← Nat.mul_assoc]; exact hi'
  have b10 : 10 * Ln y * i + 10 * Ln y ≤ 320 := by rw [Nat.mul_assoc]; omega_using [hX]
  have b13 : 13 * Ln y * i + 13 * Ln y ≤ 416 := by rw [Nat.mul_assoc]; omega_using [hX]
  have L2 := Arith.AddWindows.Ln_le y
  have et : ∀ c < 256, coeffAt s.mem T c = coeffAt m T c := fun c hc => VG.Proof.MlDsa.Round.coeffAt_frame hI.fr E.dt hc
  have es : ∀ c < 256, coeffAt s.mem S c = coeffAt m S c := fun c hc => VG.Proof.MlDsa.Round.coeffAt_frame hI.fr E.ds hc
  have ev : ∀ c < 256, sv s.mem T S c = sv m T S c := fun c hc => by unfold sv; rw [et c hc, es c hc]
  have inp : InP s.mem T S s := ⟨rfl, by rw [hI.rd]; exact List.mem_append_left _ E.rt, by rw [hI.rd]; exact List.mem_append_left _ E.rs,
    fun c hc => by rw [et c hc]; exact E.ct c hc, fun c hc => by rw [es c hc]; exact E.cs c hc⟩
  rw [step, WP.block_append_iff]
  refine WP.mono (fields_ok (j := 8 * Ln y * i) hi' hI.cs inp hI.rdi hI.rsi) fun s1 ⟨v1, o1⟩ => ?_
  have reg : ∀ {P : Addr} {n len : Nat} (b : Region), b = ⟨P, len⟩ → b ∈ wr → n * Ln y * i + n * Ln y ≤ len → len < 2 ^ 64 →
      ∀ u k, u + k ≤ n * Ln y → InRegions s1.wr (P + BitVec.ofNat 64 (n * Ln y * i) + BitVec.ofNat 64 u) k := by
    intro P n len b hb hm hl hl' u k h
    rw [o1.wr, hI.wr, Offset.add_add]
    exact ⟨b, hm, by rw [hb]; exact Offset.contains_base P (by omega_using [hl, h]) (by omega_using [hl, hl', h])⟩
  rw [WP.block_append_iff]
  refine WP.mono (puts_ok (F := hiO s.mem T S) (G := loO s.mem T S) (fun _ => hiF_lt _) (fun _ => loF_lt _) (j := 8 * Ln y * i)
    (fun l hl i' hi'' => v1 l hl i' hi'')
    (fun e => (hI.cy e).keep fun r hr l hl => o1.lane r (by revert hr; revert r; decide) l (by subst e; exact hl))
    (by rw [o1.gpr, hI.rdx]; exact reg _ rfl E.rp b10 (by decide))
    (by rw [o1.gpr, hI.r9]; exact reg _ rfl E.rk b13 (by decide))) fun s2 ⟨m₁, w₁, w₂, k2, l2⟩ => ?_
  refine WP.mono (tail_ok y s2) fun s3 ⟨a3, b3, c3, d3, e3, z3, m3, r3, w3, l3⟩ => ?_
  have g12 : ∀ r ∉ [Reg.rax, .r10, .r11, .r8], s2.gpr r = s.gpr r := fun r hr => by rw [k2.gpr hr, o1.gpr]
  rw [o1.mem, o1.gpr, hI.rdx] at w₁
  rw [o1.gpr, hI.r9] at w₂
  have st := two_step (vP := outB 10 (hiO m T S)) (vS := outB 13 (loO m T S)) hI.fr E.dk hI.bp hI.bs
    (w₁.congr fun j' hj => gv_out (.inl rfl) (fun _ => hiF_lt _) hi' (fun c hc => by simp only [hiO]; rw [ev c hc]) hj)
    (w₂.congr fun j' hj => gv_out (.inr rfl) (fun _ => loF_lt _) hi' (fun c hc => by simp only [loO]; rw [ev c hc]) hj)
    b10 b13 (by decide) (by decide)
  rw [← Nat.mul_succ, ← Nat.mul_succ] at st
  have cs3 : Cs y s3 := hI.cs.keep' fun r hr l hl => by
    rw [l3, l2 r (by revert hr; revert r; decide) l hl, o1.lane r (by revert hr; revert r; decide) l hl]
  refine ⟨⟨?_, ?_, ?_, ?_, by rw [r3, k2.2.1, o1.rd, hI.rd], by rw [w3, k2.2.2, o1.wr, hI.wr], cs3, fun e => ?_,
    by rw [m3]; exact st.1, by rw [m3]; exact st.2.1, by rw [m3]; exact st.2.2⟩, ?_, ?_⟩
  · rw [a3, g12 _ (by decide), hI.rdi, coeffAddr_add, Nat.mul_succ]
  · rw [b3, g12 _ (by decide), hI.rsi, coeffAddr_add, Nat.mul_succ]
  · rw [c3, g12 _ (by decide), hI.rdx, Offset.add_add, Nat.mul_succ]
  · rw [d3, g12 _ (by decide), hI.r9, Offset.add_add, Nat.mul_succ]
  · subst e
    exact (hI.cy rfl).keep fun r hr l hl => by
      rw [l3, l2 r (by revert hr; revert r; decide) l hl, o1.lane r (by revert hr; revert r; decide) l hl]
  · rw [e3, g12 _ (by decide)]
  · rw [z3, g12 _ (by decide)]


/-! ## The constants -/

open VG.Proof.MlKem.X86_64.D12Y (yconst_ok')

theorem cntY_ok (s : State) : WP isa (.block cntY) s fun s' => Cy s' ∧ Keep [.rax] s s' ∧ s'.mem = s.mem ∧
    ∀ r ∉ [XReg.xmm4, .xmm7, .xmm8, .xmm9], ∀ l < 2, s'.lane r l = s.lane r l := by
  unfold cntY
  refine yconst_ok' _ _ fun s1 a1 o1 g1 m1 r1 w1 => MlKem.X86_64.S4.wp_vshift fun s2 u2 => yconst_ok' _ _ fun s3 a3 o3 g3 m3 r3 w3 =>
    MlKem.X86_64.S4.wp_vshift fun s4 u4 => yconst_ok' _ _ fun s5 a5 o5 g5 m5 r5 w5 => MlKem.X86_64.S4.wp_vshift fun s6 u6 =>
    MlKem.X86_64.E12Y.wp_vblend fun s7 u7 => MlKem.X86_64.S4.wp_vbin fun s8 u8 => WP.block_nil ⟨⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_,
      fun l hl => ?_⟩, ⟨fun r hr => ?_, ?_, ?_⟩, ?_, fun r hr l hl => ?_⟩
  · rw [u8.other _ (by decide) l hl, u7.other _ (by decide) l hl, u6.other _ (by decide) l hl, o5 _ (by decide) l hl, u4.other _ (by decide) l hl,
      o3 _ (by decide) l hl, u2.val l hl, a1 l hl]; decide
  · rw [u8.other _ (by decide) l hl, u7.other _ (by decide) l hl, u6.other _ (by decide) l hl, o5 _ (by decide) l hl, u4.val l hl, a3 l hl]; decide
  · rw [u8.other _ (by decide) l hl, u7.val l hl, u6.other .xmm8 (by decide) 0 (by decide), u6.other .xmm8 (by decide) 1 (by decide),
      o5 .xmm8 (by decide) 0 (by decide), o5 .xmm8 (by decide) 1 (by decide), u4.val 0 (by decide), u4.val 1 (by decide), a3 0 (by decide),
      a3 1 (by decide), u6.val 0 (by decide), u6.val 1 (by decide), a5 0 (by decide), a5 1 (by decide)]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> decide
  · rw [u8.val l hl]; exact BitVec.xor_self
  · have hr : r ≠ .rax := by simpa using hr
    rw [u8.gpr, u7.gpr, u6.gpr, g5 r hr, u4.gpr, g3 r hr, u2.gpr, g1 r hr]
  · rw [u8.rd, u7.rd, u6.rd, r5, u4.rd, r3, u2.rd, r1]
  · rw [u8.wr, u7.wr, u6.wr, w5, u4.wr, w3, u2.wr, w1]
  · rw [u8.mem, u7.mem, u6.mem, m5, u4.mem, m3, u2.mem, m1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h4, h7, h8, h9⟩ := hr
    rw [u8.other _ h4 l hl, u7.other _ h7 l hl, u6.other _ h7 l hl, o5 _ h7 l hl, u4.other _ h8 l hl, o3 _ h8 l hl, u2.other _ h9 l hl, o1 _ h9 l hl]

open VG.Proof.MlDsa.X86_64.Round.W1 (cst_then)

theorem csts_ok (s : State) :
    WP isa (.block (csts y)) s fun s' => Cs y s' ∧ (y = true → Cy s') ∧ Keep [.rax] s s' ∧ s'.mem = s.mem := by
  unfold csts
  refine cst_then fun s1 v1 k1 m1 o1 => cst_then fun s2 v2 k2 m2 o2 => cst_then fun s3 v3 k3 m3 o3 => cst_then fun s4 v4 k4 m4 o4 =>
    cst_then fun s5 v5 k5 m5 o5 => ?_
  have k := ((((k1.trans k2).trans k3).trans k4).trans k5)
  have m : s5.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  have c5 : Cs y s5 := fun l hl => ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · show s5.lane .xmm15 l = _
    rw [o5 _ (by decide) l hl, o4 _ (by decide) l hl, o3 _ (by decide) l hl, o2 _ (by decide) l hl, v1 l hl, qV_eq]; rfl
  · show s5.lane .xmm14 l = _
    rw [o5 _ (by decide) l hl, o4 _ (by decide) l hl, o3 _ (by decide) l hl, v2 l hl]; rfl
  · show s5.lane .xmm12 l = _
    rw [o5 _ (by decide) l hl, o4 _ (by decide) l hl, v3 l hl]; rfl
  · show s5.lane .xmm11 l = _
    rw [o5 _ (by decide) l hl, v4 l hl]; rfl
  · show s5.lane .xmm10 l = _
    rw [v5 l hl]; rfl
  cases y
  · exact WP.block_nil ⟨c5, (fun e => by cases e), k.mono (by decide), m⟩
  · refine WP.mono (cntY_ok s5) fun s6 ⟨c6, k6, m6, l6⟩ => ⟨c5.keep' fun r hr l hl => l6 r (by revert hr; revert r; decide) l hl,
      fun _ => c6, (k.trans k6).mono (by decide), by rw [m6, m]⟩


/-! ## The function -/

theorem all_ok {m : Mem} {T S pk sk : Addr} {rd wr : List Region} (E : Env m T S pk sk rd wr) {s : State} (h1 : s.gpr .rdi = T)
    (h2 : s.gpr .rsi = S) (h3 : s.gpr .rdx = pk) (h4 : s.gpr .rcx = sk) (h5 : s.rd = rd) (h6 : s.wr = wr) (h7 : s.mem = m) :
    WP isa (rowPack y) s fun s' => Frame [⟨pk, 320⟩, ⟨sk, 416⟩] m s'.mem ∧ (∀ k < 320, s'.mem (pk + BitVec.ofNat 64 k) = outB 10 (hiO m T S) k) ∧
      ∀ k < 416, s'.mem (sk + BitVec.ofNat 64 k) = outB 13 (loO m T S) k := by
  have N : Ln y * (bif y then 16 else 32) = 32 := by cases y <;> rfl
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine VG.X86_64.Steps.WP.cons (s' := s.setReg .r9 (s.gpr .rcx)) rfl (WP.block_nil ?_)
  have k0 := keep_setReg s .r9 (s.gpr .rcx)
  rw [WP.block_append_iff]
  refine WP.mono (csts_ok (s.setReg .r9 (s.gpr .rcx))) fun s1 ⟨c1, y1, k1, m1⟩ => ?_
  refine VG.X86_64.Steps.WP.cons (s' := s1.setReg .rcx (BitVec.ofNat 64 (bif y then 16 else 32))) (by cases y <;> rfl) (WP.block_nil ?_)
  have k01 := k0.trans k1
  have g : ∀ r ∉ [Reg.r9, .rax], s1.gpr r = s.gpr r := fun r hr => k01.gpr (by simpa [or_comm] using hr)
  refine WP.seq (WP.mono (MlKem.X86_64.wp_countdown (N := bif y then 16 else 32) (by cases y <;> decide) (by cases y <;> decide)
    (J y m T S pk sk rd wr) (fun i hi s hI _ => step_ok E (by cases y <;> simp only [Ln, Bool.cond_false, Bool.cond_true] at hi ⊢ <;> omega_using [hi]) hI)
    (fun s hI => hI) ⟨?_, ?_, ?_, ?_, ?_, ?_, c1.keep' fun _ _ _ _ => rfl, fun e => (y1 e).keep fun _ _ _ _ => rfl, ?_, ?_, ?_⟩ rfl) fun s2 hJ => ?_)
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), g _ (by decide), h1, Nat.mul_zero, coeffAddr, Nat.mul_zero]; exact (MlKem.X86_64.add_ofNat_zero T).symm
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), g _ (by decide), h2, Nat.mul_zero, coeffAddr, Nat.mul_zero]; exact (MlKem.X86_64.add_ofNat_zero S).symm
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), g _ (by decide), h3, Nat.mul_zero]; exact (MlKem.X86_64.add_ofNat_zero pk).symm
  · rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), k1.gpr (by decide), RegUpd.gpr_setReg_self, h4, Nat.mul_zero]
    exact (MlKem.X86_64.add_ofNat_zero sk).symm
  · exact k01.2.1.trans h5
  · exact k01.2.2.trans h6
  · rw [show (s1.setReg .rcx _).mem = m from m1.trans h7]; exact Frame.refl _ _
  · intro k hk; rw [Nat.mul_zero] at hk; exact absurd hk (Nat.not_lt_zero _)
  · intro k hk; rw [Nat.mul_zero] at hk; exact absurd hk (Nat.not_lt_zero _)
  · have e1 : 10 * Ln y * (bif y then 16 else 32) = 320 := by rw [Nat.mul_assoc, N]
    have e2 : 13 * Ln y * (bif y then 16 else 32) = 416 := by rw [Nat.mul_assoc, N]
    have p : Frame [⟨pk, 320⟩, ⟨sk, 416⟩] m s2.mem ∧ (∀ k < 320, s2.mem (pk + BitVec.ofNat 64 k) = outB 10 (hiO m T S) k) ∧
        ∀ k < 416, s2.mem (sk + BitVec.ofNat 64 k) = outB 13 (loO m T S) k :=
      ⟨hJ.fr, fun k hk => hJ.bp k (by rw [e1]; exact hk), fun k hk => hJ.bs k (by rw [e2]; exact hk)⟩
    cases y
    · exact WP.block_nil p
    · exact VG.X86_64.Steps.WP.cons rfl (WP.block_nil p)

/-! ## The standard's bytes -/

theorem digits8 (d : Nat) (f : Nat → Nat) (a : Nat) : VG.Proof.MlKem.digits d ((List.range' a 8).map f) = nE d fun c => f (a + c) := by
  simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, VG.Proof.MlKem.digits_cons, VG.Proof.MlKem.digits_nil, nE,
    Nat.mul_zero, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

theorem chunk8 {L : List Nat} (hL : L.length = 256) {F : Nat → Nat} (hF : ∀ c < 256, L[c]! = F c) {g : Nat} (hg : g < 32) :
    (L.drop (8 * g)).take 8 = (List.range' (8 * g) 8).map F := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hL, List.length_map, List.length_range']; omega_using [hg]
  · intro c h1 h2
    rw [List.length_map, List.length_range'] at h2
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range', Nat.one_mul, ← hF _ (by omega_using [hg, h2]),
      getElem!_pos L _ (by rw [hL]; omega_using [hg, h2])]

/-- The bytes `outB` describes are those of the standard's packing of fields of `w` bits. -/
theorem packed8 {w : Nat} (hw : W w) {L : List Nat} (hL : L.length = 256) {F : Nat → Nat} (hF : ∀ c < 256, L[c]! = F c)
    (hlt : ∀ c, F c < 2 ^ w) {m : Mem} {out : Addr} (hb : ∀ k < 32 * w, m (out + BitVec.ofNat 64 k) = outB w F k) :
    Spec.Sha3.bytesAt m out (32 * w) = Spec.MlDsa.bitsToBytes (VG.Proof.MlDsa.Pack.fieldBits w L) := by
  have hl' : ∀ a ∈ L, a < 2 ^ w := fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
    rw [← getElem!_pos L c hc, hF c (by omega_using [hc, hL])]; exact hlt c
  apply List.ext_getElem
  · rw [VG.Proof.MlDsa.Pack.pack_length _ _ hL, Spec.Sha3.bytesAt, List.length_map, List.length_range]
  · intro k h1 h2
    rw [VG.Proof.MlDsa.Pack.pack_length _ _ hL] at h2
    refine Eq.trans ?_ (getElem!_pos _ k _)
    simp only [Spec.Sha3.bytesAt, List.getElem_map, List.getElem_range, hb k h2]
    have p : 0 < w := by omega_using [hw]
    have hk := Nat.div_add_mod k w
    have hi : k / w < 32 := Nat.div_lt_of_lt_mul (by omega_using [h2])
    have P := VG.Proof.MlDsa.Pack.pack_group (d := w) (c := 8) (nb := w) p (by omega_using []) hL hl' (g := k / w) (t := k % w)
      (Nat.mod_lt _ p) (by rw [hk]; exact h2)
    rw [hk, chunk8 hL hF hi, digits8] at P
    exact P.symm

open VG.Spec.MlDsa (Poly IPoly n add simpleBitPack bitPack power2Round bitlen)
open VG.Proof.MlDsa (Reduced polyAt rowPackSig rowPackContract)

/-- A row's `t`. -/
abbrev row (m : Mem) (T S : Addr) : Poly := add (polyAt m T) (polyAt m S)

theorem row_val {m : Mem} {T S : Addr} (hT : Reduced m T) (hS : Reduced m S) {c : Nat} (hc : c < 256) :
    ((row m T S)[c]!).val = sv m T S c % q := by
  rw [row, VG.Proof.MlDsa.Arith.add_get _ _ hc, Fin.val_add, VG.Proof.MlDsa.Round.polyAt_val hT hc, VG.Proof.MlDsa.Round.polyAt_val hS hc]; rfl

theorem toList_get {α : Type} [Inhabited α] (v : Vector α n) {c : Nat} (hc : c < 256) : v.toList[c]! = v[c]! := by
  rw [getElem!_pos v.toList c (by simpa [n] using hc), getElem!_pos v c hc, Vector.getElem_toList]

theorem pk_bytes {m m' : Mem} {T S pk : Addr} (hT : Reduced m T) (hS : Reduced m S)
    (hb : ∀ k < 320, m' (pk + BitVec.ofNat 64 k) = outB 10 (hiO m T S) k) :
    Spec.Sha3.bytesAt m' pk 320 = simpleBitPack ((row m T S).map fun c => (power2Round c).1.toNat) 1023 := by
  rw [VG.Proof.MlDsa.Pack.simpleBitPack_eq, show bitlen 1023 = 10 from by decide]
  refine packed8 (w := 10) (Or.inl rfl) (by simp [n]) (fun c hc => ?_) (fun c => hiF_lt _) hb
  rw [toList_get _ hc, VG.Proof.MlDsa.Round.map_get _ _ hc, VG.Proof.MlDsa.Round.power2Round_eq, Int.toNat_natCast, row_val hT hS hc]; rfl

theorem sk_bytes {m m' : Mem} {T S sk : Addr} (hT : Reduced m T) (hS : Reduced m S)
    (hb : ∀ k < 416, m' (sk + BitVec.ofNat 64 k) = outB 13 (loO m T S) k) :
    Spec.Sha3.bytesAt m' sk 416 = bitPack ((row m T S).map fun c => (power2Round c).2) 4095 4096 := by
  rw [VG.Proof.MlDsa.Pack.bitPack_eq, show bitlen (4095 + 4096) = 13 from by decide, ← Vector.toList_map]
  refine packed8 (w := 13) (Or.inr rfl) (by simp [n]) (fun c hc => ?_) (fun c => loF_lt _) hb
  rw [toList_get _ hc, VG.Proof.MlDsa.Round.map_get _ _ hc, VG.Proof.MlDsa.Round.map_get _ _ hc, VG.Proof.MlDsa.Round.power2Round_eq]
  rw [row_val hT hS hc]
  show _ = 8191 - (sv m T S c % q + 4095) % 8192
  omega_arith

/-! ## The contract -/

open VG.Proof.MlDsa.X86_64.Round (retR regsLo agree_regsLo)

/-- `vg_mldsa_row_pack(t = rdi, s = rsi, pk = rdx, sk = rcx)`. -/
def rowK : Contract isa where
  pre s :=
    s.rd = [Arith.pR (s.gpr .rdi), Arith.pR (s.gpr .rsi)] ∧ s.wr = [⟨s.gpr .rdx, 320⟩, ⟨s.gpr .rcx, 416⟩] ∧
    (Arith.pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rdx, 320⟩ ∧ (Arith.pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rcx, 416⟩ ∧
    (Arith.pR (s.gpr .rsi)).Disjoint ⟨s.gpr .rdx, 320⟩ ∧ (Arith.pR (s.gpr .rsi)).Disjoint ⟨s.gpr .rcx, 416⟩ ∧
    Region.Disjoint ⟨s.gpr .rdx, 320⟩ ⟨s.gpr .rcx, 416⟩ ∧
    (retR s).Disjoint (Arith.pR (s.gpr .rdi)) ∧ (retR s).Disjoint (Arith.pR (s.gpr .rsi)) ∧
    (retR s).Disjoint ⟨s.gpr .rdx, 320⟩ ∧ (retR s).Disjoint ⟨s.gpr .rcx, 416⟩ ∧
    Reduced s.mem (s.gpr .rdi) ∧ Reduced s.mem (s.gpr .rsi)
  post s s' :=
    Spec.Sha3.bytesAt s'.mem (s.gpr .rdx) 320 = simpleBitPack ((row s.mem (s.gpr .rdi) (s.gpr .rsi)).map fun c => (power2Round c).1.toNat) 1023 ∧
      Spec.Sha3.bytesAt s'.mem (s.gpr .rcx) 416 = bitPack ((row s.mem (s.gpr .rdi) (s.gpr .rsi)).map fun c => (power2Round c).2) 4095 4096
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .rsp = s₂.gpr .rsp

theorem row_correct (y : Bool) (s : State) (hs : rowK.pre s) :
    ∃ t s', Exec isa (rowPack y) s t s' ∧ abiPreserved s s' ∧ rowK.post s s' := by
  obtain ⟨h1, h2, d1, d2, d3, d4, d5, r1, r2, r3, r4, la, lb⟩ := hs
  have E : Env s.mem (s.gpr .rdi) (s.gpr .rsi) (s.gpr .rdx) (s.gpr .rcx) s.rd s.wr :=
    { rt := by rw [h1]; simp
      rs := by rw [h1]; simp
      rp := by rw [h2]; simp
      rk := by rw [h2]; simp
      dt := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [d1, d2]
      ds := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [d3, d4]
      dk := d5.symm
      ct := la
      cs := lb }
  obtain ⟨t, s', he, ⟨hf, hp, hk⟩, kp⟩ := WP.keep (c := rowPack y) [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]
    (all_ok (y := y) E rfl rfl rfl rfl rfl rfl rfl) (Proof.MlKem.X86_64.writesOnly_of (by cases y <;> decide +kernel))
  refine ⟨t, s', he, abiPreserved_of_exec (by cases y <;> decide +kernel) he
    (MlKem.X86_64.gprPreserved_of kp (by decide) hf fun r hr => ?_), pk_bytes la lb hp, sk_bytes la lb hk⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  exacts [r3, r4]

/-! ## Constant time -/

theorem row_ct (y : Bool) : ConstantTime isa rowK.pre rowK.pub (rowPack y) := by
  have agree : ∀ s₁ s₂, rowK.pre s₁ → rowK.pre s₂ → rowK.pub s₁ s₂ → taint.Agree (regsLo [.rdi, .rsi, .rdx, .rcx, .rsp] []) s₁ s₂ :=
    fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]) fun _ h => by cases h
  cases y
  · exact VG.Taint.constantTime (A := taint) _ agree (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) _ agree (by taint_decide)

/-! ## Its contract -/

/-- A state satisfying the precondition. -/
def rowSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x4000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 1024⟩, ⟨0x2000, 1024⟩]
  wr := [⟨0x3000, 320⟩, ⟨0x4000, 416⟩]

theorem row_verified (y : Bool) : Verified X86_64.target (rowPack y) (rowPackContract X86_64.abi) :=
  Verified.of_correct (row_correct y) (row_ct y) (by
    round_implies [rowPackContract, rowPackSig, rowK, X86_64.abi, X86_64.argRegs] [rowSat] using rowSat)

end VG.Proof.MlDsa.X86_64.Round.RowPack
